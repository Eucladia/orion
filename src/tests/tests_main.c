// ----- Headers
#include "core/core_include.h"
#include "os/os_include.h"
#include "orion/i8085_include.h"
#include "tests/core_test.h"
// -----  Definitions
DIAGNOSTIC_PUSH()
DIAGNOSTIC_IGNORE_UNUSED_FUNCTIONS()
#include "core/core_include.c"
#include "os/os_include.c"
#include "orion/i8085_include.c"
#include "tests/core_test.c"
DIAGNOSTIC_POP()

// ----- Tests
#include "tests/lexer_tests.h"
#include "tests/lexer_tests.c"
#include "tests/command_line_tests.c"

GLOBAL TestSuite ALL_TESTS[] = {
  TEST_SUITE("lexer", LEXER_TESTS),
  TEST_SUITE("command_line", COMMAND_LINE_TESTS),
};

GLOBAL CommandLineArgSpec CLI_ARGS_SPEC[] = {
  COMMAND_LINE_SPEC_OPT("exclude", MultiValue),
};

INTERNAL void program_entry_point(String8List args) {
  Arena *arena = ARENA_ALLOC();

  // ----- Handle CLI inputs
  CommandLine cmd_line
    = command_line_parse_from_string8_list(arena, args, CLI_ARGS_SPEC, ARRAY_COUNT(CLI_ARGS_SPEC));

  // Print ignored options
  if (cmd_line.ignored.node_count) {
    TempArena temp             = temp_begin(arena);
    String8List ignored_inputs = { 0 };

    // TODO: Add per-element prefix/suffix strings to string8_join?
    for (String8Node *node = cmd_line.ignored.first; node; node = node->next) {
      string8_list_pushf(
        temp.arena, &ignored_inputs, "`%.*s`", STRING8_FORMAT_UNPACK(node->string)
      );
    }

    String8 joined = string8_list_join(temp.arena, &ignored_inputs, STRING8_LIT(", "));

    printf("Ignored the following invalid inputs: %.*s.\n\n", STRING8_FORMAT_UNPACK(joined));

    temp_end(temp);
  }

  // Run all by default
  b32 run_all = cmd_line.inputs.node_count == 0;

  for (String8Node *node = cmd_line.inputs.first; node; node = node->next) {
    if (string8_equal_case_insensitive(node->string, STRING8_LIT("all"))) {
      run_all = 1;
      break;
    }
  }

  // ----- Test runner
  String8List ignore   = command_line_option_string8_list(&cmd_line, STRING8_LIT("exclude"));
  TestContext test_ctx = { .arena = arena };

  usize total_checks_count  = 0;
  usize total_checks_passed = 0;
  usize tests_passed        = 0;
  usize tests_failed        = 0;

  for (usize i = 0; i < ARRAY_COUNT(ALL_TESTS); i++) {
    TestSuite *suite = &ALL_TESTS[i];

    b32 should_run = run_all;

    // Check if we should run this test
    for (String8Node *node = cmd_line.inputs.first; node; node = node->next) {
      if (string8_contains(suite->name, node->string)) {
        should_run = 1;
        break;
      }
    }

    // Ignored has higher precedence over `all` and explicitly allowed
    for (String8Node *node = ignore.first; node; node = node->next) {
      if (string8_contains(suite->name, node->string)) {
        should_run = 0;
        break;
      }
    }

    if (!should_run) {
      continue;
    }

    for (usize j = 0; j < suite->tests_count; j++) {
      TestCase *test = &suite->tests[j];
      TempArena temp = temp_begin(test_ctx.arena);

      test_ctx.current_test = test;
      test->fn(&test_ctx);

      if (test_ctx.failures) {
        tests_failed++;
      } else {
        String8 file_name = test_ctx.current_test->file_name;
        String8 test_name = test_ctx.current_test->test_name;

        printf(
          "[PASSED] [%.*s:%zu] [%.*s]: All %zu checks passed.\n", STRING8_FORMAT_UNPACK(file_name),
          test_ctx.current_test->fn_line, STRING8_FORMAT_UNPACK(test_name), test_ctx.checks_count
        );

        tests_passed++;
      }

      total_checks_count += test_ctx.checks_count;
      total_checks_passed += test_ctx.checks_passed;

      test_ctx.failures      = 0;
      test_ctx.checks_count  = 0;
      test_ctx.checks_passed = 0;

      temp_end(temp);
    }

    // Newline to make it easier to visually disambiguate test suites
    printf("\n");
  }

  printf(
    "\nChecks Passed: %zu/%zu, Tests Passed: %zu/%zu.\n", total_checks_passed, total_checks_count,
    tests_passed, tests_failed + tests_passed
  );

  if (tests_failed) {
    os_exit(1);
  }
}
