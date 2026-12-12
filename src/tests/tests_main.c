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

GLOBAL TestSuite ALL_TESTS[] = {
  TEST_SUITE("lexer", LEXER_TESTS),
};

INTERNAL void main_thread_entry_point(int argc, char **argv) {
  TestContext test_ctx = { 0 };
  test_ctx.arena       = ARENA_ALLOC();

  usize total_checks_count  = 0;
  usize total_checks_passed = 0;
  usize tests_passed        = 0;
  usize tests_failed        = 0;

  for (usize i = 0; i < ARRAY_COUNT(ALL_TESTS); i++) {
    TestSuite *suite = &ALL_TESTS[i];

    for (usize j = 0; j < suite->tests_count; j++) {
      TestCase *test = &suite->tests[j];

      test_ctx.current_test = test;

      TempArena temp = temp_begin(test_ctx.arena);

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
  }

  printf(
    "\nChecks Passed: %zu/%zu, Tests Passed: %zu/%zu.\n", total_checks_passed, total_checks_count,
    tests_passed, tests_failed + tests_passed
  );

  if (tests_failed) {
    os_exit(1);
  }
}
