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
  TestContext test_ctx = { .arena = ARENA_ALLOC(), .current_test = NULL, .checks_failed = 0 };
  usize tests_passed   = 0;
  usize tests_failed   = 0;

  for (usize i = 0; i < ARRAY_COUNT(ALL_TESTS); i++) {
    TestSuite *suite = &ALL_TESTS[i];

    for (usize j = 0; j < suite->tests_count; j++) {
      TestCase *test = &suite->tests[j];

      test_ctx.current_test = test;

      TempArena temp = temp_begin(test_ctx.arena);

      test->fn(&test_ctx);

      if (test_ctx.checks_failed) {
        tests_failed++;
      } else {
        String8 file_name = test_ctx.current_test->file_name;
        String8 test_name = test_ctx.current_test->test_name;

        printf(
          "[PASSED] [%.*s:%zu] [%.*s]\n", (int)file_name.count, file_name.ptr,
          test_ctx.current_test->fn_line, (int)test_name.count, test_name.ptr
        );

        tests_passed++;
      }

      test_ctx.checks_failed = 0;

      temp_end(temp);
    }
  }

  printf("\nTests Passed: %zu\nTests Failed: %zu\n", tests_passed, tests_failed);
}
