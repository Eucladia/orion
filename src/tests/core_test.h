#ifndef CORE_TEST_H
#define CORE_TEST_H

typedef struct TestContext TestContext;
typedef struct TestCase TestCase;
typedef struct TestSuite TestSuite;
typedef void TestFn(TestContext *t);

struct TestContext {
  Arena *arena;
  TestCase *current_test;
  usize checks_passed;
  usize checks_count;
  usize failures;
};

struct TestCase {
  String8 file_name;
  String8 test_name;
  TestFn *fn;
  usize fn_line;
};

struct TestSuite {
  String8 name;
  TestCase *tests;
  usize tests_count;
};

// ----- Test creation
#define TEST_LINE_IDENT(fn) CONCAT_TOKENS(TEST_, CONCAT_TOKENS(fn, _LINE))
#define TEST_CASE(fn) { STRING8_LIT_INIT(__FILE__), STRING8_LIT_INIT(#fn), fn, TEST_LINE_IDENT(fn) }
#define TEST_SUITE(name, tests) { STRING8_LIT_INIT(name), (tests), ARRAY_COUNT(tests) }
// clang-format off
#define TEST_DEF(fn, ctx) enum { TEST_LINE_IDENT(fn) = __LINE__ }; INTERNAL void fn(TestContext *ctx)
// clang-format on

// ----- Functions

INTERNAL void test_failf(TestContext *test_ctx, usize failure_line, const char *fmt, ...);

// -----  Test helpers

INTERNAL void expect_true_impl(TestContext *t, b32 got, String8 expr_str, usize failed_at);
INTERNAL void expect_eq_usize_impl(TestContext *t, usize got, usize expected, usize failed_at);
INTERNAL void
expect_eq_string8_impl(TestContext *t, String8 got, String8 expected, usize failed_at);
INTERNAL void
expect_eq_string8_list_impl(TestContext *t, String8List got, String8List expected, usize failed_at);

#define EXPECT_TRUE(t, expr)           expect_true_impl(t, (expr), STRING8_LIT(#expr), __LINE__)
#define EXPECT_EQ_USIZE(t, got, exp)   expect_eq_usize_impl(t, (got), (exp), __LINE__)
#define EXPECT_EQ_STRING8(t, got, exp) expect_eq_string8_impl(t, (got), (exp), __LINE__)
#define EXPECT_EQ_STRING8_LIST(t, got, exp) expect_eq_string8_list_impl(t, (got), (exp), __LINE__)

#endif
