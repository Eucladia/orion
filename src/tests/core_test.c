INTERNAL void test_failf(TestContext *t, usize failing_line, const char *fmt, ...) {
  t->checks_failed++;

  va_list args;
  va_start(args, fmt);

  String8 test_name = t->current_test->test_name;
  String8 file_name = t->current_test->file_name;

  TempArena scratch = SCRATCH_BEGIN(&t->arena, 1);

  String8 err_msg = string8_format_v(scratch.arena, fmt, args);

  printf(
    "[FAILED] [%.*s:%zu] [%.*s]: %.*s\n", (int)file_name.count, file_name.ptr, failing_line,
    (int)test_name.count, test_name.ptr, (int)err_msg.count, err_msg.ptr
  );

  SCRATCH_END(scratch);

  va_end(args);
}

INTERNAL void expect_true_impl(TestContext *t, b32 got, String8 expr_str, usize failed_at) {
  if (!got) {
    const char *fmt = "Expected `%.*s` to be true.";

    test_failf(t, failed_at, fmt, (int)expr_str.count, expr_str.ptr);
  }
}

INTERNAL void expect_eq_usize_impl(TestContext *t, usize got, usize expected, usize failed_at) {
  if (got != expected) {
    const char *fmt = "Expected %zu, got %zu.";

    test_failf(t, failed_at, fmt, expected, got);
  }
}

INTERNAL void
expect_eq_string8_impl(TestContext *t, String8 got, String8 expected, usize failed_at) {
  if (!string8_equal(got, expected)) {
    const char *fmt = "Expected `%.*s`, got `%.*s`.";

    test_failf(t, failed_at, fmt, (int)expected.count, expected.ptr, (int)got.count, got.ptr);
  }
}
