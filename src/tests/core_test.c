INTERNAL void test_failf(TestContext *t, usize failing_line, const char *fmt, ...) {
  t->failures++;

  va_list args;
  va_start(args, fmt);

  String8 test_name = t->current_test->test_name;
  String8 file_name = t->current_test->file_name;

  TempArena scratch = SCRATCH_BEGIN(&t->arena, 1);

  String8 err_msg = string8_format_v(scratch.arena, fmt, args);

  printf(
    "[FAILED] [%.*s:%zu] [%.*s]: %.*s\n", STRING8_FORMAT_UNPACK(file_name), failing_line,
    STRING8_FORMAT_UNPACK(test_name), STRING8_FORMAT_UNPACK(err_msg)
  );

  SCRATCH_END(scratch);

  va_end(args);
}

INTERNAL void expect_true_impl(TestContext *t, b32 expr, String8 expr_str, usize failed_at) {
  t->checks_count++;

  if (expr) {
    t->checks_passed++;
  } else {
    test_failf(t, failed_at, "Expected `%.*s` to be true.", STRING8_FORMAT_UNPACK(expr_str));
  }
}

INTERNAL void expect_eq_usize_impl(TestContext *t, usize got, usize expected, usize failed_at) {
  t->checks_count++;

  if (got == expected) {
    t->checks_passed++;
  } else {
    test_failf(t, failed_at, "Expected %zu, got %zu.", expected, got);
  }
}

INTERNAL void
expect_eq_string8_impl(TestContext *t, String8 got, String8 expected, usize failed_at) {
  t->checks_count++;

  if (string8_equal(got, expected)) {
    t->checks_passed++;
  } else {
    test_failf(
      t, failed_at, "Expected `%.*s`, got `%.*s`.", STRING8_FORMAT_UNPACK(expected),
      STRING8_FORMAT_UNPACK(got)
    );
  }
}

INTERNAL void expect_eq_string8_list_impl(
  TestContext *t, String8List got, String8List expected, usize failed_at
) {
  t->checks_count++;

  b32 failed = got.node_count != expected.node_count;

  if (!failed) {
    String8Node *got_node = got.first;
    String8Node *exp_node = expected.first;

    while (got_node && exp_node) {
      if (!string8_equal(got_node->string, exp_node->string)) {
        failed = 1;
        break;
      }

      got_node = got_node->next;
      exp_node = exp_node->next;
    }

    // In case of mismatched node_count vs nodes
    if (got_node || exp_node) {
      failed = 1;
    }
  }

  if (failed) {
    String8 got_string = string8_list_join(t->arena, &got, STRING8_LIT(" -> "));
    String8 exp_string = string8_list_join(t->arena, &expected, STRING8_LIT(" -> "));

    test_failf(
      t, failed_at, "Expected string list of `%.*s`, got string list of `%.*s`.",
      STRING8_FORMAT_UNPACK(exp_string), STRING8_FORMAT_UNPACK(got_string)
    );
  } else {
    t->checks_passed++;
  }
}
