#ifndef LEXER_TESTS_H
#define LEXER_TESTS_H

typedef struct LexerExpectedToken LexerExpectedToken;
struct LexerExpectedToken {
  I8085_LexerTokenKind kind;
  String8 source;
};

typedef struct LexerExpectedDiagnostic LexerExpectedDiagnostic;
struct LexerExpectedDiagnostic {
  String8 containing;
  RangeUsize span;
};

// ----- Functions

INTERNAL void lexer_expect_tokens_impl(
  TestContext *t, String8 source, I8085_LexerTokenArray tokens, LexerExpectedToken *expected,
  usize expected_count, usize failed_at
);
INTERNAL void
lexer_expect_no_tokens_impl(TestContext *t, I8085_LexerTokenArray tokens, usize failed_at);

INTERNAL void lexer_expect_diagnostics_impl(
  TestContext *t, String8 source, I8085_LexerDiagnosticList diags,
  LexerExpectedDiagnostic *expected, usize expected_count, usize failed_at
);
INTERNAL void
lexer_expect_no_diagnostics_impl(TestContext *t, I8085_LexerDiagnosticList diags, usize failed_at);

// ----- Helpers

#define LEX_TOK_LIT(k, s) { CONCAT_TOKENS(I8085_LexerTokenKind_, k), STRING8_LIT_INIT(s) }
#define LEXER_EXPECT_TOKENS(t, source, tokens, expected) \
  lexer_expect_tokens_impl(t, source, tokens, expected, ARRAY_COUNT(expected), __LINE__)
#define LEXER_EXPECT_NO_TOKENS(t, tokens) lexer_expect_no_tokens_impl(t, tokens, __LINE__)

#define LEX_DIAG_LIT(msg, min, max) { STRING8_LIT_INIT(msg), RANGE(Usize, min, max) }
#define LEXER_EXPECT_DIAGNOSTICS(t, source, diags, expected) \
  lexer_expect_diagnostics_impl(t, source, diags, expected, ARRAY_COUNT(expected), __LINE__)
#define LEXER_EXPECT_NO_DIAGNOSTICS(t, diags) lexer_expect_no_diagnostics_impl(t, diags, __LINE__)

#endif
