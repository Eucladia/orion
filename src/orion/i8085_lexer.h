#ifndef I8085_LEXER_H
#define I8085_LEXER_H

typedef u8 I8085_LexerTokenKind;
enum {
  I8085_LexerTokenKind_Null = 0,
  // A token representing a string.
  I8085_LexerTokenKind_String,
  // The colon character, `:`.
  I8085_LexerTokenKind_Colon,
  // The comma character, `,`.
  I8085_LexerTokenKind_Comma,
  // The comment character, `;`.
  I8085_LexerTokenKind_Comment,
  // A numeric literal.
  //
  // Numeric literals may end in a `B`, `D, `Q`, `O` or `H` suffix.
  //
  // For hex literals, the first number must start with a number (0xFF is 0FFH).
  I8085_LexerTokenKind_Numeric,
  // An identifier.
  //
  // Possible identifiers include:
  // $:      The program counter
  // Labels: Starts with a letter or '?' or '@', then the rest must be alphanumeric or ?.
  I8085_LexerTokenKind_Identifier,
  // An 8085 assembly instruction.
  I8085_LexerTokenKind_Instruction,
  // An 8085 directive.
  I8085_LexerTokenKind_Directive,
  // An 8085 register.
  //
  // The registers are `A`, `B`, `C`, `D`, `E`, `H`, `L`, and a psuedo-register `M`.
  I8085_LexerTokenKind_Register,
  // An 8085 operator.
  //
  // These include arithmetical operators - `+`, `-`, `*`, `/`, `MOD`, `SHR`, and `SHL` - as well
  // as logical operators - `NOT`, `AND`,`OR`, `XOR`, `EQ`, `NE`, `LT`, `LE`, `GT`, and `GE`.
  I8085_LexerTokenKind_Operator,
  // A left parenthesis, `(`.
  I8085_LexerTokenKind_LeftParenthesis,
  // A right parenthesis, `)`.
  I8085_LexerTokenKind_RightParenthesis,
  // The following whitespace characters: `\t`, ` `, and `\x0C`.
  I8085_LexerTokenKind_Whitespace,
  // A linebreak character.
  //
  // These linebreak characters include `\n` and `\r`.
  I8085_LexerTokenKind_Linebreak,
  // An invalid token.
  I8085_LexerTokenKind_Invalid,
};

typedef struct I8085_LexerToken I8085_LexerToken;
typedef struct I8085_LexerTokenArray I8085_LexerTokenArray;
typedef struct I8085_LexerTokenNode I8085_LexerTokenNode;
typedef struct I8085_LexerTokenList I8085_LexerTokenList;
typedef struct I8085_LexerDiagnostic I8085_LexerDiagnostic;
typedef struct I8085_LexerDiagnosticList I8085_LexerDiagnosticList;
typedef struct I8085_LexerParseResult I8085_LexerParseResult;

struct I8085_LexerTokenArray {
  I8085_LexerToken *v;
  usize count;
};

struct I8085_LexerDiagnosticList {
  I8085_LexerDiagnostic *first;
  I8085_LexerDiagnostic *last;
  usize count;
};

struct I8085_LexerParseResult {
  I8085_LexerTokenArray tokens;
  I8085_LexerDiagnosticList diagnostics;
};

struct I8085_LexerToken {
  I8085_LexerTokenKind kind;
  RangeUsize span;
};

struct I8085_LexerTokenNode {
  I8085_LexerTokenNode *next;
  I8085_LexerToken token;
};

struct I8085_LexerTokenList {
  I8085_LexerTokenNode *first;
  usize count;
};

struct I8085_LexerDiagnostic {
  I8085_LexerDiagnostic *next;
  RangeUsize span;
  String8 message;
};

GLOBAL const String8 I8085_LEXER_TOKEN_KIND_STRINGS[] = {
  [I8085_LexerTokenKind_Null]             = STRING8_LIT_INIT("Null"),
  [I8085_LexerTokenKind_String]           = STRING8_LIT_INIT("String"),
  [I8085_LexerTokenKind_Colon]            = STRING8_LIT_INIT("Colon"),
  [I8085_LexerTokenKind_Comma]            = STRING8_LIT_INIT("Comma"),
  [I8085_LexerTokenKind_Comment]          = STRING8_LIT_INIT("Comment"),
  [I8085_LexerTokenKind_Numeric]          = STRING8_LIT_INIT("Numeric"),
  [I8085_LexerTokenKind_Identifier]       = STRING8_LIT_INIT("Identifier"),
  [I8085_LexerTokenKind_Instruction]      = STRING8_LIT_INIT("Instruction"),
  [I8085_LexerTokenKind_Directive]        = STRING8_LIT_INIT("Directive"),
  [I8085_LexerTokenKind_Register]         = STRING8_LIT_INIT("Register"),
  [I8085_LexerTokenKind_Operator]         = STRING8_LIT_INIT("Operator"),
  [I8085_LexerTokenKind_LeftParenthesis]  = STRING8_LIT_INIT("LeftParenthesis"),
  [I8085_LexerTokenKind_RightParenthesis] = STRING8_LIT_INIT("RightParenthesis"),
  [I8085_LexerTokenKind_Whitespace]       = STRING8_LIT_INIT("Whitespace"),
  [I8085_LexerTokenKind_Linebreak]        = STRING8_LIT_INIT("Linebreak"),
  [I8085_LexerTokenKind_Invalid]          = STRING8_LIT_INIT("Invalid"),
};

// ----- Lexer functions

INTERNAL I8085_LexerParseResult i8085_lexer_parse_from_string8(Arena *arena, String8 program);
INTERNAL void i8085_lexer_token_list_push(
  Arena *arena, I8085_LexerTokenList *tokens, I8085_LexerTokenKind token_kind, usize span_start,
  usize span_end
);
INTERNAL void i8085_lexer_diagnostic_list_pushf(
  Arena *arena, I8085_LexerDiagnosticList *diagnostics, usize span_start, usize span_end,
  const char *fmt, ...
);
INTERNAL I8085_LexerTokenArray
i8085_lexer_token_array_from_token_list(Arena *arena, I8085_LexerTokenList *list);

#endif
