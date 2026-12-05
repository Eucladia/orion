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
  // A numeric literal.
  //
  // Numeric literals may end in a `B`, `D, `Q`, `O` or `H` suffix.
  //
  // For hex literals, the first number must start with a number (0xFF is 0FFH).
  I8085_LexerTokenKind_Numeric,
  // An identifier.
  //
  // Identifiers MUST start with a letter or `?`, but can be followed with a number, `$`, or `_`.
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
  // The comment character, `;`.
  I8085_LexerTokenKind_Comment,
  // The following whitespace characters: `\t`, ` `, and `\x0C`.
  I8085_LexerTokenKind_Whitespace,
  // A linebreak character.
  //
  // These linebreak characters include `\n` and `\r`
  I8085_LexerTokenKind_Linebreak,
  // The end of the input source.
  I8085_LexerTokenKind_EOF,
};

typedef struct I8085_LexerToken I8085_LexerToken;
struct I8085_LexerToken {
  I8085_LexerTokenKind kind;
  RangeUsize range;
};

typedef u8 I8085_DirectiveKind;
enum {
  I8085_DirectiveKind_Null = 0,
  // Defines up to 8 comma-separated 16 bit values, in the form of `name EQU d16`.
  I8085_DirectiveKind_EQU,
  // Defines up to 8 comma-separated 16 bit values, in the form of `name SET d16`, allowing
  // redefinition.
  I8085_DirectiveKind_SET,
  // Defines up to 8 comma-separated 8 bit values, in the form of `DB d8`.
  I8085_DirectiveKind_DB,
  // Defines up to 8 comma-separated 16 bit values, in the form of `DW d16`.
  I8085_DirectiveKind_DW,
  // Reserves the following memory locations, in the form of `DS d16`.
  I8085_DirectiveKind_DS,
  // Starts assembling at the provided address, in the form of `ORG d16`.
  I8085_DirectiveKind_ORG,
  // Tells the assembler to stop assembling.
  I8085_DirectiveKind_END,
};

// The flags for the Intel 8085 processor.
//
// The flags are stored in the following order:
//
// | Bit # | 7   6   5   4   3   2   1   0  |
// |----------------------------------------|
// | Flag  | S   Z   0   AC  0   P   0   CY |
//
// Bits 1, 3, and 5 are "undefined" on 8085, so they're set to 0.
typedef u8 I8085_StatusFlags;
enum {
  // Set if the resulting operation produced a carry.
  I8085_StatusFlags_Carry = 1 << 0,
  // "Overflow" flag, undocumented.
  I8085_StatusFlags_Overflow = 1 << 1,
  // Set if the resulting operation produced an even number of `1`s.
  I8085_StatusFlags_Parity = 1 << 2,
  // An unused flag that is always set to 0, undocumented.
  I8085_StatusFlags_Z = 1 << 3,
  // Set if the resulting operation produced a carry over the nibbles.
  I8085_StatusFlags_AuxiliaryCarry = 1 << 4,
  // "K" flag for overflow or underflow, undocumented.
  I8085_StatusFlags_K = 1 << 5,
  // Set if the resulting operation produced a `0`.
  I8085_StatusFlags_Zero = 1 << 6,
  // Set if the resulting operation produced a negative number.
  I8085_StatusFlags_Sign = 1 << 7,
};

typedef u8 I8085_RegisterKind;
enum {
  I8085_RegisterKind_Null = 0,
  // Register A.
  //
  // A special register that acts as an accumulator.
  I8085_RegisterKind_A,
  // Register B.
  //
  // This register can be paired with register `C`.
  I8085_RegisterKind_B,
  // Register C.
  I8085_RegisterKind_C,
  // Register D.
  //
  // This register can be paired with register `E`.
  I8085_RegisterKind_D,
  // Register E.
  I8085_RegisterKind_E,
  // Register H.
  //
  // This register can be paired with register `L`.
  I8085_RegisterKind_H,
  // Register L.
  I8085_RegisterKind_L,
  // Pseudo-register M.
  //
  // This register points to the HL register pair.
  I8085_RegisterKind_M,
  // Stack Pointer.
  //
  // Not a real register but it can be used as one in certain instructions.
  I8085_RegisterKind_SP,
  // Program Status Word.
  //
  // Not a real register but it can be used as one in certain instructions to
  // store the accumulator and flags
  I8085_RegisterKind_PSW,
};

#endif
