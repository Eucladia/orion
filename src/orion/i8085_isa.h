#ifndef I8085_ISA_H
#define I8085_ISA_H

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
  //
  I8085_DirectiveKind__COUNT,
};

// Directive -> Source string
GLOBAL const String8 I8085_DIRECTIVE_STRINGS[] = {
  [I8085_DirectiveKind_Null] = STRING8_LIT_INIT("Null"),
  [I8085_DirectiveKind_EQU]  = STRING8_LIT_INIT("EQU"),
  [I8085_DirectiveKind_SET]  = STRING8_LIT_INIT("SET"),
  [I8085_DirectiveKind_DB]   = STRING8_LIT_INIT("DB"),
  [I8085_DirectiveKind_DW]   = STRING8_LIT_INIT("DW"),
  [I8085_DirectiveKind_DS]   = STRING8_LIT_INIT("DS"),
  [I8085_DirectiveKind_ORG]  = STRING8_LIT_INIT("ORG"),
  [I8085_DirectiveKind_END]  = STRING8_LIT_INIT("END"),
};
STATIC_ASSERT(
  I8085_DirectiveKind__COUNT == ARRAY_COUNT(I8085_DIRECTIVE_STRINGS), directive_table_check,
  "Size mismatch for Directive table"
);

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
  //
  I8085_RegisterKind__COUNT,
};

// Register -> Source string
GLOBAL const String8 I8085_REGISTER_STRINGS[] = {
  [I8085_RegisterKind_Null] = STRING8_LIT_INIT("Null"),
  [I8085_RegisterKind_A]    = STRING8_LIT_INIT("A"),
  [I8085_RegisterKind_B]    = STRING8_LIT_INIT("B"),
  [I8085_RegisterKind_C]    = STRING8_LIT_INIT("C"),
  [I8085_RegisterKind_D]    = STRING8_LIT_INIT("D"),
  [I8085_RegisterKind_E]    = STRING8_LIT_INIT("E"),
  [I8085_RegisterKind_H]    = STRING8_LIT_INIT("H"),
  [I8085_RegisterKind_L]    = STRING8_LIT_INIT("L"),
  [I8085_RegisterKind_M]    = STRING8_LIT_INIT("M"),
  [I8085_RegisterKind_SP]   = STRING8_LIT_INIT("SP"),
  [I8085_RegisterKind_PSW]  = STRING8_LIT_INIT("PSW"),
};
STATIC_ASSERT(
  I8085_RegisterKind__COUNT == ARRAY_COUNT(I8085_REGISTER_STRINGS), register_table_check,
  "Size mismatch for Register table"
);

typedef u8 I8085_OperatorKind;
enum {
  I8085_OperatorKind_Null = 0,
  // Unary or binary addition.
  I8085_OperatorKind_ADDITION,
  // Unary or binary subtraction.
  I8085_OperatorKind_SUBTRACTION,
  // Binary integer division.
  I8085_OperatorKind_DIVISION,
  // Binary multiplication.
  I8085_OperatorKind_MULTIPLICATION,
  // Binary modulus.
  I8085_OperatorKind_MOD,
  // Binary left shift.
  I8085_OperatorKind_SHL,
  // Binary right shift.
  I8085_OperatorKind_SHR,
  // Unary bit negation.
  I8085_OperatorKind_NOT,
  // Binary bitwise AND.
  I8085_OperatorKind_AND,
  // Unary operator that gets the upper 8 bits in a 16 bit integer.
  I8085_OperatorKind_HIGH,
  // Unary operator that gets the lower 8 bits in a 16 bit integer.
  I8085_OperatorKind_LOW,
  // Binary bitwise OR.
  I8085_OperatorKind_OR,
  // Binary bitwise XOR
  I8085_OperatorKind_XOR,
  // Binary operator equality.
  I8085_OperatorKind_EQ,
  // Binary operator inequality.
  I8085_OperatorKind_NE,
  // Binary operator less than. This compares via bits, not values.
  I8085_OperatorKind_LT,
  // Binary operator less than or equal to. This compares via bits, not values.
  I8085_OperatorKind_LE,
  // Binary operator greater than or equal to. This compares via bits, not values.
  I8085_OperatorKind_GE,
  // Binary operator greater than or equal to. This compares via bits, not values.
  I8085_OperatorKind_GT,
  //
  I8085_OperatorKind__COUNT,
};

// Operator -> Source string
GLOBAL const String8 I8085_OPERATOR_STRINGS[] = {
  [I8085_OperatorKind_Null]           = STRING8_LIT_INIT("Null"),
  [I8085_OperatorKind_ADDITION]       = STRING8_LIT_INIT("+"),
  [I8085_OperatorKind_SUBTRACTION]    = STRING8_LIT_INIT("-"),
  [I8085_OperatorKind_DIVISION]       = STRING8_LIT_INIT("/"),
  [I8085_OperatorKind_MULTIPLICATION] = STRING8_LIT_INIT("*"),
  [I8085_OperatorKind_MOD]            = STRING8_LIT_INIT("MOD"),
  [I8085_OperatorKind_SHL]            = STRING8_LIT_INIT("SHL"),
  [I8085_OperatorKind_SHR]            = STRING8_LIT_INIT("SHR"),
  [I8085_OperatorKind_NOT]            = STRING8_LIT_INIT("NOT"),
  [I8085_OperatorKind_AND]            = STRING8_LIT_INIT("AND"),
  [I8085_OperatorKind_HIGH]           = STRING8_LIT_INIT("HIGH"),
  [I8085_OperatorKind_LOW]            = STRING8_LIT_INIT("LOW"),
  [I8085_OperatorKind_OR]             = STRING8_LIT_INIT("OR"),
  [I8085_OperatorKind_XOR]            = STRING8_LIT_INIT("XOR"),
  [I8085_OperatorKind_EQ]             = STRING8_LIT_INIT("EQ"),
  [I8085_OperatorKind_NE]             = STRING8_LIT_INIT("NE"),
  [I8085_OperatorKind_LT]             = STRING8_LIT_INIT("LT"),
  [I8085_OperatorKind_LE]             = STRING8_LIT_INIT("LE"),
  [I8085_OperatorKind_GE]             = STRING8_LIT_INIT("GE"),
  [I8085_OperatorKind_GT]             = STRING8_LIT_INIT("GT"),
};
STATIC_ASSERT(
  I8085_OperatorKind__COUNT == ARRAY_COUNT(I8085_OPERATOR_STRINGS), operator_table_check,
  "Size mismatch for Operator table"
);

typedef u8 I8085_InstructionKind;
enum {
  I8085_InstructionKind_Null = 0,
  // ----- Data movement
  I8085_InstructionKind_MOV,
  I8085_InstructionKind_MVI,
  I8085_InstructionKind_LDA,
  I8085_InstructionKind_LDAX,
  I8085_InstructionKind_LHLD,
  I8085_InstructionKind_STA,
  I8085_InstructionKind_STAX,
  I8085_InstructionKind_SHLD,
  I8085_InstructionKind_LXI,
  I8085_InstructionKind_XCHG,
  I8085_InstructionKind_XTHL,
  I8085_InstructionKind_PCHL,
  I8085_InstructionKind_SPHL,
  // ---- Arithmetical and Logical
  I8085_InstructionKind_ADD,
  I8085_InstructionKind_ADC,
  I8085_InstructionKind_ADI,
  I8085_InstructionKind_ACI,
  I8085_InstructionKind_SUB,
  I8085_InstructionKind_SBB,
  I8085_InstructionKind_SUI,
  I8085_InstructionKind_SBI,
  I8085_InstructionKind_INR,
  I8085_InstructionKind_DCR,
  I8085_InstructionKind_INX,
  I8085_InstructionKind_DCX,
  I8085_InstructionKind_DAD,
  I8085_InstructionKind_CMA,
  I8085_InstructionKind_CMC,
  I8085_InstructionKind_CMP,
  I8085_InstructionKind_CPI,
  I8085_InstructionKind_RAL,
  I8085_InstructionKind_RAR,
  I8085_InstructionKind_RLC,
  I8085_InstructionKind_RRC,
  I8085_InstructionKind_ANA,
  I8085_InstructionKind_ANI,
  I8085_InstructionKind_ORA,
  I8085_InstructionKind_ORI,
  I8085_InstructionKind_XRA,
  I8085_InstructionKind_XRI,
  I8085_InstructionKind_DAA,
  // ----- Program flow
  I8085_InstructionKind_JMP,
  I8085_InstructionKind_JZ,
  I8085_InstructionKind_JNZ,
  I8085_InstructionKind_JC,
  I8085_InstructionKind_JNC,
  I8085_InstructionKind_JP,
  I8085_InstructionKind_JM,
  I8085_InstructionKind_JPE,
  I8085_InstructionKind_JPO,
  I8085_InstructionKind_CALL,
  I8085_InstructionKind_CZ,
  I8085_InstructionKind_CNZ,
  I8085_InstructionKind_CC,
  I8085_InstructionKind_CNC,
  I8085_InstructionKind_CP,
  I8085_InstructionKind_CM,
  I8085_InstructionKind_CPE,
  I8085_InstructionKind_CPO,
  I8085_InstructionKind_RET,
  I8085_InstructionKind_RZ,
  I8085_InstructionKind_RNZ,
  I8085_InstructionKind_RC,
  I8085_InstructionKind_RNC,
  I8085_InstructionKind_RP,
  I8085_InstructionKind_RM,
  I8085_InstructionKind_RPE,
  I8085_InstructionKind_RPO,
  I8085_InstructionKind_RST,
  // Manipulation
  I8085_InstructionKind_HLT,
  I8085_InstructionKind_PUSH,
  I8085_InstructionKind_POP,
  I8085_InstructionKind_STC,
  I8085_InstructionKind_NOP,
  //
  I8085_InstructionKind__COUNT,
};

// Instruction -> Source string
GLOBAL const String8 I8085_INSTRUCTION_STRINGS[] = {
  [I8085_InstructionKind_Null] = STRING8_LIT_INIT("Null"),
  [I8085_InstructionKind_MOV]  = STRING8_LIT_INIT("MOV"),
  [I8085_InstructionKind_MVI]  = STRING8_LIT_INIT("MVI"),
  [I8085_InstructionKind_LDA]  = STRING8_LIT_INIT("LDA"),
  [I8085_InstructionKind_LDAX] = STRING8_LIT_INIT("LDAX"),
  [I8085_InstructionKind_LHLD] = STRING8_LIT_INIT("LHLD"),
  [I8085_InstructionKind_STA]  = STRING8_LIT_INIT("STA"),
  [I8085_InstructionKind_STAX] = STRING8_LIT_INIT("STAX"),
  [I8085_InstructionKind_SHLD] = STRING8_LIT_INIT("SHLD"),
  [I8085_InstructionKind_LXI]  = STRING8_LIT_INIT("LXI"),
  [I8085_InstructionKind_XCHG] = STRING8_LIT_INIT("XCHG"),
  [I8085_InstructionKind_XTHL] = STRING8_LIT_INIT("XTHL"),
  [I8085_InstructionKind_PCHL] = STRING8_LIT_INIT("PCHL"),
  [I8085_InstructionKind_SPHL] = STRING8_LIT_INIT("SPHL"),
  [I8085_InstructionKind_ADD]  = STRING8_LIT_INIT("ADD"),
  [I8085_InstructionKind_ADC]  = STRING8_LIT_INIT("ADC"),
  [I8085_InstructionKind_ADI]  = STRING8_LIT_INIT("ADI"),
  [I8085_InstructionKind_ACI]  = STRING8_LIT_INIT("ACI"),
  [I8085_InstructionKind_SUB]  = STRING8_LIT_INIT("SUB"),
  [I8085_InstructionKind_SBB]  = STRING8_LIT_INIT("SBB"),
  [I8085_InstructionKind_SUI]  = STRING8_LIT_INIT("SUI"),
  [I8085_InstructionKind_SBI]  = STRING8_LIT_INIT("SBI"),
  [I8085_InstructionKind_INR]  = STRING8_LIT_INIT("INR"),
  [I8085_InstructionKind_DCR]  = STRING8_LIT_INIT("DCR"),
  [I8085_InstructionKind_INX]  = STRING8_LIT_INIT("INX"),
  [I8085_InstructionKind_DCX]  = STRING8_LIT_INIT("DCX"),
  [I8085_InstructionKind_DAD]  = STRING8_LIT_INIT("DAD"),
  [I8085_InstructionKind_CMA]  = STRING8_LIT_INIT("CMA"),
  [I8085_InstructionKind_CMC]  = STRING8_LIT_INIT("CMC"),
  [I8085_InstructionKind_CMP]  = STRING8_LIT_INIT("CMP"),
  [I8085_InstructionKind_CPI]  = STRING8_LIT_INIT("CPI"),
  [I8085_InstructionKind_RAL]  = STRING8_LIT_INIT("RAL"),
  [I8085_InstructionKind_RAR]  = STRING8_LIT_INIT("RAR"),
  [I8085_InstructionKind_RLC]  = STRING8_LIT_INIT("RLC"),
  [I8085_InstructionKind_RRC]  = STRING8_LIT_INIT("RRC"),
  [I8085_InstructionKind_ANA]  = STRING8_LIT_INIT("ANA"),
  [I8085_InstructionKind_ANI]  = STRING8_LIT_INIT("ANI"),
  [I8085_InstructionKind_ORA]  = STRING8_LIT_INIT("ORA"),
  [I8085_InstructionKind_ORI]  = STRING8_LIT_INIT("ORI"),
  [I8085_InstructionKind_XRA]  = STRING8_LIT_INIT("XRA"),
  [I8085_InstructionKind_XRI]  = STRING8_LIT_INIT("XRI"),
  [I8085_InstructionKind_DAA]  = STRING8_LIT_INIT("DAA"),
  [I8085_InstructionKind_JMP]  = STRING8_LIT_INIT("JMP"),
  [I8085_InstructionKind_JZ]   = STRING8_LIT_INIT("JZ"),
  [I8085_InstructionKind_JNZ]  = STRING8_LIT_INIT("JNZ"),
  [I8085_InstructionKind_JC]   = STRING8_LIT_INIT("JC"),
  [I8085_InstructionKind_JNC]  = STRING8_LIT_INIT("JNC"),
  [I8085_InstructionKind_JP]   = STRING8_LIT_INIT("JP"),
  [I8085_InstructionKind_JM]   = STRING8_LIT_INIT("JM"),
  [I8085_InstructionKind_JPE]  = STRING8_LIT_INIT("JPE"),
  [I8085_InstructionKind_JPO]  = STRING8_LIT_INIT("JPO"),
  [I8085_InstructionKind_CALL] = STRING8_LIT_INIT("CALL"),
  [I8085_InstructionKind_CZ]   = STRING8_LIT_INIT("CZ"),
  [I8085_InstructionKind_CNZ]  = STRING8_LIT_INIT("CNZ"),
  [I8085_InstructionKind_CC]   = STRING8_LIT_INIT("CC"),
  [I8085_InstructionKind_CNC]  = STRING8_LIT_INIT("CNC"),
  [I8085_InstructionKind_CP]   = STRING8_LIT_INIT("CP"),
  [I8085_InstructionKind_CM]   = STRING8_LIT_INIT("CM"),
  [I8085_InstructionKind_CPE]  = STRING8_LIT_INIT("CPE"),
  [I8085_InstructionKind_CPO]  = STRING8_LIT_INIT("CPO"),
  [I8085_InstructionKind_RET]  = STRING8_LIT_INIT("RET"),
  [I8085_InstructionKind_RZ]   = STRING8_LIT_INIT("RZ"),
  [I8085_InstructionKind_RNZ]  = STRING8_LIT_INIT("RNZ"),
  [I8085_InstructionKind_RC]   = STRING8_LIT_INIT("RC"),
  [I8085_InstructionKind_RNC]  = STRING8_LIT_INIT("RNC"),
  [I8085_InstructionKind_RP]   = STRING8_LIT_INIT("RP"),
  [I8085_InstructionKind_RM]   = STRING8_LIT_INIT("RM"),
  [I8085_InstructionKind_RPE]  = STRING8_LIT_INIT("RPE"),
  [I8085_InstructionKind_RPO]  = STRING8_LIT_INIT("RPO"),
  [I8085_InstructionKind_RST]  = STRING8_LIT_INIT("RST"),
  [I8085_InstructionKind_HLT]  = STRING8_LIT_INIT("HLT"),
  [I8085_InstructionKind_PUSH] = STRING8_LIT_INIT("PUSH"),
  [I8085_InstructionKind_POP]  = STRING8_LIT_INIT("POP"),
  [I8085_InstructionKind_STC]  = STRING8_LIT_INIT("STC"),
  [I8085_InstructionKind_NOP]  = STRING8_LIT_INIT("NOP"),
};
STATIC_ASSERT(
  I8085_InstructionKind__COUNT == ARRAY_COUNT(I8085_INSTRUCTION_STRINGS), instruction_table_check,
  "Size mismatch for Instruction table"
);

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

// ----- ISA Conversion Functions

INTERNAL I8085_DirectiveKind i8085_isa_directive_from_string8(String8 input);
INTERNAL I8085_RegisterKind i8085_isa_register_from_string8(String8 input);
INTERNAL I8085_OperatorKind i8085_isa_operator_from_string8(String8 input);
INTERNAL I8085_InstructionKind i8085_isa_instruction_from_string8(String8 input);

INTERNAL b32 i8085_isa_string8_is_directive(String8 input);
INTERNAL b32 i8085_isa_string8_is_register(String8 input);
INTERNAL b32 i8085_isa_string8_is_operator(String8 input);
INTERNAL b32 i8085_isa_string8_is_instruction(String8 input);

#endif
