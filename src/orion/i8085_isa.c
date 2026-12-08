INTERNAL I8085_DirectiveKind i8085_isa_directive_from_string8(String8 input) {
  I8085_DirectiveKind directive = I8085_DirectiveKind_Null;

  for (usize i = 1; i < ARRAY_COUNT(I8085_DIRECTIVE_STRINGS); i++) {
    String8 dir_string = I8085_DIRECTIVE_STRINGS[i];

    if (string8_equal_case_insensitive(input, dir_string)) {
      directive = (I8085_DirectiveKind)i;
      break;
    }
  }

  return directive;
}

INTERNAL I8085_RegisterKind i8085_isa_register_from_string8(String8 input) {
  I8085_RegisterKind reg = I8085_RegisterKind_Null;

  for (usize i = 1; i < ARRAY_COUNT(I8085_REGISTER_STRINGS); i++) {
    String8 reg_string = I8085_REGISTER_STRINGS[i];

    if (string8_equal_case_insensitive(input, reg_string)) {
      reg = (I8085_RegisterKind)i;
      break;
    }
  }

  return reg;
}

INTERNAL I8085_OperatorKind i8085_isa_operator_from_string8(String8 input) {
  I8085_OperatorKind op = I8085_OperatorKind_Null;

  for (usize i = 1; i < ARRAY_COUNT(I8085_OPERATOR_STRINGS); i++) {
    String8 operator_string = I8085_OPERATOR_STRINGS[i];

    if (string8_equal_case_insensitive(input, operator_string)) {
      op = (I8085_OperatorKind)i;
      break;
    }
  }

  return op;
}

INTERNAL I8085_InstructionKind i8085_isa_instruction_from_string8(String8 input) {
  I8085_InstructionKind instruction = I8085_InstructionKind_Null;

  for (usize i = 1; i < ARRAY_COUNT(I8085_INSTRUCTION_STRINGS); i++) {
    String8 instruction_string = I8085_INSTRUCTION_STRINGS[i];

    if (string8_equal_case_insensitive(input, instruction_string)) {
      instruction = (I8085_InstructionKind)i;
      break;
    }
  }

  return instruction;
}

INTERNAL b32 i8085_isa_string8_is_directive(String8 input) {
  return i8085_isa_directive_from_string8(input) != I8085_DirectiveKind_Null;
}

INTERNAL b32 i8085_isa_string8_is_register(String8 input) {
  return i8085_isa_register_from_string8(input) != I8085_RegisterKind_Null;
}

INTERNAL b32 i8085_isa_string8_is_operator(String8 input) {

  return i8085_isa_operator_from_string8(input) != I8085_OperatorKind_Null;
}

INTERNAL b32 i8085_isa_string8_is_instruction(String8 input) {
  return i8085_isa_instruction_from_string8(input) != I8085_InstructionKind_Null;
}
