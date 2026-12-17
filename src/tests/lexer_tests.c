// ----- Tests

TEST_DEF(lexer_strings, t) {
  // ----- Single char string
  {
    String8 src                   = STRING8_LIT("MVI A, 'F'");
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(String, "'F'"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }

  // ----- Multi-char string
  {
    String8 src                   = STRING8_LIT("MVI A, 'FOO'");
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(String, "'FOO'"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }

  // ----- Unclosed single char string
  {
    String8 src                   = STRING8_LIT("MVI A, 'F");
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(String, "'F"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LexerExpectedDiagnostic exp_diags[] = { LEX_DIAG_LIT("Expected closing quote", 7, 9) };
    LEXER_EXPECT_DIAGNOSTICS(t, src, res.diagnostics, exp_diags);
  }

  // ----- Unclosed multi-char string
  {
    String8 src                   = STRING8_LIT("MVI A, 'FOO");
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(String, "'FOO"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LexerExpectedDiagnostic exp_diags[] = { LEX_DIAG_LIT("Expected closing quote", 7, 11) };
    LEXER_EXPECT_DIAGNOSTICS(t, src, res.diagnostics, exp_diags);
  }

  // ----- Unclosed multi-char escaped string
  {
    String8 src                   = STRING8_LIT("MVI A, 'FOO''S BAR");
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "A"),      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(String, "'FOO''S BAR"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LexerExpectedDiagnostic exp_diags[] = { LEX_DIAG_LIT("Expected closing quote", 7, 18) };
    LEXER_EXPECT_DIAGNOSTICS(t, src, res.diagnostics, exp_diags);
  }

  // ----- Multi-char escaped string
  {
    String8 src                   = STRING8_LIT("MVI A, 'FOO''S BAR'");
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "A"),      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(String, "'FOO''S BAR'"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }

  // ----- Escaped multi-char string followed by instruction
  {
    String8 src                   = STRING8_LIT("MVI A, 'FOO''S BAR'\nHLT");
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "A"),      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(String, "'FOO''S BAR'"),
      LEX_TOK_LIT(Linebreak, "\n"),    LEX_TOK_LIT(Instruction, "HLT"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }

  // ----- Unclosed multi char string followed by instruction
  {
    String8 src                   = STRING8_LIT("MVI A, 'FOO''S BAR\nHLT");
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "A"),      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(String, "'FOO''S BAR"),
      LEX_TOK_LIT(Linebreak, "\n"),    LEX_TOK_LIT(Instruction, "HLT"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LexerExpectedDiagnostic exp_diags[] = { LEX_DIAG_LIT("Expected closing quote", 7, 18) };
    LEXER_EXPECT_DIAGNOSTICS(t, src, res.diagnostics, exp_diags);
  }
}

TEST_DEF(lexer_test_files, t) {
  // Adds two bytes
  {
    String8 file = STRING8_LIT("./src/tests/files/add_two_bytes.asm");
    String8 src  = os_file_read_from_path(t->arena, file);
    EXPECT_TRUE(t, src.count > 0);
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "LXI"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "H"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "2000H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MOV"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "M"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "INX"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "ADD"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "M"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "STA"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "2002H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "HLT"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }
  // Even numbers in array
  {
    String8 file = STRING8_LIT("./src/tests/files/even_numbers_in_array.asm");
    String8 src  = os_file_read_from_path(t->arena, file);
    EXPECT_TRUE(t, src.count > 0);
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "C"),      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(Numeric, "07H"),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(Comment, "; Array size"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "B"),      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(Numeric, "00H"),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(Comment, "; count number of even"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "LXI"), LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "H"),      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(Numeric, "2040H"),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(Comment, "; Array starting address"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Identifier, "L1"),   LEX_TOK_LIT(Colon, ":"),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(Instruction, "MOV"),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "M"),      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "RAR"), LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "JC"),  LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Identifier, "L2"),   LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "INR"), LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "B"),      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Identifier, "L2"),   LEX_TOK_LIT(Colon, ":"),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(Instruction, "INX"),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(Register, "H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "DCR"), LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "C"),      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "JNZ"), LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Identifier, "L1"),   LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MOV"), LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "A"),      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),    LEX_TOK_LIT(Register, "B"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "STA"), LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "2070H"),   LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "HLT"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }
  // Max array value
  {
    String8 file = STRING8_LIT("./src/tests/files/max_array_value.asm");
    String8 src  = os_file_read_from_path(t->arena, file);
    EXPECT_TRUE(t, src.count > 0);
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "LXI"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "H"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "0050H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MOV"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "M"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "INX"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "CMP"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "M"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "JNC"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Identifier, "XX"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MOV"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "M"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Identifier, "XX"),   LEX_TOK_LIT(Colon, ":"),      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Instruction, "STA"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "0060H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "HLT"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }
  // Min number in N array
  {
    String8 file = STRING8_LIT("./src/tests/files/min_num_in_n_array.asm");
    String8 src  = os_file_read_from_path(t->arena, file);
    EXPECT_TRUE(t, src.count > 0);
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "LXI"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "H"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "0030H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MOV"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "C"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "M"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "INX"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MOV"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "M"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "DCR"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "C"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Identifier, "XX"),   LEX_TOK_LIT(Colon, ":"),      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Instruction, "INX"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "CMP"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "M"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "JC"),  LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Identifier, "YY"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MOV"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "M"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Identifier, "YY"),   LEX_TOK_LIT(Colon, ":"),      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Instruction, "DCR"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "C"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "JNZ"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Identifier, "XX"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "STA"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "0040H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "HLT"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }
  // Number of zeros in byte
  {
    String8 file = STRING8_LIT("./src/tests/files/num_zeros_in_byte.asm");
    String8 src  = os_file_read_from_path(t->arena, file);
    EXPECT_TRUE(t, src.count > 0);
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "LXI"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "H"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "0030H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MOV"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "M"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "C"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "00H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "B"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "08H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Identifier, "YY"),   LEX_TOK_LIT(Colon, ":"),      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Instruction, "RAR"), LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "JC"),  LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Identifier, "XX"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "INR"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "C"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Identifier, "XX"),   LEX_TOK_LIT(Colon, ":"),      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Instruction, "DCR"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "B"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "JNZ"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Identifier, "YY"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MOV"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "C"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "STA"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "0040H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "HLT"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }
  // Occurrences of number
  {
    String8 file = STRING8_LIT("./src/tests/files/occurrences_of_num.asm");
    String8 src  = os_file_read_from_path(t->arena, file);
    EXPECT_TRUE(t, src.count > 0);
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "LXI"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "H"),
      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "0040H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MVI"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "C"),
      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "07H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MVI"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "B"),
      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "00H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "LDA"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "0060H"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Comment, "; number we are searching for"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Identifier, "YY"),
      LEX_TOK_LIT(Colon, ":"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Instruction, "CMP"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "M"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "INX"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "JNZ"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Identifier, "XX"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "INR"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "B"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Identifier, "XX"),
      LEX_TOK_LIT(Colon, ":"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Instruction, "DCR"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "C"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "JNZ"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Identifier, "YY"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MOV"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "B"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "STA"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "0070H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "HLT"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }
  // Ones complement
  {
    String8 file = STRING8_LIT("./src/tests/files/ones_complement.asm");
    String8 src  = os_file_read_from_path(t->arena, file);
    EXPECT_TRUE(t, src.count > 0);
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "85H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "CMA"), LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "STA"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "0050H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "HLT"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }
  // Positive or negative
  {
    String8 file = STRING8_LIT("./src/tests/files/pos_or_neg.asm");
    String8 src  = os_file_read_from_path(t->arena, file);
    EXPECT_TRUE(t, src.count > 0);
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Comment, "; Stores 0 in 0x2055 if the number is positive, and 1 if negative"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "LDA"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "2050H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "RAL"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "JC"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Identifier, "L1"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MVI"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "00H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "STA"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "2055H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "JMP"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Identifier, "DONE"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Identifier, "L1"),
      LEX_TOK_LIT(Colon, ":"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Instruction, "MVI"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "01H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "STA"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "2055H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Identifier, "DONE"),
      LEX_TOK_LIT(Colon, ":"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Instruction, "HLT"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }
  // Sum of array
  {
    String8 file = STRING8_LIT("./src/tests/files/sum_of_array.asm");
    String8 src  = os_file_read_from_path(t->arena, file);
    EXPECT_TRUE(t, src.count > 0);
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "MVI"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "C"),
      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "05H"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Comment, "; counter"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "LXI"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "H"),
      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "2050H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MOV"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "M"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MVI"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "B"),
      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "00H"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Comment, "; to store carry"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Identifier, "L0"),
      LEX_TOK_LIT(Colon, ":"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Instruction, "INX"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "ADD"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "M"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "JNC"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Identifier, "L1"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "INR"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "B"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Comment, "; if carry, increment B"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Identifier, "L1"),
      LEX_TOK_LIT(Colon, ":"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Instruction, "DCR"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "C"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "JNZ"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Identifier, "L0"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "STA"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "3000H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "MOV"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Register, "B"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "STA"),
      LEX_TOK_LIT(Whitespace, " "),
      LEX_TOK_LIT(Numeric, "3001H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "HLT"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }
  // Twos complement
  {
    String8 file = STRING8_LIT("./src/tests/files/twos_complement.asm");
    String8 src  = os_file_read_from_path(t->arena, file);
    EXPECT_TRUE(t, src.count > 0);
    I8085_LexerParseResult res    = i8085_lexer_parse_from_string8(t->arena, src);
    LexerExpectedToken exp_toks[] = {
      LEX_TOK_LIT(Instruction, "MVI"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Comma, ","),         LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "65H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "CMA"), LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "INR"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Register, "A"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "STA"), LEX_TOK_LIT(Whitespace, " "), LEX_TOK_LIT(Numeric, "0050H"),
      LEX_TOK_LIT(Linebreak, "\n"),

      LEX_TOK_LIT(Instruction, "HLT"),
    };
    LEXER_EXPECT_TOKENS(t, src, res.tokens, exp_toks);
    LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
  }
}

TEST_DEF(lexer_empty_input, t) {
  String8 src                = STRING8_LIT("");
  I8085_LexerParseResult res = i8085_lexer_parse_from_string8(t->arena, src);
  LEXER_EXPECT_NO_TOKENS(t, res.tokens);
  LEXER_EXPECT_NO_DIAGNOSTICS(t, res.diagnostics);
}

TEST_DEF(lexer_lossless, t) {
  String8 src
    = os_file_read_from_path(t->arena, STRING8_LIT("./src/tests/files/add_two_bytes.asm"));
  EXPECT_TRUE(t, src.count > 0);
  I8085_LexerParseResult res       = i8085_lexer_parse_from_string8(t->arena, src);
  String8List reconstructed_chunks = { 0 };
  TempArena scratch                = SCRATCH_BEGIN(&t->arena, 1);

  for (usize i = 0; i < res.tokens.count; i++) {
    I8085_LexerToken token   = res.tokens.v[i];
    String8 token_src_string = string8_substring(src, token.span);

    string8_list_push(scratch.arena, &reconstructed_chunks, token_src_string);
  }

  String8 got_string = string8_list_join(t->arena, &reconstructed_chunks, STRING8_LIT(""));

  SCRATCH_END(scratch);

  EXPECT_EQ_STRING8(t, got_string, src);
}

// ----- Helpers

INTERNAL void lexer_expect_tokens_impl(
  TestContext *t, String8 source, I8085_LexerTokenArray tokens, LexerExpectedToken *expected,
  usize expected_count, usize failed_at
) {
  t->checks_count++;

  usize prev_failures   = t->failures;
  b32 tokens_mismatched = 0;

  if (tokens.count != expected_count) {
    test_failf(t, failed_at, "Expected %zu tokens, got %zu tokens.", expected_count, tokens.count);
    tokens_mismatched = 1;
  }

  usize loop_count = MIN(tokens.count, expected_count);
  usize prev_end   = 0;

  for (usize i = 0; i < loop_count; i++) {
    I8085_LexerToken got_token        = tokens.v[i];
    LexerExpectedToken expected_token = expected[i];

    if (got_token.span.min != prev_end) {
      test_failf(
        t, failed_at,
        "token[%zu]: Expected span to start at index %zu, but started at "
        "%zu.",
        i, prev_end, got_token.span.min
      );
      // Make this unrecoverable to prevent a cascade of errors
      tokens_mismatched = 1;
      break;
    }

    if (got_token.span.min > got_token.span.max || got_token.span.max > source.count) {
      test_failf(
        t, failed_at, "token[%zu]: Invalid span [%zu, %zu) for source [%zu, %zu).", i,
        got_token.span.min, got_token.span.max, (usize)0, source.count
      );
      // Make this unrecoverable to prevent a cascade of errors
      tokens_mismatched = 1;
      break;
    }

    String8 got_str = string8_substring(source, got_token.span);

    if (got_token.kind != expected_token.kind) {
      String8 got_kind_str = I8085_LEXER_TOKEN_KIND_STRINGS[got_token.kind];
      String8 exp_kind_str = I8085_LEXER_TOKEN_KIND_STRINGS[expected_token.kind];

      test_failf(
        t, failed_at, "token[%zu]: Expected `%.*s` (`%.*s` token), got `%.*s` (`%.*s` token).", i,
        STRING8_FORMAT_UNPACK(expected_token.source), STRING8_FORMAT_UNPACK(exp_kind_str),
        STRING8_FORMAT_UNPACK(got_str), STRING8_FORMAT_UNPACK(got_kind_str)
      );
    } else if (!string8_equal(got_str, expected_token.source)) {
      test_failf(
        t, failed_at, "token[%zu]: Expected `%.*s`, got `%.*s`.", i,
        STRING8_FORMAT_UNPACK(expected_token.source), STRING8_FORMAT_UNPACK(got_str)
      );
    }

    prev_end = got_token.span.max;
  }

  if (!tokens_mismatched && prev_end != source.count) {
    test_failf(t, failed_at, "Missing source tokens after index %zu.", prev_end);
  }

  if (prev_failures == t->failures) {
    t->checks_passed++;
  }
}

INTERNAL void
lexer_expect_no_tokens_impl(TestContext *t, I8085_LexerTokenArray tokens, usize failed_at) {
  t->checks_count++;

  if (tokens.count == 0) {
    t->checks_passed++;
  } else {
    String8List token_msg_list = { 0 };
    usize max_tokens_to_show   = 5;
    usize loop_count           = MIN(tokens.count, max_tokens_to_show);
    TempArena scratch          = SCRATCH_BEGIN(&t->arena, 1);

    for (usize i = 0; i < loop_count; i++) {
      I8085_LexerToken token = tokens.v[i];
      String8 token_kind_str = I8085_LEXER_TOKEN_KIND_STRINGS[token.kind];

      string8_list_pushf(
        scratch.arena, &token_msg_list, "  %zu: `%.*s` at span [%zu, %zu).", i + 1,
        STRING8_FORMAT_UNPACK(token_kind_str), token.span.min, token.span.max
      );
    }

    if (tokens.count > max_tokens_to_show) {
      string8_list_pushf(
        scratch.arena, &token_msg_list, "  ... (%zu more)", tokens.count - max_tokens_to_show
      );
    }

    String8 token_msg = string8_list_join(t->arena, &token_msg_list, STRING8_LIT("\n"));

    SCRATCH_END(scratch);

    test_failf(
      t, failed_at, "Expected 0 tokens, got %zu instead. Tokens:\n%.*s", tokens.count,
      STRING8_FORMAT_UNPACK(token_msg)
    );
  }
}

INTERNAL void lexer_expect_diagnostics_impl(
  TestContext *t, String8 source, I8085_LexerDiagnosticList diags,
  LexerExpectedDiagnostic *expected, usize expected_count, usize failed_at
) {
  t->checks_count++;

  usize prev_failures = t->failures;

  if (diags.count != expected_count) {
    test_failf(t, failed_at, "Expected %zu diagnostics, got %zu.", expected_count, diags.count);
  }

  usize loop_count                = MIN(diags.count, expected_count);
  I8085_LexerDiagnostic *got_diag = diags.first;

  for (usize i = 0; i < loop_count; i++) {
    LexerExpectedDiagnostic exp_diag = expected[i];
    String8 got_source_str           = string8_substring(source, got_diag->span);
    String8 exp_source_str           = string8_substring(source, exp_diag.span);

    if (!(got_diag->span.min <= got_diag->span.max && got_diag->span.max <= source.count)) {
      test_failf(
        t, failed_at, "diagnostics[%zu]: Invalid span [%zu, %zu) for source [%zu, %zu).", i,
        got_diag->span.min, got_diag->span.max, (usize)0, source.count
      );
      // Make this unrecoverable to prevent a cascade of errors
      break;
    } else if (!RANGE_EQUAL(got_diag->span, exp_diag.span)) {
      test_failf(
        t, failed_at,
        "diagnostics[%zu]: Expected span [%zu, %zu) (`%.*s`), got [%zu, %zu) (`%.*s`).", i,
        exp_diag.span.min, exp_diag.span.max, STRING8_FORMAT_UNPACK(exp_source_str),
        got_diag->span.min, got_diag->span.max, STRING8_FORMAT_UNPACK(got_source_str)
      );
      // Make this unrecoverable to prevent a cascade of errors
      break;
    }

    if (!string8_contains(got_diag->message, exp_diag.containing)) {
      test_failf(
        t, failed_at, "diagnostics[%zu]: Expected diagnostic containing `%.*s`, but got `%.*s`.", i,
        STRING8_FORMAT_UNPACK(exp_diag.containing), STRING8_FORMAT_UNPACK(got_diag->message)
      );
    }

    got_diag = got_diag->next;
  }

  if (prev_failures == t->failures) {
    t->checks_passed++;
  }
}

INTERNAL void
lexer_expect_no_diagnostics_impl(TestContext *t, I8085_LexerDiagnosticList diags, usize failed_at) {
  t->checks_count++;

  if (diags.count == 0) {
    t->checks_passed++;
  } else {
    String8List diag_msg_list   = { 0 };
    I8085_LexerDiagnostic *diag = diags.first;
    usize max_diags_to_show     = 5;
    usize loop_count            = MIN(diags.count, max_diags_to_show);
    TempArena scratch           = SCRATCH_BEGIN(&t->arena, 1);

    for (usize i = 0; i < loop_count; i++) {
      string8_list_pushf(
        scratch.arena, &diag_msg_list, "  %zu: `%.*s` at span [%zu, %zu).", i + 1,
        STRING8_FORMAT_UNPACK(diag->message), diag->span.min, diag->span.max
      );
      diag = diag->next;
    }

    if (diags.count > max_diags_to_show) {
      string8_list_pushf(
        scratch.arena, &diag_msg_list, "  ... (%zu more)", diags.count - max_diags_to_show
      );
    }

    String8 diag_msg = string8_list_join(t->arena, &diag_msg_list, STRING8_LIT("\n"));

    SCRATCH_END(scratch);

    test_failf(
      t, failed_at, "Expected 0 diagnostics, got %zu instead. Diagnostics:\n%.*s", diags.count,
      STRING8_FORMAT_UNPACK(diag_msg)
    );
  }
}

// ----- All lexer tests

TestCase LEXER_TESTS[] = {
  TEST_CASE(lexer_strings),
  TEST_CASE(lexer_test_files),
  TEST_CASE(lexer_empty_input),
  TEST_CASE(lexer_lossless),
};
