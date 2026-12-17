INTERNAL I8085_LexerParseResult i8085_lexer_parse_from_string8(Arena *arena, String8 program) {
  I8085_LexerTokenList tokens     = { 0 };
  I8085_LexerDiagnosticList diags = { 0 };
  usize i                         = 0;

  TempArena scratch = SCRATCH_BEGIN(&arena, 1);

  while (i < program.count) {
    usize span_start                = i;
    u8 starting_char                = program.ptr[i++];
    I8085_LexerTokenKind token_kind = I8085_LexerTokenKind_Null;

    switch (starting_char) {
      // String
      case '\'': {
        token_kind            = I8085_LexerTokenKind_String;
        b32 string_was_closed = 0;

        while (i < program.count) {
          u8 curr_char = program.ptr[i];

          // Strings can't contain linebreaks
          if (char_is_linebreak(curr_char)) {
            break;
          }

          // Non-ASCII characters aren't allowed in strings, consume all continguous invalids
          if (!char_is_ascii(curr_char)) {
            // We already know that the i-th character is invalid
            usize invalid_ascii_start = i++;

            while (i < program.count && !char_is_ascii(program.ptr[i])) {
              i++;
            }

            i8085_lexer_diagnostic_list_pushf(
              arena, &diags, invalid_ascii_start, i, "Strings must contain only ASCII characters"
            );
            continue;
          }

          // 'ABC''DEF' produces a string of ABC'DEF
          if (curr_char == '\'') {
            // This new  single quote means its either the end of the string or an escaped
            // single quote.
            i++;

            if (i >= program.count || program.ptr[i] != '\'') {
              string_was_closed = 1;
              break;
            }
          }

          i++;
        }

        if (!string_was_closed) {
          if (i < program.count) {
            i8085_lexer_diagnostic_list_pushf(
              arena, &diags, span_start, i, "Expected closing quote, but got linebreak"
            );
          } else {

            i8085_lexer_diagnostic_list_pushf(
              arena, &diags, span_start, i, "Expected closing quote, but got EOF"
            );
          }
        }
      } break;

        // clang-format off
      // Numeric
      case '0': case '1': case '2': case '3': case '4':
      case '5': case '6': case '7': case '8': case '9': {
        // clang-format on
        token_kind = I8085_LexerTokenKind_Numeric;

        // Scan a numeric literal, without checking if it's valid
        while (i < program.count) {
          u8 curr_char  = program.ptr[i];
          u8 lower_char = char_to_ascii_lowercase(curr_char);

          b32 is_suffix_valid = lower_char == 'a' // Hex character
            || lower_char == 'b' // Hex character + base 2
            || lower_char == 'c' // Hex character
            || lower_char == 'd' // Hex character
            || lower_char == 'e' // Hex character
            || lower_char == 'f' // Hex character
            || lower_char == 'h' // Base 16
            || lower_char == 'o' || lower_char == 'q'; // Base 8

          if (char_is_numeric(curr_char) || is_suffix_valid) {
            i++;
          } else {
            break;
          }
        }
      } break;

        // clang-format off
      // Identifier start
      case '$': case '?': case '@':
      // Identifier or assembler operator
      case 'a': case 'b': case 'c': case 'd': case 'e': case 'f': case 'g': case 'h':
      case 'i': case 'j': case 'k': case 'l': case 'm': case 'n': case 'o': case 'p':
      case 'q': case 'r': case 's': case 't': case 'u': case 'v': case 'w': case 'x':
      case 'y': case 'z':
      case 'A': case 'B': case 'C': case 'D': case 'E': case 'F': case 'G': case 'H':
      case 'I': case 'J': case 'K': case 'L': case 'M': case 'N': case 'O': case 'P':
      case 'Q': case 'R': case 'S': case 'T': case 'U': case 'V': case 'W': case 'X':
      case 'Y': case 'Z': {
        // clang-format on
        token_kind = I8085_LexerTokenKind_Identifier;

        while (i < program.count
               && (program.ptr[i] == '?' || char_is_alphanumeric(program.ptr[i]))) {
          i++;
        }

        String8 ident_string = { 0 };
        ident_string.ptr     = &program.ptr[span_start];
        ident_string.count   = i - span_start;

        if (i8085_isa_string8_is_instruction(ident_string)) {
          token_kind = I8085_LexerTokenKind_Instruction;
        } else if (i8085_isa_string8_is_register(ident_string)) {
          token_kind = I8085_LexerTokenKind_Register;
        } else if (i8085_isa_string8_is_directive(ident_string)) {
          token_kind = I8085_LexerTokenKind_Directive;
        } else if (i8085_isa_string8_is_operator(ident_string)) {
          token_kind = I8085_LexerTokenKind_Operator;
        } else {
          // NOTE: This includes identifiers that starts with `$`, which is invalid.
          token_kind = I8085_LexerTokenKind_Identifier;
        }
      } break;

      // Comment
      case ';': {
        token_kind = I8085_LexerTokenKind_Comment;

        while (i < program.count && !char_is_linebreak(program.ptr[i])) {
          i++;
        }
      } break;

        // clang-format off
      // Horizontal whitespace
      case ' ': case '\t': case '\x0C': {
        // clang-format on
        token_kind = I8085_LexerTokenKind_Whitespace;

        // Consume all continguous inline whitespace
        while (i < program.count && char_is_horizontal_whitespace(program.ptr[i])) {
          i++;
        }
      } break;

        // clang-format off
      // Linebreak
      case '\n': case '\r': {
        // clang-format on
        token_kind = I8085_LexerTokenKind_Linebreak;
      } break;

        // clang-format off
      // Mathematical operators
      case '+': case '-': case '*': case '/': {
        // clang-format on
        token_kind = I8085_LexerTokenKind_Operator;
      } break;

      // Colon
      case ':': {
        token_kind = I8085_LexerTokenKind_Colon;
      } break;

      // Comma
      case ',': {
        token_kind = I8085_LexerTokenKind_Comma;
      } break;

      // Left parenthesis
      case '(': {
        token_kind = I8085_LexerTokenKind_LeftParenthesis;
      } break;

      // Right parenthesis
      case ')': {
        token_kind = I8085_LexerTokenKind_RightParenthesis;
      } break;

      default: {
        token_kind = I8085_LexerTokenKind_Invalid;
      } break;
    }

    i8085_lexer_token_list_push(scratch.arena, &tokens, token_kind, span_start, i);
  }

  I8085_LexerParseResult parse_res = { 0 };

  parse_res.tokens      = i8085_lexer_token_array_from_token_list(arena, &tokens);
  parse_res.diagnostics = diags;

  SCRATCH_END(scratch);

  return parse_res;
}

INTERNAL I8085_LexerTokenArray
i8085_lexer_token_array_from_token_list(Arena *arena, I8085_LexerTokenList *list) {
  I8085_LexerTokenArray tokens = { 0 };
  tokens.v                     = PUSH_ARRAY_NO_ZERO(arena, I8085_LexerToken, list->count);
  tokens.count                 = list->count;

  I8085_LexerTokenNode *curr = list->first;

  // Write in reverse order since the diagnostic list is a stack
  FOR_EACH_INDEX_REVERSE(usize, i, list->count) {
    tokens.v[i] = curr->token;
    curr        = curr->next;
  }

  return tokens;
}

INTERNAL void i8085_lexer_token_list_push(
  Arena *arena, I8085_LexerTokenList *tokens, I8085_LexerTokenKind token_kind, usize span_start,
  usize span_end
) {
  I8085_LexerTokenNode *node = PUSH_STRUCT(arena, I8085_LexerTokenNode);
  I8085_LexerToken token     = { 0 };

  token.kind  = token_kind;
  token.span  = RANGE(Usize, span_start, span_end);
  node->token = token;

  SLL_STACK_PUSH(tokens->first, node);
  tokens->count++;
}

INTERNAL void i8085_lexer_diagnostic_list_pushf(
  Arena *arena, I8085_LexerDiagnosticList *diagnostics, usize span_start, usize span_end,
  const char *fmt, ...
) {
  va_list args;

  va_start(args, fmt);

  I8085_LexerDiagnostic *diag = PUSH_STRUCT_NO_ZERO(arena, I8085_LexerDiagnostic);
  diag->message               = string8_format_v(arena, fmt, args);
  diag->span                  = RANGE(Usize, span_start, span_end);

  SLL_QUEUE_PUSH(diagnostics->first, diagnostics->last, diag);
  diagnostics->count++;

  va_end(args);
}
