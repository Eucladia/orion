INTERNAL CommandLine command_line_parse_from_string8_list(
  Arena *arena, String8List args, CommandLineArgSpec *args_spec, usize args_spec_count
) {
  CommandLine cmd_line = { 0 };
  cmd_line.slot_count  = 128;
  cmd_line.slots       = PUSH_ARRAY(arena, CommandLineArgSlot, cmd_line.slot_count);

  b32 positional_only = 0;

  for (String8Node *arg_node = args.first; arg_node; arg_node = arg_node->next) {
    String8 arg_string = arg_node->string;

    if (positional_only) {
      string8_list_push(arena, &cmd_line.inputs, arg_string);
      continue;
    }

    usize arg_key_start = 0;
    usize arg_key_end   = arg_string.count;

    // ---- Check to see if it's an option
    if (string8_equal(arg_string, STRING8_LIT("--"))) {
      // Only -- means we should pass the rest of the args to the inputs
      positional_only = 1;
      continue;
    }

    b32 arg_is_option = 0;

    if (string8_starts_with(arg_string, STRING8_LIT("--"))) {
      arg_key_start = STRING8_LIT("--").count;
      arg_is_option = 1;
    } else if (string8_starts_with(arg_string, STRING8_LIT("-"))) {
      arg_key_start = STRING8_LIT("-").count;
      arg_is_option = 1;
    }

    usize eq_index = string8_index_of(arg_string, STRING8_LIT("="));

    // Allow option values as `--foo bar`, `--foo=bar`, and `foo=bar`, otherwise
    // parse it as an input
    if (!arg_is_option && eq_index >= arg_string.count) {
      string8_list_push(arena, &cmd_line.inputs, arg_string);
      continue;
    }

    // ----- Find spec for this arg
    arg_key_end = eq_index;

    String8 arg_key = string8_substring(arg_string, RANGE(Usize, arg_key_start, arg_key_end));
    CommandLineArgSpec *arg_spec = NULL;

    for (usize j = 0; j < args_spec_count; j++) {
      if (string8_equal_case_insensitive(arg_key, args_spec[j].name)) {
        arg_spec = &args_spec[j];
        break;
      }
    }

    if (!arg_spec) {
      string8_list_push(arena, &cmd_line.ignored, arg_string);
      continue;
    }

    // ----- Argument value extraction
    b32 arg_value_required = arg_spec->kind == CommandLineArgKind_SingleValue
      || arg_spec->kind == CommandLineArgKind_MultiValue;
    String8List arg_values = { 0 };

    if (arg_value_required) {
      String8 arg_value = { 0 };

      // For `--foo=bar`
      if (eq_index + 1 < arg_string.count) {
        arg_value = string8_substring(arg_string, RANGE(Usize, eq_index + 1, arg_string.count));
      } else if (arg_node->next) {
        String8Node *next_node = arg_node->next;
        String8 next_string    = arg_node->next->string;

        // For `--foo bar` and `--foo= bar`
        if (!string8_starts_with(next_string, STRING8_LIT("-"))) {
          arg_node  = next_node;
          arg_value = next_string;
        }
      }

      if (arg_spec->kind == CommandLineArgKind_SingleValue && arg_value.count) {
        string8_list_push(arena, &arg_values, arg_value);
      }

      // For comma-separated values, `--foo=bar,bazz,fizz`
      if (arg_spec->kind == CommandLineArgKind_MultiValue && arg_value.count) {
        TempArena scratch = SCRATCH_BEGIN(&arena, 1);

        String8List splits = string8_split_by_char(scratch.arena, arg_value, ',');

        for (String8Node *split = splits.first; split; split = split->next) {
          if (split->string.count) {
            string8_list_push(arena, &arg_values, split->string);
          }
        }

        SCRATCH_END(scratch);
      }

      if (arg_values.node_count == 0) {
        string8_list_push(arena, &cmd_line.ignored, arg_string);
        continue;
      }
    }

    // ----- Insert into hashmap
    u64 hash                       = HASH64_STRING(arg_spec->name);
    CommandLineArgSlot *slot       = &cmd_line.slots[hash % cmd_line.slot_count];
    CommandLineArg *found_slot_arg = NULL;

    for (CommandLineArg *slot_arg = slot->first; slot_arg; slot_arg = slot_arg->hash_next) {
      if (slot_arg->hash == hash && string8_equal(slot_arg->arg_name, arg_spec->name)) {
        found_slot_arg = slot_arg;
        break;
      }
    }

    if (!found_slot_arg) {
      found_slot_arg           = PUSH_STRUCT(arena, CommandLineArg);
      found_slot_arg->hash     = hash;
      found_slot_arg->arg_name = arg_spec->name;
      SLL_QUEUE_PUSH_N(slot->first, slot->last, found_slot_arg, hash_next);
    }

    if (arg_value_required) {
      string8_list_concat_in_place(&found_slot_arg->values, &arg_values);
    }
  }

  return cmd_line;
}

INTERNAL String8 command_line_option_string(CommandLine *cmd_line, String8 option) {
  String8 res         = { 0 };
  CommandLineArg *arg = command_line_find_arg(cmd_line, option);

  if (arg && arg->values.last) {
    res = arg->values.last->string;
  }

  return res;
}

INTERNAL String8List command_line_option_string_list(CommandLine *cmd_line, String8 option) {
  String8List res     = { 0 };
  CommandLineArg *arg = command_line_find_arg(cmd_line, option);

  if (arg && arg->values.node_count) {
    res = arg->values;
  }

  return res;
}

INTERNAL b32 command_line_has_option(CommandLine *cmd_line, String8 option) {
  CommandLineArg *arg = command_line_find_arg(cmd_line, option);
  b32 found           = arg != NULL;

  return found;
}

INTERNAL CommandLineArg *command_line_find_arg(CommandLine *cmd_line, String8 option) {
  CommandLineArg *found = NULL;

  if (cmd_line->slot_count) {
    u64 hash                 = HASH64_STRING(option);
    CommandLineArgSlot *slot = &cmd_line->slots[hash % cmd_line->slot_count];

    for (CommandLineArg *node = slot->first; node; node = node->hash_next) {
      if (node->hash == hash && string8_equal(node->arg_name, option)) {
        found = node;
        break;
      }
    }
  }

  return found;
}
