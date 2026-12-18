#ifndef CORE_COMMAND_LINE_H
#define CORE_COMMAND_LINE_H

typedef struct CommandLine CommandLine;
typedef struct CommandLineArgSlot CommandLineArgSlot;
typedef struct CommandLineArg CommandLineArg;

struct CommandLine {
  CommandLineArgSlot *slots;
  usize slot_count;
  String8List inputs;
  String8List ignored;
  usize parsed_options_count;
};

struct CommandLineArgSlot {
  CommandLineArg *first;
  CommandLineArg *last;
};

struct CommandLineArg {
  CommandLineArg *hash_next;
  u64 hash;
  String8 arg_name;
  String8List values;
};

typedef u8 CommandLineArgKind;
enum {
  CommandLineArgKind_Null = 0,
  CommandLineArgKind_Flag,
  CommandLineArgKind_SingleValue,
  CommandLineArgKind_MultiValue,
};

typedef struct CommandLineArgSpec CommandLineArgSpec;
struct CommandLineArgSpec {
  String8 name;
  CommandLineArgKind kind;
};

#define COMMAND_LINE_SPEC_OPT(s, k) { STRING8_LIT_INIT(s), CONCAT_TOKENS(CommandLineArgKind_, k) }

INTERNAL CommandLine command_line_parse_from_string8_list(
  Arena *arena, String8List args, CommandLineArgSpec *args_spec, usize args_spec_count
);

INTERNAL String8 command_line_option_string8(CommandLine *cmd_line, String8 option);
INTERNAL String8List command_line_option_string8_list(CommandLine *cmd_line, String8 option);
INTERNAL b32 command_line_has_option(CommandLine *cmd_line, String8 option);
INTERNAL CommandLineArg *command_line_find_arg(CommandLine *cmd_line, String8 option);

#endif
