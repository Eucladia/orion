INTERNAL void main_thread_entry_point(int argc, char **argv) {
  TempArena scratch = SCRATCH_BEGIN(0, 0);
  String8List args  = { 0 };

  for (int i = 1; i < argc; i++) {
    String8 arg = string8_from_c_string(argv[i]);

    string8_list_push(scratch.arena, &args, arg);
  }

  program_entry_point(args);

  SCRATCH_END(scratch);
}
