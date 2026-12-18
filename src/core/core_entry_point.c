INTERNAL void main_thread_entry_point(int argc, char **argv) {
  TempArena scratch = SCRATCH_BEGIN(0, 0);
  String8List args  = { 0 };

  // NOTE: argc can be 0 in some cases
  if (argc) {
    args = string8_list_from_c_string_array(scratch.arena, argv + 1, argc - 1);
  }

  program_entry_point(args);

  SCRATCH_END(scratch);
}
