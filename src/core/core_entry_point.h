#ifndef CORE_ENTRY_POINT_H
#define CORE_ENTRY_POINT_H

// Shared platform-agnostic entry point
INTERNAL void main_thread_entry_point(int argc, char **argv);
// Program entry point
INTERNAL void program_entry_point(String8List args);

#endif
