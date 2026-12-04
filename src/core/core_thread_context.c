THREAD_LOCAL ThreadContext *THREAD_LOCAL_THREAD_CONTEXT = NULL;

INTERNAL ThreadContext *thread_ctx_alloc(void) {
  Arena *a0 = ARENA_ALLOC();
  Arena *a1 = ARENA_ALLOC();

  ThreadContext *thread_ctx = PUSH_STRUCT(a0, ThreadContext);

  thread_ctx->arenas[0] = a0;
  thread_ctx->arenas[1] = a1;

  return thread_ctx;
}

INTERNAL void thread_ctx_release(ThreadContext *thread_ctx) {
  Arena *a0 = thread_ctx->arenas[0];
  Arena *a1 = thread_ctx->arenas[1];

  arena_release(a0);
  arena_release(a1);
  // The ThreadContext is stored on the first arena, so it's no longer valid
  THREAD_LOCAL_THREAD_CONTEXT = NULL;
}

INTERNAL void thread_ctx_select(ThreadContext *thread_ctx) {
  THREAD_LOCAL_THREAD_CONTEXT = thread_ctx;
}

INTERNAL ThreadContext *thread_ctx_selected(void) {
  return THREAD_LOCAL_THREAD_CONTEXT;
}

INTERNAL Arena *thread_ctx_get_scratch(Arena **conflicts, usize conflicts_count) {
  ThreadContext *thread_ctx = thread_ctx_selected();
  usize num_scratches       = ARRAY_COUNT(thread_ctx->arenas);
  Arena *found              = NULL;

  // Find a free scratch arena that isn't in the conflicts array
  for (usize i = 0; i < num_scratches; i++) {
    Arena *scratch     = thread_ctx->arenas[i];
    b32 is_conflicting = 0;

    for (usize j = 0; j < conflicts_count; j++) {
      Arena *conflicting = conflicts[j];

      if (scratch == conflicting) {
        is_conflicting = 1;
        break;
      }
    }

    if (!is_conflicting) {
      found = scratch;
      break;
    }
  }

  return found;
}
