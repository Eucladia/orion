#ifndef CORE_THREAD_CONTEXT_H
#define CORE_THREAD_CONTEXT_H

typedef struct ThreadContext ThreadContext;
struct ThreadContext {
  Arena *arenas[2];
};

INTERNAL ThreadContext *thread_ctx_alloc(void);
INTERNAL void thread_ctx_release(ThreadContext *thread_ctx);
INTERNAL void thread_ctx_select(ThreadContext *thread_ctx);
INTERNAL ThreadContext *thread_ctx_selected(void);

INTERNAL Arena *thread_ctx_get_scratch(Arena **conflicts, usize conflicts_count);

#define SCRATCH_BEGIN(conflicts, count) temp_begin(thread_ctx_get_scratch((conflicts), (count)))
#define SCRATCH_END(scratch)            temp_end((scratch))

#endif
