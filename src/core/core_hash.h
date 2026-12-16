#ifndef CORE_HASH_H
#define CORE_HASH_H

INTERNAL u64 u64_hash_s_from_pod(Pod data, u64 seed);
INTERNAL u64 u64_hash_from_pod(Pod data);

#define HASH64_DATA_S(base_ptr, size, seed) \
  u64_hash_s_from_pod((Pod){ .ptr = (u8 *)(base_ptr), .count = (usize)(size) }, (seed))
#define HASH64_DATA(base_ptr, size) \
  u64_hash_from_pod((Pod){ .ptr = (u8 *)(base_ptr), .count = (usize)(size) })

#define HASH64_STRING_S(string) u64_hash_from_pod(string)
#define HASH64_STRING(string)   u64_hash_from_pod(string)

// For values that are already inherently evenly distributed
#define HASH64_DATA_IDENTITY(x) (u64)(x)

#endif
