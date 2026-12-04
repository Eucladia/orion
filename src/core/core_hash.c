// DJB2 hash function
INTERNAL u64 u64_hash_s_from_pod(Pod data, u64 seed) {
  u64 hash = seed;

  for (usize i = 0; i < data.count; i++) {
    // hash * 33 + byte
    hash = ((hash << 5) + hash) + data.ptr[i];
  }

  return hash;
}

INTERNAL u64 u64_hash_from_pod(Pod data) {
  // Le lucky odd/prime number that gives decent hash distributions?
  u64 seed = 5381;

  return u64_hash_s_from_pod(data, seed);
}
