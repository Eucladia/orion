#if OS_MAC
  #include "os_mac.c"
#else
  #error "No platform implementation for this OS"
#endif
