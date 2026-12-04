#ifndef OS_INCLUDE_H
#define OS_INCLUDE_H

#include "os_base.h"

#if OS_MAC
  #include "os_mac.h"
#else
  #error "No platform implementation for this OS"
#endif

#endif
