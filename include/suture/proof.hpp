#pragma once

#ifdef SUTURE_VERIFY
namespace proof {
void invariant(bool);
void assert_that(bool);
template<class T> void decreases(T);
template<class T> T old(T);
}

#define SUTURE_PROOF(...) __VA_ARGS__
#define SUTURE_SPEC [[proof::spec]]
#define SUTURE_GHOST(name, ...) [[proof::ghost]] const auto name = (__VA_ARGS__)
#define SUTURE_INVARIANT(...) ::proof::invariant((__VA_ARGS__))
#define SUTURE_DECREASES(...) ::proof::decreases((__VA_ARGS__))
#define SUTURE_ASSERT(...) ::proof::assert_that((__VA_ARGS__))
#else
#define SUTURE_PROOF(...)
#define SUTURE_SPEC
#define SUTURE_GHOST(name, ...)
#define SUTURE_INVARIANT(...) ((void)0)
#define SUTURE_DECREASES(...) ((void)0)
#define SUTURE_ASSERT(...) ((void)0)
#endif
