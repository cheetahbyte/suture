cmake_minimum_required(VERSION 3.20)
if(NOT DEFINED CMAKE_CXX_COMPILER AND NOT DEFINED ENV{CXX})
  find_program(CMAKE_CXX_COMPILER NAMES g++-16 g++ REQUIRED)
endif()
project(suture LANGUAGES CXX)

if(NOT CMAKE_CXX_COMPILER_ID STREQUAL "GNU" OR NOT CMAKE_CXX_COMPILER_VERSION MATCHES "^16[.]")
  message(FATAL_ERROR "Suture requires GCC 16. Configure with -DCMAKE_CXX_COMPILER=g++-16")
endif()

execute_process(
  COMMAND "${CMAKE_CXX_COMPILER}" -print-file-name=plugin
  OUTPUT_VARIABLE plugin_dir OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY
)
if(NOT EXISTS "${plugin_dir}/include/cp/contracts.h")
  message(FATAL_ERROR "Missing GCC 16 plugin headers in ${plugin_dir}/include")
endif()
find_path(GMP_INCLUDE_DIR gmp.h REQUIRED)
find_path(Z3_INCLUDE_DIR z3++.h REQUIRED)
find_library(Z3_LIBRARY z3 REQUIRED)

add_library(suture MODULE src/verifier.cpp)
set_target_properties(suture PROPERTIES PREFIX "")
target_compile_features(suture PRIVATE cxx_std_20)
target_compile_options(suture PRIVATE -Wall -Wextra -fno-rtti)
target_include_directories(suture SYSTEM PRIVATE "${plugin_dir}/include" "${GMP_INCLUDE_DIR}" "${Z3_INCLUDE_DIR}")
target_link_libraries(suture PRIVATE "${Z3_LIBRARY}")
if(APPLE)
  target_link_options(suture PRIVATE "LINKER:-undefined,dynamic_lookup")
endif()

set(driver "${CMAKE_CURRENT_BINARY_DIR}/suture")
set(script_mode OWNER_READ OWNER_WRITE OWNER_EXECUTE GROUP_READ GROUP_EXECUTE WORLD_READ WORLD_EXECUTE)
file(GENERATE OUTPUT "${driver}" CONTENT
"#!/bin/sh
exec python3 \"${CMAKE_CURRENT_SOURCE_DIR}/src/project.py\" \"${driver}-gcc\" \"$@\"
" FILE_PERMISSIONS ${script_mode})

file(GENERATE OUTPUT "${driver}-gcc" CONTENT
"#!/bin/sh
exec \"${CMAKE_CXX_COMPILER}\" -std=c++26 -fcontracts -fcontract-evaluation-semantic=ignore \\
  -DSUTURE_VERIFY=1 -I\"${CMAKE_CURRENT_SOURCE_DIR}/include\" -fsyntax-only \"-fplugin=$<TARGET_FILE:suture>\" \"$@\"
" FILE_PERMISSIONS ${script_mode})

add_custom_target(verify
  COMMAND "${driver}" -Werror examples/checked.cpp examples/proof.cpp
  WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}" DEPENDS suture VERBATIM
)

enable_testing()
add_test(NAME project COMMAND python3 "${CMAKE_CURRENT_SOURCE_DIR}/tests/project.py"
    "${driver}" "${CMAKE_COMMAND}" "${CMAKE_CXX_COMPILER}")
add_test(NAME example COMMAND "${driver}" -Werror "${CMAKE_CURRENT_SOURCE_DIR}/examples/checked.cpp")
add_test(NAME valid COMMAND "${driver}" -Werror "${CMAKE_CURRENT_SOURCE_DIR}/tests/valid.cpp")
add_test(NAME proof COMMAND "${driver}" -Werror "${CMAKE_CURRENT_SOURCE_DIR}/tests/proof.cpp")
add_test(NAME no-overhead COMMAND sh "${CMAKE_CURRENT_SOURCE_DIR}/tests/no-overhead.sh" "${CMAKE_CXX_COMPILER}")
add_test(NAME diagnostics COMMAND sh "${CMAKE_CURRENT_SOURCE_DIR}/tests/diagnostics.sh" "${driver}")
set_tests_properties(diagnostics no-overhead PROPERTIES WORKING_DIRECTORY "${CMAKE_CURRENT_SOURCE_DIR}")

add_custom_target(check
  COMMAND "${CMAKE_CTEST_COMMAND}" --output-on-failure
  DEPENDS suture VERBATIM USES_TERMINAL
)

add_test(NAME modern COMMAND python3 "${CMAKE_CURRENT_SOURCE_DIR}/tests/modern.py" "${driver}")
set(SUTURE_CALLOSUM_SOURCE "" CACHE PATH "Callosum directory containing core/run.cpp")
if(SUTURE_CALLOSUM_SOURCE)
  add_test(NAME callosum COMMAND python3 "${CMAKE_CURRENT_SOURCE_DIR}/tests/callosum.py"
           "${driver}" "${SUTURE_CALLOSUM_SOURCE}")
endif()
