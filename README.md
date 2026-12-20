# C89 preprocessor, scanner, parser and code generator for CVM

The initial source matches [CVM 5595c36](https://github.com/CVMStudioLabs/cvm/tree/5595c36dd1560c2e4ac60d9905a26ebbfd97fc13).
Use a CMake installation of that development SDK or a compatible build.
Version 0.1.0 predates the shared IR library. See the
[language and ABI guide](https://github.com/CVMStudioLabs/cvm/blob/master/docs/front-ends.md).

```sh
cmake -S . -B build -DCVM_SDK="/absolute/path/to/installed/sdk"
cmake --build build
ctest --test-dir build --output-on-failure
```

The C90 stages link against the installed headers and IR library.
The POSIX tests require Python 3. They put the new stages in a temporary
directory with the other language and the SDK linker. A BASIC entry
point calls C, which calls BASIC again. Both image formats check the
computed return value. CVM2 also prints 42 using the installed guest library.
The original installation stays intact.

Submit language changes here and update the bundled source in CVM for
offline builds. Coordinate ABI changes with the core project first.
