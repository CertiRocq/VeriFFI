# Installing VeriFFI (Rocq 9.1)

## Prerequisites

- opam 2.1 or later, initialized with `opam init`
- git, GNU make and a C compiler (clang)
- GMP, used by the CertiRocq runtime (`brew install gmp` on macOS)

## 1. Get the sources

Clone the Rocq 9.1-compatible branch of VeriFFI with its submodules:

```sh
git clone -b rocq91-compat https://github.com/CertiRocq/VeriFFI.git
cd VeriFFI
git submodule update --init
```

This checks out the required revisions of
[CertiGraph](https://github.com/CertiGraph/CertiGraph) and
[CertiRocq](https://github.com/CertiRocq/certirocq) (on its `main` branch).

## 2. Set up the opam environment

Create a switch with OCaml 4.14.2 and add the Rocq package repository:

```sh
opam switch create veriffi ocaml-base-compiler.4.14.2
eval $(opam env --switch=veriffi --set-switch)
opam repo add rocq-released https://rocq-prover.org/opam/released
```

## 3. Install CertiRocq

CertiRocq's `main` branch depends on a version of MetaRocq that has not been
released yet. Pin MetaRocq to its `9.1` branch, then install the dependencies
of CertiRocq (Rocq 9.1, CompCert 3.17, MetaRocq, ...) and CertiRocq itself
from the `certirocq` submodule:

```sh
opam pin add --no-action -y git+https://github.com/MetaRocq/metarocq.git#9.1
cd certirocq
opam install --deps-only -y .
dune build -p rocq-certirocq
dune install rocq-certirocq
cd ..
```

See `certirocq/INSTALL.md` for more details.

## 4. Install VST

```sh
opam install -y coq-vst.2.16
```

## 5. Build VeriFFI

From the root of the VeriFFI repository, run:

```sh
make
```

This also builds the required CertiGraph development. Use a sequential build
for now, as parallel builds can cause race conditions when generating glue code.
