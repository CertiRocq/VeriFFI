#!/usr/bin/env bash
# This BUILD script follows INSTALL.md.

OPAMJOBS=${OPAMJOBS:-1}
SWITCH=${SWITCH:-veriffi}

echo "RUN: git submodule update --init"
git submodule update --init || exit 1

echo "RUN: opam switch create $SWITCH ocaml-base-compiler.4.14.2"
opam switch create $SWITCH ocaml-base-compiler.4.14.2  # this will fail if the switch already exists
eval $(opam env --switch=$SWITCH --set-switch)

echo "RUN: opam repo add rocq-released https://rocq-prover.org/opam/released"
opam repo add rocq-released https://rocq-prover.org/opam/released

# CertiRocq main needs MetaRocq's unreleased 9.1 branch
echo "RUN: opam pin add --no-action -y git+https://github.com/MetaRocq/metarocq.git#9.1"
opam pin add --no-action -y git+https://github.com/MetaRocq/metarocq.git#9.1 || exit 1

echo "RUN: cd certirocq; opam install --deps-only -y ."
(cd certirocq; opam install --deps-only -y -j $OPAMJOBS .) || exit 1
echo "RUN: cd certirocq; dune build -p rocq-certirocq; dune install rocq-certirocq"
(cd certirocq; dune build -p rocq-certirocq -j $OPAMJOBS && dune install rocq-certirocq) || exit 1

echo "RUN: opam install -y coq-vst.2.16"
opam install -y -j $OPAMJOBS coq-vst.2.16 || exit 1

# Now build VeriFFI itself (this also builds CertiGraph's certigc)
echo "RUN: make"
make || exit 1
