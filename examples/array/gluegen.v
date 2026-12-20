From CertiRocq.Plugin Require Import CertiRocq.
Require Import VeriFFI.examples.array.prog.

CertiRocq Compile --build-dir "examples/array/" --output "prog" prog.
CertiRocq Generate Glue --build-dir "examples/array" --output "glue" [ option, nat, C.MI ].
