From CertiRocq.Plugin Require Import CertiRocq.
Require Import ZArith.
Require Import VeriFFI.examples.uint63z.prog.

CertiRocq Compile --build-dir "examples/uint63z/" --output "prog" prog.
CertiRocq Generate Glue --build-dir "examples/uint63z" --output "glue" [ Z ].
