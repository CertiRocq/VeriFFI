From CertiRocq.Plugin Require Import CertiRocq.
Require Import VeriFFI.examples.uint63nat.prog.

CertiRocq Compile --build-dir "examples/uint63nat/" --output "prog" prog.
CertiRocq Generate Glue --build-dir "examples/uint63nat" --output "glue" [ nat ].
