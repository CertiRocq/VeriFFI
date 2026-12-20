From CertiRocq.Plugin Require Import CertiRocq.
Require Import VeriFFI.examples.compose.prog.

CertiRocq Compile --build-dir "examples/compose/" --output "prog" prog.
CertiRocq Generate Glue --build-dir "examples/compose" --output "glue" [ ].
