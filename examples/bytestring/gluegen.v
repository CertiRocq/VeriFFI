From CertiRocq.Plugin Require Import CertiRocq.
Require Import String.
Require Import VeriFFI.examples.bytestring.prog.

CertiRocq Compile --build-dir "examples/bytestring/" --output "prog" prog.
CertiRocq Generate Glue --build-dir "examples/bytestring" --output "glue"
  [ unit, nat, bool, string, C.MI ].
