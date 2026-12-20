From CertiRocq.Plugin Require Import CertiRocq.

Require Import ZArith.
Require Import Psatz.

Module Type UInt63.
  Axiom t : Type.
  Axiom from_nat : nat -> t.
  Axiom to_nat : t -> nat.
  Axiom add : t -> t -> t.
  Axiom mul : t -> t -> t.
End UInt63.

Module C : UInt63.
  Axiom t : Type.
  Axiom from_nat : nat -> t.
  Axiom to_nat : t -> nat.
  Axiom add : t -> t -> t.
  Axiom mul : t -> t -> t.
End C.

CertiRocq Register [
    C.from_nat => "uint63_from_nat" with tinfo,
    C.to_nat => "uint63_to_nat" with tinfo,
    C.add => "uint63_add" with tinfo
  ] Include [ "prims.h" ].

Definition prog := C.to_nat (C.add (C.from_nat 1) (C.from_nat 2)).
