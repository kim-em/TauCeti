/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Semilinear actions are linear over the fixed scalars

Let $`G` act on an $`A`-algebra $`B` by $`A`-algebra automorphisms. A _semilinear_ action of $`G` on
a $`B`-module $`N` is a distributive action with
$`g \cdot (b \cdot n) = (g \cdot b) \cdot (g \cdot n)` (Mathlib's {name}`SMulDistribClass` for $`G`,
$`B` and $`N`). Since $`G` fixes the image of $`A` in $`B`, such an action commutes with the action
of $`A`, so the invariants of $`N` form an $`A`-submodule.

The statement only needs scalars $`A` acting on $`B` and $`N` compatibly ({name}`IsScalarTower`
for $`A`, $`B` and $`N`) and fixed by $`G` ({name}`SMulCommClass` for $`G`, $`A` and $`B`), so it
also applies when $`A` is not commutative or $`B` is not an $`A`-algebra, for example to the action
of a submonoid of $`G`.

More generally, for a monoid $`G` acting on a semiring $`L` by ring endomorphisms and semilinearly
on an $`L`-module $`D`, the action of each $`g : G` on $`D` is a semilinear map along the action of
$`g` on $`L`.

## Main definitions

* {forward}`TauCeti.DistribMulAction.toSemilinearMap` applied to $`L`, $`D` and $`g`: the action of
  $`g` on a semilinear module, as a semilinear map along the action of $`g` on $`L`.

## Main results

* {forward}`TauCeti.MulSemiringAction.smulCommClass_of_smulDistribClass`: a $`B`-semilinear action
  is $`A`-linear.
* {forward}`TauCeti.MulSemiringAction.smulDistribClass_self`: a semiring with an action by ring
  endomorphisms is a semilinear module over itself.
-/

public section

namespace TauCeti.MulSemiringAction

variable (A B G : Type*) [Monoid B] [Monoid G] [MulDistribMulAction G B] [SMul A B]
  [SMulCommClass G A B]

/-- A {lean}`B`-semilinear action of {lean}`G` on {lean}`N` is {lean}`A`-linear, since {lean}`G`
fixes the scalars {lean}`A`. Thus the invariants of {lean}`N` form an {lean}`A`-submodule. -/
theorem smulCommClass_of_smulDistribClass (N : Type*) [MulAction B N] [SMul A N]
    [IsScalarTower A B N] [SMul G N] [SMulDistribClass G B N] :
    SMulCommClass G A N where
  smul_comm g a n := by
    calc g • a • n = g • (a • (1 : B)) • n := by rw [smul_one_smul]
      _ = (g • a • (1 : B)) • g • n := smul_distrib_smul g _ n
      _ = (a • (1 : B)) • g • n := by rw [smul_comm g a (1 : B), smul_one]
      _ = a • g • n := smul_one_smul B a (g • n)

/-- A semiring {lean}`R` on which {lean}`G` acts by ring endomorphisms is a semilinear
{lean}`G`-module over itself.

This is a special case of
{name (scope := "TauCeti.Algebra.Group.Action.MulDistribMulAction")}`TauCeti.smulDistribClass_self`.
It states the action of {lean}`G` on {lean}`R` through {name}`MulSemiringAction.toDistribMulAction`,
which is how it appears in {name}`SMulDistribClass` for $`G`, $`R` and $`D := R`. Found through
{name (scope := "TauCeti.Algebra.Group.Action.MulDistribMulAction")}`TauCeti.smulDistribClass_self`,
that instance needs a nested search for {lean}`MulDistribMulAction G R` inside a unification
problem. {tactic}`simp` and {tactic}`rw` run that search while already solving a pending instance,
so it exceeds the default {option}`maxSynthPendingDepth` and fails. Then lemmas such as
{name}`smul_add` do not fire on tensor products with {lean}`R` as a factor (see
{name (scope := "TauCeti.LinearAlgebra.TensorProduct.SemilinearTensor")}`TauCeti.SemilinearTensor.lid_smul`).
-/
instance smulDistribClass_self (G R : Type*) [Monoid G] [Semiring R] [MulSemiringAction G R] :
    SMulDistribClass G R R :=
  ⟨smul_mul'⟩

end TauCeti.MulSemiringAction

namespace TauCeti.DistribMulAction

variable (L : Type*) [Semiring L] (D : Type*) [AddCommMonoid D] [Module L D] {G : Type*}
  [Monoid G] [MulSemiringAction G L] [DistribMulAction G D] [SMulDistribClass G L D]

/-- The action of {lean}`g` on an {lean}`L`-module {lean}`D` on which {lean}`G` acts semilinearly,
as a semilinear map along the action of {lean}`g` on {lean}`L`. -/
def toSemilinearMap (g : G) : D →ₛₗ[MulSemiringAction.toRingHom G L g] D where
  toFun := (g • ·)
  map_add' := smul_add g
  map_smul' := smul_distrib_smul g

@[simp]
theorem toSemilinearMap_apply (g : G) (x : D) : toSemilinearMap L D g x = g • x :=
  (rfl)

end TauCeti.DistribMulAction
