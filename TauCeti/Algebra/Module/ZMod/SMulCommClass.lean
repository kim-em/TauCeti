/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
import scripts.DocRoles

set_option doc.verso true

/-!
# {forward_lean}`ZMod n`-scalars commute with every additive action

A {forward_lean}`ZMod n`-module is an abelian group ({name}`Module.addCommMonoidToAddCommGroup`),
its {forward_lean}`ZMod n`-module structure is unique, and every additive endomorphism is
{forward_lean}`ZMod n`-linear for it ({name}`ZMod.map_smul`). So any distributive action on a
{forward_lean}`ZMod n`-module commutes with the {forward_lean}`ZMod n`-scalars. These are the
{forward_lean}`ZMod n` counterparts of Mathlib's {name}`AddMonoid.nat_smulCommClass` and
{name}`AddGroup.int_smulCommClass`, and they supply the linearity hypothesis of a $`G`-module with
{forward_lean}`ZMod n` coefficients.

## Main results

* {forward}`TauCeti.ZMod.smulCommClass`, {forward}`TauCeti.ZMod.smulCommClass'`: a distributive
  action on a {forward_lean}`ZMod n`-module commutes with the {forward_lean}`ZMod n`-scalars.
-/

public section

namespace TauCeti.ZMod

variable {n : ℕ} {M A : Type*} [AddCommMonoid A] [Module (ZMod n) A] [DistribSMul M A]

/-- A distributive action on a {lean}`ZMod n`-module commutes with the {lean}`ZMod n`-scalars, each
operator being additive and hence {lean}`ZMod n`-linear. -/
instance smulCommClass : SMulCommClass (ZMod n) M A where
  smul_comm c x y := by
    -- a `ZMod n`-module is an additive group, which `ZMod.map_smul` needs
    let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup (ZMod n)
    exact (ZMod.map_smul (DistribSMul.toAddMonoidHom A x) c y).symm

-- `SMulCommClass.symm` is not registered as an instance, as it would cause a loop
/-- A distributive action on a {lean}`ZMod n`-module commutes with the {lean}`ZMod n`-scalars. -/
instance smulCommClass' : SMulCommClass M (ZMod n) A :=
  .symm _ _ _

end TauCeti.ZMod
