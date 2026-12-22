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
# Linear maps between $`\mathbb{Z}/n\mathbb{Z}`-modules commute with the
$`\mathbb{Z}/n\mathbb{Z}`-scalars

Every additive map between {forward_lean}`ZMod n`-modules is {forward_lean}`ZMod n`-linear
({name}`ZMod.map_smul`). So a map between {forward_lean}`ZMod n`-modules that is linear over any
semiring $`S` commutes with the {forward_lean}`ZMod n`-scalars, which is Mathlib's
{name}`LinearMap.CompatibleSMul` applied to $`M`, $`M₂`, {forward_lean}`ZMod n` and $`S`. This is
the {forward_lean}`ZMod n` counterpart of Mathlib's {name}`LinearMap.CompatibleSMul.intModule`, and
it lets {name}`LinearMap.restrictScalars` and
{name (scope := "Mathlib.Algebra.Module.Equiv.Basic")}`LinearEquiv.restrictScalars` turn a
$`\mathbb{Z}`-linear map between {forward_lean}`ZMod n`-modules into a {forward_lean}`ZMod n`-linear
one.

## Main results

* {forward}`LinearMap.CompatibleSMul.zmodModule`: the instance
  {name}`LinearMap.CompatibleSMul` applied to $`M`, $`M₂`, {forward_lean}`ZMod n` and $`S`.
-/

public section

/-- A map between {lean}`ZMod n`-modules that is linear over a semiring {lean}`S` commutes with the
{lean}`ZMod n`-scalars, since it is additive. -/
instance LinearMap.CompatibleSMul.zmodModule {n : ℕ} {M M₂ S : Type*} [AddCommMonoid M]
    [AddCommMonoid M₂] [Module (ZMod n) M] [Module (ZMod n) M₂] [Semiring S] [Module S M]
    [Module S M₂] : LinearMap.CompatibleSMul M M₂ (ZMod n) S :=
  ⟨fun f c x ↦ by
    -- a `ZMod n`-module is an additive group, which `ZMod.map_smul` needs
    let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup (ZMod n)
    let _ : AddCommGroup M₂ := Module.addCommMonoidToAddCommGroup (ZMod n)
    exact ZMod.map_smul f c x⟩
