/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Data.ZMod.Units
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The diamond label of $`\Gamma_0(N)` under reduction of the level

{name}`CongruenceSubgroup.Gamma0Map` reads off the lower-right entry of a matrix of $`\Gamma_0(N)`
in {forward_lean}`ZMod N`, and {forward_lean}`(CongruenceSubgroup.Gamma0Map N).toHomUnits` is its
unit-valued form. This file records the one fact about that label which needs the reduction map
{name}`ZMod.unitsMap`: for $`M \mid N`, reading a matrix of $`\Gamma_0(N)` as a matrix of
$`\Gamma_0(M)` reduces its label along
{forward_lean}`(ZMod N)ˣ → (ZMod M)ˣ`.

It is a separate module from {module}`TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic`
because the statement is the only thing in the congruence-subgroup API that mentions
{name}`ZMod.unitsMap`. Keeping it out of
{module}`TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic` keeps that foundational module
from re-exporting {module}`Mathlib.Data.ZMod.Units` to its whole downstream cone.

## Main results

* {forward}`CongruenceSubgroup.Gamma0Map_toHomUnits_of_dvd`: for $`M \mid N`, the diamond label of a
  $`\Gamma_0(N)` matrix read in $`\Gamma_0(M)` is the reduction of its label at level $`N`.
-/

public section

open Matrix Matrix.SpecialLinearGroup

open scoped MatrixGroups

namespace CongruenceSubgroup

/-- *The diamond label is compatible with reduction.* For $`M \mid N`, a matrix of $`\Gamma_0(N)`
read as a matrix of $`\Gamma_0(M)` has lower-right entry the reduction of its lower-right entry at
level {lean}`N`, so a nebentypus character pulls back along {lean}`(ZMod N)ˣ → (ZMod M)ˣ`.

The membership proof is an explicit argument rather than {lean}`Gamma0_le_Gamma0_of_dvd h γ.2`, so
that the left-hand side mentions {lean}`h` nowhere: both {lean}`M` and {lean}`N` are still fixed by
the left-hand side, which leaves $`M \mid N` as an ordinary side condition simp can discharge from
context. Written the other way the divisibility is reachable only inside a proof term, and the
{attr}`@[simp]` rule is inert. -/
@[simp]
lemma Gamma0Map_toHomUnits_of_dvd {M N : ℕ} (h : M ∣ N) (γ : ↥(Gamma0 N))
    (hγ : (γ : SL(2, ℤ)) ∈ Gamma0 M) :
    (Gamma0Map M).toHomUnits ⟨(γ : SL(2, ℤ)), hγ⟩ =
      ZMod.unitsMap h ((Gamma0Map N).toHomUnits γ) := by
  ext
  simp [Gamma0Map_apply, ZMod.unitsMap_def]

end CongruenceSubgroup
