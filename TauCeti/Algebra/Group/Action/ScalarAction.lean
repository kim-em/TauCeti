/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Module.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# An element acting by a scalar

Let $`z` act on $`M` in the same way as a scalar $`r`, in the sense that $`z \cdot m = r \cdot m`
for every $`m : M`. If the action of $`r` commutes with an action of $`G`, then so does the action
of $`z`; and if $`r` lies in a ring with $`r - 1` a unit, then $`m \mapsto z \cdot m - m` is
bijective. These are the two hypotheses of Sah's lemma
{name (scope := "TauCeti.RepresentationTheory.Homological.GroupCohomology.Sah")}`groupCohomology.IsCocycle₁.isCoboundary₁_of_bijective`
when $`z` acts by a scalar.

## Main results

* {forward}`TauCeti.smul_comm_of_smul_eq`: if $`z` acts by a scalar $`r` commuting with $`G`, then
  $`z \cdot g \cdot m = g \cdot z \cdot m`.
* {forward}`TauCeti.commutatorElement_smul_eq_self`: if the action of $`z` commutes with that of
  $`g` in a group, the commutator $`[g, z]` acts trivially.
* {forward}`TauCeti.forall_smul_sub_eq_smul_iff_of_smul_eq_zero`: if $`s` acts as $`0`, the identity
  $`\gamma - 1 = s (\varphi - 1)` says that $`\gamma` acts trivially.
* {forward}`TauCeti.bijective_smul_sub_of_smul_eq`: if $`z` acts by a scalar $`r` with $`r - 1` a
  unit, then $`m \mapsto z \cdot m - m` is bijective.
-/

public section

namespace TauCeti

open scoped commutatorElement in
/-- If the action of {lean}`z` on {lean}`M` commutes with that of an element {lean}`g` of a group
{lean}`G`, then the commutator {lean}`⁅g, z⁆ = g * z * g⁻¹ * z⁻¹` acts trivially on {lean}`M`. -/
theorem commutatorElement_smul_eq_self {G M : Type*} [Group G] [MulAction G M] {z g : G}
    (hz : ∀ m : M, z • g • m = g • z • m) (m : M) : ⁅g, z⁆ • m = m := by
  simpa [commutatorElement_def, mul_smul] using (hz (g⁻¹ • z⁻¹ • m)).symm

variable {G R M : Type*} [SMul G M]

/-- If {lean}`s` acts as $`0` on {lean}`M`, then
$`\gamma \cdot m - m = s \cdot (\varphi \cdot m - m)` holds for every $`m` exactly when {lean}`γ`
acts trivially on {lean}`M`. -/
theorem forall_smul_sub_eq_smul_iff_of_smul_eq_zero [AddGroup M] [SMul R M] {γ φ : G} {s : R}
    (hs : ∀ m : M, s • m = 0) :
    (∀ m : M, γ • m - m = s • (φ • m - m)) ↔ ∀ m : M, γ • m = m := by
  simp only [hs, sub_eq_zero]

/-- If {lean}`z` acts on {lean}`M` by a scalar {lean}`r` whose action commutes with that of
{lean}`G`, then the action of {lean}`z` commutes with that of {lean}`G`. -/
theorem smul_comm_of_smul_eq [SMul R M] [SMulCommClass G R M] {z : G} {r : R}
    (hzr : ∀ m : M, z • m = r • m) (g : G) (m : M) : z • g • m = g • z • m := by
  rw [hzr, hzr, smul_comm g r m]

/-- If {lean}`z` acts on {lean}`M` by a scalar {lean}`r` of a ring with $`r - 1` a unit, then
$`m \mapsto z \cdot m - m` is bijective. -/
theorem bijective_smul_sub_of_smul_eq [Ring R] [AddCommGroup M] [Module R M] {z : G} {r : R}
    (hzr : ∀ m : M, z • m = r • m) (hr : IsUnit (r - 1)) :
    Function.Bijective fun m : M => z • m - m := by
  simpa only [hzr, sub_smul, one_smul] using hr.smul_bijective (β := M)

end TauCeti
