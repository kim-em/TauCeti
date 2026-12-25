/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Data.Matrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Congruence subgroups of $`\operatorname{GL}_n` attached to a subring and a scalar

Let $`R` be a commutative ring, $`\mathcal{O} \subseteq R` a subring and $`c : R` a scalar. The
invertible matrices $`\gamma \in \operatorname{GL}_n(R)` that are invertible over $`\mathcal{O}`, in
the sense that every entry of $`\gamma` and of $`\gamma^{-1}` lies in $`\mathcal{O}` (so $`\gamma`
lies in the subgroup of units {name}`Submonoid.units` of the submonoid
{name (full := Subsemiring.toSubmonoid)}`toSubmonoid` underlying the matrix subring
{name}`Subring.matrix` of 𝒪),
and such that every entry of $`c \cdot (\gamma - 1)` lies in $`\mathcal{O}`, form a subgroup
{forward}`TauCeti.subringCongruenceSubgroup` applied to n, 𝒪 and c of $`\operatorname{GL}_n(R)`. The
scalar $`c` need not lie in $`\mathcal{O}` or be a unit. For a unit $`g : R^x`, passing
$`c = (g^{-1} : R^x)` gives the matrices congruent to $`1` modulo $`g`; for the finite adeles $`R`
of a number field, the integral finite adeles $`\mathcal{O}` and an integral finite idele $`g`,
these are the principal congruence subgroups of $`\operatorname{GL}_n` of level $`g`, and
intersected with a unitary group they are the principal congruence levels of algebraic modular
forms.

## Main definitions

* {forward}`TauCeti.subringCongruenceSubgroup` applied to n, 𝒪 and c: the subgroup of
  $`\operatorname{GL}_n(R)` described above.

## Main results

* {forward}`TauCeti.mem_subringCongruenceSubgroup`: membership in terms of the matrix subring
  {name}`Subring.matrix` of 𝒪.
-/

public section

open Matrix

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {𝒪 : Subring R}

variable (n 𝒪) in
/-- The *congruence subgroup of $`\operatorname{GL}_n` cut out by a scalar {lean}`c` over a subring
{lean}`𝒪`*: the invertible matrices $`\gamma` such that $`\gamma` and $`\gamma^{-1}` lie in the
matrix subring {name}`Subring.matrix` of 𝒪, and such that $`c \cdot (\gamma - 1)` lies in
{name}`Subring.matrix` of 𝒪. -/
def subringCongruenceSubgroup (c : R) : Subgroup (GL n R) where
  carrier := {γ | γ ∈ (𝒪.matrix (n := n)).toSubmonoid.units ∧
    c • ((γ : Matrix n n R) - 1) ∈ 𝒪.matrix}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' {x y} hx hy := by
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    -- `x y - 1 = (x - 1) y + (y - 1)`.
    have h : (x : Matrix n n R) * y - 1 =
        ((x : Matrix n n R) - 1) * y + ((y : Matrix n n R) - 1) := by
      simp only [sub_mul, Matrix.one_mul]
      abel
    simp only [Units.val_mul, h, smul_add, ← Matrix.smul_mul]
    exact add_mem
      (mul_mem hx.2 (Subring.mem_toSubmonoid.1 ((Submonoid.mem_units_iff _ _).1 hy.1).1)) hy.2
  inv_mem' {x} hx := by
    refine ⟨inv_mem hx.1, ?_⟩
    -- `x⁻¹ - 1 = -x⁻¹ (x - 1)`.
    have h : ((x⁻¹ : GL n R) : Matrix n n R) - 1 =
        -(((x⁻¹ : GL n R) : Matrix n n R) * ((x : Matrix n n R) - 1)) := by
      rw [Matrix.mul_sub, Units.inv_mul, Matrix.mul_one, neg_sub]
    simp only [h, smul_neg, ← Matrix.mul_smul]
    exact neg_mem
      (mul_mem (Subring.mem_toSubmonoid.1 ((Submonoid.mem_units_iff _ _).1 hx.1).2) hx.2)

/-- Membership in the congruence subgroup cut out by {lean}`c` over {lean}`𝒪`, in terms of the
matrix subring {name}`Subring.matrix` of 𝒪. -/
@[simp]
theorem mem_subringCongruenceSubgroup {c : R} {γ : GL n R} :
    γ ∈ subringCongruenceSubgroup n 𝒪 c ↔ (γ : Matrix n n R) ∈ 𝒪.matrix ∧
      ((γ⁻¹ : GL n R) : Matrix n n R) ∈ 𝒪.matrix ∧
      c • ((γ : Matrix n n R) - 1) ∈ 𝒪.matrix :=
  -- Membership in the subgroup is membership in its carrier.
  (and_congr_left' ((Submonoid.mem_units_iff _ _).trans
    (and_congr Subring.mem_toSubmonoid Subring.mem_toSubmonoid))).trans and_assoc

end TauCeti
