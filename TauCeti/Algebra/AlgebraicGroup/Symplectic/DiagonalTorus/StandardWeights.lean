/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.DiagonalTorus.RootDatum
public import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The weights of the standard representations of $`\operatorname{Sp}_{2n}` and
$`\operatorname{SO}_{2n+1}`

The root data of $`\operatorname{Sp}_{2n}` ({name}`TauCeti.Symplectic.diagonalRootDatum`) and of
$`\operatorname{SO}_{2n+1}` ({name}`TauCeti.soOddRootDatum`) are dual to each other, on the lattices
$`X` = {forward_lean}`ULift (Fin n) →₀ ℤ` and $`X^\vee` = {forward_lean}`ULift (Fin n) → ℤ`. This
file records the weights of the standard representation of each group, as a finite set of characters
of its diagonal torus:

* the standard representation of $`\operatorname{Sp}_{2n}`, on the $`2n`-dimensional symplectic
  space, has the weights $`\pm\varepsilon_i` ({forward}`TauCeti.Symplectic.standardWeights`);
* the standard representation of $`\operatorname{SO}_{2n+1}`, on the $`(2n + 1)`-dimensional
  quadratic space, has the weights $`\pm\varepsilon_i` and $`0`
  ({forward}`TauCeti.soOddStandardWeights`).

Each weight occurs once. Through the duality, the second is the standard representation of the
Langlands dual group of $`\operatorname{Sp}_{2n}`, whose weights are cocharacters of the diagonal
torus of $`\operatorname{Sp}_{2n}`; the first is that of the dual group of
$`\operatorname{SO}_{2n+1}`. They number $`2n` and $`2n + 1`, and they sum to zero, so both standard
representations have trivial determinant on the torus.

The reflections and coreflections of $`\operatorname{Sp}_{2n}` are signed permutations of the
coordinates ({name}`TauCeti.Symplectic.diagonalRootDatum_reflection_positiveLong_apply` and its
companions), so they preserve the standard dot product; the two sets of weights are the vectors of
norm one, together with $`0` for $`\operatorname{SO}_{2n+1}`, so the Weyl group permutes them.

## Main definitions

* {forward}`TauCeti.Symplectic.standardWeights`: the weights $`\pm\varepsilon_i` of the standard
  representation of $`\operatorname{Sp}_{2n}`.
* {forward}`TauCeti.soOddStandardWeights`: the weights $`\pm\varepsilon_i`, $`0` of the standard
  representation of $`\operatorname{SO}_{2n+1}`.

## Main results

* {forward}`TauCeti.Symplectic.mem_standardWeights` and {forward}`TauCeti.mem_soOddStandardWeights`:
  the weights are $`\pm\varepsilon_a`, with $`0` added for $`\operatorname{SO}_{2n+1}`; with
  {forward}`TauCeti.Symplectic.mem_standardWeights_iff_dotProduct_self_eq_one` and
  {forward}`TauCeti.mem_soOddStandardWeights_iff_dotProduct_self_le_one`, they are the vectors of
  norm one, together with $`0` for $`\operatorname{SO}_{2n+1}`.
* {forward}`TauCeti.Symplectic.weylGroup_smul_mem_standardWeights_iff` and
  {forward}`TauCeti.weylGroup_smul_mem_soOddStandardWeights_iff`: the Weyl groups permute the
  weights.
* {forward}`TauCeti.Symplectic.card_standardWeights` and
  {forward}`TauCeti.card_soOddStandardWeights`: the degrees are $`2n` and $`2n + 1`.
* {forward}`TauCeti.Symplectic.sum_standardWeights` and {forward}`TauCeti.sum_soOddStandardWeights`:
  the weights sum to zero.

## References

* A. Borel, _Automorphic L-functions_, Proc. Sympos. Pure Math. 33, part 2 (1979), §2 and §I.2.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 7–9_, Ch. VIII, §13.2 and §13.3.
-/

public section

open Finset Matrix

namespace TauCeti

universe u

variable {n : ℕ}

namespace Symplectic

/-! ### The standard representation of $`\operatorname{Sp}_{2n}` -/

variable (n) in
/-- The weights $`\pm\varepsilon_i` of the standard representation of $`\operatorname{Sp}_{2n}`, in
the character lattice of its diagonal torus: the signed coordinate vectors. -/
noncomputable def standardWeights : Finset (ULift.{u} (Fin n) →₀ ℤ) :=
  (signedCoordinateVectors (ULift.{u} (Fin n))).map
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift.{u} (Fin n))).symm.toEquiv.toEmbedding

/-- The standard weights of $`\operatorname{Sp}_{2n}` are the characters $`\varepsilon_a` and
$`-\varepsilon_a`. -/
theorem mem_standardWeights {y : ULift.{u} (Fin n) →₀ ℤ} :
    y ∈ standardWeights.{u} n ↔ ∃ a, y = Finsupp.single a 1 ∨ y = -Finsupp.single a 1 := by
  simp only [standardWeights, mem_map_equiv, ← DFunLike.coe_fn_eq, FunLike.coe_neg,
    Finsupp.coe_single]
  exact mem_signedCoordinateVectors

/-- The standard weights of $`\operatorname{Sp}_{2n}` are the characters of norm one. -/
theorem mem_standardWeights_iff_dotProduct_self_eq_one {y : ULift.{u} (Fin n) →₀ ℤ} :
    y ∈ standardWeights.{u} n ↔ ⇑y ⬝ᵥ ⇑y = 1 := by
  rw [mem_standardWeights, ← mem_signedCoordinateVectors_iff_dotProduct_self_eq_one,
    mem_signedCoordinateVectors]
  simp only [← DFunLike.coe_fn_eq, FunLike.coe_neg, Finsupp.coe_single]

/-- The character $`\varepsilon_a` is a standard weight of $`\operatorname{Sp}_{2n}`. -/
@[simp]
theorem single_mem_standardWeights (a : ULift.{u} (Fin n)) :
    Finsupp.single a 1 ∈ standardWeights.{u} n :=
  mem_standardWeights.2 ⟨a, .inl rfl⟩

/-- The character $`-\varepsilon_a` is a standard weight of $`\operatorname{Sp}_{2n}`. -/
@[simp]
theorem neg_single_mem_standardWeights (a : ULift.{u} (Fin n)) :
    -Finsupp.single a 1 ∈ standardWeights.{u} n :=
  mem_standardWeights.2 ⟨a, .inr rfl⟩

/-- *The degree of the standard representation of $`\operatorname{Sp}_{2n}` is $`2n`.* -/
@[simp]
theorem card_standardWeights : #(standardWeights.{u} n) = 2 * n := by
  rw [standardWeights, card_map, card_signedCoordinateVectors, Fintype.card_ulift,
    Fintype.card_fin]

/-- *The standard representation of $`\operatorname{Sp}_{2n}` has trivial determinant*: its weights
sum to zero. -/
@[simp]
theorem sum_standardWeights : ∑ y ∈ standardWeights.{u} n, y = 0 := by
  rw [standardWeights, sum_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv, ← map_sum,
    sum_signedCoordinateVectors, map_zero]

/-- *The Weyl group of $`\operatorname{Sp}_{2n}` permutes the weights of its standard
representation.* -/
@[simp]
theorem weylGroup_smul_mem_standardWeights_iff (w : (diagonalRootDatum.{u} n).weylGroup)
    {y : ULift.{u} (Fin n) →₀ ℤ} :
    w • y ∈ standardWeights.{u} n ↔ y ∈ standardWeights.{u} n := by
  refine RootPairing.weylGroup.smul_mem_iff_of_forall_mapsTo
    (S := (standardWeights.{u} n : Set (ULift.{u} (Fin n) →₀ ℤ))) (fun p y hy ↦ ?_) w
  simp only [mem_coe, mem_standardWeights_iff_dotProduct_self_eq_one,
    dotProduct_self_diagonalRootDatum_reflection] at hy ⊢
  exact hy

end Symplectic

/-! ### The standard representation of $`\operatorname{SO}_{2n+1}` -/

variable (n) in
/-- The weights $`\pm\varepsilon_i` and $`0` of the standard representation of
$`\operatorname{SO}_{2n+1}`, in the character lattice of its diagonal torus. This lattice is the
cocharacter lattice of the diagonal torus of $`\operatorname{Sp}_{2n}`, of which
$`\operatorname{SO}_{2n+1}` is the dual group. -/
def soOddStandardWeights : Finset (ULift.{u} (Fin n) → ℤ) :=
  insert 0 (signedCoordinateVectors (ULift.{u} (Fin n)))

variable (n) in
/-- The standard weights of $`\operatorname{SO}_{2n+1}` are $`0` together with the signed coordinate
vectors. -/
theorem soOddStandardWeights_def :
    soOddStandardWeights.{u} n = insert 0 (signedCoordinateVectors (ULift.{u} (Fin n))) :=
  (rfl)

/-- The zero character is a standard weight of $`\operatorname{SO}_{2n+1}`. -/
@[simp]
theorem zero_mem_soOddStandardWeights : (0 : ULift.{u} (Fin n) → ℤ) ∈ soOddStandardWeights.{u} n :=
  mem_insert_self _ _

/-- The standard weights of $`\operatorname{SO}_{2n+1}` are $`0` and the vectors $`\varepsilon_a`
and $`-\varepsilon_a`. -/
theorem mem_soOddStandardWeights {y : ULift.{u} (Fin n) → ℤ} :
    y ∈ soOddStandardWeights.{u} n ↔ y = 0 ∨ ∃ a, y = Pi.single a 1 ∨ y = -Pi.single a 1 := by
  rw [soOddStandardWeights, mem_insert, mem_signedCoordinateVectors]

/-- The vector $`\varepsilon_a` is a standard weight of $`\operatorname{SO}_{2n+1}`. -/
@[simp]
theorem single_mem_soOddStandardWeights (a : ULift.{u} (Fin n)) :
    Pi.single a 1 ∈ soOddStandardWeights.{u} n :=
  mem_soOddStandardWeights.2 (.inr ⟨a, .inl rfl⟩)

/-- The vector $`-\varepsilon_a` is a standard weight of $`\operatorname{SO}_{2n+1}`. -/
@[simp]
theorem neg_single_mem_soOddStandardWeights (a : ULift.{u} (Fin n)) :
    -Pi.single a 1 ∈ soOddStandardWeights.{u} n :=
  mem_soOddStandardWeights.2 (.inr ⟨a, .inr rfl⟩)

/-- The standard weights of $`\operatorname{SO}_{2n+1}` are the vectors of norm at most one. -/
theorem mem_soOddStandardWeights_iff_dotProduct_self_le_one {y : ULift.{u} (Fin n) → ℤ} :
    y ∈ soOddStandardWeights.{u} n ↔ y ⬝ᵥ y ≤ 1 := by
  rw [soOddStandardWeights, mem_insert, mem_signedCoordinateVectors_iff_dotProduct_self_eq_one,
    ← dotProduct_self_eq_zero]
  have := dotProduct_self_nonneg y
  omega

/-- *The degree of the standard representation of $`\operatorname{SO}_{2n+1}` is $`2n + 1`.* -/
@[simp]
theorem card_soOddStandardWeights : #(soOddStandardWeights.{u} n) = 2 * n + 1 := by
  rw [soOddStandardWeights, card_insert_of_notMem zero_notMem_signedCoordinateVectors,
    card_signedCoordinateVectors, Fintype.card_ulift, Fintype.card_fin]

/-- *The standard representation of $`\operatorname{SO}_{2n+1}` has trivial determinant*: its
weights sum to zero. -/
@[simp]
theorem sum_soOddStandardWeights : ∑ y ∈ soOddStandardWeights.{u} n, y = 0 := by
  rw [soOddStandardWeights, sum_insert zero_notMem_signedCoordinateVectors, zero_add,
    sum_signedCoordinateVectors]

/-- *The Weyl group of $`\operatorname{SO}_{2n+1}` permutes the weights of its standard
representation.* Its reflections are the coreflections of $`\operatorname{Sp}_{2n}`. -/
@[simp]
theorem weylGroup_smul_mem_soOddStandardWeights_iff (w : (soOddRootDatum.{u} n).weylGroup)
    {y : ULift.{u} (Fin n) → ℤ} :
    w • y ∈ soOddStandardWeights.{u} n ↔ y ∈ soOddStandardWeights.{u} n := by
  refine RootPairing.weylGroup.smul_mem_iff_of_forall_mapsTo
    (S := (soOddStandardWeights.{u} n : Set (ULift.{u} (Fin n) → ℤ))) (fun p y hy ↦ ?_) w
  rw [← Symplectic.flip_diagonalRootDatum, ← RootPairing.coreflection_eq_flip_reflection]
  simp only [mem_coe, mem_soOddStandardWeights_iff_dotProduct_self_le_one,
    Symplectic.dotProduct_self_diagonalRootDatum_coreflection] at hy ⊢
  exact hy

/-! ### Checks -/

/-- The standard representation of the dual group `SO₃` of `Sp₂ = SL₂` has degree `3`, not `2`. -/
example : #(soOddStandardWeights.{0} 1) = 3 := by simp

/-- The standard representation of the dual group `Sp₂` of `SO₃` has degree `2`, not `3`. -/
example : #(Symplectic.standardWeights.{0} 1) = 2 := by simp

end TauCeti
