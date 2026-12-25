/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.IntegralDomain
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import scripts.DocRoles

set_option doc.verso true

/-!
# The hyperplane-fixing subgroup of $`\operatorname{GL}(r, R)`

For a row vector $`l : r \to R` over a ring $`R`, the invertible matrices of the form
$`1 + \operatorname{vecMulVec}(v, l)` (which fix the hyperplane $`\{x \mid l \cdot x = 0\}`
pointwise) form a subgroup {forward}`TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup`
$`l` of $`\operatorname{GL}(r, R)`.

When $`R` is commutative and $`l` is unimodular ($`\exists w, l \cdot w = 1`), the determinant
restricts to a surjective homomorphism from
{forward}`TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup` $`l` to $`R^\times`
({forward}`TauCeti.Matrix.GeneralLinearGroup.det_comp_subtype_hyperplaneFixingSubgroup_surjective`).
Consequently, whenever {forward}`TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup` $`l` is
finite and $`\psi : R^\times \to A` is a nontrivial homomorphism into an integral domain $`A`, the
sum $`\sum_{s \in \operatorname{hyperplaneFixingSubgroup}(l)} \psi(\det s)` vanishes
({forward}`TauCeti.Matrix.GeneralLinearGroup.sum_hom_det_hyperplaneFixingSubgroup_eq_zero`).

## Main definitions

* {forward}`TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup`: the subgroup of
  $`\operatorname{GL}(r, R)` consisting of matrices of the form
  $`1 + \operatorname{vecMulVec}(v, l)`.

## Main results

* {forward}`TauCeti.Matrix.GeneralLinearGroup.mem_hyperplaneFixingSubgroup_iff`: membership
  characterization.
* {forward}`TauCeti.Matrix.GeneralLinearGroup.mulVec_eq_self_of_mem_hyperplaneFixingSubgroup`:
  elements of {forward}`TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup` $`l` fix
  $`\{x \mid l \cdot x = 0\}` pointwise.
* {forward}`TauCeti.Matrix.GeneralLinearGroup.mem_hyperplaneFixingSubgroup_iff_forall_mulVec_eq_self`:
  for unimodular $`l`, these are all the invertible matrices that do so.
* {forward}`TauCeti.Matrix.GeneralLinearGroup.toLin_mem_fixingSubgroup_ker_iff`: the same, read as
  the pointwise fixer of $`\ker(l \cdot -)` among the automorphisms of $`r \to R`.
* {forward}`TauCeti.Matrix.GeneralLinearGroup.det_comp_subtype_hyperplaneFixingSubgroup_surjective`:
  surjectivity of $`\det` on {forward}`TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup`
  $`l` whenever $`\exists w, l \cdot w = 1`.
* {forward}`TauCeti.Matrix.GeneralLinearGroup.sum_hom_det_hyperplaneFixingSubgroup_eq_zero`:
  vanishing of the sum of $`\psi(\det s)` over a finite
  {forward}`TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup` $`l` for any nontrivial
  $`\psi : R^\times \to A` into an integral domain.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[grh/src/New/OneLift/FalseLifts/BottomOfTower.lean][BottomOfTower] ({lit}`section Hyperplane`: the
source's subgroup definition, the source's membership lemma, the source's vanishing lemma for the
sum over inverse determinants), generalized from {forward_lean}`[Field k]` and multiplicative
characters $`\chi : k \to \mathbb{C}` to {forward_lean}`[Ring R]` for the subgroup
definition, {forward_lean}`[CommRing R]` with unimodular $`\exists w, l \cdot w = 1` for
determinant surjectivity, and arbitrary nontrivial
$`\psi : R^\times \to A` into an integral domain $`A` for the character sum.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[BottomOfTower]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/FalseLifts/BottomOfTower.lean
-/

public section

open _root_.Matrix

namespace TauCeti.Matrix.GeneralLinearGroup

/-- The subgroup of {lean}`GL r R` consisting of invertible matrices of the form
$`1 + \operatorname{vecMulVec}(v, l)` for a fixed row $`l : r \to R` (each fixing $`\ker l`
pointwise). -/
def hyperplaneFixingSubgroup {R r : Type*} [Ring R] [Fintype r] [DecidableEq r] (l : r → R) :
    Subgroup (GL r R) where
  carrier := {s : GL r R | ∃ v : r → R, (s : Matrix r r R) = 1 + vecMulVec v l}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro s t ⟨v, hv⟩ ⟨v', hv'⟩
    refine ⟨v + (s : Matrix r r R) *ᵥ v', ?_⟩
    rw [Units.val_mul, hv']
    simp [mul_add, mul_vecMulVec, add_vecMulVec, ← add_assoc, ← hv]
  inv_mem' := by
    rintro s ⟨v, hv⟩
    refine ⟨-(((s⁻¹ : GL r R) : Matrix r r R) *ᵥ v), ?_⟩
    have hmul : (1 : Matrix r r R) =
        (s⁻¹ : GL r R) + vecMulVec (((s⁻¹ : GL r R) : Matrix r r R) *ᵥ v) l := by
      simpa [mul_add, mul_vecMulVec] using congrArg (((s⁻¹ : GL r R) : Matrix r r R) * ·) hv
    simp [neg_vecMulVec, hmul]

/-- An element {lean}`s : GL r R` belongs to {lean}`hyperplaneFixingSubgroup l` iff its underlying
matrix has the form $`1 + \operatorname{vecMulVec}(v, l)`. -/
@[simp]
theorem mem_hyperplaneFixingSubgroup_iff {R r : Type*} [Ring R] [Fintype r] [DecidableEq r]
    {l : r → R} {s : GL r R} :
    s ∈ hyperplaneFixingSubgroup l ↔ ∃ v : r → R, (s : Matrix r r R) = 1 + vecMulVec v l :=
  Iff.rfl

/-- Membership in {lean}`hyperplaneFixingSubgroup l` is decidable over a finite ring with decidable
equality. -/
instance instDecidablePredMemHyperplaneFixingSubgroup {R r : Type*} [Ring R] [Fintype R]
    [DecidableEq R] [Fintype r] [DecidableEq r] (l : r → R) :
    DecidablePred (· ∈ hyperplaneFixingSubgroup l) := fun _ ↦
  decidable_of_iff' _ mem_hyperplaneFixingSubgroup_iff

/-- Every element of {lean}`hyperplaneFixingSubgroup l` fixes the hyperplane
{lean}`{x | l ⬝ᵥ x = 0}` pointwise. -/
theorem mulVec_eq_self_of_mem_hyperplaneFixingSubgroup {R r : Type*} [Ring R] [Fintype r]
    [DecidableEq r] {l : r → R} {s : GL r R} (hs : s ∈ hyperplaneFixingSubgroup l) {x : r → R}
    (hx : l ⬝ᵥ x = 0) : (s : Matrix r r R) *ᵥ x = x := by
  obtain ⟨v, hv⟩ := hs
  simp [hv, add_mulVec, vecMulVec_mulVec, hx]

/-- If $`l : r \to R` is unimodular ({lean}`∃ w, l ⬝ᵥ w = 1`), an invertible matrix lies in
{lean}`hyperplaneFixingSubgroup l` exactly when it fixes {lean}`{x | l ⬝ᵥ x = 0}` pointwise. -/
theorem mem_hyperplaneFixingSubgroup_iff_forall_mulVec_eq_self {R r : Type*} [Ring R]
    [Fintype r] [DecidableEq r] {l : r → R} (hl : ∃ w : r → R, l ⬝ᵥ w = 1) {s : GL r R} :
    s ∈ hyperplaneFixingSubgroup l ↔ ∀ x : r → R, l ⬝ᵥ x = 0 → (s : Matrix r r R) *ᵥ x = x := by
  refine ⟨fun hs _ hx ↦ mulVec_eq_self_of_mem_hyperplaneFixingSubgroup hs hx, fun h ↦ ?_⟩
  obtain ⟨w, hw⟩ := hl
  refine mem_hyperplaneFixingSubgroup_iff.mpr
    ⟨(s : Matrix r r R) *ᵥ w - w, mulVec_injective (funext fun x ↦ ?_)⟩
  -- `x - w (l ⬝ᵥ x)` lies on the hyperplane, so `s` fixes it.
  have hx := h (x - MulOpposite.op (l ⬝ᵥ x) • w) (by
    rw [dotProduct_sub, dotProduct_smul, hw, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      one_mul, sub_self])
  rw [mulVec_sub, mulVec_smul, sub_eq_iff_eq_add] at hx
  simp only [add_mulVec, one_mulVec, vecMulVec_mulVec, hx, smul_sub]
  abel

/-- Over a commutative ring {lean}`R`, for unimodular {lean}`l`, the automorphism
$`\operatorname{toLin}(s)` of $`r \to R` fixes the kernel of {lean}`(l ⬝ᵥ ·)` pointwise exactly when
{lean}`s ∈ hyperplaneFixingSubgroup l`. -/
theorem toLin_mem_fixingSubgroup_ker_iff {R r : Type*} [CommRing R] [Fintype r] [DecidableEq r]
    {l : r → R} (hl : ∃ w : r → R, l ⬝ᵥ w = 1) {s : GL r R} :
    GeneralLinearGroup.toLin s ∈ fixingSubgroup (Module.End R (r → R))ˣ
        (LinearMap.ker (dotProductEquiv R r l) : Set (r → R)) ↔
      s ∈ hyperplaneFixingSubgroup l := by
  rw [mem_hyperplaneFixingSubgroup_iff_forall_mulVec_eq_self hl, mem_fixingSubgroup_iff]
  simp [Units.smul_def]

/-- Over a commutative ring {lean}`R`, if $`l : r \to R` is unimodular ({lean}`∃ w, l ⬝ᵥ w = 1`),
then the determinant restricts to a surjective homomorphism
{lean}`hyperplaneFixingSubgroup l →* Rˣ`. -/
theorem det_comp_subtype_hyperplaneFixingSubgroup_surjective {R r : Type*} [CommRing R] [Fintype r]
    [DecidableEq r] {l : r → R} (hl : ∃ w : r → R, l ⬝ᵥ w = 1) :
    Function.Surjective (GeneralLinearGroup.det.comp (hyperplaneFixingSubgroup l).subtype) := by
  obtain ⟨w, hw⟩ := hl
  have hw' : w ⬝ᵥ l = 1 := by rwa [dotProduct_comm]
  intro τ
  let v : r → R := (τ.val - 1) • w
  have hdet : (1 + vecMulVec v l).det = τ.val := by
    simpa [v, smul_dotProduct, hw'] using det_smul_one_add_vecMulVec (1 : R) v l
  refine ⟨⟨GeneralLinearGroup.mk'' (1 + vecMulVec v l) (hdet.symm ▸ τ.isUnit),
    mem_hyperplaneFixingSubgroup_iff.mpr ⟨v, by simp⟩⟩, ?_⟩
  ext
  simp [hdet]

/-- Over a commutative ring {lean}`R`, if $`l : r \to R` is unimodular ({lean}`∃ w, l ⬝ᵥ w = 1`),
{lean}`hyperplaneFixingSubgroup l` is finite, and {lean}`ψ : Rˣ →* A` is a nontrivial homomorphism
into an integral domain {lean}`A`, then the sum of $`\psi(\det s)` over
$`s : \operatorname{hyperplaneFixingSubgroup}(l)` vanishes. -/
theorem sum_hom_det_hyperplaneFixingSubgroup_eq_zero {R r A : Type*} [CommRing R] [Fintype r]
    [DecidableEq r] [CommRing A] [IsDomain A] {l : r → R} [Fintype (hyperplaneFixingSubgroup l)]
    (hl : ∃ w : r → R, l ⬝ᵥ w = 1) {ψ : Rˣ →* A} (hψ : ψ ≠ 1) :
    ∑ s : hyperplaneFixingSubgroup l, ψ (GeneralLinearGroup.det (s : GL r R)) = 0 :=
  sum_hom_units_eq_zero
    (ψ.comp (GeneralLinearGroup.det.comp (hyperplaneFixingSubgroup l).subtype))
    fun h ↦ hψ <| (MonoidHom.cancel_right
      (det_comp_subtype_hyperplaneFixingSubgroup_surjective hl)).1
        (h.trans (MonoidHom.one_comp _).symm)

end TauCeti.Matrix.GeneralLinearGroup
