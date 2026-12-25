/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.KernelDivisibility
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SubspaceOrbit
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel of the reduction of a matrix over a local ring

For a square matrix $`A` over a local ring $`R` with residue field $`k`,
{forward}`Matrix.residueKer` of $`A` is the kernel of its reduction $`\bar{A} : k^n \to k^n`. This
file studies it over a discrete valuation ring with uniformizer $`\varpi`, for the matrices $`A`
such that $`\varpi A^{-1}` is again integral, that is $`A \cdot B = \varpi \cdot 1` for some
integral $`B`. Such a matrix is determined up to left multiplication by $`\operatorname{GL}_n(R)` by
the kernel of its reduction, and the dimension of that kernel is the valuation of its determinant:

* {forward}`Matrix.associated_det_pow_finrank_residueKer`: if $`A \cdot B = \varpi \cdot 1`, then
  $`\det A` is associated to $`\varpi^{\dim \ker \bar{A}}`;
* {forward}`Matrix.exists_eq_mul_iff_residueKer_eq`: if $`A \cdot B = \varpi \cdot 1` and
  $`A' \cdot B' = \varpi \cdot 1`, then $`A' = U A` for some $`U \in \operatorname{GL}_n(R)` exactly
  when $`\ker \bar{A} = \ker \bar{A}'`;
* {forward}`Matrix.exists_residueKer_mul_eq`: right multiplication by $`\operatorname{GL}_n(R)`
  moves the kernel of the reduction of any square matrix over a local ring to every subspace of the
  same dimension.
* {forward}`Matrix.residueKer_eq_bot_iff_isUnit_det`: over a local ring, {forward_lean}`Ā` is
  injective exactly when $`\det A` is a unit.

In lattice terms, $`A \cdot B = \varpi \cdot 1` says $`\varpi R^n \subseteq A R^n \subseteq R^n`,
the lattice $`A^{-1} R^n` lies between $`R^n` and $`\varpi^{-1} R^n`, and $`\ker \bar{A}` is its
image in $`\varpi^{-1} R^n / R^n \cong k^n`. These are the facts behind the decomposition of the
double coset
$`\operatorname{GL}_n(R) \operatorname{diag}(\varpi, \ldots, \varpi, 1, \ldots, 1) \operatorname{GL}_n(R)`
into single cosets indexed by the subspaces of $`k^n`, which is the basis of the spherical Hecke
operators of $`\operatorname{GL}_n` over a local field.

## Main definitions

* {forward}`Matrix.residueKer` $`A`: the kernel of the reduction of $`A` modulo the maximal ideal.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), §3.2.
* I. G. Macdonald, _Symmetric functions and Hall polynomials_, 2nd ed., Oxford (1995),
  Chapter V, §2.

The classification of the cosets by the kernel of the reduction is adapted from grh-lean
({url}`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026 Anthropic PBC), the file
Lib/Weil/Unramified/HeckeGL.lean, declarations New.residueKer (the source's kernel of the
reduction), the source's lemma characterizing membership of $`A' A^{-1}` in the local integral
$`\operatorname{GL}_n` and the source's lemma on the dimension of the kernel of the reduction.
-/

public section

noncomputable section

open Module IsLocalRing
open scoped Pointwise

namespace Matrix

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

section LocalRing

variable [IsLocalRing R]

/-- The kernel of the reduction $`\bar{A} : k^n \to k^n` of a square matrix {lean}`A` over a local
ring {lean}`R` modulo its maximal ideal, $`k` the residue field. -/
def residueKer (A : Matrix ι ι R) : Submodule (ResidueField R) (ι → ResidueField R) :=
  LinearMap.ker (A.map (residue R)).mulVecLin

/-- The defining equation of {name}`residueKer`, for modules that import it: the definition is not
exposed. -/
theorem residueKer_def (A : Matrix ι ι R) :
    A.residueKer = LinearMap.ker (A.map (residue R)).mulVecLin :=
  (rfl)

/-- A vector lies in the kernel of the reduction of {lean}`A` when {forward_lean}`Ā` sends it to
$`0`. -/
@[simp]
theorem mem_residueKer {A : Matrix ι ι R} {v : ι → ResidueField R} :
    v ∈ A.residueKer ↔ A.map (residue R) *ᵥ v = 0 := by
  rw [residueKer_def, LinearMap.mem_ker, mulVecLin_apply]

/-- The reduction of the zero matrix kills every vector. -/
@[simp]
theorem residueKer_zero : (0 : Matrix ι ι R).residueKer = ⊤ := by
  ext v
  simp

variable [DecidableEq ι]

/-- The reduction of the identity matrix is injective. -/
@[simp]
theorem residueKer_one : (1 : Matrix ι ι R).residueKer = ⊥ := by
  ext v
  simp [Submodule.mem_bot]

/-- The reduction {forward_lean}`Ā` is injective exactly when {lean}`det A` is a unit, that is when
{lean}`A` is invertible over {lean}`R`. -/
theorem residueKer_eq_bot_iff_isUnit_det {A : Matrix ι ι R} :
    A.residueKer = ⊥ ↔ IsUnit A.det := by
  rw [residueKer_def, LinearMap.ker_eq_bot, coe_mulVecLin, mulVec_injective_iff_isUnit,
    isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, _root_.isUnit_map_iff]

/-- Left multiplication by $`\operatorname{GL}_n(R)` does not change the kernel of the reduction. -/
@[simp]
theorem residueKer_units_mul (U : GL ι R) (A : Matrix ι ι R) :
    ((U : Matrix ι ι R) * A).residueKer = A.residueKer := by
  ext v
  simp only [mem_residueKer, Matrix.map_mul, ← mulVec_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, mulVec_zero]⟩
  -- the reduction of `U⁻¹` undoes the reduction of `U`
  have hU : ((U⁻¹ : GL ι R) : Matrix ι ι R).map (residue R) *
      (U : Matrix ι ι R).map (residue R) = 1 := by
    simp [← Matrix.map_mul]
  rw [← one_mulVec (A.map (residue R) *ᵥ v), ← hU, ← mulVec_mulVec, h, mulVec_zero]

/-- Right multiplication by $`U \in \operatorname{GL}_n(R)` moves the kernel of the reduction by the
reduction of $`U^{-1}`. -/
theorem residueKer_mul_units (A : Matrix ι ι R) (U : GL ι R) :
    (A * (U : Matrix ι ι R)).residueKer =
      (GeneralLinearGroup.map (residue R) U)⁻¹ • A.residueKer := by
  set Ū := GeneralLinearGroup.map (residue R) U
  -- the matrix of `Ū` is the entrywise reduction of `U`
  have hŪ (v : ι → ResidueField R) :
      (U : Matrix ι ι R).map (residue R) *ᵥ v = Ū • v := by
    rw [GeneralLinearGroup.smul_eq_mulVec, GeneralLinearGroup.val_map_apply]
  ext v
  refine ⟨fun h ↦ (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨Ū • v, mem_residueKer.mpr ?_, inv_smul_smul Ū v⟩, fun h ↦ ?_⟩
  · rw [← hŪ, mulVec_mulVec, ← Matrix.map_mul]
    exact mem_residueKer.mp h
  · obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
    rw [mem_residueKer, Matrix.map_mul, ← mulVec_mulVec, hŪ, smul_inv_smul]
    exact mem_residueKer.mp hw

/-- *Moving the kernel of the reduction.* Right multiplication by $`\operatorname{GL}_n(R)` carries
the kernel of the reduction of a square matrix over a local ring to any subspace of the same
dimension. -/
theorem exists_residueKer_mul_eq (A : Matrix ι ι R)
    {W : Submodule (ResidueField R) (ι → ResidueField R)}
    (hW : finrank (ResidueField R) W = finrank (ResidueField R) A.residueKer) :
    ∃ U : GL ι R, (A * (U : Matrix ι ι R)).residueKer = W := by
  obtain ⟨P, hP⟩ := GeneralLinearGroup.exists_smul_eq_of_finrank_eq hW.symm
  obtain ⟨U, hU⟩ := GeneralLinearGroup.map_surjective (n := ι) (residue R) residue_surjective P⁻¹
  exact ⟨U, by rw [residueKer_mul_units, hU, inv_inv, hP]⟩

/-- If {lean}`ϖ` generates the maximal ideal, then $`\varpi^{\dim \ker \bar{A}}` divides
{lean}`det A`. -/
theorem pow_finrank_residueKer_dvd_det {ϖ : R} (hϖ : maximalIdeal R = Ideal.span {ϖ})
    (A : Matrix ι ι R) : ϖ ^ finrank (ResidueField R) A.residueKer ∣ A.det := by
  rw [residueKer_def]
  exact pow_finrank_ker_map_dvd_det (IsLocalRing.ker_residue.trans hϖ).le residue_surjective A

end LocalRing

section DiscreteValuationRing

variable [IsDomain R] [IsDiscreteValuationRing R] {ϖ : R}

variable [DecidableEq ι]

omit [Fintype ι] in
/-- The reduction of $`\varpi \cdot 1` vanishes. -/
private theorem map_residue_smul_one (hϖ : Irreducible ϖ) :
    (ϖ • (1 : Matrix ι ι R)).map (residue R) = 0 := by
  have : residue R ϖ = 0 := (residue_eq_zero_iff ϖ).mpr hϖ.not_isUnit
  ext i j
  simp [this]

/-- If $`A \cdot B = \varpi \cdot 1`, the image of the reduction of {lean}`B` lies in the kernel of
{forward_lean}`Ā`. -/
private theorem mulVec_mem_residueKer (hϖ : Irreducible ϖ) {A B : Matrix ι ι R}
    (h : A * B = ϖ • 1) (v : ι → ResidueField R) : B.map (residue R) *ᵥ v ∈ A.residueKer := by
  rw [mem_residueKer, mulVec_mulVec, ← Matrix.map_mul, h, map_residue_smul_one hϖ, zero_mulVec]

/-- *The determinant and the kernel of the reduction.* If {lean}`ϖ` is a uniformizer and
$`A \cdot B = \varpi \cdot 1`, so that $`\varpi A^{-1}` is integral, then {lean}`det A` is
associated to $`\varpi^{\dim \ker \bar{A}}`. -/
theorem associated_det_pow_finrank_residueKer (hϖ : Irreducible ϖ) {A B : Matrix ι ι R}
    (h : A * B = ϖ • 1) :
    Associated A.det (ϖ ^ finrank (ResidueField R) A.residueKer) := by
  have hmax := hϖ.maximalIdeal_eq
  obtain ⟨a, ha⟩ := pow_finrank_residueKer_dvd_det hmax A
  obtain ⟨b, hb⟩ := pow_finrank_residueKer_dvd_det hmax B
  -- the reduction of `B` kills the image of `Ā`, as `B * A = ϖ • 1`; so
  -- `n = dim im Ā + dim ker Ā ≤ dim ker Ā + dim B.residueKer`
  have hBA := (mul_eq_smul_one_comm (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)).mp h
  have hle : Fintype.card ι ≤ finrank (ResidueField R) A.residueKer +
      finrank (ResidueField R) B.residueKer := by
    have hrange : LinearMap.range (A.map (residue R)).mulVecLin ≤ B.residueKer := by
      rintro _ ⟨v, rfl⟩
      exact mulVec_mem_residueKer hϖ hBA v
    have := (A.map (residue R)).mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card, ← residueKer_def] at this
    have := Submodule.finrank_mono hrange
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
  -- `ϖ ^ k * a * (ϖ ^ m * b) = det A * det B = ϖ ^ n` and `ϖ ^ k * ϖ ^ m = ϖ ^ n * ϖ ^ t`, so
  -- `ϖ ^ n * (ϖ ^ t * a * b) = ϖ ^ n`, and cancelling `ϖ ^ n` shows that `a` is a unit
  have hpow : ϖ ^ finrank (ResidueField R) A.residueKer *
      ϖ ^ finrank (ResidueField R) B.residueKer = ϖ ^ Fintype.card ι * ϖ ^ t := by
    rw [← pow_add, ← pow_add, ht]
  have hprod : ϖ ^ Fintype.card ι * (ϖ ^ t * a * b) = ϖ ^ Fintype.card ι * 1 := by
    have hdet := congrArg det h
    simp only [det_mul, det_smul, det_one, mul_one, ha, hb] at hdet
    linear_combination hdet - a * b * hpow
  have hunit : IsUnit a := IsUnit.of_mul_eq_one (ϖ ^ t * b) <| by
    linear_combination mul_left_cancel₀ (pow_ne_zero _ hϖ.ne_zero) hprod
  rw [ha]
  exact (associated_mul_unit_right _ _ hunit).symm

/-- If $`A \cdot B = \varpi \cdot 1` and {lean}`det A` is associated to $`\varpi^j`, the kernel of
the reduction of {lean}`A` has dimension {lean}`j`. -/
theorem finrank_residueKer_eq_of_associated_det (hϖ : Irreducible ϖ) {A B : Matrix ι ι R}
    (h : A * B = ϖ • 1) {j : ℕ} (hj : Associated A.det (ϖ ^ j)) :
    finrank (ResidueField R) A.residueKer = j := by
  have h' := (associated_det_pow_finrank_residueKer hϖ h).symm.trans hj
  exact le_antisymm ((pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp h'.dvd)
    ((pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).mp h'.symm.dvd)

/-- If $`A \cdot B = \varpi \cdot 1`, the valuation of {lean}`det A` is at most the size of the
matrix. -/
theorem le_card_of_associated_det (hϖ : Irreducible ϖ) {A B : Matrix ι ι R} (h : A * B = ϖ • 1)
    {j : ℕ} (hj : Associated A.det (ϖ ^ j)) : j ≤ Fintype.card ι := by
  rw [← finrank_residueKer_eq_of_associated_det hϖ h hj]
  simpa using Submodule.finrank_le A.residueKer

/-- If $`A \cdot B = \varpi \cdot 1` and the kernel of {forward_lean}`Ā` lies in that of
{forward_lean}`Ā'`, then $`A' \cdot B` reduces to $`0`, so it is divisible by {lean}`ϖ`. -/
private theorem exists_mul_eq_smul (hϖ : Irreducible ϖ) {A B A' : Matrix ι ι R}
    (h : A * B = ϖ • 1) (hker : A.residueKer ≤ A'.residueKer) :
    ∃ C : Matrix ι ι R, A' * B = ϖ • C := by
  refine (map_eq_zero_iff_exists_eq_smul (f := residue R)
    (ker_residue.trans hϖ.maximalIdeal_eq)).mp
    (ext fun i j ↦ ?_)
  have h0 := mem_residueKer.mp (hker (mulVec_mem_residueKer hϖ h (Pi.single j 1)))
  rw [mulVec_mulVec, ← Matrix.map_mul] at h0
  simpa [-Matrix.map_mul] using congrFun h0 i

/-- *The cosets $`\operatorname{GL}_n(R) A` and the kernel of the reduction.* Let
$`A \cdot B = \varpi \cdot 1` and $`A' \cdot B' = \varpi \cdot 1` for a uniformizer {lean}`ϖ`. Then
$`A' = U A` for some $`U \in \operatorname{GL}_n(R)` exactly when the reductions of {lean}`A` and
{lean}`A'` have the same kernel. -/
theorem exists_eq_mul_iff_residueKer_eq (hϖ : Irreducible ϖ) {A B A' B' : Matrix ι ι R}
    (h : A * B = ϖ • 1) (h' : A' * B' = ϖ • 1) :
    (∃ U : GL ι R, A' = (U : Matrix ι ι R) * A) ↔ A.residueKer = A'.residueKer := by
  refine ⟨?_, fun hker ↦ ?_⟩
  · rintro ⟨U, rfl⟩
    exact (residueKer_units_mul U A).symm
  obtain ⟨C, hC⟩ := exists_mul_eq_smul hϖ h hker.le
  obtain ⟨C', hC'⟩ := exists_mul_eq_smul hϖ h' hker.ge
  have hϖ0 := hϖ.ne_zero
  have hBA := (mul_eq_smul_one_comm (mem_nonZeroDivisors_of_ne_zero hϖ0)).mp h
  -- `ϖ (C A) = A' B A = ϖ A'`
  have hCA : C * A = A' := (smul_right_inj hϖ0).mp <| by
    rw [← smul_mul, ← hC]
    simp [Matrix.mul_assoc, hBA]
  -- `ϖ (C C') = C A B' = A' B' = ϖ 1`
  have hCC' : C * C' = 1 := (smul_right_inj hϖ0).mp <| by
    rw [← Matrix.mul_smul, ← hC']
    simpa only [← Matrix.mul_assoc, hCA] using h'
  exact ⟨⟨C, C', hCC', mul_eq_one_comm.mp hCC'⟩, hCA.symm⟩

end DiscreteValuationRing

end Matrix
