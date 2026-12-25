/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalizer of the diagonal torus of the special linear group

Over a commutative ring with cancellation by nonzero elements, the diagonal torus of
$`\operatorname{SL}_n(k)` is the group of determinant-one diagonal matrices, the preimage of the
diagonal torus of $`\operatorname{GL}_n(k)`. When this torus separates every pair of coordinates,
its normalizer in $`\operatorname{SL}_n(k)` consists of the determinant-one monomial matrices, and
the normalizer quotient is the symmetric group on the coordinate lines, exactly as for
$`\operatorname{GL}_n(k)`. In dimensions zero and one, the quotient is trivial over any commutative
ring, without cancellation or separation assumptions.

The separation hypothesis cannot simply be dropped. Over $`\mathbb{F}_3` the torus of
$`\operatorname{SL}_2` is the central subgroup $`\{\pm 1\}`, so its normalizer is all of
$`\operatorname{SL}_2(\mathbb{F}_3)` and the normalizer quotient has order twelve rather than two;
over $`\mathbb{F}_2` the torus is trivial. In dimensions at least three, however, the
determinant-one torus over $`\mathbb{F}_3` does separate coordinates, so the natural separation
hypothesis retains that valid case.

This is the group-of-points computation of the Weyl group of the standard split maximal torus of
$`\operatorname{SL}_n`. It reduces to the $`\operatorname{GL}_n` computation of
{module}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer`: a normalizer element
in $`\operatorname{SL}_n(k)` normalizes the diagonal torus of $`\operatorname{GL}_n(k)`, and its
coordinate permutation is read off there.

## Main declarations

* {forward}`Matrix.SpecialLinearGroup.exists_toGL_eq_diagGL_mul_permutationGL`: every permutation is
  the permutation part of a determinant-one monomial matrix.
* {forward}`Matrix.SpecialLinearGroup.mem_normalizer_diagonalTorus_iff_toGL_mem`: an element of
  $`\operatorname{SL}_n(k)` normalizes its diagonal torus exactly when it normalizes the diagonal
  torus of $`\operatorname{GL}_n(k)`.
* {forward}`Matrix.SpecialLinearGroup.diagonalNormalizerPerm`: the coordinate permutation of a
  normalizer element.
* {forward}`Matrix.SpecialLinearGroup.diagonalNormalizerPerm_eq_one_iff`: its kernel is the torus.
* {forward}`Matrix.SpecialLinearGroup.diagonalNormalizerPerm_surjective`: every permutation arises.
* {forward}`Matrix.SpecialLinearGroup.diagonalNormalizerQuotientMulEquivPerm`: the normalizer
  quotient is the symmetric group.

## References

* J. S. Milne, _Algebraic Groups_ (2017), Example 21.2 and Section 21.1.
* J. E. Humphreys, _Linear Algebraic Groups_ (1975), Section 26.3.
-/

public section

open Matrix TauCeti

namespace Matrix.SpecialLinearGroup

universe u

noncomputable section

variable {k : Type u} {n : ℕ}

section CommRing

variable [CommRing k]

/-- In dimensions zero and one, the determinant-one diagonal normalizer quotient is trivial
over any commutative ring. -/
instance [Subsingleton (Fin n)] :
    Subsingleton (Subgroup.normalizerQuotient (diagonalTorus k n)) := by
  apply QuotientGroup.subsingleton_iff.mpr
  apply top_unique
  intro g _
  exact mem_diagonalTorus_iff.mpr (Matrix.isDiag_of_subsingleton _)

/-- *Every permutation is the permutation part of a determinant-one monomial matrix*: the
permutation matrix of {lean}`σ` has determinant one after a diagonal correction. -/
theorem exists_toGL_eq_diagGL_mul_permutationGL (σ : Equiv.Perm (Fin n)) :
    ∃ g : SpecialLinearGroup (Fin n) k, ∃ d : Fin n → kˣ,
      toGL g = GeneralLinearGroup.diagonal d * permutationGL (k := k) σ := by
  obtain ⟨g, d, hg⟩ := GeneralLinearGroup.exists_toGL_mul_eq ((permutationGL (k := k) σ)⁻¹)
  exact ⟨g⁻¹, d, by rw [map_inv, inv_eq_iff_mul_eq_one, ← mul_assoc, hg, inv_mul_cancel]⟩

/-- An element of $`\operatorname{SL}_n(k)` normalizing the diagonal torus of
$`\operatorname{GL}_n(k)` normalizes the diagonal torus of $`\operatorname{SL}_n(k)`. -/
theorem mem_normalizer_diagonalTorus_of_toGL_mem {g : SpecialLinearGroup (Fin n) k}
    (hg : toGL g ∈ Subgroup.normalizer (TauCeti.diagonalTorus k n : Set (GL (Fin n) k))) :
    g ∈ Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  simp only [mem_diagonalTorus_iff_toGL_mem, map_mul, map_inv]
  exact Subgroup.mem_normalizer_iff.mp hg (toGL h)

/-- Conjugation by a normalizer element of the diagonal torus of $`\operatorname{SL}_n(k)` keeps a
diagonal matrix separating any two given coordinates diagonal. -/
private theorem exists_conj_mem_diagonalTorus_apply_ne
    (hsep : DiagonalTorusSeparatesCoordinates k n)
    {g : SpecialLinearGroup (Fin n) k}
    (hg : g ∈ Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)))
    {i j : Fin n} (hij : i ≠ j) :
    ∃ t : Fin n → kˣ,
      toGL g * GeneralLinearGroup.diagonal t * (toGL g)⁻¹ ∈ TauCeti.diagonalTorus k n ∧ t i ≠
          t j := by
  obtain ⟨t, htprod, htne⟩ := diagonalTorusSeparatesCoordinates_iff.mp hsep i j hij
  let d : SpecialLinearGroup (Fin n) k :=
    .mk (GeneralLinearGroup.diagonal t : Matrix (Fin n) (Fin n) k) (by
      simpa only [GeneralLinearGroup.coe_diagonal_apply, det_diagonal] using htprod)
  have hd : toGL d = GeneralLinearGroup.diagonal t := Units.ext rfl
  have hs : d ∈ diagonalTorus k n := by
    rw [mem_diagonalTorus_iff_toGL_mem, hd]
    exact mem_diagonalTorus_iff_exists_diagGL.mpr ⟨t, rfl⟩
  have hconj := (Subgroup.mem_normalizer_iff.mp hg _).mp hs
  rw [mem_diagonalTorus_iff_toGL_mem, map_mul, map_mul, map_inv, hd] at hconj
  exact ⟨t, hconj, htne⟩

end CommRing

section IsCancelMulZero

variable [CommRing k] [IsCancelMulZero k]

/-- When the determinant-one diagonal torus separates coordinates, an element of
$`\operatorname{SL}_n(k)` normalizes it exactly when it normalizes the diagonal torus of
$`\operatorname{GL}_n(k)`, that is, exactly when it is a monomial matrix. -/
theorem mem_normalizer_diagonalTorus_iff_toGL_mem
    (hsep : DiagonalTorusSeparatesCoordinates k n)
    {g : SpecialLinearGroup (Fin n) k} :
    g ∈ Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)) ↔
      toGL g ∈ Subgroup.normalizer (TauCeti.diagonalTorus k n : Set (GL (Fin n) k)) := by
  refine ⟨fun hg ↦ ?_, mem_normalizer_diagonalTorus_of_toGL_mem⟩
  obtain ⟨d, σ, hdσ⟩ := exists_eq_diagGL_mul_permutationGL_of_forall_ne fun i j hij ↦
    exists_conj_mem_diagonalTorus_apply_ne hsep hg hij
  rw [hdσ]
  exact (Subgroup.normalizer (TauCeti.diagonalTorus k n : Set (GL (Fin n) k))).mul_mem
    (Subgroup.le_normalizer (mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩))
    (permutationGL_mem_normalizer σ)

/-- The homomorphism from the normalizer of the diagonal torus of $`\operatorname{SL}_n(k)` to the
normalizer of the diagonal torus of $`\operatorname{GL}_n(k)`. -/
private def diagonalNormalizerToGL (hsep : DiagonalTorusSeparatesCoordinates k n) :
    Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)) →*
      Subgroup.normalizer (TauCeti.diagonalTorus k n : Set (GL (Fin n) k)) :=
  (toGL.comp (Subgroup.normalizer _).subtype).codRestrict _ fun g ↦
    (mem_normalizer_diagonalTorus_iff_toGL_mem hsep).mp g.property

/-- The permutation of coordinate lines induced by an element of $`\operatorname{SL}_n(k)`
normalizing its diagonal torus. It is the coordinate permutation of the same matrix in
$`\operatorname{GL}_n(k)`. -/
def diagonalNormalizerPerm (hsep : DiagonalTorusSeparatesCoordinates k n) :
    Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)) →*
      Equiv.Perm (Fin n) := by
  classical
  by_cases hn : Subsingleton (Fin n)
  · exact 1
  · let _ := hsep.nontrivial_of_not_subsingleton hn
    exact TauCeti.diagonalNormalizerPerm.comp (diagonalNormalizerToGL hsep)

/-- The coordinate permutation of a normalizer element of $`\operatorname{SL}_n(k)` is the
coordinate permutation of the same matrix in $`\operatorname{GL}_n(k)`. -/
theorem diagonalNormalizerPerm_apply (hsep : DiagonalTorusSeparatesCoordinates k n)
    (hn : ¬ Subsingleton (Fin n))
    (g : Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k))) :
    diagonalNormalizerPerm hsep g =
      let _ := hsep.nontrivial_of_not_subsingleton hn
      TauCeti.diagonalNormalizerPerm
        ⟨toGL (g : SpecialLinearGroup (Fin n) k),
          (mem_normalizer_diagonalTorus_iff_toGL_mem hsep).mp g.property⟩ := by
  classical
  rw [diagonalNormalizerPerm]
  split
  · contradiction
  · rfl

/-- There is only the trivial coordinate permutation when the coordinate type is a
subsingleton. -/
@[simp]
theorem diagonalNormalizerPerm_apply_of_subsingleton
    (hsep : DiagonalTorusSeparatesCoordinates k n) [Subsingleton (Fin n)]
    (g : Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k))) :
    diagonalNormalizerPerm hsep g = 1 :=
  Subsingleton.elim _ _

/-- The coordinate permutation of a normalizer element of the diagonal torus of
$`\operatorname{SL}_n(k)` is trivial exactly for elements of the torus. -/
@[simp]
theorem diagonalNormalizerPerm_eq_one_iff (hsep : DiagonalTorusSeparatesCoordinates k n)
    (g : Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k))) :
    diagonalNormalizerPerm hsep g = 1 ↔
      (g : SpecialLinearGroup (Fin n) k) ∈ diagonalTorus k n := by
  classical
  by_cases hn : Subsingleton (Fin n)
  · let _ := hn
    constructor
    · intro _
      rw [mem_diagonalTorus_iff_toGL_mem, TauCeti.mem_diagonalTorus_iff]
      exact Matrix.isDiag_of_subsingleton _
    · intro _
      exact diagonalNormalizerPerm_apply_of_subsingleton hsep g
  · let _ := hsep.nontrivial_of_not_subsingleton hn
    rw [diagonalNormalizerPerm_apply hsep hn,
      TauCeti.diagonalNormalizerPerm_eq_one_iff, mem_diagonalTorus_iff_toGL_mem]

/-- Every permutation of the coordinate lines is induced by an element of $`\operatorname{SL}_n(k)`
normalizing the diagonal torus: a permutation matrix with a diagonal correction of its determinant.
-/
theorem diagonalNormalizerPerm_surjective (hsep : DiagonalTorusSeparatesCoordinates k n) :
    Function.Surjective (diagonalNormalizerPerm (k := k) (n := n) hsep) := by
  classical
  by_cases hn : Subsingleton (Fin n)
  · let _ := hn
    intro σ
    refine ⟨1, ?_⟩
    rw [map_one, Subsingleton.elim σ 1]
  · let _ := hsep.nontrivial_of_not_subsingleton hn
    intro σ
    obtain ⟨g, d, hg⟩ := exists_toGL_eq_diagGL_mul_permutationGL (k := k) σ
    have hgN : g ∈ Subgroup.normalizer
        (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)) :=
      mem_normalizer_diagonalTorus_of_toGL_mem
        ((mem_normalizer_diagonalTorus_iff_exists (k := k)).mpr ⟨d, σ, hg⟩)
    refine ⟨⟨g, hgN⟩, ?_⟩
    rw [diagonalNormalizerPerm_apply hsep hn]
    exact diagonalNormalizerPerm_eq_of_eq_diagGL_mul_permutationGL _ d σ hg

/-- *The Weyl group of the diagonal torus of $`\operatorname{SL}_n(k)`*: when the determinant-one
diagonal torus separates coordinates, its normalizer modulo the torus is canonically the symmetric
group on the coordinate lines. -/
def diagonalNormalizerQuotientMulEquivPerm
    (hsep : DiagonalTorusSeparatesCoordinates k n) :
    Subgroup.normalizerQuotient (diagonalTorus k n) ≃* Equiv.Perm (Fin n) := by
  let φ := diagonalNormalizerPerm (k := k) (n := n) hsep
  have hkill : ∀ g : Subgroup.normalizer
      (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k)),
      (g : SpecialLinearGroup (Fin n) k) ∈ diagonalTorus k n → φ g = 1 :=
    fun g hg ↦ (diagonalNormalizerPerm_eq_one_iff hsep g).mpr hg
  apply MulEquiv.ofBijective (Subgroup.normalizerQuotientLift (diagonalTorus k n) φ hkill)
  constructor
  · exact (Subgroup.normalizerQuotientLift_injective_iff
      (diagonalTorus k n) φ hkill).mpr (diagonalNormalizerPerm_eq_one_iff hsep)
  · exact (Subgroup.normalizerQuotientLift_surjective_iff
      (diagonalTorus k n) φ hkill).mpr (diagonalNormalizerPerm_surjective hsep)

/-- The quotient equivalence sends the class of a normalizer element to its coordinate
permutation. -/
@[simp]
theorem diagonalNormalizerQuotientMulEquivPerm_mk
    (hsep : DiagonalTorusSeparatesCoordinates k n)
    (g : Subgroup.normalizer (diagonalTorus k n : Set (SpecialLinearGroup (Fin n) k))) :
    diagonalNormalizerQuotientMulEquivPerm hsep
        (g : Subgroup.normalizerQuotient (diagonalTorus k n)) =
      diagonalNormalizerPerm hsep g :=
  (rfl)

end IsCancelMulZero

end

end Matrix.SpecialLinearGroup
