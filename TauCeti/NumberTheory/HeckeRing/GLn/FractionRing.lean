/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.NumberTheory.HeckeRing.Associativity

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Commensurable
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.Localization.IntegerMultiple
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke pair $`(\operatorname{GL}_n(K), \operatorname{GL}_n(R))` for the fraction field $`K` of
$`R`

Let $`R` be a domain with fraction field $`K`. The integral points $`\operatorname{GL}_{\iota}(R)`
form a subgroup of $`\operatorname{GL}_{\iota}(K)` ({forward}`HeckeRing.GLn.integralGL` applied
to $`R`, $`K`, $`\iota`), the image of {name}`Matrix.GeneralLinearGroup.map`. When every quotient
of $`R` by a nonzero ideal is finite ({name}`Ring.HasFiniteQuotients` for $`R`), as for the
valuation ring of a nonarchimedean local field, *every element of $`\operatorname{GL}_{\iota}(K)`
commensurates $`\operatorname{GL}_{\iota}(R)`*
({forward}`HeckeRing.GLn.commensurator_integralGL_eq_top`), so
$`(\top, \operatorname{GL}_{\iota}(R))` is a Hecke pair and
$`\mathbb{T} \top (\operatorname{integralGL}(R, K, \iota))(S)` is the local Hecke ring
$`H(\operatorname{GL}_{\iota}(K), \operatorname{GL}_{\iota}(R))` over any coefficient semiring $`S`.
For a nonarchimedean local field $`L` with valuation ring $`O_L` this is the spherical Hecke ring
$`H(\operatorname{GL}_n(L), \operatorname{GL}_n(O_L))`. The cases $`\mathbb{Z} \subset \mathbb{Q}`
and $`\mathbb{Z}_p \subset \mathbb{Q}_p`,
{name (scope := "TauCeti.NumberTheory.HeckeRing.GLn.Rational")}`HeckeRing.GLn.commensurator_GLnZ_eq_top`
and
{name (scope := "TauCeti.NumberTheory.HeckeRing.GLn.Padic.Basic")}`HeckeRing.GLn.commensurator_glPadicInt_eq_top`,
are derived from this one.

The proof is the usual congruence argument. For $`g \in \operatorname{GL}_{\iota}(K)` clear
denominators, $`b g = A` and $`c g^{-1} = B` with $`A`, $`B` integral and $`b, c \in R` nonzero. If
$`\gamma \in \operatorname{GL}_{\iota}(R)` is congruent to $`1` modulo $`b c`, say
$`\gamma = 1 + b c C`, then $`g^{-1} \gamma g = 1 + B C A` is integral with unit determinant, so it
lies in $`\operatorname{GL}_{\iota}(R)`. The congruence subgroup of level $`b c` is the kernel of
reduction to the finite group $`\operatorname{GL}_{\iota}(R / (b c))`, so it has finite index in
$`\operatorname{GL}_{\iota}(R)`, and it lies in $`g \operatorname{GL}_{\iota}(R) g^{-1}`. By
{name}`Subgroup.Commensurable.commensurator_eq_top_iff` this suffices.

## Main definitions

* {forward}`HeckeRing.GLn.integralGL` (applied to $`R`, $`K`, $`\iota`): the subgroup
  $`\operatorname{GL}_{\iota}(R)` of $`\operatorname{GL}_{\iota}(K)`.

## Main results

* {forward}`HeckeRing.GLn.mem_integralGL_iff`: $`g \in \operatorname{GL}_{\iota}(R)` exactly when
  $`g` is the image of an integral matrix with unit determinant.
* {forward}`HeckeRing.GLn.transpose_inv_mul_transpose_mem_integralGL_iff`: transposition swaps left
  and right cosets of $`\operatorname{GL}_{\iota}(R)`,
  $`g^T \operatorname{GL}_{\iota}(R) = h^T \operatorname{GL}_{\iota}(R)` exactly when
  $`\operatorname{GL}_{\iota}(R) g = \operatorname{GL}_{\iota}(R) h`.
* {forward}`HeckeRing.GLn.inv_mul_map_mul_mem_integralGL_of_map_eq`: a conjugate $`g^{-1} \gamma g`
  of $`\gamma \in \operatorname{GL}_{\iota}(R)` with integral entries lies in
  $`\operatorname{GL}_{\iota}(R)`, since its determinant is that of $`\gamma`
  ({forward}`HeckeRing.GLn.det_inv_mul_map_mul`).
* {forward}`HeckeRing.GLn.inv_mul_map_mul_mem_integralGL_of_eq_one_add_smul`: the conjugation step
  of the congruence argument: if $`b g` and $`c g^{-1}` are integral, the conjugate of
  $`\gamma = 1 + b c C` is the integral matrix $`g^{-1} \gamma g = 1 + (c g^{-1}) C (b g)`, so it
  lies in $`\operatorname{GL}_{\iota}(R)`.
* {forward}`HeckeRing.GLn.commensurator_integralGL_eq_top`: the commensurator of
  $`\operatorname{GL}_{\iota}(R)` in $`\operatorname{GL}_{\iota}(K)` is the whole group.
* the {name}`IsHeckeTriple` instance for $`(\top, \operatorname{GL}_{\iota}(R))`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.1.
* I. G. Macdonald, _Spherical Functions on a Group of p-adic Type_, Ramanujan Institute (1971),
  Chapter V.
-/

public section

open Matrix Subgroup Subgroup.Commensurable
open scoped Pointwise

namespace HeckeRing.GLn

variable (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] (ι : Type*) [Fintype ι]
  [DecidableEq ι]

/-- The integral points $`\operatorname{GL}_{\iota}(R)` inside $`\operatorname{GL}_{\iota}(K)`: the
image of the entrywise map $`\operatorname{GL}_{\iota}(R) \to \operatorname{GL}_{\iota}(K)`. For the
valuation ring {lean}`R` of a nonarchimedean local field {lean}`K` this is the maximal compact
subgroup $`\operatorname{GL}_{\iota}(O_K)` that defines the spherical Hecke ring. It is the subgroup
used by the Cartan decomposition
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing")}`TauCeti.existsUnique_monotone_mem_doubleCoset_diagGL_zpow`.
-/
abbrev integralGL : Subgroup (GL ι K) :=
  (GeneralLinearGroup.map (n := ι) (algebraMap R K)).range

variable {R K ι}

/-- An invertible matrix over {lean}`K` lies in $`\operatorname{GL}_{\iota}(R)` exactly when it is
the image of a matrix over {lean}`R` whose determinant is a unit of {lean}`R`. -/
theorem mem_integralGL_iff {g : GL ι K} :
    g ∈ integralGL R K ι ↔
      ∃ A : Matrix ι ι R, IsUnit A.det ∧ A.map (algebraMap R K) = g := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, isUnits_det_units k, rfl⟩
  · rintro ⟨A, hA, hAg⟩
    exact ⟨GeneralLinearGroup.mk'' A hA, Units.ext hAg⟩

/-- Inverse transpose preserves $`\operatorname{GL}_{\iota}(R)`. Not tagged {attr}`@[simp]` because
{name}`integralGL` is a reducible abbreviation of {name}`MonoidHom.range`, so
{name}`MonoidHom.mem_range` already simplifies the left-hand side (the
{name (full := Batteries.Linter.simpNF)}`simpNF` linter). -/
theorem inverseTranspose_mem_integralGL_iff {g : GL ι K} :
    GeneralLinearGroup.inverseTranspose g ∈ integralGL R K ι ↔ g ∈ integralGL R K ι := by
  have hmap (u : GL ι R) :
      GeneralLinearGroup.map (algebraMap R K) (GeneralLinearGroup.inverseTranspose u) =
        GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map (algebraMap R K) u) :=
    GeneralLinearGroup.map_inverseTranspose (algebraMap R K) u
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨GeneralLinearGroup.inverseTranspose u, by
      rw [hmap, hu, GeneralLinearGroup.inverseTranspose_inverseTranspose]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨GeneralLinearGroup.inverseTranspose u, hmap u⟩

/-- Inverse transpose maps $`\operatorname{GL}_{\iota}(R)` onto itself. -/
theorem image_inverseTranspose_integralGL :
    GeneralLinearGroup.inverseTranspose '' (integralGL R K ι : Set (GL ι K)) =
      (integralGL R K ι : Set (GL ι K)) := by
  rw [Set.image_eq_preimage_of_inverse GeneralLinearGroup.inverseTranspose_inverseTranspose
    GeneralLinearGroup.inverseTranspose_inverseTranspose]
  exact Set.ext fun _ ↦ inverseTranspose_mem_integralGL_iff

/-- Membership in an {name}`integralGL` double coset is preserved by
{name (full := Matrix.GeneralLinearGroup.inverseTranspose)}`inverseTranspose`. -/
theorem inverseTranspose_mem_doubleCoset_integralGL_iff {g h : GL ι K} :
    GeneralLinearGroup.inverseTranspose h ∈
        DoubleCoset.doubleCoset (GeneralLinearGroup.inverseTranspose g)
          (integralGL R K ι) (integralGL R K ι) ↔
      h ∈ DoubleCoset.doubleCoset g (integralGL R K ι) (integralGL R K ι) := by
  simpa only [image_inverseTranspose_integralGL] using
    DoubleCoset.mem_doubleCoset_image_iff GeneralLinearGroup.inverseTranspose.injective
      g (integralGL R K ι : Set (GL ι K)) (integralGL R K ι : Set (GL ι K)) h

/-- Transposition preserves $`\operatorname{GL}_{\iota}(R)`. -/
theorem transposeMulEquiv_mem_integralGL {g : GL ι K} (hg : g ∈ integralGL R K ι) :
    (GeneralLinearGroup.transposeMulEquiv ι g).unop ∈ integralGL R K ι := by
  rw [GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv,
    inverseTranspose_mem_integralGL_iff]
  exact Subgroup.inv_mem _ hg

/-- *Transposition swaps left and right cosets of $`\operatorname{GL}_{\iota}(R)`*:
$`g^T \operatorname{GL}_{\iota}(R) = h^T \operatorname{GL}_{\iota}(R)` exactly when
$`\operatorname{GL}_{\iota}(R) g = \operatorname{GL}_{\iota}(R) h`. -/
theorem transpose_inv_mul_transpose_mem_integralGL_iff (g h : GL ι K) :
    ((GeneralLinearGroup.transposeMulEquiv ι g).unop)⁻¹ *
        (GeneralLinearGroup.transposeMulEquiv ι h).unop ∈ integralGL R K ι ↔
      h * g⁻¹ ∈ integralGL R K ι := by
  simp only [GeneralLinearGroup.unop_transposeMulEquiv_eq_inverseTranspose_inv, ← map_inv,
    ← map_mul, inverseTranspose_mem_integralGL_iff, ← inv_mem_iff (x := h * g⁻¹),
    _root_.mul_inv_rev, inv_inv]

/-- When $`R \to K` is injective, an invertible matrix over {lean}`K` whose determinant is the image
of a unit of {lean}`R` lies in $`\operatorname{GL}_{\iota}(R)` as soon as its entries lie in
{lean}`R`. -/
theorem mem_integralGL_of_map_eq (hinj : Function.Injective (algebraMap R K)) {g : GL ι K}
    {A : Matrix ι ι R} (hA : A.map (algebraMap R K) = g) {u : Rˣ}
    (hdet : (g : Matrix ι ι K).det = algebraMap R K u) : g ∈ integralGL R K ι := by
  refine mem_integralGL_iff.mpr ⟨A, ?_, hA⟩
  have h : algebraMap R K A.det = algebraMap R K u := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, hdet]
  rw [hinj h]
  exact u.isUnit

/-- The determinant of an element of $`\operatorname{GL}_{\iota}(R)` is the image of a unit of
{lean}`R`. -/
theorem exists_det_eq_algebraMap_of_mem_integralGL {g : GL ι K} (hg : g ∈ integralGL R K ι) :
    ∃ u : Rˣ, (g : Matrix ι ι K).det = algebraMap R K u := by
  obtain ⟨k, rfl⟩ := hg
  refine ⟨GeneralLinearGroup.det k, ?_⟩
  rw [GeneralLinearGroup.val_det_apply, RingHom.map_det, GeneralLinearGroup.val_map_apply,
    RingHom.mapMatrix_apply]

/-- The determinant of a conjugate $`g^{-1} \gamma g` of an element {lean}`γ` of
$`\operatorname{GL}_{\iota}(R)` by $`g \in \operatorname{GL}_{\iota}(K)` is the image of the
determinant of {lean}`γ`. -/
theorem det_inv_mul_map_mul (g : GL ι K) (γ : GL ι R) :
    ((g⁻¹ * GeneralLinearGroup.map (algebraMap R K) γ * g : GL ι K) : Matrix ι ι K).det =
      algebraMap R K (GeneralLinearGroup.det γ : R) := by
  rw [← GeneralLinearGroup.val_det_apply, map_mul, map_mul, mul_right_comm, map_inv,
    inv_mul_cancel, one_mul, GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_map_apply,
    GeneralLinearGroup.val_det_apply, RingHom.map_det, RingHom.mapMatrix_apply]

/-- When $`R \to K` is injective, a conjugate $`g^{-1} \gamma g` of an element {lean}`γ` of
$`\operatorname{GL}_{\iota}(R)` lies in $`\operatorname{GL}_{\iota}(R)` as soon as its entries lie
in {lean}`R`. -/
theorem inv_mul_map_mul_mem_integralGL_of_map_eq (hinj : Function.Injective (algebraMap R K))
    {g : GL ι K} {γ : GL ι R} {A : Matrix ι ι R}
    (hA : A.map (algebraMap R K) = ↑(g⁻¹ * GeneralLinearGroup.map (algebraMap R K) γ * g)) :
    g⁻¹ * GeneralLinearGroup.map (algebraMap R K) γ * g ∈ integralGL R K ι :=
  mem_integralGL_of_map_eq hinj hA (det_inv_mul_map_mul g γ)

/-- *The conjugation step of the congruence argument.* Let {lean}`algebraMap R K` be injective. If
$`b g = A` and $`c g^{-1} = B` are integral and $`\gamma = 1 + b c C` for a matrix {lean}`C` over
{lean}`R`, then the conjugate $`g^{-1} \gamma g`, which is the integral matrix $`1 + B C A`, lies in
$`\operatorname{GL}_{\iota}(R)`. -/
theorem inv_mul_map_mul_mem_integralGL_of_eq_one_add_smul
    (hinj : Function.Injective (algebraMap R K)) {g : GL ι K} {b c : R} {A B C : Matrix ι ι R}
    (hA : A.map (algebraMap R K) = b • (g : Matrix ι ι K))
    (hB : B.map (algebraMap R K) = c • (↑g⁻¹ : Matrix ι ι K)) {γ : GL ι R}
    (hγ : (γ : Matrix ι ι R) = 1 + (b * c) • C) :
    g⁻¹ * GeneralLinearGroup.map (algebraMap R K) γ * g ∈ integralGL R K ι := by
  refine inv_mul_map_mul_mem_integralGL_of_map_eq hinj (A := 1 + B * C * A) ?_
  -- `g⁻¹ γ g = g⁻¹ (1 + b c C) g = 1 + (c g⁻¹) C (b g) = 1 + B C A`
  have hg : (↑g⁻¹ : Matrix ι ι K) * g = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [← RingHom.mapMatrix_apply, map_add, map_one, map_mul, map_mul]
  simp only [RingHom.mapMatrix_apply]
  rw [hA, hB, Units.val_mul, Units.val_mul, GeneralLinearGroup.val_map_apply, hγ,
    Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_smul _ _ fun a ↦ by rw [smul_eq_mul, map_mul, Algebra.smul_def], mul_add, add_mul,
    Matrix.mul_one, hg]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]

section Commensurator

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The conjugation step for the congruence subgroup: if $`b g` and $`c g^{-1}` are integral and
$`\gamma \in \operatorname{GL}_{\iota}(R)` is congruent to $`1` modulo $`b c`, then
$`g^{-1} \gamma g` lies in $`\operatorname{GL}_{\iota}(R)`. -/
private theorem inv_mul_map_mul_mem_integralGL {g : GL ι K} {b c : R} {A B : Matrix ι ι R}
    (hA : A.map (algebraMap R K) = b • (g : Matrix ι ι K))
    (hB : B.map (algebraMap R K) = c • (↑g⁻¹ : Matrix ι ι K)) {γ : GL ι R}
    (hγ : γ ∈ (GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk (Ideal.span {b * c}))).ker) :
    g⁻¹ * GeneralLinearGroup.map (algebraMap R K) γ * g ∈ integralGL R K ι := by
  -- the entries of `γ - 1` are multiples of `b c`
  have hent (i j : ι) : ∃ x : R, (γ : Matrix ι ι R) i j = (1 : Matrix ι ι R) i j + b * c * x := by
    have h := congrArg (fun x : GL ι (R ⧸ Ideal.span {b * c}) ↦
      (x : Matrix ι ι (R ⧸ Ideal.span {b * c})) i j) (MonoidHom.mem_ker.mp hγ)
    simp only [GeneralLinearGroup.val_map_apply, map_apply, Units.val_one] at h
    have h1 : (1 : Matrix ι ι (R ⧸ Ideal.span {b * c})) i j =
        Ideal.Quotient.mk _ ((1 : Matrix ι ι R) i j) := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, Ideal.Quotient.eq] at h
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp h
    exact ⟨x, by linear_combination hx.symm⟩
  choose C hC using hent
  have hγC : (γ : Matrix ι ι R) = 1 + (b * c) • Matrix.of C := by
    ext i j
    simp [hC]
  exact inv_mul_map_mul_mem_integralGL_of_eq_one_add_smul (IsFractionRing.injective R K) hA hB hγC

variable [Ring.HasFiniteQuotients R]

/-- *Every element of $`\operatorname{GL}_{\iota}(K)` commensurates
$`\operatorname{GL}_{\iota}(R)`.* For $`g \in \operatorname{GL}_{\iota}(K)`, a congruence subgroup
of $`\operatorname{GL}_{\iota}(R)`, of finite index since {lean}`R` has finite quotients, lies in
$`g \operatorname{GL}_{\iota}(R) g^{-1}`. -/
theorem commensurator_integralGL_eq_top : commensurator (integralGL R K ι) = ⊤ := by
  have : IsDomain R := Function.Injective.isDomain _ (IsFractionRing.injective R K)
  refine commensurator_eq_top_iff.mpr fun g ↦ ?_
  obtain ⟨⟨b, hb⟩, A, hA⟩ :=
    TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors R) (g : Matrix ι ι K)
  obtain ⟨⟨c, hc⟩, B, hB⟩ :=
    TauCeti.IsLocalization.exists_matrix_map_eq_smul (nonZeroDivisors R) (↑g⁻¹ : Matrix ι ι K)
  set φ := GeneralLinearGroup.map (n := ι) (algebraMap R K)
  set N := (GeneralLinearGroup.map (n := ι) (Ideal.Quotient.mk (Ideal.span {b * c}))).ker
  have hφ : Function.Injective φ :=
    GeneralLinearGroup.map_injective (IsFractionRing.injective R K)
  -- the congruence subgroup of level `b c` has finite index in `GL_ι(R)`
  have : Finite (R ⧸ Ideal.span {b * c}) := Ring.HasFiniteQuotients.finiteQuotient (by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (nonZeroDivisors.ne_zero hb) (nonZeroDivisors.ne_zero hc))
  have hN : (N.map φ).IsFiniteRelIndex (integralGL R K ι) := by
    rw [isFiniteRelIndex_iff_relIndex_ne_zero, integralGL, MonoidHom.range_eq_map,
      relIndex_map_map_of_injective _ _ hφ, relIndex_top_right]
    exact (finiteIndex_ker _).index_ne_zero
  refine isFiniteRelIndex_of_le_left (integralGL R K ι) (H := N.map φ) ?_
  -- and it lies in `g GL_ι(R) g⁻¹`
  rintro _ ⟨γ, hγ, rfl⟩
  rw [mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
  exact inv_mul_map_mul_mem_integralGL hA hB hγ

/-- The local Hecke pair $`(\operatorname{GL}_{\iota}(K), \operatorname{GL}_{\iota}(R))`. -/
instance instIsHeckeTripleTopIntegralGL :
    IsHeckeTriple (⊤ : Submonoid (GL ι K)) (integralGL R K ι) (integralGL R K ι) :=
  IsHeckeTriple.of_diagonal le_top (by rw [commensurator_integralGL_eq_top]; exact le_top)

end Commensurator

end HeckeRing.GLn
