/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.NumberTheory.NumberField.Global.Adeles.Denominator
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.RingTheory.FractionalIdeal.Norm
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# The generalised index of a finite adele of a number field

For a number field $`K` with finite adeles $`\mathbb{A}_f` and integral finite adeles
{forward_lean}`Ô`, the *generalised index* $`[a]` of a finite adele $`a` is the absolute norm of its
fractional ideal when $`a` is a unit, and $`0` otherwise
({forward}`NumberField.FiniteAdeleRing.genIndex`). It is multiplicative, it is
$`|N_{K/\mathbb{Q}} x|` on the diagonal image of $`x \in K`, on a finite idele $`t` it is the
inverse $`\|t\|^{-1} = \left(\prod_v \|t_v\|\right)^{-1}` of its norm, the product of the norms of
the components, and for an integral adele $`g` that is a unit of $`\mathbb{A}_f` it is the index
$`[\hat{O} : g\hat{O}]`. It is invariant under ring automorphisms of $`\mathbb{A}_f` that preserve
{forward_lean}`Ô`, and the determinant of a square matrix over {forward_lean}`Ô` that is invertible
over {forward_lean}`Ô` has index $`1`.

## Main declarations

* {forward}`NumberField.FiniteAdeleRing.genIndex`: the generalised index a monoid-with-zero
  homomorphism from $`\mathbb{A}_f` to $`\mathbb{Q}`.
* {forward}`NumberField.FiniteAdeleRing.genIndex_units_eq_inv_norm`: $`[t] = \|t\|^{-1}` for a
  finite idele $`t`.
* {forward}`TauCeti.GlobalNumberFields.coe_ideleClassNorm_ofFiniteIdele`: the idele class with
  finite part $`t` and infinite part $`1` has norm $`[t]^{-1}`.
* {forward}`NumberField.FiniteAdeleRing.genIndex_algebraMap`: $`[x] = |N_{K/\mathbb{Q}} x|` for
  $`x \in K`.
* {forward}`NumberField.FiniteAdeleRing.genIndex_eq_cardQuot`: $`[g] = [\hat{O} : g\hat{O}]`.
* {forward}`NumberField.FiniteAdeleRing.cardQuot_span_singleton_ne_zero`:
  $`[\hat{O} : g\hat{O}] \ne 0` for $`g` a unit of $`\mathbb{A}_f`.
* {forward}`NumberField.FiniteAdeleRing.absNorm_le_genIndex_of_mem_completedIdeal`: $`N(I) \le [a]`
  when $`a \in I\hat{O}` and $`a` is a unit of $`\mathbb{A}_f`.
* {forward}`NumberField.FiniteAdeleRing.genIndex_map`: invariance under automorphisms preserving
  {forward_lean}`Ô`.
* {forward}`NumberField.FiniteAdeleRing.genIndex_det_map_eq_one`: $`[\det U] = 1` for
  $`U \in \operatorname{GL}_r(\hat{O})`.
* {forward}`NumberField.FiniteAdeleRing.genIndex_det_eq_one_of_mul_eq_one`: the same for a matrix
  over $`\mathbb{A}_f` with entries in {forward_lean}`Ô` and a right inverse with entries in
  {forward_lean}`Ô`.
* {forward}`NumberField.FiniteAdeleRing.genIndex_det_map_val_eq_one`: the same for the image in
  $`\operatorname{GL}_r(\mathbb{A}_f)` of $`k \in \operatorname{GL}_r(\hat{O})`.

## Attribution

The generalised index is the definition New.genIndex in the file
src/Lib/General/Measure/HaarModulus.lean of grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic, PBC), where it is defined as the inverse of the factor by which
multiplication scales a Haar measure. Its properties
{forward (full := NumberField.FiniteAdeleRing.genIndex_eq_cardQuot)}`genIndex_eq_cardQuot`,
{forward (full := NumberField.FiniteAdeleRing.genIndex_det_map_eq_one)}`genIndex_det_map_eq_one` and
{forward (full := NumberField.FiniteAdeleRing.genIndex_map)}`genIndex_map` are adapted from the
source's cardinality lemma for the index, its determinant lemma and its star-invariance lemma in the
same file; here they come from the fractional ideal of a finite idele instead.
{forward (full := NumberField.FiniteAdeleRing.genIndex_units_eq_inv_norm)}`genIndex_units_eq_inv_norm`
is adapted from https://github.com/TauCetiProject/TauCeti/pull/47174 by Dharmavati213.
-/

public section
noncomputable section

namespace NumberField.FiniteAdeleRing

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Classical in
variable (K) in
/-- The *generalised index* $`[a]` of a finite adele $`a` of a number field: the absolute norm of
the fractional ideal of $`a` if $`a` is a unit, and $`0` otherwise. -/
def genIndex : 𝔸ᶠ[K] →*₀ ℚ where
  toFun a := if h : IsUnit a then
    FractionalIdeal.absNorm ((toFractionalIdeal h.unit : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
      FractionalIdeal (𝓞 K)⁰ K) else 0
  map_zero' := dite_eq_right not_isUnit_zero
  map_one' := by
    rw [dite_eq_left isUnit_one, IsUnit.unit_one, map_one, Units.val_one,
      map_one]
  map_mul' a b := by
    by_cases ha : IsUnit a
    · by_cases hb : IsUnit b
      · rw [dite_eq_left (ha.mul hb), dite_eq_left ha, dite_eq_left hb, ← map_mul,
          ← Units.val_mul, ← map_mul, IsUnit.unit_mul]
      · rw [dite_eq_right (fun h ↦ hb (isUnit_of_mul_isUnit_right h)), dite_eq_right hb, mul_zero]
    · rw [dite_eq_right (fun h ↦ ha (isUnit_of_mul_isUnit_left h)), dite_eq_right ha, zero_mul]

/-- The generalised index of a finite idele is the absolute norm of its fractional ideal. -/
@[simp]
theorem genIndex_units (t : 𝔸ᶠ[K]ˣ) :
    genIndex K t = FractionalIdeal.absNorm (toFractionalIdeal t : FractionalIdeal (𝓞 K)⁰ K) := by
  simp only [genIndex, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, dite_eq_left t.isUnit,
    IsUnit.unit_of_val_units]

/-- The generalised index of a finite idele {lean}`t` is the inverse of its norm,
$`[t] = \|t\|^{-1} = \left(\prod_v \|t_v\|\right)^{-1}`. -/
theorem genIndex_units_eq_inv_norm (t : 𝔸ᶠ[K]ˣ) :
    (genIndex K t : ℝ) = ‖(t : 𝔸ᶠ[K])‖⁻¹ := by
  have hnorm (v : HeightOneSpectrum (𝓞 K)) :
      ‖(t : 𝔸ᶠ[K]) v‖ = ((Nat.card (𝓞 K ⧸ v.asIdeal) : ℝ) ^ adicOrd t v)⁻¹ := by
    rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v (coe_units_apply_ne_zero t v),
      adicOrd_def, zpow_neg, inv_inv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [FiniteAdeleRing.norm_eq_finprod_of_unit, genIndex_units,
    ← FractionalIdeal.finprod_zpow_count_units_eq_absNorm (toFractionalIdeal t),
    ← Rat.coe_castHom,
    map_finprod (Rat.castHom ℝ) (FractionalIdeal.hasFiniteMulSupport_zpow_count _ _),
    finprod_congr hnorm, finprod_inv_distrib, inv_inv]
  simp

/-- The generalised index of a finite adele that is not a unit is $`0`. -/
theorem genIndex_of_not_isUnit {a : 𝔸ᶠ[K]} (ha : ¬ IsUnit a) : genIndex K a = 0 := by
  simp only [genIndex, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, dite_eq_right ha]

/-- The generalised index of a finite idele is positive. -/
theorem genIndex_units_pos (t : 𝔸ᶠ[K]ˣ) : 0 < genIndex K t := by
  rw [genIndex_units]
  refine (FractionalIdeal.absNorm_nonneg _).lt_of_ne' fun h ↦ ?_
  exact (toFractionalIdeal t).ne_zero (FractionalIdeal.absNorm_eq_zero_iff.1 h)

/-- The generalised index is nonnegative. -/
theorem genIndex_nonneg (a : 𝔸ᶠ[K]) : 0 ≤ genIndex K a := by
  by_cases ha : IsUnit a
  · exact (genIndex_units_pos ha.unit).le
  · exact (genIndex_of_not_isUnit ha).ge

/-- The generalised index of a finite adele vanishes exactly when it is not a unit. -/
theorem genIndex_eq_zero_iff {a : 𝔸ᶠ[K]} : genIndex K a = 0 ↔ ¬ IsUnit a :=
  ⟨fun h ha ↦ (genIndex_units_pos ha.unit).ne' h, genIndex_of_not_isUnit⟩

/-- The generalised index of the diagonal image of $`x \in K` is $`|N_{K/\mathbb{Q}} x|`. -/
@[simp]
theorem genIndex_algebraMap (x : K) : genIndex K (algebraMap K 𝔸ᶠ[K] x) = |Algebra.norm ℚ x| := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have h := genIndex_units (unitEmbedding (𝓞 K) K (Units.mk0 x hx))
  rw [toFractionalIdeal_unitEmbedding, coe_toPrincipalIdeal, Units.val_mk0,
    FractionalIdeal.absNorm_span_singleton] at h
  exact h

/-- Let {lean}`g` be an integral finite adele that is a unit of the finite adeles. Its generalised
index is the index $`[\hat{O} : g\hat{O}]` of the ideal it generates in the integral finite adeles
{forward_lean}`Ô`. -/
theorem genIndex_eq_cardQuot {g : integralAdeles (𝓞 K) K} (hg : IsUnit (g : 𝔸ᶠ[K])) :
    genIndex K g = (Ideal.span {g}).cardQuot := by
  obtain ⟨N, hN⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1
    ((toFractionalIdeal_le_one_iff hg.unit).2 g.property)
  have hN0 : N ≠ ⊥ := by
    rintro rfl
    exact (toFractionalIdeal hg.unit).ne_zero (by rw [← hN, FractionalIdeal.coeIdeal_bot])
  have ht : toFractionalIdeal hg.unit =
      FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN0⟩ :=
    Units.ext (by rw [FractionalIdeal.coe_mk0, hN])
  have h_span : Ideal.span {g} = completedIdeal K N := by
    rw [completedIdeal_eq_span_singleton hN0 ht]
    exact congrArg (fun y ↦ Ideal.span {y}) (Subtype.ext hg.unit_spec.symm)
  calc genIndex K g
    _ = FractionalIdeal.absNorm (N : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [hN, ← genIndex_units, IsUnit.unit_spec]
    _ = Nat.card (𝓞 K ⧸ N) := by
      rw [FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    _ = (Ideal.span {g}).cardQuot := by
      rw [h_span, cardQuot_completedIdeal K hN0, Submodule.cardQuot_apply]

/-- An integral finite adele {lean}`g` that is a unit of $`\mathbb{A}_f` generates an ideal of
finite index in {forward_lean}`Ô`: the index is the generalised index of {lean}`g`
({name}`genIndex_eq_cardQuot`), which is not zero. -/
theorem cardQuot_span_singleton_ne_zero {g : integralAdeles (𝓞 K) K} (hg : IsUnit (g : 𝔸ᶠ[K])) :
    (Ideal.span {g}).cardQuot ≠ 0 := by
  have h := genIndex_eq_zero_iff.not.2 (not_not.2 hg)
  rw [genIndex_eq_cardQuot hg] at h
  exact_mod_cast h

/-- If an integral finite idele belongs to a completed ideal, its index is at least the
absolute norm of that ideal. -/
theorem absNorm_le_genIndex_of_mem_completedIdeal {I : Ideal (𝓞 K)}
    {a : integralAdeles (𝓞 K) K} (ha : IsUnit (a : 𝔸ᶠ[K])) (h : a ∈ completedIdeal K I) :
    (Ideal.absNorm I : ℚ) ≤ genIndex K a := by
  by_cases hI : I = ⊥
  · simpa [hI] using genIndex_nonneg (a : 𝔸ᶠ[K])
  have hle : Ideal.span {a} ≤ completedIdeal K I := (Ideal.span_singleton_le_iff_mem _).mpr h
  have hdvd : (completedIdeal K I).cardQuot ∣ (Ideal.span {a}).cardQuot := by
    rw [Submodule.cardQuot, Submodule.cardQuot]
    exact AddSubgroup.index_dvd_of_le ((Submodule.toAddSubgroup_le _ _).mpr hle)
  rw [genIndex_eq_cardQuot ha, Ideal.absNorm_apply, ← cardQuot_completedIdeal K hI]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (cardQuot_span_singleton_ne_zero ha)) hdvd

/-- The generalised index is invariant under a ring automorphism {lean}`σ` of the finite adeles that
preserves the integral finite adeles. -/
theorem genIndex_map (σ : 𝔸ᶠ[K] ≃+* 𝔸ᶠ[K])
    (hσ : ∀ x, σ x ∈ integralAdeles (𝓞 K) K ↔ x ∈ integralAdeles (𝓞 K) K) (a : 𝔸ᶠ[K]) :
    genIndex K (σ a) = genIndex K a := by
  by_cases ha : IsUnit a
  swap
  · rw [genIndex_of_not_isUnit ha, genIndex_of_not_isUnit (by rwa [isUnit_map_iff])]
  -- Reduce to an integral multiple `m a`, on which the index is that of an ideal of `Ô`.
  obtain ⟨m, hm, hma⟩ := exists_natCast_mul_mem_integralAdeles a
  have hm' : IsUnit (m : 𝔸ᶠ[K]) := by
    simpa using (Nat.cast_ne_zero.2 hm : (m : K) ≠ 0).isUnit.map (algebraMap K 𝔸ᶠ[K])
  let τ := σ.restrict (integralAdeles (𝓞 K) K) (integralAdeles (𝓞 K) K) fun x ↦ (hσ x).symm
  have h_int : genIndex K (σ ((m : 𝔸ᶠ[K]) * a)) = genIndex K ((m : 𝔸ᶠ[K]) * a) := by
    have h₁ := genIndex_eq_cardQuot (g := τ ⟨_, hma⟩) ((isUnit_map_iff σ _).2 (hm'.mul ha))
    have h₂ := genIndex_eq_cardQuot (g := ⟨_, hma⟩) (hm'.mul ha)
    rw [← Set.image_singleton, ← RingHom.coe_coe τ, ← Ideal.map_span,
      Ideal.cardQuot_map_of_ringEquiv] at h₁
    exact h₁.trans h₂.symm
  rw [map_mul, map_natCast, map_mul, map_mul] at h_int
  exact mul_left_cancel₀ ((genIndex_units_pos hm'.unit).ne') h_int

/-- A square matrix {lean}`U` over the integral finite adeles with a right inverse over the integral
finite adeles has a determinant of generalised index $`1`. -/
theorem genIndex_det_map_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n (integralAdeles (𝓞 K) K)} (h : U * V = 1) :
    genIndex K (U.map (algebraMap (integralAdeles (𝓞 K) K) 𝔸ᶠ[K])).det = 1 := by
  have h_unit : IsUnit U.det := .of_mul_eq_one V.det (by rw [← Matrix.det_mul, h, Matrix.det_one])
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Subalgebra.algebraMap_apply,
    genIndex_eq_cardQuot (h_unit.map (algebraMap (integralAdeles (𝓞 K) K) 𝔸ᶠ[K])),
    Ideal.span_singleton_eq_top.2 h_unit, Submodule.cardQuot_top, Nat.cast_one]

/-- A square matrix {lean}`M` over $`\mathbb{A}_f` with entries in {forward_lean}`Ô` and a right
inverse with entries in {forward_lean}`Ô` has a determinant of generalised index $`1`:
{name}`genIndex_det_map_eq_one` in $`\mathbb{A}_f` coordinates. -/
theorem genIndex_det_eq_one_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {M M' : Matrix n n 𝔸ᶠ[K]} (hM : ∀ i j, M i j ∈ integralAdeles (𝓞 K) K)
    (hM' : ∀ i j, M' i j ∈ integralAdeles (𝓞 K) K) (h : M * M' = 1) : genIndex K M.det = 1 := by
  obtain ⟨U, rfl⟩ := Subalgebra.exists_map_algebraMap_eq hM
  obtain ⟨V, rfl⟩ := Subalgebra.exists_map_algebraMap_eq hM'
  refine genIndex_det_map_eq_one (V := V) (Matrix.map_injective
    (FaithfulSMul.algebraMap_injective (integralAdeles (𝓞 K) K) 𝔸ᶠ[K]) ?_)
  dsimp only
  rw [Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]

/-- The image in $`\operatorname{GL}_n(\mathbb{A}_f)` of a matrix
$`k \in \operatorname{GL}_n(\hat{O})` has a determinant of generalised index $`1`.
-/
theorem genIndex_det_map_val_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    (k : GL n (integralAdeles (𝓞 K) K)) :
    genIndex K (Matrix.GeneralLinearGroup.map (integralAdeles (𝓞 K) K).val.toRingHom k :
      Matrix n n 𝔸ᶠ[K]).det = 1 :=
  genIndex_det_eq_one_of_mul_eq_one
    (M' := Matrix.GeneralLinearGroup.map (integralAdeles (𝓞 K) K).val.toRingHom k⁻¹)
    (Subalgebra.mem_matrix.1 (Matrix.GeneralLinearGroup.coe_map_val_mem_matrix _))
    (Subalgebra.mem_matrix.1 (Matrix.GeneralLinearGroup.coe_map_val_mem_matrix _))
    (by rw [← Units.val_mul, Matrix.GeneralLinearGroup.map_mul_map_inv, Units.val_one])

end NumberField.FiniteAdeleRing

namespace TauCeti.GlobalNumberFields

open IsDedekindDomain NumberField NumberField.FiniteAdeleRing
open scoped NumberField.AdeleRing

variable {K : Type*} [Field K] [NumberField K]

/-- The norm of the idele class with finite part {lean}`x` and infinite part $`1` is $`[x]^{-1}`,
where $`[x] = |x|^{-1}` is the generalised index of {lean}`x`. -/
theorem coe_ideleClassNorm_ofFiniteIdele (x : 𝔸ᶠ[K]ˣ) :
    (((ideleClassNorm (IdeleGroup.ofFiniteIdele (𝓞 K) K x : IdeleClassGroup (𝓞 K) K) : NNReal) :
      ℝ)) = (genIndex K (x : 𝔸ᶠ[K]) : ℝ)⁻¹ := by
  rw [ideleClassNorm_mk, coe_ideleNorm_ofFiniteIdele, genIndex_units_eq_inv_norm, inv_inv]

end TauCeti.GlobalNumberFields
