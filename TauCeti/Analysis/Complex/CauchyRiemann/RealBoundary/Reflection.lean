/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Complex.Wirtinger.RealBoundary.Reflection
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Comparison
import TauCeti.Analysis.Complex.Wirtinger.Regularity
import TauCeti.Analysis.Complex.Wirtinger.Similarity.Examples
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear Cauchy–Riemann equations with a real boundary condition: reflection

Let $`F` be a complex normed space whose real structure is its {name}`star` operation, so that
$`x : F` is real when $`\operatorname{star}(x) = x`. A solution $`\xi` of the linear Cauchy–Riemann
equation $`\partial_s \xi + i \partial_t \xi + C(z) \xi = 0` on the closed upper part
$`\Omega \cap \{0 \le \operatorname{im}\}` of a conjugation-invariant open set $`\Omega`, real on
the real axis, is reflected to a solution on all of $`\Omega`: the reflection
{name}`TauCeti.starSchwarzReflection` of $`\xi` ($`\xi z` on $`0 \le im`,
$`\operatorname{star}(\xi(\operatorname{conj}(z)))` below) solves the same kind of equation with the
reflected coefficient {forward}`TauCeti.starSchwarzReflectionCoeff` of $`C`, which is $`C(z)` on
$`0 \le im` and $`\operatorname{star} \circ C(\operatorname{conj}(z)) \circ \operatorname{star}`
below. This is the reflection step of the boundary version of the similarity principle and unique
continuation, in the model where the structure is $`i` everywhere.

The weak equation on the half-plane part is
{name}`TauCeti.HasWeakConjWirtingerDerivRealBoundaryOn` for $`\Omega`, $`\xi` and
$`z \mapsto -(2)^{-1} \cdot C(z)(\xi(z))`, the weak
form of $`\bar\partial \xi = -C \xi / 2` with the real boundary condition encoded by the test
functions; in McDuff–Salamon's normalization $`\partial_s + i \partial_t = 2 \bar\partial` this is
$`\partial_s \xi + i \partial_t \xi + C \xi = 0`.

## Main results

* {forward}`TauCeti.starSchwarzReflectionCoeff`: the reflected coefficient field, and
  {forward}`TauCeti.starSchwarzReflection_clm_apply`, the pointwise identity
  $`R(C \xi) = (R C)(R \xi)`.
* {forward}`TauCeti.MemLpLoc.starSchwarzReflectionCoeff`: a coefficient field locally $`L^p` up to
  the boundary reflects to one locally $`L^p` on the doubled domain.
* {forward (full := TauCeti.HasWeakConjWirtingerDerivRealBoundaryOn.hasWeakConjWirtingerDerivOn_starSchwarzReflectionCoeff)}`HasWeakConjWirtingerDerivRealBoundaryOn.hasWeakConjWirtingerDerivOn_starSchwarzReflectionCoeff`:
  the reflection of a solution solves the reflected weak equation on $`\Omega`.
* {forward (full := TauCeti.HasWeakConjWirtingerDerivRealBoundaryOn.isWeakLinearCauchyRiemannOn_starSchwarzReflection)}`HasWeakConjWirtingerDerivRealBoundaryOn.isWeakLinearCauchyRiemannOn_starSchwarzReflection`:
  for $`1 < p < \infty` and finite-dimensional $`F`, a continuous solution real on the axis with
  coefficient locally $`L^p` up to the boundary reflects to a weak solution
  $`\operatorname{IsWeakLinearCauchyRiemannOn}(p, \Omega, z \mapsto I \cdot \operatorname{id}, R C, R \xi)`
  on $`\Omega`.
* Checks: the reflected coefficient of $`0` is $`0` and the reflection of $`z` solves the reflected
  equation; the constant real coefficient $`2` and $`z e^{-\operatorname{conj}(z)}` are fixed by the
  reflections, and the reflection of $`z e^{-\operatorname{conj}(z)}` solves the reflected equation;
  the constant coefficient $`i` is reflected to $`-i` below the axis, so the coefficient is
  genuinely conjugated.

The general facts about the reflection used here are in
{module}`TauCeti.Analysis.Complex.Conformal.Reflection.Basic` and
{module}`TauCeti.Analysis.Complex.Wirtinger.RealBoundary.Reflection`: continuity of the reflection
({name}`TauCeti.continuousOn_starSchwarzReflection_of_symmetric`), local $`L^p` bounds on the
doubled domain ({name}`TauCeti.MemLpLoc.starSchwarzReflection`), and the transfer of zeros
({name}`TauCeti.eqOn_starSchwarzReflection_of_subset_im_nonneg`) and of vanishing order
({name}`TauCeti.isBigO_starSchwarzReflection_sub_pow`) from the closed upper half-plane, so that the
interior unique continuation theorems apply to the reflected solution.

Only the structure $`i` is treated here. A variable structure anticommuting with the real structure
on the axis, such as one equal to $`i` there, is reflected directly in
{module -checked}`TauCeti.Analysis.Complex.CauchyRiemann.RealBoundary.VariableStructure`, for
solutions with derivatives locally $`L^p` up to the axis.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications *52*, 2012, Section 2.3 and Appendix B.4.
-/

public noncomputable section

open Complex MeasureTheory TopologicalSpace Set
open scoped ComplexConjugate ENNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F]

section Real

variable [NormedSpace ℝ F] [StarAddMonoid F] [StarModule ℝ F] [ContinuousStar F]

/-! ### The reflected coefficient -/

/-- The reflection of a field of real-linear endomorphisms across the real axis: {lean}`C z` on the
closed upper half-plane and {lean}`star ∘ C (conj z) ∘ star` below it. It is the coefficient of the
reflected equation, by {forward}`TauCeti.starSchwarzReflection_clm_apply`. -/
def starSchwarzReflectionCoeff (C : ℂ → F →L[ℝ] F) (z : ℂ) : F →L[ℝ] F :=
  if 0 ≤ z.im then C z else (starL' ℝ : F ≃L[ℝ] F).arrowCongr (starL' ℝ) (C (conj z))

variable {C : ℂ → F →L[ℝ] F}

/-- The reflected coefficient is the explicit upper/lower half-plane witness. -/
theorem starSchwarzReflectionCoeff_def (C : ℂ → F →L[ℝ] F) (z : ℂ) :
    starSchwarzReflectionCoeff C z =
      if 0 ≤ z.im then C z else (starL' ℝ : F ≃L[ℝ] F).arrowCongr (starL' ℝ) (C (conj z)) := by
  rw [starSchwarzReflectionCoeff]

@[simp]
theorem starSchwarzReflectionCoeff_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) :
    starSchwarzReflectionCoeff C z = C z := ite_eq_left_iff.2 fun h ↦ (h hz).elim

@[simp]
theorem starSchwarzReflectionCoeff_apply_of_im_neg {z : ℂ} (hz : z.im < 0) (x : F) :
    starSchwarzReflectionCoeff C z x = star (C (conj z) (star x)) := by
  simp [starSchwarzReflectionCoeff, hz.not_ge]

/-- *The reflected equation, pointwise.* Reflecting {lean}`fun z ↦ C z (ξ z)` is applying the
reflected coefficient to the reflected function. -/
theorem starSchwarzReflection_clm_apply (C : ℂ → F →L[ℝ] F) (ξ : ℂ → F) :
    starSchwarzReflection (fun z ↦ C z (ξ z)) =
      fun z ↦ starSchwarzReflectionCoeff C z (starSchwarzReflection ξ z) := by
  funext z
  by_cases hz : 0 ≤ z.im
  · simp [hz]
  · simp [not_le.1 hz]

/-- The reflection of a coefficient field locally $`L^p` up to the boundary is locally $`L^p` on the
doubled domain. -/
theorem MemLpLoc.starSchwarzReflectionCoeff {p : ℝ≥0∞} {Ω : Set ℂ}
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hC : MemLpLoc p (Ω ∩ {z | 0 ≤ z.im}) C) :
    MemLpLoc p Ω (starSchwarzReflectionCoeff C) := by
  rw [funext (starSchwarzReflectionCoeff_def C)]
  simpa only [ContinuousLinearEquiv.coe_coe] using
    hC.ite_conj hΩ ((starL' ℝ : F ≃L[ℝ] F).arrowCongr (starL' ℝ)).toContinuousLinearMap

end Real

/-! ### The reflected equation -/

section Complex

variable [NormedSpace ℂ F] [StarAddMonoid F] [StarModule ℂ F] [ContinuousStar F]
  {C : ℂ → F →L[ℝ] F} {ξ : ℂ → F}

namespace HasWeakConjWirtingerDerivRealBoundaryOn

/-- *The reflected weak equation.* Let {lean}`Ω` be conjugation invariant and let {lean}`ξ` solve
$`\partial_s \xi + i \partial_t \xi + C(z) \xi = 0` weakly on
$`\Omega \cap \{0 \le \operatorname{im}\}` with the real boundary condition. Then the reflection
$`R \xi` weakly solves $`\partial_s(R \xi) + i \partial_t(R \xi) + (R C)(R \xi) = 0` on all of
{lean}`Ω`, in the form $`\bar\partial (R \xi) = \tfrac{1}{2} (-(R C)(R \xi))` consumed by the
interior similarity principle. -/
theorem hasWeakConjWirtingerDerivOn_starSchwarzReflectionCoeff
    {Ω : Opens ℂ} (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    (h : HasWeakConjWirtingerDerivRealBoundaryOn Ω ξ fun z ↦ -(2 : ℂ)⁻¹ • C z (ξ z)) :
    HasWeakConjWirtingerDerivOn volume Ω (starSchwarzReflection ξ)
      (fun z ↦ (2 : ℂ)⁻¹ • -starSchwarzReflectionCoeff C z (starSchwarzReflection ξ z)) := by
  -- The normalizing factor `-1/2` is real, so it commutes with the reflection.
  have hs (x : F) : -(2 : ℂ)⁻¹ • x = (-(2 : ℝ)⁻¹) • x := by
    rw [← Complex.coe_smul]
    norm_num
  have hw := h.hasWeakConjWirtingerDerivOn_starSchwarzReflection hΩ
  simp only [hs, starSchwarzReflection_const_smul, starSchwarzReflection_clm_apply] at hw
  simpa only [smul_neg, ← neg_smul, hs] using hw

end HasWeakConjWirtingerDerivRealBoundaryOn

/-- *Reflection of the linear Cauchy–Riemann equation with a real boundary condition.* Let
$`1 < p < \infty`, let {lean}`F` be finite-dimensional, let {lean}`Ω` be conjugation invariant, and
let {lean}`ξ` be continuous on $`\Omega \cap \{0 \le \operatorname{im}\}` and real on
$`\Omega \cap \mathbb{R}`, solving $`\partial_s \xi + i \partial_t \xi + C(z) \xi = 0` weakly on
$`\Omega \cap \{0 \le \operatorname{im}\}` with the real boundary condition, for a coefficient field
{lean}`C` locally $`L^p` up to the boundary. Then the reflection of {lean}`ξ` is a weak solution on
all of {lean}`Ω` of the same equation with the reflected coefficient field. -/
theorem HasWeakConjWirtingerDerivRealBoundaryOn.isWeakLinearCauchyRiemannOn_starSchwarzReflection
    [FiniteDimensional ℂ F] {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) {Ω : Opens ℂ}
    (hΩ : MapsTo (starRingEnd ℂ) Ω Ω) (hC : MemLpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) C)
    (hξc : ContinuousOn ξ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hξr : ∀ x : ℝ, (x : ℂ) ∈ Ω → star (ξ x) = ξ x)
    (h : HasWeakConjWirtingerDerivRealBoundaryOn Ω ξ fun z ↦ -(2 : ℂ)⁻¹ • C z (ξ z)) :
    IsWeakLinearCauchyRiemannOn p Ω (fun _ ↦ I • ContinuousLinearMap.id ℝ F)
      (starSchwarzReflectionCoeff C) (starSchwarzReflection ξ) := by
  have hc := continuousOn_starSchwarzReflection_of_symmetric hΩ hξc hξr
  have hw := h.hasWeakConjWirtingerDerivOn_starSchwarzReflectionCoeff hΩ
  have hf : MemLpLoc p Ω
      (fun z ↦ (2 : ℂ)⁻¹ • -starSchwarzReflectionCoeff C z (starSchwarzReflection ξ z)) := by
    -- The factor `1/2` is real.
    convert ((hC.starSchwarzReflectionCoeff hΩ).clm_apply_continuousOn hc).neg.const_smul
      ((2 : ℝ)⁻¹) using 2 with z
    rw [Pi.smul_apply, Pi.neg_apply, ← Complex.coe_smul]
    norm_num
  exact isWeakCauchyRiemannOn_I_smul_id_iff.2 ⟨hc, hw.memWkpLoc_one hp hp_top hc.memLpLoc hf, hw⟩

end Complex

/-! ### Checks -/

section Real

variable [NormedSpace ℝ F] [StarAddMonoid F] [StarModule ℝ F] [ContinuousStar F]

@[simp]
theorem starSchwarzReflectionCoeff_zero :
    starSchwarzReflectionCoeff (0 : ℂ → F →L[ℝ] F) = 0 := by
  funext z
  by_cases hz : 0 ≤ z.im
  · simp [hz]
  · ext x
    simp [not_le.1 hz]

/-- *Check.* A constant real multiple of the identity is its own reflected coefficient. -/
theorem starSchwarzReflectionCoeff_const_real_smul_id (c : ℝ) :
    starSchwarzReflectionCoeff (fun _ ↦ c • ContinuousLinearMap.id ℝ F) =
      fun _ ↦ c • ContinuousLinearMap.id ℝ F := by
  funext z
  by_cases hz : 0 ≤ z.im
  · simp [hz]
  · ext x
    simp [not_le.1 hz, star_smul]

end Real

/-- *Check.* For $`C = 0` the reflected equation is $`\bar\partial = 0`, solved by the reflection of
the real-boundary solution $`z`, which is $`z` itself. -/
theorem isWeakLinearCauchyRiemannOn_starSchwarzReflection_id {p : ℝ≥0∞} {Ω : Opens ℂ} :
    IsWeakLinearCauchyRiemannOn p Ω (fun _ ↦ I • ContinuousLinearMap.id ℝ ℂ)
      (starSchwarzReflectionCoeff 0) (starSchwarzReflection id) := by
  rw [starSchwarzReflectionCoeff_zero, starSchwarzReflection_id]
  exact isWeakCauchyRiemannOn_of_contDiffOn contDiff_id.contDiffOn fun z _ ↦ by simp

/-- *Check.* The constant coefficient $`i` is reflected to $`-i` below the axis: the reflected
coefficient is the conjugate, not the even reflection. -/
theorem starSchwarzReflectionCoeff_const_I_smul_id_of_im_neg [NormedSpace ℂ F] [StarAddMonoid F]
    [StarModule ℂ F] [ContinuousStar F] {z : ℂ} (hz : z.im < 0) :
    starSchwarzReflectionCoeff (fun _ ↦ I • ContinuousLinearMap.id ℝ F) z =
      -(I • ContinuousLinearMap.id ℝ F) := by
  ext x
  simp [hz, star_smul]

/-- *Check.* The solution $`z e^{-\operatorname{conj}(z)}` of
$`\partial_s \xi + i \partial_t \xi + 2\xi = 0`, which is real on the real axis, is its own
reflection. -/
theorem starSchwarzReflection_mul_cexp_neg_conj :
    starSchwarzReflection (fun z : ℂ ↦ z * cexp (-conj z)) = fun z ↦ z * cexp (-conj z) := by
  funext z
  by_cases hz : 0 ≤ z.im
  · rw [starSchwarzReflection_of_im_nonneg hz]
  · rw [starSchwarzReflection_of_im_neg (not_le.1 hz), Complex.star_def, map_mul,
      ← Complex.exp_conj, map_neg, conj_conj]

/-- *Check.* With the nonzero coefficient $`C = 2`, the reflection of the real-boundary solution
$`z e^{-\operatorname{conj}(z)}` solves the reflected equation
$`\partial_s \xi + i \partial_t \xi + 2\xi = 0` on every open set. -/
theorem isWeakLinearCauchyRiemannOn_starSchwarzReflection_mul_cexp_neg_conj {p : ℝ≥0∞}
    {Ω : Opens ℂ} :
    IsWeakLinearCauchyRiemannOn p Ω (fun _ ↦ I • ContinuousLinearMap.id ℝ ℂ)
      (starSchwarzReflectionCoeff fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℂ)
      (starSchwarzReflection fun z : ℂ ↦ z * cexp (-conj z)) := by
  rw [starSchwarzReflectionCoeff_const_real_smul_id, starSchwarzReflection_mul_cexp_neg_conj]
  have hd : ContDiff ℝ 1 fun z : ℂ ↦ z * cexp (-conj z) := by
    simpa only [Complex.conjCLE_apply, id_eq] using contDiff_id.mul conjCLE.contDiff.neg.cexp
  refine isWeakCauchyRiemannOn_of_contDiffOn hd.contDiffOn fun z _ ↦ ?_
  have := fderiv_mul_cexp_neg_conj_add_eq_zero z
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  linear_combination this

end TauCeti
