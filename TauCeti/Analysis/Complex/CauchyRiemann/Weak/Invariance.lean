/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.MeasureTheory.Function.Jacobian
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariance of the planar weak Cauchy–Riemann equation

The weak equation $`\operatorname{IsWeakCauchyRiemannOn}(p, U, J, \eta, u)`, that is
$`\partial_s u + J(z, u)\, \partial_t u = \eta(z, u)` almost everywhere, is invariant under
biholomorphic changes of the domain variable and under real-linear isomorphisms of the target, with
$`J` and $`\eta` transported.

For a holomorphic map $`\varphi` with nonvanishing derivative $`\varphi' = a + b i`, the weak
derivative of $`u \circ \varphi` is $`D(\varphi z) \circ (\varphi' \cdot)`, so it sends $`1` to
$`a D(1) + b D(i)` and $`i` to $`a D(i) - b D(1)`. Hence
$`\partial_s(u \circ \varphi) + J \partial_t(u \circ \varphi) = a (D(1) + J D(i)) + b (D(i) - J D(1))`,
and when $`J^2 = -1` the second bracket is $`-J \eta`
({name}`ContinuousLinearMap.add_apply_eq_iff_sub_apply_eq_neg_apply`). The pulled back map solves
the equation with the same field $`J \circ \varphi` and the inhomogeneous term
$`a \eta(\varphi z, x) - b J(\varphi z, x) \eta(\varphi z, x)`. In invariant form the equation says
that the $`J`-antilinear part $`\tfrac{1}{2} (du + J\, du\, j)` of $`du` is a given $`J`-antilinear
one-form $`\nu` (McDuff–Salamon, Section 3.1), and since $`j \partial_s = \partial_t`, the term
$`\eta` is the coordinate form of $`2\nu(\partial_s)`. The antilinear part of $`d(u \circ \varphi)`
is $`\nu \circ d\varphi` and $`d\varphi\, \partial_s = a \partial_s + b \partial_t`, so the new term
is the coordinate form of $`2\nu(d\varphi\, \partial_s)`. For $`\eta = 0` the equation is unchanged,
and for real dilations $`z \mapsto c z + b` the term is simply scaled by $`c`, with no hypothesis on
$`J`.

Almost-everywhere identities are transported along $`\varphi` with
{name}`MeasureTheory.ae_restrict_comp_of_differentiableOn`, a consequence of the change of variables
formula
{name (full := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar)}`map_withDensity_abs_det_fderiv_eq_addHaar`:
the image of the Lebesgue measure under a map with invertible derivative has a density, so preimages
of null sets are null.

## Main results

* {forward}`TauCeti.IsWeakCauchyRiemannOn.comp_differentiableOn`: invariance under a holomorphic
  map, injective with nonvanishing derivative, between arbitrary sets $`U \to U'` (half-discs
  allowed), holomorphic on an open neighbourhood of $`U`;
  {forward (full := TauCeti.IsWeakCauchyRiemannOn.comp_differentiableOn_of_isOpen)}`comp_differentiableOn_of_isOpen`
  is the open form.
* {forward}`TauCeti.isWeakCauchyRiemannOn_image_iff_comp_openPartialHomeomorph`: for a holomorphic
  open partial homeomorphism $`\varphi`, the invariance is an equivalence, since the inverse is
  holomorphic with derivative $`1 / \varphi'`
  ({name}`OpenPartialHomeomorph.hasDerivAt_symm_of_differentiableOn`) and, when $`J^2 = -1`, the map
  $`a + b i \mapsto a - b J` is multiplicative ({name}`TauCeti.re_smul_sub_im_smul_apply_mul`), so
  the two transformations of $`\eta` compose to multiplication by
  $`\varphi'(z) \cdot (1 / \varphi'(z)) = 1`.
* {forward}`TauCeti.IsWeakCauchyRiemannOn.comp_differentiableOn_homogeneous`: the homogeneous
  equation is invariant.
* {forward}`TauCeti.IsWeakCauchyRiemannOn.comp_real_mul_add`: real dilations and translations, with
  the inhomogeneous term scaled, for every field $`J`.
* {forward}`ContinuousLinearEquiv.isWeakCauchyRiemannOn_comp_iff`: transport along a real-linear
  isomorphism $`A`, a continuous $`\mathbb{R}`-linear equivalence ({name}`ContinuousLinearEquiv`)
  from $`V` to $`W` of the target, $`u \mapsto A \circ u`, $`J \mapsto A J A^{-1}`,
  $`\eta \mapsto A \eta(z, A^{-1} x)`.
* Examples: the dilation $`z \mapsto 2 z` doubles the inhomogeneous term, and the rotation
  $`z \mapsto i z` carries the solution $`\operatorname{conj}(z)` of
  $`\partial_s u + i \partial_t u = 2` to the solution $`z \mapsto \operatorname{conj}(i z)` of
  $`\partial_s u + i \partial_t u = -2 i`, which pins the sign of the $`J \eta` term.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Sections 2.2 and 3.1.
-/

public noncomputable section

open Complex MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {p : ENNReal} {U U' O : Set ℂ} {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V}
  {u : ℂ → V} {φ : ℂ → ℂ}

/-! ### Changes of the domain variable -/

/-- The data of a weak solution pulled back along a $`C^1` change of variables, with the equation
still evaluated at the image point. -/
private theorem IsWeakCauchyRiemannOn.exists_comp (h : IsWeakCauchyRiemannOn p U' J η u)
    (hO : IsOpen O) (hφ : ContDiffOn ℝ 1 φ O) (hUO : U ⊆ O) (hinj : InjOn φ U)
    (hdet : ∀ z ∈ U, (fderiv ℝ φ z).det ≠ 0) (hmaps : MapsTo φ U U') :
    ContinuousOn (fun z => u (φ z)) U ∧ MemLpLoc p U (fun z => u (φ z)) ∧
      ∃ D : ℂ → ℂ →L[ℝ] V,
        HasWeakFDerivOn volume (Opens.interior U) (fun z => u (φ z))
          (fun z => (D (φ z)).comp (fderiv ℝ φ z)) ∧
        MemLpLoc p U (fun z => (D (φ z)).comp (fderiv ℝ φ z)) ∧
        ∀ᵐ z ∂volume.restrict (interior U),
          D (φ z) 1 + J (φ z) (u (φ z)) (D (φ z) I) = η (φ z) (u (φ z)) := by
  obtain ⟨hc, hu, D, hD, hDp, hae⟩ := isWeakCauchyRiemannOn_iff.1 h
  have hφi : ContDiffOn ℝ 1 φ (interior U) := hφ.mono (interior_subset.trans hUO)
  have hdeti : ∀ z ∈ interior U, (fderiv ℝ φ z).det ≠ 0 := fun z hz =>
    hdet z (interior_subset hz)
  have hint : MapsTo φ (interior U) (interior U') :=
    hmaps.interior_of_contDiffOn (hφ.mono hUO) le_rfl fun z hz =>
      ⟨(fderiv ℝ φ z).toContinuousLinearEquivOfDetNeZero (hdeti z hz),
        ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _⟩
  exact ⟨hc.comp (hφ.continuousOn.mono hUO) hmaps,
    hu.comp_contDiffOn_diffeo hO hφ hdet hUO hmaps, D,
    hD.comp_contDiffOn_diffeo hφi hdeti (by simpa using hint),
    hDp.comp_fderiv_contDiffOn_diffeo hO hφ hdet hUO hmaps,
    ae_restrict_comp_of_differentiableOn volume isOpen_interior (hφi.differentiableOn one_ne_zero)
      (hinj.mono interior_subset) hdeti hint hae⟩

/-- *Invariance under biholomorphic changes of the domain variable.* Let {lean}`φ` be holomorphic on
an open neighbourhood {lean}`O` of {lean}`U`, injective with nonvanishing derivative on {lean}`U`
and mapping {lean}`U` into {lean}`U'`, and let $`J(\varphi z, u(\varphi z))` square to $`-1` on the
interior of {lean}`U`. If {lean}`u` is a weak solution on {lean}`U'`, then $`u \circ \varphi` is a
weak solution on {lean}`U` for the field $`J \circ \varphi` and the inhomogeneous term
$`a \eta(\varphi z, x) - b J(\varphi z, x) \eta(\varphi z, x)`, where $`\varphi'(z) = a + b i`. The
sets may reach their boundaries, as half-discs do. -/
theorem IsWeakCauchyRiemannOn.comp_differentiableOn (h : IsWeakCauchyRiemannOn p U' J η u)
    (hO : IsOpen O) (hφ : DifferentiableOn ℂ φ O) (hUO : U ⊆ O) (hinj : InjOn φ U)
    (hφ' : ∀ z ∈ U, deriv φ z ≠ 0) (hmaps : MapsTo φ U U')
    (hJ : ∀ z ∈ interior U, J (φ z) (u (φ z)) * J (φ z) (u (φ z)) = -1) :
    IsWeakCauchyRiemannOn p U (fun z => J (φ z))
      (fun z x => (deriv φ z).re • η (φ z) x - (deriv φ z).im • J (φ z) x (η (φ z) x))
      (fun z => u (φ z)) := by
  obtain ⟨hc, hu, D, hD, hDp, hae⟩ := h.exists_comp hO
    ((hφ.contDiffOn hO).restrict_scalars ℝ) hUO hinj
    (fun z hz => by
      simpa [(hφ.differentiableAt (hO.mem_nhds (hUO hz))).det_complexToReal_fderiv] using hφ' z hz)
    hmaps
  refine isWeakCauchyRiemannOn_iff.2 ⟨hc, hu, _, hD, hDp, ?_⟩
  filter_upwards [hae, self_mem_ae_restrict isOpen_interior.measurableSet] with z hz hzU
  have hd := hφ.differentiableAt (hO.mem_nhds (hUO (interior_subset hzU)))
  rw [hd.comp_fderiv_apply_one_add_apply_I, hz,
    ((ContinuousLinearMap.add_apply_eq_iff_sub_apply_eq_neg_apply (hJ z hzU)).1 hz), smul_neg,
    ← sub_eq_add_neg]

/-- *Invariance under biholomorphisms of open sets.* The form of
{name}`TauCeti.IsWeakCauchyRiemannOn.comp_differentiableOn` for open sets {lean}`Ω` and {lean}`Ω'`.
-/
theorem IsWeakCauchyRiemannOn.comp_differentiableOn_of_isOpen {Ω Ω' : Opens ℂ}
    (h : IsWeakCauchyRiemannOn p Ω' J η u) (hφ : DifferentiableOn ℂ φ Ω) (hinj : InjOn φ Ω)
    (hφ' : ∀ z ∈ (Ω : Set ℂ), deriv φ z ≠ 0) (hmaps : MapsTo φ Ω Ω')
    (hJ : ∀ z ∈ (Ω : Set ℂ), J (φ z) (u (φ z)) * J (φ z) (u (φ z)) = -1) :
    IsWeakCauchyRiemannOn p Ω (fun z => J (φ z))
      (fun z x => (deriv φ z).re • η (φ z) x - (deriv φ z).im • J (φ z) x (η (φ z) x))
      (fun z => u (φ z)) :=
  h.comp_differentiableOn Ω.isOpen hφ subset_rfl hinj hφ' hmaps fun z hz =>
    hJ z (interior_subset hz)

/-- *Invariance under a biholomorphic change of the domain chart, as an equivalence.* Let {lean}`φ`
be an open partial homeomorphism of $`\mathbb{C}`, holomorphic on its source, with
$`\varphi' = a + b i`, let {lean}`U` be a subset of its source, and let $`J(w, u(w))` square to
$`-1` on the interior of $`\varphi '' U`. Then {lean}`u` is a weak solution on $`\varphi '' U` if
and only if $`u \circ \varphi` is a weak solution on {lean}`U` for the field $`J \circ \varphi` and
the term $`a \eta(\varphi z, x) - b J(\varphi z, x) \eta(\varphi z, x)`. -/
theorem isWeakCauchyRiemannOn_image_iff_comp_openPartialHomeomorph
    {φ : OpenPartialHomeomorph ℂ ℂ} (hφ : DifferentiableOn ℂ φ φ.source) (hU : U ⊆ φ.source)
    (hJ : ∀ w ∈ interior (φ '' U), J w (u w) * J w (u w) = -1) :
    IsWeakCauchyRiemannOn p (φ '' U) J η u ↔
      IsWeakCauchyRiemannOn p U (fun z => J (φ z))
        (fun z x => (deriv φ z).re • η (φ z) x - (deriv φ z).im • J (φ z) x (η (φ z) x))
        (fun z => u (φ z)) := by
  have hφ' : ∀ z ∈ φ.source, deriv φ z ≠ 0 := fun z hz =>
    deriv_ne_zero_of_injOn hφ φ.open_source φ.injOn hz
  have hUt : φ '' U ⊆ φ.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact φ.map_source (hU hz)
  constructor
  · intro h
    refine h.comp_differentiableOn φ.open_source hφ hU (φ.injOn.mono hU)
      (fun z hz => hφ' z (hU hz)) (mapsTo_image _ _) fun z hz => hJ _ ?_
    exact interior_maximal (image_mono interior_subset)
      (φ.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hU)) ⟨z, hz, rfl⟩
  · intro h
    have hsd : ∀ {w}, w ∈ φ.target → HasDerivAt φ.symm (deriv φ (φ.symm w))⁻¹ w :=
      φ.hasDerivAt_symm_of_differentiableOn hφ
    have h₂ := h.comp_differentiableOn φ.open_target
      (fun w hw => (hsd hw).differentiableAt.differentiableWithinAt) hUt (φ.symm.injOn.mono hUt)
      (fun w hw => by
        rw [(hsd (hUt hw)).deriv]
        exact inv_ne_zero (hφ' _ (φ.map_target (hUt hw))))
      (by
        rintro _ ⟨z, hz, rfl⟩
        rwa [φ.left_inv (hU hz)])
      (fun w hw => by
        rw [φ.right_inv (hUt (interior_subset hw))]
        exact hJ w hw)
    have h₃ := h₂.congr (v := u) fun w hw => by
      simp only [φ.right_inv (hUt hw)]
    refine (isWeakCauchyRiemannOn_congr_ae ?_ ?_).1 h₃ <;>
      refine (ae_restrict_iff' measurableSet_interior).2 (.of_forall fun w hw => ?_)
    · simp only [φ.right_inv (hUt (interior_subset hw))]
    · have hwt := hUt (interior_subset hw)
      rw [(hsd hwt).deriv, φ.right_inv hwt,
        re_smul_sub_im_smul_apply_mul (fun y => by simpa using congr($(hJ w hw) y)),
        inv_mul_cancel₀ (hφ' _ (φ.map_target hwt)), one_re, one_im, one_smul, zero_smul,
        sub_zero]

/-- *The homogeneous equation is invariant* under biholomorphic changes of the domain variable,
with the field $`J \circ \varphi`. -/
theorem IsWeakCauchyRiemannOn.comp_differentiableOn_homogeneous
    (h : IsWeakCauchyRiemannOn p U' J (fun _ _ => 0) u) (hO : IsOpen O)
    (hφ : DifferentiableOn ℂ φ O) (hUO : U ⊆ O) (hinj : InjOn φ U)
    (hφ' : ∀ z ∈ U, deriv φ z ≠ 0) (hmaps : MapsTo φ U U')
    (hJ : ∀ z ∈ interior U, J (φ z) (u (φ z)) * J (φ z) (u (φ z)) = -1) :
    IsWeakCauchyRiemannOn p U (fun z => J (φ z)) (fun _ _ => 0) (fun z => u (φ z)) := by
  simpa using h.comp_differentiableOn hO hφ hUO hinj hφ' hmaps hJ

/-- *Real dilations and translations.* For $`c : \mathbb{R}` nonzero and $`b : \mathbb{C}` with
$`z \mapsto c z + b` mapping {lean}`U` into {lean}`U'`, a weak solution {lean}`u` on {lean}`U'`
pulls back to a weak solution on {lean}`U` with the field $`J(c z + b, \cdot)` and the inhomogeneous
term $`c \eta(c z + b, \cdot)`. No hypothesis on {lean}`J` is needed, since the derivative is real.
-/
theorem IsWeakCauchyRiemannOn.comp_real_mul_add (h : IsWeakCauchyRiemannOn p U' J η u) {c : ℝ}
    (hc : c ≠ 0) (b : ℂ) (hmaps : MapsTo (fun z => (c : ℂ) * z + b) U U') :
    IsWeakCauchyRiemannOn p U (fun z => J (c * z + b)) (fun z x => c • η (c * z + b) x)
      (fun z => u (c * z + b)) := by
  have hφ : Differentiable ℂ (fun z : ℂ => (c : ℂ) * z + b) :=
    (differentiable_id.const_mul _).add_const _
  have hderiv : ∀ z, deriv (fun z : ℂ => (c : ℂ) * z + b) z = c := fun z => by
    simp
  obtain ⟨hcU, hu, D, hD, hDp, hae⟩ := h.exists_comp isOpen_univ
    ((hφ.differentiableOn.contDiffOn isOpen_univ).restrict_scalars ℝ) (subset_univ U)
    (((add_left_injective b).comp (mul_right_injective₀ (ofReal_ne_zero.2 hc))).injOn)
    (fun z _ => by rw [(hφ z).det_complexToReal_fderiv, hderiv]; simpa using hc)
    hmaps
  refine isWeakCauchyRiemannOn_iff.2 ⟨hcU, hu, _, hD, hDp, ?_⟩
  filter_upwards [hae] with z hz
  rw [(hφ z).comp_fderiv_apply_one_add_apply_I, hz, hderiv]
  simp

/-! ### Changes of the target -/

/-- *Transport along a linear isomorphism of the target.* For {lean}`A : V ≃L[ℝ] W`, a weak solution
{lean}`u` for $`(J, \eta)` gives the weak solution $`A \circ u` for the conjugated field
$`A J(z, A^{-1} y) A^{-1}` and the inhomogeneous term $`A \eta(z, A^{-1} y)`, on any set {lean}`U`.
-/
theorem IsWeakCauchyRiemannOn.continuousLinearEquiv_comp (h : IsWeakCauchyRiemannOn p U J η u)
    (A : V ≃L[ℝ] W) :
    IsWeakCauchyRiemannOn p U
      (fun z y => (A : V →L[ℝ] W) ∘L J z (A.symm y) ∘L (A.symm : W →L[ℝ] V))
      (fun z y => A (η z (A.symm y))) (fun z => A (u z)) := by
  obtain ⟨hc, hu, D, hD, hDp, hae⟩ := isWeakCauchyRiemannOn_iff.1 h
  have := hD.completeSpace
  have : CompleteSpace W :=
    (completeSpace_congr (e := A.toLinearEquiv.toEquiv) A.isUniformEmbedding).1 ‹_›
  refine isWeakCauchyRiemannOn_iff.2 ⟨A.continuous.comp_continuousOn hc,
    hu.clm_comp (A : V →L[ℝ] W), fun z => (A : V →L[ℝ] W).comp (D z),
    by simpa using hD.clm_comp (A : V →L[ℝ] W),
    hDp.clm_comp (ContinuousLinearMap.compL ℝ ℂ V W (A : V →L[ℝ] W)), ?_⟩
  filter_upwards [hae] with z hz
  simp [← hz]

/-- *Invariance under linear isomorphisms of the target.* For {lean}`A : V ≃L[ℝ] W`, the map
$`A \circ u` solves the weak equation for the transported data $`A J(z, A^{-1} y) A^{-1}` and
$`A \eta(z, A^{-1} y)` exactly when {lean}`u` solves it for $`(J, \eta)`. -/
theorem _root_.ContinuousLinearEquiv.isWeakCauchyRiemannOn_comp_iff (A : V ≃L[ℝ] W) :
    IsWeakCauchyRiemannOn p U
        (fun z y => (A : V →L[ℝ] W) ∘L J z (A.symm y) ∘L (A.symm : W →L[ℝ] V))
        (fun z y => A (η z (A.symm y))) (fun z => A (u z)) ↔
      IsWeakCauchyRiemannOn p U J η u := by
  refine ⟨fun h => ?_, fun h => h.continuousLinearEquiv_comp A⟩
  convert h.continuousLinearEquiv_comp A.symm using 2 with z y
  · ext x
    simp
  · simp
  · simp

/-! ### Examples -/

/-- *Dilation.* Pulling back along `z ↦ 2 z` from the disc of radius `2` to the unit disc keeps
the field, evaluated at `2 z`, and doubles the inhomogeneous term. -/
example (h : IsWeakCauchyRiemannOn p (Metric.ball 0 2) J η u) :
    IsWeakCauchyRiemannOn p (Metric.ball 0 1) (fun z => J (2 * z))
      (fun z x => (2 : ℝ) • η (2 * z) x) (fun z => u (2 * z)) := by
  have hmaps : MapsTo (fun z : ℂ => ((2 : ℝ) : ℂ) * z + 0) (Metric.ball 0 1) (Metric.ball 0 2) :=
    fun z hz => by
      simp only [Metric.mem_ball, dist_zero_right, add_zero, norm_mul, ofReal_ofNat,
        Complex.norm_ofNat] at hz ⊢
      linarith
  simpa using h.comp_real_mul_add (c := 2) two_ne_zero 0 hmaps

/-- Conjugation solves $`\partial_s u + i \partial_t u = 2` on every open set:
$`1 + i\cdot(-i) = 2`. -/
private theorem isWeakCauchyRiemannOn_conj_two {Ω : Opens ℂ} :
    IsWeakCauchyRiemannOn p Ω (fun _ _ => I • ContinuousLinearMap.id ℝ ℂ) (fun _ _ => 2)
      conj := by
  refine isWeakCauchyRiemannOn_of_contDiffOn conjCLE.contDiff.contDiffOn fun z _ => ?_
  have hconj : (conj : ℂ → ℂ) = conjCLE := funext fun x => (conjCLE_apply x).symm
  rw [hconj, conjCLE.fderiv]
  norm_num [Complex.ext_iff]

/-- *Rotation.* The rotation `φ z = i z` has `φ' = i`, so `a = 0`, `b = 1`, and it
carries the solution `conj z` of `∂ₛu + i ∂ₜu = 2` to the solution `z ↦ conj (i z)` of
`∂ₛu + i ∂ₜu = -2 i`. Since the inhomogeneous term of a weak solution is determined almost
everywhere, the opposite sign `+ b J η` in the transformed term would give `2 i` and is ruled
out. -/
example {Ω : Opens ℂ} :
    IsWeakCauchyRiemannOn p Ω (fun _ _ => I • ContinuousLinearMap.id ℝ ℂ) (fun _ _ => -2 * I)
      (fun z => conj (I * z)) := by
  have h := (isWeakCauchyRiemannOn_conj_two (p := p) (Ω := ⊤)).comp_differentiableOn_of_isOpen
    (Ω := Ω) (φ := fun z => I * z) (differentiable_id.const_mul _).differentiableOn
    ((mul_right_injective₀ I_ne_zero).injOn) (fun z _ => by simp) (mapsTo_univ _ _)
    fun z _ => by ext x; simp [← mul_assoc]
  convert h using 2 with z x
  simp [mul_comm]

end TauCeti
