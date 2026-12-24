/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Function.L2Space
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetry of second weak derivatives of $`W^{1,p}` functions

The first weak derivatives $`\partial_y u = \langle \nabla u, y \rangle` of a Sobolev function
$`u \in W^{1,p}(\Omega)` are weak derivatives of $`u` itself, so the commutation of weak derivatives
({name}`TauCeti.HasWeakLineDerivOn.comm`) applies to them: if $`\partial_y u` has a weak derivative
$`G` in the direction $`w`, then $`\partial_w u` has the same weak derivative $`G` in the direction
$`y`. Tested against a test function $`\psi`, the first weak derivatives of $`u` pair symmetrically
with those of $`\psi`: $`\int (\partial_v \psi) \partial_w u = \int (\partial_w \psi) \partial_v u`,
as both equal $`-\int (\partial_v \partial_w \psi) u`. When $`p` and $`q` are Hölder conjugate, both
sides are continuous in $`\psi` for the $`W^{1,q}` norm, so the symmetry extends from test functions
to $`W^{1,q}_0(\Omega)`.

## Main declarations

* {forward}`TauCeti.W1p.hasWeakLineDerivOn_inner_gradient`: the weak line derivative of a $`W^{1,p}`
  function in the direction $`z` is $`\langle \nabla u, z \rangle`.
* {forward}`TauCeti.W1p.hasWeakLineDerivOn_inner_gradient_comm`: second weak derivatives of a
  $`W^{1,p}` function are symmetric.
* {forward}`TauCeti.W1p.inner_gradient_ae_eq_of_hasWeakLineDerivOn`: the same symmetry for first
  derivatives given as elements $`d, d'` of $`W^{1,p}(\Omega)`, $`\partial_w d = \partial_y d'`.
* {forward}`TauCeti.W1p.toReal_eLpNorm_le_of_hasWeakLineDerivOn`: a weak derivative of $`u` in the
  direction $`y` on $`V \subseteq \Omega` has $`L^p(V)` norm at most $`\|y\| \|\nabla u\|_{L^p(V)}`.
* {forward}`TauCeti.W1p.integral_lineDeriv_smul_inner_gradient_comm`: first derivatives of a test
  function and of a $`W^{1,p}` function pair symmetrically.
* {forward}`TauCeti.W1p.setIntegral_inner_gradient_mul_inner_gradient_comm`: the same symmetry for
  the first derivatives of $`f \in W^{1,p}(\Omega)` and $`g \in W^{1,q}_0(\Omega)` with Hölder
  conjugate $`p` and $`q`, $`\int \partial_v f \, \partial_w g = \int \partial_w f \, \partial_v g`,
  by density of test functions in $`W^{1,q}_0(\Omega)`.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

section OpensMeasurable

variable [OpensMeasurableSpace E]

/-- The weak line derivative of $`u \in W^{1,p}(\Omega)` in the direction {lean}`z` is
$`\langle \nabla u, z \rangle`. -/
theorem W1p.hasWeakLineDerivOn_inner_gradient (U : W1p μ Ω p) (z : E) :
    HasWeakLineDerivOn μ Ω (W1p.value U) (fun x => ⟪W1p.gradient U x, z⟫_ℝ) z := by
  simpa only [innerSL_apply_apply] using (W1p.hasWeakFDerivOn U).hasWeakLineDerivOn z

/-- *Second derivatives of a Sobolev function are symmetric.* If
$`\partial_y u = \langle \nabla u, y \rangle` has the weak derivative {lean}`G` in the direction
{lean}`w`, then $`\partial_w u` has the weak derivative {lean}`G` in the direction {lean}`y`. -/
theorem W1p.hasWeakLineDerivOn_inner_gradient_comm {U : W1p μ Ω p} {y w : E} {G : E → ℝ}
    (hG : HasWeakLineDerivOn μ Ω (fun x => ⟪W1p.gradient U x, y⟫_ℝ) G w) :
    HasWeakLineDerivOn μ Ω (fun x => ⟪W1p.gradient U x, w⟫_ℝ) G y :=
  (W1p.hasWeakLineDerivOn_inner_gradient U y).comm hG (W1p.hasWeakLineDerivOn_inner_gradient U w)

/-- *Second derivatives of a Sobolev function are symmetric, through its first derivatives.* If
$`d, d' \in W^{1,p}(\Omega)` are the weak derivatives of $`u` in the directions {lean}`y` and
{lean}`w`, then $`\partial_w d = \partial_y d'` almost everywhere on {lean}`Ω`. -/
theorem W1p.inner_gradient_ae_eq_of_hasWeakLineDerivOn [BorelSpace E] {U d d' : W1p μ Ω p}
    {y w : E}
    (hd : HasWeakLineDerivOn μ Ω (W1p.value U) (W1p.value d) y)
    (hd' : HasWeakLineDerivOn μ Ω (W1p.value U) (W1p.value d') w) :
    (fun x => ⟪W1p.gradient d x, w⟫_ℝ) =ᵐ[μ.restrict Ω] fun x => ⟪W1p.gradient d' x, y⟫_ℝ :=
  -- Both are weak derivatives of `∂_w u` in the direction `y`.
  (W1p.hasWeakLineDerivOn_inner_gradient_comm ((W1p.hasWeakLineDerivOn_inner_gradient d w).congr_ae
    (hd.ae_eq (W1p.hasWeakLineDerivOn_inner_gradient U y)))).ae_eq
    ((W1p.hasWeakLineDerivOn_inner_gradient d' y).congr_ae
      (hd'.ae_eq (W1p.hasWeakLineDerivOn_inner_gradient U w)))

/-- *The $`L^p` norm of a first weak derivative.* If {lean}`D` is the weak derivative of
$`u \in W^{1,p}(\Omega)` in the direction {lean}`y` on an open set $`V \subseteq \Omega`, then
$`\|D\|_{L^p(V)} \le \|y\| \|\nabla u\|_{L^p(V)}`. -/
theorem W1p.toReal_eLpNorm_le_of_hasWeakLineDerivOn [BorelSpace E] {U : W1p μ Ω p} {V : Opens E}
    (hVΩ : (V : Set E) ⊆ Ω) {D : E → ℝ} {y : E}
    (hD : HasWeakLineDerivOn μ V (W1p.value U) D y) :
    (eLpNorm D p (μ.restrict V)).toReal ≤
      ‖y‖ * (eLpNorm (W1p.gradient U) p (μ.restrict V)).toReal := by
  rw [eLpNorm_congr_ae (hD.ae_eq ((W1p.hasWeakLineDerivOn_inner_gradient U y).mono
    (SetLike.coe_subset_coe.mp hVΩ)))]
  exact ((Lp.memLp (W1p.gradient U)).mono_measure
    (Measure.restrict_mono hVΩ le_rfl)).toReal_eLpNorm_inner_const_le y

open LineDeriv in
/-- *Symmetric pairing of first derivatives.* For $`u \in W^{1,p}(\Omega)`, a test function
{lean}`ψ` on {lean}`Ω` and directions {lean}`v`, {lean}`w`,
$`\int (\partial_v \psi) \langle \nabla u, w \rangle = \int (\partial_w \psi) \langle \nabla u, v \rangle`:
integrating by parts, both sides are $`-\int (\partial_w \partial_v \psi) u`, and derivatives of
test functions commute.
-/
theorem W1p.integral_lineDeriv_smul_inner_gradient_comm (U : W1p μ Ω p) (ψ : 𝓓(Ω, ℝ)) (v w : E) :
    ∫ x, lineDeriv ℝ (ψ : E → ℝ) x v • ⟪W1p.gradient U x, w⟫_ℝ ∂μ =
      ∫ x, lineDeriv ℝ (ψ : E → ℝ) x w • ⟪W1p.gradient U x, v⟫_ℝ ∂μ := by
  have h := fun z z' : E =>
    (W1p.hasWeakLineDerivOn_inner_gradient U z).integral_lineDeriv_smul_eq_neg_integral_smul
      (∂_{z'} ψ)
  simp only [TestFunction.lineDerivOp_apply] at h
  rw [← neg_neg (∫ x, _ ∂μ), ← h w v]
  simp_rw [TestFunction.lineDeriv_lineDerivOp_comm ψ v w]
  rw [h v w, neg_neg]

end OpensMeasurable

open LineDeriv in
/-- *Symmetric pairing of first weak derivatives.* For $`f \in W^{1,p}(\Omega)`,
$`g \in W^{1,q}_0(\Omega)` with Hölder conjugate exponents and directions {lean}`v`, {lean}`w`,
$`\int_\Omega \partial_v f \, \partial_w g = \int_\Omega \partial_w f \, \partial_v g`. On the whole
space every $`g \in W^{1,q}` qualifies for $`q < \infty`
({name (scope := "TauCeti.Analysis.Sobolev.W1p.Density")}`TauCeti.w1p0Submodule_top_eq_top`). -/
theorem W1p.setIntegral_inner_gradient_mul_inner_gradient_comm [BorelSpace E] {q : ENNReal}
    [Fact (1 ≤ q)] [p.HolderConjugate q] (f : W1p μ Ω p) {g : W1p μ Ω q}
    (hg : g ∈ w1p0Submodule μ Ω q) (v w : E) :
    ∫ x in Ω, ⟪W1p.gradient f x, v⟫_ℝ * ⟪W1p.gradient g x, w⟫_ℝ ∂μ =
      ∫ x in Ω, ⟪W1p.gradient f x, w⟫_ℝ * ⟪W1p.gradient g x, v⟫_ℝ ∂μ := by
  -- The pairing `h ↦ ∫_Ω ∂_a f ∂_b h` is a continuous linear functional on `W^{1,q}(Ω)`.
  let Φ : E → E → W1p μ Ω q →L[ℝ] ℝ := fun a b ↦
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (μ.restrict Ω) p q
      ((innerSL ℝ a).compLp (W1p.gradient f))).comp
      (W1p.directionalGradientL b)
  have hΦ (a b : E) (h : W1p μ Ω q) : Φ a b h =
      ∫ x in Ω, ⟪W1p.gradient f x, a⟫_ℝ * ⟪W1p.gradient h x, b⟫_ℝ ∂μ := by
    simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(innerSL ℝ a).coeFn_compLp (W1p.gradient f),
      W1p.coeFn_directionalGradientL b h] with x h₁ h₂
    rw [ContinuousLinearMap.mul_apply', h₁, h₂, innerSL_apply_apply, real_inner_comm a,
      real_inner_comm b]
  -- Both functionals agree on test functions, hence on their closure `W^{1,q}_0(Ω)`.
  have key := w1p0Submodule_subset_of_isClosed
    (isClosed_eq (Φ v w).continuous (Φ w v).continuous) (fun φ ↦ ?_) hg
  · simpa only [Set.mem_ofPred_eq, hΦ] using key
  have hφ (a b : E) : Φ a b (W1p.ofTestFunctionₗ μ Ω q φ) =
      ∫ x, lineDeriv ℝ (φ : E → ℝ) x b • ⟪W1p.gradient f x, a⟫_ℝ ∂μ := by
    rw [hΦ, ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_ofTestFunctionₗ (mu := μ) (Omega := Ω) (p := q) φ ▸
      gradientTestFunctionLp_apply_ae (mu := μ) q φ] with x hx
    rw [hx, TestFunction.lineDeriv_eq_fderiv _ le_top, smul_eq_mul, mul_comm, inner_gradient_left]
  simp only [Set.mem_ofPred_eq, hφ]
  exact W1p.integral_lineDeriv_smul_inner_gradient_comm f φ w v

end TauCeti
