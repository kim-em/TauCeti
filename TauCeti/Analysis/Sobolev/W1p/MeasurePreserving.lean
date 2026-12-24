/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Integral.Average.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Measure-preserving Lipschitz changes of variables in $`W^{1,p}`

Let $`\Phi : E \to E'` be a measure-preserving map between finite-dimensional real inner product
spaces carrying additive Haar measures, and let $`U = \Phi^{-1}(V)` for open sets $`U \subseteq E`,
$`V \subseteq E'`. If $`\Phi` is locally Lipschitz on $`U` with
$`\|\operatorname{fderiv}(\mathbb{R}, \Phi, x)\| \le M` there, precomposition with $`\Phi` is a
bounded linear operator

{forward}`TauCeti.W1p.compMeasurePreservingL` $`: W^{1,p}(V) \to W^{1,p}(U)` (a continuous
$`\mathbb{R}`-linear map),

of norm at most {forward_lean}`max 1 M`. The value of $`u \circ \Phi` is $`u \circ \Phi` and its
weak gradient is
$`x \mapsto (\operatorname{fderiv}(\mathbb{R}, \Phi, x))^\dagger(\nabla u(\Phi(x)))`, the weak chain
rule {name}`TauCeti.HasWeakFDerivOn.comp_measurePreserving` read through the Riesz representation.
For $`p < \infty` and $`\Phi` proper (for instance a homeomorphism) the operator maps
$`W^{1,p}_0(V)` into $`W^{1,p}_0(U)`: a test function on $`V` composed with $`\Phi` is supported in
the compact set $`\Phi^{-1}(\operatorname{tsupport}(\varphi)) \subseteq U`.

Such changes of variables are the local charts of the boundary theory: a shear of a product flattens
the region above the graph of a Lipschitz function onto a half-space, and transports the half-space
trace to that region. Since $`\operatorname{fderiv}(\mathbb{R}, \Phi)` vanishes where $`\Phi` is not
differentiable, a $`K`-Lipschitz $`\Phi` satisfies the derivative bound with $`M = K`
({name}`norm_fderiv_le_of_lipschitz`).

## Main declarations

* {forward}`TauCeti.W1p.compMeasurePreservingL`: the composition operator.
* {forward}`TauCeti.W1p.value_compMeasurePreservingL_ae`,
  {forward}`TauCeti.W1p.gradient_compMeasurePreservingL_ae`: its value and weak gradient.
* {forward}`TauCeti.W1p.norm_compMeasurePreservingL_le`: the bound
  $`\|u \circ \Phi\| \le \max 1 M \|u\|`.
* {forward}`TauCeti.W1p.value_compMeasurePreservingL_ae_nonneg`: almost-everywhere nonnegativity of
  the value is preserved.
* {forward}`TauCeti.W1p.restrictL_compMeasurePreservingL`: the operator commutes with restriction to
  smaller open sets.
* {forward}`TauCeti.W1p.compMeasurePreservingL_mem_w1p0Submodule`: zero boundary values are
  preserved.
* {forward}`TauCeti.W1p.compMeasurePreservingL_mem_w1p0Submodule_of_contDiff`: the same for smooth
  proper $`\Phi` and every exponent, without mollification.
* {forward}`TauCeti.W1p.compAffineIsometryEquivL`: precomposition with an affine isometry $`g`, the
  rigid change of coordinates of a boundary chart. Its weak gradient at $`x` is the inverse of the
  linear part of $`g` applied to $`\nabla u(g(x))`, so the $`L^p` norm of the gradient is unchanged
  ({forward}`TauCeti.W1p.norm_gradient_compAffineIsometryEquivL`), and it does not increase the
  norm. It preserves and reflects zero boundary values
  ({forward}`TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff`), and it commutes with
  restriction to smaller open sets ({forward}`TauCeti.W1p.restrictL_compAffineIsometryEquivL`).
* {forward}`TauCeti.W1p.eLpNorm_value_compAffineIsometryEquivL_sub` and
  {forward}`TauCeti.W1p.setAverage_value_compAffineIsometryEquivL`: precomposition with an affine
  isometry preserves the $`L^p` distance of the value from a constant, and the mean over a subset of
  the domain.
* {forward}`TauCeti.W1p.isCompactOperator_value_of_affineIsometryEquiv`: compactness of the value
  map $`W^{1,p} \to L^p` transfers along an affine isometry.
* {forward}`TauCeti.W1p.eLpNorm_value_le_of_affineIsometryEquiv`: a bound
  $`\|u\|_{L^s} \le C \|u\|_{W^{1,p}}` transfers along an affine isometry, with the same constant.
* {forward}`TauCeti.W1p.setIntegral_inner_gradient_compAffineIsometryEquivL`: the Dirichlet pairing
  $`\int \langle \nabla u, \nabla \varphi \rangle` of $`u` against a test function $`\varphi` is
  invariant under a linear isometric change of coordinates.
* {forward}`TauCeti.W1p.setIntegral_inner_gradient_compAffineIsometryEquivL_eq_setIntegral_mul`: a
  weak solution of $`-\Delta u = f` stays a weak solution, of $`-\Delta(u \circ e) = f \circ e`,
  after a linear isometric change of coordinates $`e`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {ν : Measure E'} [ν.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Opens E} {V : Opens E'} {Φ : E → E'} {M : ℝ}

omit [μ.IsAddHaarMeasure] in
/-- The transported gradient
$`x \mapsto (\operatorname{fderiv}(\mathbb{R}, \Phi, x))^\dagger(\nabla u(\Phi(x)))` lies in
$`L^p(U)`. -/
private theorem memLp_adjoint_gradient (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    MemLp (fun x => ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (W1p.gradient u (Φ x))) p
      (μ.restrict U) := by
  have hg := (Lp.memLp (W1p.gradient u)).comp_measurePreserving
    (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV)
  refine hg.of_le_mul (c := M) ?_ ((ae_restrict_iff' U.isOpen.measurableSet).2 <|
    Filter.Eventually.of_forall fun x hx => ?_)
  · exact (ContinuousLinearMap.apply ℝ E).aestronglyMeasurable_comp₂ hg.aestronglyMeasurable
      (ContinuousLinearMap.adjoint.continuous.measurable.comp
        (measurable_fderiv ℝ Φ)).aestronglyMeasurable |>.congr
        (Filter.Eventually.of_forall fun x => rfl)
  · exact ((ContinuousLinearMap.adjoint (fderiv ℝ Φ x)).le_opNorm _).trans <| by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)

/-- The element $`u \circ \Phi` of $`W^{1,p}(U)`, before linearity and boundedness are proved. -/
private def compAux (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p μ U p :=
  W1p.mk (Lp.compMeasurePreserving Φ (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV)
      (W1p.value u))
    ((memLp_adjoint_gradient hΦ hUV hM u).toLp _) <| by
      have hmaps : MapsTo Φ U V := fun x hx => by rwa [hUV] at hx
      refine (((W1p.hasWeakFDerivOn u).comp_measurePreserving hΦ hΦl
        hmaps).congr_ae (Lp.coeFn_compMeasurePreserving _ _).symm).congr_ae_deriv ?_
      filter_upwards [(memLp_adjoint_gradient hΦ hUV hM u).coeFn_toLp] with x hx
      ext v
      simp [hx, ContinuousLinearMap.adjoint_inner_left]

private theorem value_compAux_ae (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p.value (compAux hΦ hUV hΦl hM u) =ᵐ[μ.restrict U] fun x => W1p.value u (Φ x) := by
  rw [compAux, W1p.value_mk]
  exact Lp.coeFn_compMeasurePreserving _ _

private theorem gradient_compAux_ae (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p.gradient (compAux hΦ hUV hΦl hM u) =ᵐ[μ.restrict U]
      fun x => ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (W1p.gradient u (Φ x)) := by
  rw [compAux, W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

/-- The pointwise bound behind {forward}`TauCeti.W1p.norm_compMeasurePreservingL_le`. -/
private theorem norm_compAux_le (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    ‖compAux hΦ hUV hΦl hM u‖ ≤ max 1 M * ‖u‖ := by
  have hres := hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV
  rw [← Submodule.norm_coe, ← Submodule.norm_coe u,
    ← Lp.norm_compMeasurePreserving (u : Sobolev1JetLp ν V p) hres]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [W1p.coe_ae_eq_toLp_value_gradient (compAux hΦ hUV hΦl hM u),
    value_compAux_ae hΦ hUV hΦl hM u, gradient_compAux_ae hΦ hUV hΦl hM u,
    hres.quasiMeasurePreserving.ae (W1p.coe_ae_eq_toLp_value_gradient u),
    Lp.coeFn_compMeasurePreserving (u : Sobolev1JetLp ν V p) hres,
    ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 h3 h4 h5 hx
  rw [h1, h5, Function.comp_apply, h4, h2, h3]
  exact Sobolev1Jet.norm_toLp_le_max_one_mul _
    (((ContinuousLinearMap.adjoint (fderiv ℝ Φ x)).le_opNorm _).trans <| by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _))

/-- *Precomposition with a measure-preserving Lipschitz map on $`W^{1,p}`.* If $`U = \Phi^{-1}(V)`
and {lean}`Φ` is locally Lipschitz on {lean}`U` with
$`\|\operatorname{fderiv}(\mathbb{R}, \Phi)\| \le M` there, then $`u \mapsto u \circ \Phi` maps
$`W^{1,p}(V)` to $`W^{1,p}(U)`, with weak gradient
$`x \mapsto (\operatorname{fderiv}(\mathbb{R}, \Phi, x))^\dagger(\nabla u(\Phi(x)))`
({forward}`TauCeti.W1p.value_compMeasurePreservingL_ae`,
{forward}`TauCeti.W1p.gradient_compMeasurePreservingL_ae`).
-/
def W1p.compMeasurePreservingL (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) :
    W1p ν V p →L[ℝ] W1p μ U p :=
  LinearMap.mkContinuous
    { toFun := compAux hΦ hUV hΦl hM
      map_add' u v := W1p.ext_value <| by
        have h := map_add (W1p.value : W1p μ U p →L[ℝ] _) (compAux hΦ hUV hΦl hM u)
          (compAux hΦ hUV hΦl hM v)
        rw [h]
        simp only [compAux, W1p.value_mk]
        simp only [map_add]
      map_smul' c u := W1p.ext_value <| by
        have h := map_smul (W1p.value : W1p μ U p →L[ℝ] _) c (compAux hΦ hUV hΦl hM u)
        rw [RingHom.id_apply, h]
        simp only [compAux, W1p.value_mk]
        rw [map_smul]
        -- `Lp.compMeasurePreservingₗ` bundles `Lp.compMeasurePreserving` as a linear map.
        exact (Lp.compMeasurePreservingₗ (E := ℝ) (p := p) ℝ Φ
          (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV)).map_smul c _ }
    (max 1 M) (norm_compAux_le hΦ hUV hΦl hM)

/-- The value of $`u \circ \Phi` is the composition of the value of {lean}`u` with {lean}`Φ`. -/
theorem W1p.value_compMeasurePreservingL_ae (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p.value (W1p.compMeasurePreservingL hΦ hUV hΦl hM u) =ᵐ[μ.restrict U]
      fun x => W1p.value u (Φ x) :=
  value_compAux_ae hΦ hUV hΦl hM u

/-- *The chain rule in $`W^{1,p}`*: the weak gradient of $`u \circ \Phi` at $`x` is the adjoint of
$`\operatorname{fderiv}(\mathbb{R}, \Phi, x)` applied to the weak gradient of {lean}`u` at
$`\Phi x`. -/
theorem W1p.gradient_compMeasurePreservingL_ae (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) (u : W1p ν V p) :
    W1p.gradient (W1p.compMeasurePreservingL hΦ hUV hΦl hM u) =ᵐ[μ.restrict U]
      fun x => ContinuousLinearMap.adjoint (fderiv ℝ Φ x) (W1p.gradient u (Φ x)) :=
  gradient_compAux_ae hΦ hUV hΦl hM u

/-- Precomposition with {lean}`Φ` multiplies the $`W^{1,p}` norm by at most {lean}`max 1 M`. -/
theorem W1p.norm_compMeasurePreservingL_le (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) :
    ‖(W1p.compMeasurePreservingL hΦ hUV hΦl hM : W1p ν V p →L[ℝ] W1p μ U p)‖ ≤ max 1 M :=
  LinearMap.mkContinuous_norm_le _ (zero_le_one.trans (le_max_left _ _)) _

/-- Precomposition with {lean}`Φ` undoes precomposition with a left inverse {lean}`Ψ` of {lean}`Φ`
on {lean}`U`: $`(u \circ \Psi) \circ \Phi = u`. -/
theorem W1p.compMeasurePreservingL_compMeasurePreservingL {Ψ : E' → E} {M' : ℝ}
    (hΦ : MeasurePreserving Φ μ ν) (hUV : (U : Set E) = Φ ⁻¹' V)
    (hΦl : LocallyLipschitzOn U Φ) (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M)
    (hΨ : MeasurePreserving Ψ ν μ) (hVU : (V : Set E') = Ψ ⁻¹' U)
    (hΨl : LocallyLipschitzOn V Ψ)
    (hM' : ∀ x ∈ (V : Set E'), ‖fderiv ℝ Ψ x‖ ≤ M') (hΨΦ : ∀ x ∈ (U : Set E), Ψ (Φ x) = x)
    (u : W1p μ U p) :
    W1p.compMeasurePreservingL hΦ hUV hΦl hM
      (W1p.compMeasurePreservingL hΨ hVU hΨl hM' u) = u := by
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_compMeasurePreservingL_ae (p := p) hΦ hUV hΦl hM _,
    (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV).quasiMeasurePreserving.ae
      (W1p.value_compMeasurePreservingL_ae hΨ hVU hΨl hM' u),
    ae_restrict_mem U.isOpen.measurableSet] with x h1 h2 hx
  rw [h1, h2, hΨΦ x hx]

/-- Precomposition with {lean}`Φ` preserves almost-everywhere nonnegativity of the value: if
$`u \ge 0` almost everywhere on {lean}`V`, then $`u \circ \Phi \ge 0` almost everywhere on
{lean}`U`. -/
theorem W1p.value_compMeasurePreservingL_ae_nonneg (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {u : W1p ν V p}
    (hu : ∀ᵐ y ∂ν.restrict V, 0 ≤ W1p.value u y) :
    ∀ᵐ x ∂μ.restrict U, 0 ≤ W1p.value (W1p.compMeasurePreservingL hΦ hUV hΦl hM u) x := by
  have hmp := hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV
  filter_upwards [W1p.value_compMeasurePreservingL_ae hΦ hUV hΦl hM u,
    hmp.quasiMeasurePreserving.ae hu] with x h1 h2
  rw [h1]
  exact h2

/-- Precomposition with {lean}`Φ` commutes with restriction: for $`U = \Phi^{-1}(V)` and
$`U_0 = \Phi^{-1}(V_0)` with $`U_0 \subseteq U`, $`V_0 \subseteq V`, restricting $`u \circ \Phi` to
{lean}`U₀` gives $`(u|_{V_0}) \circ \Phi`. -/
theorem W1p.restrictL_compMeasurePreservingL (hΦ : MeasurePreserving Φ μ ν)
    (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {U₀ : Opens E} {V₀ : Opens E'} (hU₀ : U₀ ≤ U)
    (hV₀ : V₀ ≤ V) (hUV₀ : (U₀ : Set E) = Φ ⁻¹' V₀) (u : W1p ν V p) :
    W1p.restrictL hU₀ (W1p.compMeasurePreservingL hΦ hUV hΦl hM u) =
      W1p.compMeasurePreservingL hΦ hUV₀ (hΦl.mono hU₀) (fun x hx => hM x (hU₀ hx))
        (W1p.restrictL hV₀ u) := by
  have hmp := hΦ.restrict_of_preimage_eq V₀.isOpen.measurableSet hUV₀
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_restrictL_ae hU₀ (W1p.compMeasurePreservingL hΦ hUV hΦl hM u),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU₀)
      (W1p.value_compMeasurePreservingL_ae hΦ hUV hΦl hM u),
    W1p.value_compMeasurePreservingL_ae hΦ hUV₀ (hΦl.mono hU₀) (fun x hx => hM x (hU₀ hx))
      (W1p.restrictL hV₀ u),
    hmp.quasiMeasurePreserving.ae (W1p.value_restrictL_ae hV₀ u)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- *Zero boundary values are preserved.* For $`p < \infty` and a proper map {lean}`Φ`,
precomposition with {lean}`Φ` maps $`W^{1,p}_0(V)` into $`W^{1,p}_0(U)`. -/
theorem W1p.compMeasurePreservingL_mem_w1p0Submodule (hp : p ≠ ∞) (hΦp : IsProperMap Φ)
    (hΦ : MeasurePreserving Φ μ ν) (hUV : (U : Set E) = Φ ⁻¹' V)
    (hΦl : LocallyLipschitzOn U Φ) (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {u : W1p ν V p}
    (hu : u ∈ w1p0Submodule ν V p) :
    W1p.compMeasurePreservingL hΦ hUV hΦl hM u ∈ w1p0Submodule μ U p := by
  refine w1p0Submodule_subset_of_isClosed (p := p)
    ((w1p0Submodule μ U p).isClosed.preimage
      (W1p.compMeasurePreservingL hΦ hUV hΦl hM).continuous)
    (fun φ => ?_) hu
  -- A test function `φ` on `V` composed with `Φ` vanishes off the compact `Φ⁻¹(tsupport φ) ⊆ U`.
  have hK : IsCompact (Φ ⁻¹' tsupport φ) := hΦp.isCompact_preimage φ.hasCompactSupport.isCompact
  have hKU : Φ ⁻¹' tsupport φ ⊆ U := hUV ▸ preimage_mono φ.tsupport_subset
  refine W1p.mem_w1p0Submodule_of_isCompact hp hK hKU ?_
  filter_upwards [W1p.value_compMeasurePreservingL_ae (p := p) hΦ hUV hΦl hM _,
    (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV).quasiMeasurePreserving.ae
      (testFunctionLp_apply_ae (mu := ν) p φ)] with x h1 h2 hxK
  rw [h1, W1p.value_ofTestFunctionₗ, h2]
  exact image_eq_zero_of_notMem_tsupport hxK

open scoped ContDiff Distributions in
/-- *Zero boundary values are preserved by smooth proper changes of variables.* If {lean}`Φ` is
smooth and proper, precomposition with {lean}`Φ` maps $`W^{1,p}_0(V)` into $`W^{1,p}_0(U)`, for
every exponent: the composite $`\varphi \circ \Phi` of a test function is again a test function, so
no mollification is needed (compare {name}`TauCeti.W1p.compMeasurePreservingL_mem_w1p0Submodule`,
which needs $`p < \infty`). -/
theorem W1p.compMeasurePreservingL_mem_w1p0Submodule_of_contDiff (hΦc : ContDiff ℝ ∞ Φ)
    (hΦp : IsProperMap Φ) (hΦ : MeasurePreserving Φ μ ν) (hUV : (U : Set E) = Φ ⁻¹' V)
    (hΦl : LocallyLipschitzOn U Φ) (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {u : W1p ν V p}
    (hu : u ∈ w1p0Submodule ν V p) :
    W1p.compMeasurePreservingL hΦ hUV hΦl hM u ∈ w1p0Submodule μ U p := by
  refine w1p0Submodule_subset_of_isClosed (p := p)
    ((w1p0Submodule μ U p).isClosed.preimage
      (W1p.compMeasurePreservingL hΦ hUV hΦl hM).continuous)
    (fun φ => ?_) hu
  let ψ : 𝓓(U, ℝ) := φ.compOfIsProperMap hΦc.contDiffOn hΦp hUV.ge
  have heq : W1p.compMeasurePreservingL hΦ hUV hΦl hM (W1p.ofTestFunctionₗ ν V p φ) =
      W1p.ofTestFunctionₗ μ U p ψ := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_compMeasurePreservingL_ae (p := p) hΦ hUV hΦl hM _,
      (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV).quasiMeasurePreserving.ae
        (testFunctionLp_apply_ae (mu := ν) p φ),
      testFunctionLp_apply_ae (mu := μ) p ψ] with x h1 h2 h3
    rw [h1, W1p.value_ofTestFunctionₗ, h2, W1p.value_ofTestFunctionₗ, h3,
      TestFunction.compOfIsProperMap_apply, Function.comp_apply]
  rw [Set.mem_preimage, heq]
  exact W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ

/-! ### Affine isometries -/

section AffineIsometry

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  [FiniteDimensional ℝ F'] [MeasurableSpace F'] [BorelSpace F'] {U : Opens F} {V : Opens F'}

/-- *Rigid changes of variables in $`W^{1,p}`.* Precomposition with an affine isometry {lean}`g` is
a bounded operator from $`W^{1,p}(V)` to $`W^{1,p}(U)` for $`U = g^{-1}(V)`, of norm at most one
({forward}`TauCeti.W1p.norm_compAffineIsometryEquivL_le`). -/
def W1p.compAffineIsometryEquivL (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) :
    W1p volume V p →L[ℝ] W1p volume U p :=
  W1p.compMeasurePreservingL (M := 1) g.measurePreserving hUV
    g.lipschitzWith.locallyLipschitz.locallyLipschitzOn
    fun x _ => g.norm_fderiv_le x

/-- The value of $`u \circ g` is the composition of the value of {lean}`u` with {lean}`g`. -/
theorem W1p.value_compAffineIsometryEquivL_ae (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V)
    (u : W1p volume V p) :
    W1p.value (W1p.compAffineIsometryEquivL g hUV u) =ᵐ[volume.restrict U]
      fun x => W1p.value u (g x) :=
  W1p.value_compMeasurePreservingL_ae _ _ _ _ u

/-- Precomposition with an affine isometry preserves almost-everywhere nonnegativity of the value:
if $`u \ge 0` almost everywhere on {lean}`V`, then $`u \circ g \ge 0` almost everywhere on
{lean}`U`. -/
theorem W1p.value_compAffineIsometryEquivL_ae_nonneg (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) {u : W1p volume V p}
    (hu : ∀ᵐ y ∂volume.restrict V, 0 ≤ W1p.value u y) :
    ∀ᵐ x ∂volume.restrict U, 0 ≤ W1p.value (W1p.compAffineIsometryEquivL g hUV u) x :=
  W1p.value_compMeasurePreservingL_ae_nonneg _ _ _ _ hu

/-- The weak gradient of $`u \circ g` is the gradient of {lean}`u` at $`g(x)`, pulled back by the
inverse of the linear part of {lean}`g`. -/
theorem W1p.gradient_compAffineIsometryEquivL_ae (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) (u : W1p volume V p) :
    W1p.gradient (W1p.compAffineIsometryEquivL g hUV u) =ᵐ[volume.restrict U]
      fun x => g.linearIsometryEquiv.symm (W1p.gradient u (g x)) := by
  filter_upwards [W1p.gradient_compMeasurePreservingL_ae (p := p) (M := 1) g.measurePreserving hUV
    g.lipschitzWith.locallyLipschitz.locallyLipschitzOn
    (fun x _ => g.norm_fderiv_le x) u] with x hx
  -- The derivative of `g` is its linear part, whose adjoint is its inverse.
  have hg : ⇑g = fun y => g.linearIsometryEquiv y + g 0 := funext fun y => by
    simpa using g.map_vadd 0 y
  have hfderiv : fderiv ℝ g x = (g.linearIsometryEquiv : F →L[ℝ] F') := by
    rw [hg]
    exact ((g.linearIsometryEquiv : F →L[ℝ] F').hasFDerivAt.add_const _).fderiv
  rw [W1p.compAffineIsometryEquivL, hx, hfderiv, LinearIsometryEquiv.adjoint_eq_symm]
  simp

/-- Precomposition with an affine isometry does not increase the $`W^{1,p}` norm. -/
theorem W1p.norm_compAffineIsometryEquivL_le (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V)
    (u : W1p volume V p) : ‖W1p.compAffineIsometryEquivL g hUV u‖ ≤ ‖u‖ := by
  rw [W1p.compAffineIsometryEquivL]
  refine (ContinuousLinearMap.le_of_opNorm_le _ ?_ u).trans_eq (one_mul _)
  simpa using W1p.norm_compMeasurePreservingL_le (p := p) (M := 1) g.measurePreserving hUV
    g.lipschitzWith.locallyLipschitz.locallyLipschitzOn
    fun x _ => g.norm_fderiv_le x

/-- Precomposition with an affine isometry preserves the $`L^p` norm of the weak gradient. -/
@[simp] theorem W1p.norm_gradient_compAffineIsometryEquivL (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) (u : W1p volume V p) :
    ‖W1p.gradient (W1p.compAffineIsometryEquivL g hUV u)‖ = ‖W1p.gradient u‖ := by
  have hmp := g.measurePreserving.restrict_of_preimage_eq V.isOpen.measurableSet hUV
  have hm : AEStronglyMeasurable (fun x => W1p.gradient u (g x)) (volume.restrict (U : Set F)) :=
    (Lp.aestronglyMeasurable _).comp_measurePreserving hmp
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) hm
    ((W1p.gradient_compAffineIsometryEquivL_ae g hUV u).mono fun x hx => by
      rw [hx, LinearIsometryEquiv.norm_map])]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp)

/-- Precomposition with an affine isometry preserves the $`L^p` norm of the value. -/
@[simp] theorem W1p.norm_value_compAffineIsometryEquivL (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) (u : W1p volume V p) :
    ‖W1p.value (W1p.compAffineIsometryEquivL g hUV u)‖ = ‖W1p.value u‖ := by
  have hmp := g.measurePreserving.restrict_of_preimage_eq V.isOpen.measurableSet hUV
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (W1p.value_compAffineIsometryEquivL_ae g hUV u)]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp)

/-- Precomposition with an affine isometry preserves the $`L^p` distance of the value from a
constant: $`\|u \circ g - c\|_{L^p(U)} = \|u - c\|_{L^p(V)}`. -/
theorem W1p.eLpNorm_value_compAffineIsometryEquivL_sub (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) (u : W1p volume V p) (c : ℝ) :
    eLpNorm (fun x => W1p.value (W1p.compAffineIsometryEquivL g hUV u) x - c) p
        (volume.restrict U) =
      eLpNorm (fun y => W1p.value u y - c) p (volume.restrict V) := by
  have hmp := g.measurePreserving.restrict_of_preimage_eq V.isOpen.measurableSet hUV
  have h : (fun x => W1p.value (W1p.compAffineIsometryEquivL g hUV u) x - c) =ᵐ[volume.restrict U]
      (fun y => W1p.value u y - c) ∘ g :=
    (W1p.value_compAffineIsometryEquivL_ae g hUV u).mono fun x hx => by
      simp only [hx, Function.comp_apply]
  rw [eLpNorm_congr_ae h]
  exact eLpNorm_comp_measurePreserving ((Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const)
    hmp

/-- Precomposition with an affine isometry preserves means: for $`S \subseteq V`, the mean of
$`u \circ g` over $`g^{-1}(S)` is the mean of {lean}`u` over {lean}`S`. -/
theorem W1p.setAverage_value_compAffineIsometryEquivL (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) (u : W1p volume V p) {S : Set F'} (hS : S ⊆ V) :
    ⨍ x in g ⁻¹' S, W1p.value (W1p.compAffineIsometryEquivL g hUV u) x =
      ⨍ y in S, W1p.value u y := by
  have hSU : g ⁻¹' S ⊆ U := hUV ▸ preimage_mono hS
  rw [average_congr (ae_restrict_of_ae_restrict_of_subset hSU
    (W1p.value_compAffineIsometryEquivL_ae g hUV u))]
  exact setAverage_comp_preimage_of_map_eq_smul (e := g.toHomeomorph.toMeasurableEquiv)
    (by rw [one_smul]; exact g.measurePreserving.map_eq) one_ne_zero ENNReal.one_ne_top _ S

/-- Rigid changes of coordinates preserve zero Sobolev boundary values. -/
theorem W1p.compAffineIsometryEquivL_mem_w1p0Submodule
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) {u : W1p volume V p}
    (hu : u ∈ w1p0Submodule volume V p) :
    W1p.compAffineIsometryEquivL g hUV u ∈ w1p0Submodule volume U p := by
  rw [W1p.compAffineIsometryEquivL]
  exact W1p.compMeasurePreservingL_mem_w1p0Submodule_of_contDiff (Φ := ⇑g)
    g.toAffineIsometry.toContinuousAffineMap.contDiff g.toHomeomorph.isProperMap _ _ _ _ hu

/-- Precomposition with {lean}`g.symm` undoes precomposition with {lean}`g`:
$`(u \circ g) \circ g^{-1} = u`. -/
@[simp] theorem W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) (hVU : (V : Set F') = g.symm ⁻¹' U) (u : W1p volume V p) :
    W1p.compAffineIsometryEquivL g.symm hVU (W1p.compAffineIsometryEquivL g hUV u) = u :=
  W1p.compMeasurePreservingL_compMeasurePreservingL _ _ _ _ _ _ _ _
    (fun x _ => g.apply_symm_apply x) u

/-- Precomposition with an affine isometry commutes with restriction: for $`U = g^{-1}(V)` and
$`U_0 = g^{-1}(V_0)` with $`U_0 \subseteq U`, $`V_0 \subseteq V`, restricting $`u \circ g` to
{lean}`U₀` gives $`(u|_{V_0}) \circ g`. -/
theorem W1p.restrictL_compAffineIsometryEquivL (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V)
    {U₀ : Opens F} {V₀ : Opens F'} (hU₀ : U₀ ≤ U) (hV₀ : V₀ ≤ V)
    (hUV₀ : (U₀ : Set F) = g ⁻¹' V₀) (u : W1p volume V p) :
    W1p.restrictL hU₀ (W1p.compAffineIsometryEquivL g hUV u) =
      W1p.compAffineIsometryEquivL g hUV₀ (W1p.restrictL hV₀ u) :=
  W1p.restrictL_compMeasurePreservingL _ _ _ _ hU₀ hV₀ hUV₀ u

/-- *Zero boundary values are invariant under rigid changes of coordinates.* For
$`U = g^{-1}(V)`, the function $`u \circ g` lies in $`W^{1,p}_0(U)` exactly when {lean}`u` lies in
$`W^{1,p}_0(V)`. -/
@[simp] theorem W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) {u : W1p volume V p} :
    W1p.compAffineIsometryEquivL g hUV u ∈ w1p0Submodule volume U p ↔
      u ∈ w1p0Submodule volume V p := by
  have hVU : (V : Set F') = g.symm ⁻¹' U :=
    hUV ▸ (g.toHomeomorph.toEquiv.symm_preimage_preimage V).symm
  refine ⟨fun hu => ?_, W1p.compAffineIsometryEquivL_mem_w1p0Submodule g hUV⟩
  rw [← W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g hUV hVU u]
  exact W1p.compAffineIsometryEquivL_mem_w1p0Submodule g.symm hVU hu

/-- *Rellich compactness is invariant under rigid changes of coordinates.* For $`U = g^{-1}(V)`, if
the value map $`W^{1,p}(V) \to L^p(V)` is a compact operator, so is $`W^{1,p}(U) \to L^p(U)`: the
value of $`u` is the value of $`u \circ g^{-1}` composed with {lean}`g`. -/
theorem W1p.isCompactOperator_value_of_affineIsometryEquiv (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := V) (p := p))) :
    IsCompactOperator (W1p.value (mu := volume) (Omega := U) (p := p)) := by
  have hVU : (V : Set F') = g.symm ⁻¹' U :=
    hUV ▸ (g.toHomeomorph.toEquiv.symm_preimage_preimage V).symm
  have hmp := g.measurePreserving.restrict_of_preimage_eq V.isOpen.measurableSet hUV
  let C : Lp ℝ p (volume.restrict (V : Set F')) →L[ℝ] Lp ℝ p (volume.restrict (U : Set F)) :=
    (Lp.compMeasurePreservingₗᵢ ℝ g hmp).toContinuousLinearMap
  convert (hK.clm_comp C).comp_clm (W1p.compAffineIsometryEquivL g.symm hVU) using 1
  ext1 u
  refine Lp.ext ?_
  have hv := hmp.quasiMeasurePreserving.ae_eq_comp
    (W1p.value_compAffineIsometryEquivL_ae g.symm hVU u)
  filter_upwards [Lp.coeFn_compMeasurePreserving
    (W1p.value (W1p.compAffineIsometryEquivL g.symm hVU u)) hmp, hv] with x h1 h2
  simp only [Function.comp_apply, C, LinearIsometry.coe_toContinuousLinearMap,
    Lp.compMeasurePreservingₗᵢ_apply] at h1 h2 ⊢
  rw [h1, h2, AffineIsometryEquiv.symm_apply_apply]

open scoped Distributions Gradient in
/-- *The Dirichlet pairing under a linear isometry.* For a linear isometry equivalence {lean}`e` and
$`U = e^{-1}(V)`, pairing the gradient of $`u \circ e` with the gradient of a test function
{lean}`φ` on {lean}`U` is the same as pairing the gradient of {lean}`u` with the gradient of the
transported test function $`\varphi \circ e^{-1}` on {lean}`V`. -/
theorem W1p.setIntegral_inner_gradient_compAffineIsometryEquivL (e : F ≃ₗᵢ[ℝ] F')
    (hUV : (U : Set F) = e ⁻¹' V) (u : W1p volume V p) (φ : 𝓓(U, ℝ)) :
    ∫ y in U, ⟪W1p.gradient (W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hUV u) y,
      ∇ (φ : F → ℝ) y⟫_ℝ =
      ∫ x in V, ⟪W1p.gradient u x, ∇ (e.toContinuousLinearEquiv.transportTestFunction ℝ
        (mapsTo_iff_subset_preimage.2 hUV.subset) φ : F' → ℝ) x⟫_ℝ := by
  set ψ := e.toContinuousLinearEquiv.transportTestFunction ℝ
    (mapsTo_iff_subset_preimage.2 hUV.subset) φ with hψ
  -- Pointwise, both integrands are `Dφ(y) (e⁻¹ ∇u(e y))`.
  have hpt : ∀ y, ⟪e.symm (W1p.gradient u (e y)), ∇ (φ : F → ℝ) y⟫_ℝ =
      ⟪W1p.gradient u (e y), ∇ (ψ : F' → ℝ) (e y)⟫_ℝ := fun y => by
    rw [real_inner_comm, inner_gradient_left, real_inner_comm, inner_gradient_left, hψ,
      ContinuousLinearEquiv.fderiv_transportTestFunction]
    simp
  calc ∫ y in U, ⟪W1p.gradient (W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hUV u) y,
        ∇ (φ : F → ℝ) y⟫_ℝ
      = ∫ y in e ⁻¹' V, ⟪W1p.gradient u (e y), ∇ (ψ : F' → ℝ) (e y)⟫_ℝ := by
        rw [← hUV]
        refine integral_congr_ae ?_
        filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hUV u]
          with y hy
        rw [hy, ← hpt]
        simp
    _ = ∫ x in V, ⟪W1p.gradient u x, ∇ (ψ : F' → ℝ) x⟫_ℝ :=
        e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
          (fun x => ⟪W1p.gradient u x, ∇ (ψ : F' → ℝ) x⟫_ℝ) _

open scoped Distributions Gradient in
/-- *Poisson's equation under a linear isometry.* For a linear isometry equivalence {lean}`e` and
$`U = e^{-1}(V)`, if {lean}`u` solves $`-\Delta u = f` weakly on {lean}`V`, that is
$`\int_V \langle \nabla u, \nabla \psi \rangle = \int_V f \psi` for every test function $`\psi` on
{lean}`V`, then $`u \circ e` solves $`-\Delta(u \circ e) = f \circ e` weakly on {lean}`U`. -/
theorem W1p.setIntegral_inner_gradient_compAffineIsometryEquivL_eq_setIntegral_mul
    (e : F ≃ₗᵢ[ℝ] F') (hUV : (U : Set F) = e ⁻¹' V) (u : W1p volume V p) {f : F' → ℝ}
    (hu : ∀ ψ : 𝓓(V, ℝ),
      ∫ x in V, ⟪W1p.gradient u x, ∇ (ψ : F' → ℝ) x⟫_ℝ = ∫ x in V, f x * ψ x)
    (φ : 𝓓(U, ℝ)) :
    ∫ y in U, ⟪W1p.gradient (W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hUV u) y,
      ∇ (φ : F → ℝ) y⟫_ℝ = ∫ y in U, f (e y) * φ y := by
  rw [W1p.setIntegral_inner_gradient_compAffineIsometryEquivL, hu,
    ← e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding]
  simp [hUV]

/-- *$`L^s` bounds on the values are invariant under rigid changes of coordinates.* For
$`U = g^{-1}(V)`, if $`\|v\|_{L^s(V)} \le C \|v\|_{W^{1,p}(V)}` for every $`v \in W^{1,p}(V)`, then
$`\|u\|_{L^s(U)} \le C \|u\|_{W^{1,p}(U)}` for every $`u \in W^{1,p}(U)`: the value of {lean}`u` is
the value of $`u \circ g^{-1}` composed with {lean}`g`, and precomposition with $`g^{-1}` does not
increase the norm. -/
theorem W1p.eLpNorm_value_le_of_affineIsometryEquiv (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) {s : ℝ≥0∞} {C : ℝ≥0∞}
    (hC : ∀ v : W1p volume V p, eLpNorm (W1p.value v) s (volume.restrict (V : Set F')) ≤ C * ‖v‖ₑ)
    (u : W1p volume U p) :
    eLpNorm (W1p.value u) s (volume.restrict (U : Set F)) ≤ C * ‖u‖ₑ := by
  have hVU : (V : Set F') = g.symm ⁻¹' U :=
    hUV ▸ (g.toHomeomorph.toEquiv.symm_preimage_preimage V).symm
  have hmp := g.symm.measurePreserving.restrict_of_preimage_eq U.isOpen.measurableSet hVU
  calc eLpNorm (W1p.value u) s (volume.restrict (U : Set F))
      = eLpNorm (W1p.value u ∘ g.symm) s (volume.restrict (V : Set F')) :=
        (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp).symm
    _ = eLpNorm (W1p.value (W1p.compAffineIsometryEquivL g.symm hVU u)) s
          (volume.restrict (V : Set F')) :=
        eLpNorm_congr_ae (W1p.value_compAffineIsometryEquivL_ae g.symm hVU u).symm
    _ ≤ C * ‖W1p.compAffineIsometryEquivL g.symm hVU u‖ₑ := hC _
    _ ≤ C * ‖u‖ₑ := by
        gcongr
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (W1p.norm_compAffineIsometryEquivL_le g.symm hVU u)

end AffineIsometry

end TauCeti
