/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.GraphFlattening.Basic
public import TauCeti.Analysis.Sobolev.W1p.BoundaryPart
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of variables in the spaces $`W^{1,p}_{\Gamma}(\Omega)`

The space $`W^{1,p}_{\Gamma}(\Omega)` of Sobolev functions vanishing on $`\Gamma`
({name}`TauCeti.w1pVanishingOnSubmodule`) is transported by changes of variables: if $`p < \infty`,
$`\Phi` is smooth and proper, maps $`U` injectively into $`V`, has derivative bounded on $`U` and
Jacobian determinant bounded away from zero on $`U`, and $`u \in W^{1,p}_{\Gamma}(V)`, then
$`u \circ \Phi \in W^{1,p}_{\Phi^{-1}(\Gamma)}(U)`
({forward}`TauCeti.W1p.compL_mem_w1pVanishingOnSubmodule`). The composite $`\varphi \circ \Phi` of a
generator $`\varphi` is again a generator, since
$`\operatorname{tsupport}(\varphi \circ \Phi) \subseteq \Phi^{-1}(\operatorname{tsupport}(\varphi))`
misses
$`\Phi^{-1}(\operatorname{closure}(\Gamma)) \supseteq \operatorname{closure}(\Phi^{-1}(\Gamma))`,
and the composition operator is continuous.

With an inverse change of variables this is an equivalence. For an affine change of variables
$`x \mapsto A x + b`, with $`A` a continuous linear equivalence, it gives the invariance of
$`W^{1,p}_{\Gamma}` under the rigid motions and the dilations of the pair $`(\Omega, \Gamma)`, for
finite $`p` ({forward}`TauCeti.W1p.compL_affine_mem_w1pVanishingOnSubmodule_iff`). Precomposition
with a linear automorphism needs no density argument, so it preserves $`W^{1,p}_{\Gamma}` for every
exponent ({forward}`TauCeti.W1p.compContinuousLinearEquivL_mem_w1pVanishingOnSubmodule`), dilations
at $`p = \infty` included. For smooth proper measure-preserving changes of variables, in particular
rigid motions, the transport also holds at $`p = \infty`
({forward}`TauCeti.W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule`), and for rigid motions
it is an equivalence
({forward}`TauCeti.W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule_iff`).

For finite $`p`, smoothness of a proper measure-preserving $`\Phi` can be replaced by a local
Lipschitz bound
({forward}`TauCeti.W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_of_locallyLipschitz`). The
composite $`\varphi \circ \Phi` of a generator is then only locally Lipschitz, with compact support
missing $`\operatorname{closure}(\Phi^{-1}(\Gamma))`, which suffices for membership in
$`W^{1,p}_{\Phi^{-1}(\Gamma)}(U)`
({name}`TauCeti.W1p.mem_w1pVanishingOnSubmodule_of_locallyLipschitz`). For a homeomorphism whose
inverse is locally Lipschitz too, this is an equivalence. Its main instance is the shear
$`(t, y) \mapsto (t - \gamma y, y)` of $`\mathbb{R} \times F` by a Lipschitz $`\gamma`
({name}`TauCeti.graphFlattening`), which carries the region above the graph of $`\gamma` onto a
half-space and is not differentiable where $`\gamma` is not: Sobolev functions vanishing on a part
of a Lipschitz graph correspond to Sobolev functions vanishing on the matching part of the flat
boundary. At $`p = \infty` the transport fails for such shears: for $`\gamma y = |y|` on
$`\mathbb{R} \times \mathbb{R}` and $`\Gamma = \emptyset`, composing a test function whose
$`t`-derivative does not vanish on the line $`y = 0` with the shear creates a jump of the gradient
across that line, which no $`W^{1,\infty}`-limit of smooth functions has.

The same transport carries Poincaré–Friedrichs inequalities
$`\|u\|_{L^p(\Omega)} \le C \|\nabla u\|_{L^p(\Omega)}` on $`W^{1,p}_{\Gamma}(\Omega)`.
Precomposition with a linear automorphism $`e` multiplies both $`L^p` norms by the same power of
$`|\det e|`, and multiplies the gradient by $`e^*` inside, so a constant $`C` for
$`(e^{-1}(\Omega), e^{-1}(\Gamma))` gives the constant $`\|e\| C` for $`(\Omega, \Gamma)`.

Under the dilation by $`r \ne 0`, the dilate $`u (r \cdot \cdot)` of
$`u \in W^{1,p}_{r \Gamma}(r V)` lies in $`W^{1,p}_{\Gamma}(V)`, its $`L^p` norm is
$`|r|^{-n/p} \|u\|_p` and that of its gradient is $`|r|^{1 - n/p} \|\nabla u\|_p`, where $`n` is the
dimension. So a Poincaré–Friedrichs inequality $`\|v\|_p \le C \|\nabla v\|_p` on
$`W^{1,p}_{\Gamma}(V)` is equivalent to $`\|u\|_p \le |r| C \|\nabla u\|_p` on
$`W^{1,p}_{r \Gamma}(r V)`: the Poincaré–Friedrichs constant scales linearly under dilation
({forward}`TauCeti.W1p.forall_norm_value_le_mul_norm_gradient_iff_of_eq_smul`).

## Main results

* {forward}`TauCeti.W1p.compL_mem_w1pVanishingOnSubmodule`: for $`p < \infty`, precomposition with a
  smooth proper change of variables admissible for {name (full := TauCeti.W1p.compL)}`W1p.compL`
  maps $`W^{1,p}_{\Gamma}(V)` into $`W^{1,p}_{\Phi^{-1}(\Gamma)}(U)`.
* {forward}`TauCeti.W1p.compL_mem_w1pVanishingOnSubmodule_iff`: the equivalence for a change of
  variables with a smooth proper inverse.
* {forward}`TauCeti.W1p.compL_affine_mem_w1pVanishingOnSubmodule_iff`: the affine case, which
  contains the rigid motions and the dilations.
* {forward}`TauCeti.W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule`: smooth proper
  measure-preserving changes of variables, for every exponent $`1 \le p \le \infty`.
* {forward}`TauCeti.W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule_iff`: rigid motions for
  every exponent $`1 \le p \le \infty`.
* {forward}`TauCeti.W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_of_locallyLipschitz`: for
  $`p < \infty`, locally Lipschitz proper measure-preserving changes of variables, with the
  equivalence {forward}`TauCeti.W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_iff` for
  homeomorphisms.
* {forward}`TauCeti.W1p.compMeasurePreservingL_graphFlattening_mem_w1pVanishingOnSubmodule_iff`: for
  $`p < \infty`, invariance of $`W^{1,p}_{\Gamma}` under the shears flattening Lipschitz graphs.
* {forward}`TauCeti.W1p.compContinuousLinearEquivL_mem_w1pVanishingOnSubmodule`: precomposition with
  a linear automorphism $`e` maps $`W^{1,p}_{\Gamma}(V)` into
  $`W^{1,p}_{e^{-1}(\Gamma)}(e^{-1}(V))`, for every exponent $`1 \le p \le \infty`.
* {forward (full := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_continuousLinearEquiv)}`W1p.norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_continuousLinearEquiv`,
  in the namespace TauCeti: a Poincaré–Friedrichs inequality $`\|u\|_p \le C \|\nabla u\|_p` on
  $`W^{1,p}_{e^{-1}(\Gamma)}(e^{-1}(V))` gives one with constant $`\|e\| C` on
  $`W^{1,p}_{\Gamma}(V)`, for a linear automorphism $`e`.
* {forward}`TauCeti.W1p.forall_norm_value_le_mul_norm_gradient_iff_of_eq_smul`: the
  Poincaré–Friedrichs constant of $`(r V, r \Gamma)` is $`|r|` times that of $`(V, \Gamma)`, for
  every exponent $`1 \le p \le \infty`.

## References

* S. Bauer, D. Pauly, M. Schomburg, *The Maxwell compactness property in bounded weak Lipschitz
  domains with mixed boundary conditions*, SIAM J. Math. Anal. 48 (2016), Lemma 3.1 and
  Appendix A (boundary parts are transported by bi-Lipschitz charts).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology ContDiff Pointwise

namespace TauCeti

/-- *The generator argument.* A continuous linear operator $`T : W^{1,p}(V) \to W^{1,p}(U)` that
sends the restriction of each test function $`\varphi` to the restriction of $`\varphi \circ \Phi`,
for a smooth proper {lean}`Φ`, maps $`W^{1,p}_{\Gamma}(V)` into $`W^{1,p}_{\Phi^{-1}(\Gamma)}(U)`:
the support of $`\varphi \circ \Phi` lies in $`\Phi^{-1}(\operatorname{tsupport}(\varphi))`, which
misses
$`\Phi^{-1}(\operatorname{closure}(\Gamma)) \supseteq \operatorname{closure}(\Phi^{-1}(\Gamma))`. -/
private theorem map_mem_w1pVanishingOnSubmodule_of_compOfIsProperMap {D D' : Type*}
    [MeasurableSpace D] [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    [BorelSpace D] {mu : Measure D} [mu.IsAddHaarMeasure] [MeasurableSpace D']
    [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D'] [BorelSpace D']
    {nu : Measure D'} [nu.IsAddHaarMeasure] {U : Opens D} {V : Opens D'} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {Φ : D → D'} (hΦc : ContDiff ℝ ∞ Φ) (hΦp : IsProperMap Φ)
    (T : W1p nu V p →L[ℝ] W1p mu U p)
    (hT : ∀ φ : 𝓓((⊤ : Opens D'), ℝ),
      T (W1p.restrictL (le_top : V ≤ ⊤) (W1p.ofTestFunctionₗ nu ⊤ p φ)) =
        W1p.restrictL (le_top : U ≤ ⊤)
          (W1p.ofTestFunctionₗ mu ⊤ p (φ.compOfIsProperMap hΦc.contDiffOn hΦp (subset_univ _))))
    {Γ : Set D'} {u : W1p nu V p} (hu : u ∈ w1pVanishingOnSubmodule nu V p Γ) :
    T u ∈ w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ) := by
  refine w1pVanishingOnSubmodule_subset_of_isClosed
    ((w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ)).isClosed.preimage T.continuous)
    (fun φ hφ => ?_) hu
  rw [mem_preimage, hT]
  exact W1p.restrictL_ofTestFunctionₗ_mem_w1pVanishingOnSubmodule
    (((hφ.preimage Φ).mono_left
      (φ.tsupport_compOfIsProperMap_subset hΦc.contDiffOn hΦp _)).mono_right
        (hΦp.continuous.closure_preimage_subset Γ))

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {U V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Γ : Set E}

section ChangeOfVariables

variable {L c : ℝ} (Φ : E → E) (hp : p ≠ ⊤) (hΦ : DifferentiableOn ℝ Φ U) (hinj : InjOn Φ U)
  (hmaps : MapsTo Φ U V) (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ L) (hc : 0 < c)
  (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|)

/-- *Changes of variables preserve vanishing on a boundary part.* Let $`p < \infty`, and let
{lean}`Φ` be a change of variables admissible for {name}`W1p.compL`: it maps {lean}`U` injectively
into {lean}`V`, with $`\|\operatorname{fderiv} \Phi\| \le L` and
$`0 < c \le |\det \operatorname{fderiv} \Phi|` on {lean}`U`. If {lean}`Φ` is moreover smooth and
proper, precomposition with {lean}`Φ` maps $`W^{1,p}_{\Gamma}(V)` into
$`W^{1,p}_{\Phi^{-1}(\Gamma)}(U)`. -/
theorem W1p.compL_mem_w1pVanishingOnSubmodule (hΦc : ContDiff ℝ ∞ Φ) (hΦp : IsProperMap Φ)
    {u : W1p mu V p} (hu : u ∈ w1pVanishingOnSubmodule mu V p Γ) :
    W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u ∈ w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ) := by
  refine map_mem_w1pVanishingOnSubmodule_of_compOfIsProperMap hΦc hΦp _ (fun φ => ?_) hu
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_compL_ae Φ hp hΦ hinj hmaps hL hc hdet _,
    ae_comp_of_map_absolutelyContinuous (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn mu U.isOpen hΦ hinj hmaps hc hdet))
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : V ≤ ⊤) φ),
    W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : U ≤ ⊤) _]
    with x h1 h2 h3
  rw [h1, h2, h3, TestFunction.compOfIsProperMap_apply, Function.comp_apply]

/-- *Invariance of $`W^{1,p}_{\Gamma}` under changes of variables.* Let $`p < \infty`. If {lean}`Φ`
and {lean}`Ψ` are smooth and proper, {lean}`Φ` maps {lean}`U` injectively into {lean}`V`, {lean}`Ψ`
maps {lean}`V` into {lean}`U`, both have bounded derivative and Jacobian determinant bounded away
from zero on their domains, and $`\Phi \circ \Psi = id`, then $`u \circ \Phi` lies in
$`W^{1,p}_{\Phi^{-1}(\Gamma)}(U)` exactly when {lean}`u` lies in $`W^{1,p}_{\Gamma}(V)`. -/
theorem W1p.compL_mem_w1pVanishingOnSubmodule_iff {Ψ : E → E} {L' c' : ℝ}
    (hΦc : ContDiff ℝ ∞ Φ) (hΦp : IsProperMap Φ) (hΨc : ContDiff ℝ ∞ Ψ) (hΨp : IsProperMap Ψ)
    (hΨmaps : MapsTo Ψ V U) (hΨL : ∀ y ∈ (V : Set E), ‖fderiv ℝ Ψ y‖ ≤ L') (hc' : 0 < c')
    (hΨdet : ∀ y ∈ (V : Set E), c' ≤ |(fderiv ℝ Ψ y).det|) (hΦΨ : Function.RightInverse Ψ Φ)
    {u : W1p mu V p} :
    W1p.compL Φ hp hΦ hinj hmaps hL hc hdet u ∈ w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ) ↔
      u ∈ w1pVanishingOnSubmodule mu V p Γ := by
  refine ⟨fun hu => ?_, W1p.compL_mem_w1pVanishingOnSubmodule Φ hp hΦ hinj hmaps hL hc hdet
    hΦc hΦp⟩
  have hΨ : DifferentiableOn ℝ Ψ V := (hΨc.differentiable (by simp)).differentiableOn
  have hΨinj : InjOn Ψ V := hΦΨ.injective.injOn
  have h := W1p.compL_mem_w1pVanishingOnSubmodule Ψ hp hΨ hΨinj hΨmaps hΨL hc' hΨdet hΨc hΨp hu
  rwa [← preimage_comp, hΦΨ.comp_eq_id, preimage_id,
    W1p.compL_compL_of_leftInvOn Ψ hp hΨ hΨinj hΨmaps hΨL hc' hΨdet hΦ hinj hmaps hL hc hdet
      (fun y _ => hΦΨ y)] at h

end ChangeOfVariables

/-! ### Affine changes of variables: rigid motions and dilations -/

/-- *Invariance of $`W^{1,p}_{\Gamma}` under affine changes of variables*, among them the rigid
motions and the dilations: for a continuous linear equivalence {lean}`A`, $`b \in E`,
$`\Phi x = A x + b` and $`U = \Phi^{-1}(V)`, the function $`u \circ \Phi` lies in
$`W^{1,p}_{\Phi^{-1}(\Gamma)}(U)` exactly when {lean}`u` lies in $`W^{1,p}_{\Gamma}(V)`, for
$`1 \le p < \infty`. The regularity hypotheses of {name}`TauCeti.W1p.compL` are arguments, since
they appear in the statement; each holds for every such $`\Phi`. -/
theorem W1p.compL_affine_mem_w1pVanishingOnSubmodule_iff {L c : ℝ} (hp : p ≠ ⊤) (A : E ≃L[ℝ] E)
    (b : E) (hUV : (U : Set E) = (fun x => A x + b) ⁻¹' V)
    (hΦ : DifferentiableOn ℝ (fun x => A x + b) U) (hinj : InjOn (fun x => A x + b) U)
    (hmaps : MapsTo (fun x => A x + b) U V)
    (hL : ∀ x ∈ (U : Set E), ‖fderiv ℝ (fun x => A x + b) x‖ ≤ L) (hc : 0 < c)
    (hdet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ (fun x => A x + b) x).det|) {u : W1p mu V p} :
    W1p.compL (fun x => A x + b) hp hΦ hinj hmaps hL hc hdet u ∈
        w1pVanishingOnSubmodule mu U p ((fun x => A x + b) ⁻¹' Γ) ↔
      u ∈ w1pVanishingOnSubmodule mu V p Γ := by
  have hΦc : ContDiff ℝ ∞ (fun x => A x + b) := (A : E →L[ℝ] E).contDiff.add contDiff_const
  have hΨc : ContDiff ℝ ∞ (fun y => A.symm y + -A.symm b) :=
    (A.symm : E →L[ℝ] E).contDiff.add contDiff_const
  have hΦp : IsProperMap (fun x => A x + b) :=
    ((A.toHomeomorph).trans (Homeomorph.addRight b)).isProperMap
  have hΨp : IsProperMap (fun y => A.symm y + -A.symm b) :=
    ((A.symm.toHomeomorph).trans (Homeomorph.addRight (-A.symm b))).isProperMap
  have hdet' : (A.symm : E →L[ℝ] E).det ≠ 0 :=
    (LinearEquiv.isUnit_det' A.symm.toLinearEquiv).ne_zero
  refine W1p.compL_mem_w1pVanishingOnSubmodule_iff _ hp hΦ hinj hmaps hL hc hdet hΦc hΦp hΨc hΨp
    (fun y hy => by rw [hUV]; simpa using hy)
    (L' := ‖(A.symm : E →L[ℝ] E)‖)
    (fun y _ => by rw [fderiv_add_const, ContinuousLinearEquiv.fderiv]) (abs_pos.2 hdet')
    (fun y _ => by rw [fderiv_add_const, ContinuousLinearEquiv.fderiv]) fun y => by simp

/-! ### Poincaré–Friedrichs constants under linear changes of variables -/

/-- *Linear changes of variables preserve vanishing on a boundary part.* For every exponent
$`1 \le p \le \infty`, a linear automorphism {lean}`e` of {lean}`E` and $`U = e^{-1}(V)`,
precomposition with {lean}`e` maps $`W^{1,p}_{\Gamma}(V)` into $`W^{1,p}_{e^{-1}(\Gamma)}(U)`. -/
theorem W1p.compContinuousLinearEquivL_mem_w1pVanishingOnSubmodule (e : E ≃L[ℝ] E)
    (hUV : (U : Set E) = e ⁻¹' V) {u : W1p mu V p} (hu : u ∈ w1pVanishingOnSubmodule mu V p Γ) :
    W1p.compContinuousLinearEquivL e hUV u ∈ w1pVanishingOnSubmodule mu U p (e ⁻¹' Γ) := by
  refine map_mem_w1pVanishingOnSubmodule_of_compOfIsProperMap (Φ := e) e.contDiff
    e.toHomeomorph.isProperMap _ (fun φ => ?_) hu
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_compContinuousLinearEquivL_ae (p := p) e hUV _,
    (e.quasiMeasurePreserving_restrict mu (hUV ▸ mapsTo_preimage e V)).ae
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : V ≤ ⊤) φ),
    W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : U ≤ ⊤) _]
    with x h1 h2 h3
  rw [h1, h2, h3]
  exact (congrFun (TestFunction.compOfIsProperMap_apply _ _ _ _) x).symm

/-- A bound $`\|u\|_p \le b` with $`b \le 0` forces $`u = 0`, so {lean}`u` satisfies every bound of
Poincaré type. -/
private theorem W1p.norm_value_le_mul_norm_gradient_of_norm_value_le_of_nonpos {u : W1p mu V p}
    {b : ℝ} (h : ‖W1p.value u‖ ≤ b) (hb : b ≤ 0) (a : ℝ) :
    ‖W1p.value u‖ ≤ a * ‖W1p.gradient u‖ := by
  obtain rfl : u = 0 :=
    W1p.ext_value (by rw [map_zero]; exact norm_le_zero_iff.1 (h.trans hb))
  simp

/-- *Poincaré–Friedrichs constants under linear changes of variables.* Let $`1 \le p \le \infty`,
let {lean}`e` be a linear automorphism of {lean}`E`, and let $`U = e^{-1}(V)`. If
$`\|w\|_{L^p(U)} \le C \|\nabla w\|_{L^p(U)}` for every $`w \in W^{1,p}_{e^{-1}(\Gamma)}(U)`, then
$`\|u\|_{L^p(V)} \le \|e\| C \|\nabla u\|_{L^p(V)}` for every $`u \in W^{1,p}_{\Gamma}(V)`. For a
linear isometry the constant is unchanged. -/
theorem W1p.norm_value_le_mul_norm_gradient_of_mem_w1pVanishingOnSubmodule_of_continuousLinearEquiv
    (e : E ≃L[ℝ] E) (hUV : (U : Set E) = e ⁻¹' V) {C : ℝ}
    (hC : ∀ w ∈ w1pVanishingOnSubmodule mu U p (e ⁻¹' Γ),
      ‖W1p.value w‖ ≤ C * ‖W1p.gradient w‖)
    {u : W1p mu V p} (hu : u ∈ w1pVanishingOnSubmodule mu V p Γ) :
    ‖W1p.value u‖ ≤ ‖(e : E →L[ℝ] E)‖ * C * ‖W1p.gradient u‖ := by
  -- With `w = u ∘ e` and `K = |det e| ^ (-1/p)`: `‖w‖ = K ‖u‖` and `‖∇w‖ ≤ ‖e‖ K ‖∇u‖`.
  set w := W1p.compContinuousLinearEquivL (mu := mu) e hUV u
  have hgrad := W1p.norm_gradient_compContinuousLinearEquivL_le e hUV u
  have h := hC w (W1p.compContinuousLinearEquivL_mem_w1pVanishingOnSubmodule e hUV hu)
  rw [W1p.norm_value_compContinuousLinearEquivL e hUV u] at h
  set K := |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal
  have hK : 0 < K := Real.rpow_pos_of_pos
    (abs_pos.2 (inv_ne_zero (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero)) _
  rcases le_or_gt 0 C with hC0 | hC0
  · refine le_of_mul_le_mul_left ?_ hK
    calc K * ‖W1p.value u‖ ≤ C * (‖(e : E →L[ℝ] E)‖ * (K * ‖W1p.gradient u‖)) :=
          h.trans (mul_le_mul_of_nonneg_left hgrad hC0)
      _ = K * (‖(e : E →L[ℝ] E)‖ * C * ‖W1p.gradient u‖) := by ring
  · -- A negative constant forces `u = 0`.
    refine W1p.norm_value_le_mul_norm_gradient_of_norm_value_le_of_nonpos (b := 0) ?_ le_rfl _
    nlinarith [norm_nonneg (W1p.value u), norm_nonneg (W1p.gradient w)]

/-! ### Measure-preserving changes of variables and rigid motions at every exponent -/

section MeasurePreserving

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {nu : Measure E'} [nu.IsAddHaarMeasure] {V : Opens E'}
  {Φ : E → E'} {M : ℝ}

/-- *Measure-preserving changes of variables preserve vanishing on a boundary part*, for every
exponent: if {lean}`Φ` is smooth, proper and measure-preserving and $`U = \Phi^{-1}(V)`,
precomposition with {lean}`Φ` maps $`W^{1,p}_{\Gamma}(V)` into $`W^{1,p}_{\Phi^{-1}(\Gamma)}(U)`. -/
theorem W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule (hΦc : ContDiff ℝ ∞ Φ)
    (hΦp : IsProperMap Φ) (hΦ : MeasurePreserving Φ mu nu) (hUV : (U : Set E) = Φ ⁻¹' V)
    (hΦl : LocallyLipschitzOn U Φ) (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {Γ : Set E'}
    {u : W1p nu V p} (hu : u ∈ w1pVanishingOnSubmodule nu V p Γ) :
    W1p.compMeasurePreservingL hΦ hUV hΦl hM u ∈ w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ) := by
  refine map_mem_w1pVanishingOnSubmodule_of_compOfIsProperMap hΦc hΦp _ (fun φ => ?_) hu
  refine W1p.ext_value (Lp.ext ?_)
  filter_upwards [W1p.value_compMeasurePreservingL_ae (p := p) hΦ hUV hΦl hM _,
    (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV).quasiMeasurePreserving.ae
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := nu) (p := p) (le_top : V ≤ ⊤) φ),
    W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : U ≤ ⊤) _]
    with x h1 h2 h3
  rw [h1, h2, h3, TestFunction.compOfIsProperMap_apply, Function.comp_apply]

/-- *Lipschitz measure-preserving changes of variables preserve vanishing on a boundary part.* Let
$`1 \le p < \infty`, let {lean}`Φ` be locally Lipschitz, proper and measure-preserving, and let
$`U = \Phi^{-1}(V)`. Then precomposition with {lean}`Φ` maps $`W^{1,p}_{\Gamma}(V)` into
$`W^{1,p}_{\Phi^{-1}(\Gamma)}(U)`. Unlike in
{name}`TauCeti.W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule`, {lean}`Φ` need not be
smooth, as for the shear flattening the region above a Lipschitz graph. -/
theorem W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_of_locallyLipschitz
    (hp : p ≠ ⊤) (hΦlip : LocallyLipschitz Φ) (hΦp : IsProperMap Φ)
    (hΦ : MeasurePreserving Φ mu nu) (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {Γ : Set E'} {u : W1p nu V p}
    (hu : u ∈ w1pVanishingOnSubmodule nu V p Γ) :
    W1p.compMeasurePreservingL hΦ hUV hΦl hM u ∈ w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ) := by
  refine w1pVanishingOnSubmodule_subset_of_isClosed
    ((w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ)).isClosed.preimage
      (W1p.compMeasurePreservingL hΦ hUV hΦl hM).continuous) (fun φ hφ => ?_) hu
  -- The composite `φ ∘ Φ` of a generator is locally Lipschitz, and its support lies in the
  -- compact set `Φ⁻¹(tsupport φ)`, which misses `Φ⁻¹(closure Γ) ⊇ closure (Φ⁻¹(Γ))`.
  have hts : tsupport (⇑φ ∘ Φ) ⊆ Φ ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage (φ : E' → ℝ) hΦp.continuous
  refine W1p.mem_w1pVanishingOnSubmodule_of_locallyLipschitz hp
    ((φ.contDiff.of_le (by simp)).locallyLipschitz.comp hΦlip)
    ((hΦp.isCompact_preimage φ.hasCompactSupport.isCompact).of_isClosed_subset isClosed_closure hts)
    (((hφ.preimage Φ).mono_left hts).mono_right (hΦp.continuous.closure_preimage_subset Γ)) ?_
  filter_upwards [W1p.value_compMeasurePreservingL_ae (p := p) hΦ hUV hΦl hM _,
    (hΦ.restrict_of_preimage_eq V.isOpen.measurableSet hUV).quasiMeasurePreserving.ae
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := nu) (p := p) (le_top : V ≤ ⊤) φ)]
    with x h1 h2
  rw [h1, h2, Function.comp_apply]

/-- *Invariance of $`W^{1,p}_{\Gamma}` under Lipschitz measure-preserving homeomorphisms.* Let
$`1 \le p < \infty`, let {lean}`Φ` be a measure-preserving homeomorphism such that {lean}`Φ` and
$`\Phi^{-1}` are locally Lipschitz, and let $`U = \Phi^{-1}(V)`. If the derivative of $`\Phi^{-1}`
is bounded on {lean}`V`, then $`u \circ \Phi` lies in $`W^{1,p}_{\Phi^{-1}(\Gamma)}(U)` exactly when
{lean}`u` lies in $`W^{1,p}_{\Gamma}(V)`. -/
theorem W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_iff (hp : p ≠ ⊤) (Φ : E ≃ₜ E')
    (hΦlip : LocallyLipschitz Φ) (hΨlip : LocallyLipschitz Φ.symm)
    (hΦ : MeasurePreserving Φ mu nu) (hUV : (U : Set E) = Φ ⁻¹' V) (hΦl : LocallyLipschitzOn U Φ)
    (hM : ∀ x ∈ (U : Set E), ‖fderiv ℝ Φ x‖ ≤ M) {M' : ℝ}
    (hM' : ∀ y ∈ (V : Set E'), ‖fderiv ℝ Φ.symm y‖ ≤ M') {Γ : Set E'} {u : W1p nu V p} :
    W1p.compMeasurePreservingL hΦ hUV hΦl hM u ∈ w1pVanishingOnSubmodule mu U p (Φ ⁻¹' Γ) ↔
      u ∈ w1pVanishingOnSubmodule nu V p Γ := by
  refine ⟨fun hu => ?_, W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_of_locallyLipschitz
    hp hΦlip Φ.isProperMap hΦ hUV hΦl hM⟩
  have hΨ : MeasurePreserving Φ.symm nu mu := by
    rw [← Φ.toMeasurableEquiv_symm_coe]
    exact MeasurePreserving.symm _ (by rwa [Φ.toMeasurableEquiv_coe])
  have hVU : (V : Set E') = Φ.symm ⁻¹' U := by
    rw [hUV, ← preimage_comp, Φ.self_comp_symm, preimage_id]
  have h := W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_of_locallyLipschitz hp hΨlip
    Φ.symm.isProperMap hΨ hVU hΨlip.locallyLipschitzOn hM' hu
  rwa [W1p.compMeasurePreservingL_compMeasurePreservingL hΨ hVU _ hM' hΦ hUV hΦl hM
    (fun y _ => Φ.apply_symm_apply y), ← preimage_comp, Φ.self_comp_symm, preimage_id] at h

end MeasurePreserving

/-! ### Lipschitz shears -/

section GraphFlattening

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {U V : Opens (WithLp 2 (ℝ × F))} {M : ℝ}

open scoped NNReal in
/-- *Invariance of $`W^{1,p}_{\Gamma}` under Lipschitz shears.* Let $`1 \le p < \infty`, let
{lean}`γ` be Lipschitz, and let $`U = \Phi^{-1}(V)` for the shear $`\Phi(t, y) = (t - \gamma y, y)`
of $`\mathbb{R} \times F` ({name}`TauCeti.graphFlattening`), which flattens the region above the
graph of {lean}`γ`. Then $`u \circ \Phi` lies in $`W^{1,p}_{\Phi^{-1}(\Gamma)}(U)` exactly when
{lean}`u` lies in $`W^{1,p}_{\Gamma}(V)`. The regularity hypotheses of
{name}`TauCeti.W1p.compMeasurePreservingL` are arguments, since they appear in the statement; each
holds for every such $`\Phi` ({name}`TauCeti.lipschitzWith_graphFlattening`). -/
theorem W1p.compMeasurePreservingL_graphFlattening_mem_w1pVanishingOnSubmodule_iff (hp : p ≠ ⊤)
    {γ : F → ℝ} {K : ℝ≥0} (hγ : LipschitzWith K γ)
    (hUV : (U : Set (WithLp 2 (ℝ × F))) = graphFlattening γ hγ.continuous ⁻¹' V)
    (hΦl : LocallyLipschitzOn U (graphFlattening γ hγ.continuous))
    (hM : ∀ x ∈ (U : Set (WithLp 2 (ℝ × F))), ‖fderiv ℝ (graphFlattening γ hγ.continuous) x‖ ≤ M)
    {Γ : Set (WithLp 2 (ℝ × F))} {u : W1p volume V p} :
    W1p.compMeasurePreservingL (measurePreserving_graphFlattening γ hγ.continuous) hUV hΦl hM u ∈
        w1pVanishingOnSubmodule volume U p (graphFlattening γ hγ.continuous ⁻¹' Γ) ↔
      u ∈ w1pVanishingOnSubmodule volume V p Γ :=
  W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule_iff hp _
    (lipschitzWith_graphFlattening hγ).locallyLipschitz
    (lipschitzWith_graphFlattening_symm hγ).locallyLipschitz _ hUV hΦl hM
    (fun _ _ => norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_graphFlattening_symm hγ))

end GraphFlattening

section AffineIsometry

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  [FiniteDimensional ℝ F'] [MeasurableSpace F'] [BorelSpace F'] {U : Opens F} {V : Opens F'}

/-- *Rigid motions preserve vanishing on a boundary part*, for every exponent: for an affine
isometry {lean}`g` and $`U = g^{-1}(V)`, precomposition with {lean}`g` maps $`W^{1,p}_{\Gamma}(V)`
into $`W^{1,p}_{g^{-1}(\Gamma)}(U)`. -/
theorem W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) {Γ : Set F'} {u : W1p volume V p}
    (hu : u ∈ w1pVanishingOnSubmodule volume V p Γ) :
    W1p.compAffineIsometryEquivL g hUV u ∈ w1pVanishingOnSubmodule volume U p (g ⁻¹' Γ) := by
  -- `u ∘ g` is the measure-preserving composite of `u` with `g`; the body of
  -- `W1p.compAffineIsometryEquivL` is not exposed outside its module, so compare values.
  have h : W1p.compAffineIsometryEquivL g hUV u = W1p.compMeasurePreservingL (M := 1)
      g.measurePreserving hUV g.lipschitzWith.locallyLipschitz.locallyLipschitzOn
      (fun x _ => g.norm_fderiv_le x) u :=
    W1p.ext_value (Lp.ext ((W1p.value_compAffineIsometryEquivL_ae g hUV u).trans
      (W1p.value_compMeasurePreservingL_ae _ _ _ _ u).symm))
  rw [h]
  exact W1p.compMeasurePreservingL_mem_w1pVanishingOnSubmodule
    g.toAffineIsometry.toContinuousAffineMap.contDiff g.toHomeomorph.isProperMap _ _ _ _ hu

/-- *Invariance of $`W^{1,p}_{\Gamma}` under rigid motions*, for every exponent: for an affine
isometry {lean}`g` and $`U = g^{-1}(V)`, the function $`u \circ g` lies in
$`W^{1,p}_{g^{-1}(\Gamma)}(U)` exactly when {lean}`u` lies in $`W^{1,p}_{\Gamma}(V)`. -/
@[simp]
theorem W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule_iff (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) {Γ : Set F'} {u : W1p volume V p} :
    W1p.compAffineIsometryEquivL g hUV u ∈ w1pVanishingOnSubmodule volume U p (g ⁻¹' Γ) ↔
      u ∈ w1pVanishingOnSubmodule volume V p Γ := by
  have hVU : (V : Set F') = g.symm ⁻¹' U := by
    rw [hUV, ← preimage_comp]
    ext x
    simp
  refine ⟨fun hu => ?_, W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule g hUV⟩
  have h := W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule g.symm hVU hu
  rwa [W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL, ← preimage_comp,
    show ⇑g ∘ ⇑g.symm = id from funext g.apply_symm_apply, preimage_id] at h

end AffineIsometry

/-! ### Dilations and the Poincaré–Friedrichs constant -/

section Dilation

open scoped Pointwise

/-- *The dilate of a Sobolev function.* Let $`1 \le p \le \infty`, $`r \ne 0` and
{lean}`(U : Set E) = r • (V : Set E)`. For $`u \in W^{1,p}(U)`, the dilate
$`v = u (r \cdot \cdot) \in W^{1,p}(V)` lies in $`W^{1,p}_{\Gamma}(V)` when {lean}`u` lies in
$`W^{1,p}_{r \Gamma}(U)`, and $`\|v\|_p = d \|u\|_p`, $`\|\nabla v\|_p = |r| d \|\nabla u\|_p` for
$`d = |r|^{-n/p} > 0`. -/
private theorem exists_pos_dilate {r : ℝ} (hr : r ≠ 0)
    (hUV : (U : Set E) = r • (V : Set E)) (Γ : Set E) (u : W1p mu U p) :
    ∃ d > 0, ∃ v : W1p mu V p,
      (u ∈ w1pVanishingOnSubmodule mu U p (r • Γ) → v ∈ w1pVanishingOnSubmodule mu V p Γ) ∧
      ‖W1p.value v‖ = d * ‖W1p.value u‖ ∧ ‖W1p.gradient v‖ = |r| * (d * ‖W1p.gradient u‖) := by
  -- The dilation `e x = r • x` as a continuous linear equivalence, mapping `V` onto `U`.
  set e : E ≃L[ℝ] E := (LinearEquiv.smulOfNeZero ℝ E r hr).toContinuousLinearEquiv
  have he' : (e : E →L[ℝ] E) = r • ContinuousLinearMap.id ℝ E := by
    ext x
    simp [e]
  have hpre (S : Set E) : e ⁻¹' (r • S) = S := by
    ext x
    simp [e, smul_mem_smul_set_iff₀ hr]
  have hVU : (V : Set E) = e ⁻¹' U := by rw [hUV, hpre]
  have hdet : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 :=
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  set v := W1p.compContinuousLinearEquivL e hVU u
  -- The adjoint of `e = r • id` is `r • id`.
  have hgae : W1p.gradient v =ᵐ[mu.restrict V] r • (W1p.gradient u ∘ e) := by
    filter_upwards [W1p.gradient_compContinuousLinearEquivL_ae e hVU u] with x hx
    rw [hx, he', map_smul, ContinuousLinearMap.adjoint_id]
    simp
  -- Both norms are those on `U` scaled by `d = |det e|^{-1/p}`, by the change of variables `e`.
  refine ⟨|(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| ^ (1 / p).toReal,
    Real.rpow_pos_of_pos (abs_pos.2 (inv_ne_zero hdet)) _, v, fun hu => ?_,
    W1p.norm_value_compContinuousLinearEquivL e hVU u, ?_⟩
  · simpa [hpre] using W1p.compContinuousLinearEquivL_mem_w1pVanishingOnSubmodule e hVU hu
  · rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgae, eLpNorm_const_smul, hVU,
      Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage, ENNReal.toReal_mul,
      ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (abs_nonneg _)]

/-- One direction of {forward}`TauCeti.W1p.forall_norm_value_le_mul_norm_gradient_iff_of_eq_smul`: a
Poincaré–Friedrichs inequality with constant {lean}`C` on $`W^{1,p}_{\Gamma}(V)` gives one with
constant $`|r| C` on $`W^{1,p}_{r \Gamma}(r V)`, by testing it on dilates. -/
private theorem norm_value_le_mul_norm_gradient_of_eq_smul {r C : ℝ} (hr : r ≠ 0)
    (hUV : (U : Set E) = r • (V : Set E))
    (h : ∀ v ∈ w1pVanishingOnSubmodule mu V p Γ, ‖W1p.value v‖ ≤ C * ‖W1p.gradient v‖)
    {u : W1p mu U p} (hu : u ∈ w1pVanishingOnSubmodule mu U p (r • Γ)) :
    ‖W1p.value u‖ ≤ |r| * C * ‖W1p.gradient u‖ := by
  obtain ⟨d, hd, v, hv, hval, hgrad⟩ := exists_pos_dilate hr hUV Γ u
  have hvu := h v (hv hu)
  rw [hval, hgrad] at hvu
  refine le_of_mul_le_mul_left ?_ hd
  linarith

/-- *The Poincaré–Friedrichs constant scales linearly under dilation.* Let $`1 \le p \le \infty`,
$`r \ne 0` and {lean}`(U : Set E) = r • (V : Set E)`. Then
$`\|u\|_{L^p} \le |r| C \|\nabla u\|_{L^p}` for every $`u \in W^{1,p}_{r \Gamma}(U)` exactly when
$`\|v\|_{L^p} \le C \|\nabla v\|_{L^p}` for every $`v \in W^{1,p}_{\Gamma}(V)`: the best constant
for the pair $`(r V, r \Gamma)` is $`|r|` times the best constant for $`(V, \Gamma)`. -/
theorem W1p.forall_norm_value_le_mul_norm_gradient_iff_of_eq_smul {r C : ℝ} (hr : r ≠ 0)
    (hUV : (U : Set E) = r • (V : Set E)) :
    (∀ u ∈ w1pVanishingOnSubmodule mu U p (r • Γ), ‖W1p.value u‖ ≤ |r| * C * ‖W1p.gradient u‖) ↔
      ∀ v ∈ w1pVanishingOnSubmodule mu V p Γ, ‖W1p.value v‖ ≤ C * ‖W1p.gradient v‖ := by
  refine ⟨fun h v hv => ?_, fun h u hu => norm_value_le_mul_norm_gradient_of_eq_smul hr hUV h hu⟩
  -- Dilate back by `r⁻¹`: `V = r⁻¹ U` and `Γ = r⁻¹ (r Γ)`.
  have hVU : (V : Set E) = r⁻¹ • (U : Set E) := by rw [hUV, inv_smul_smul₀ hr]
  have h' := norm_value_le_mul_norm_gradient_of_eq_smul (inv_ne_zero hr) hVU h
    (by rwa [inv_smul_smul₀ hr])
  rwa [← mul_assoc, abs_inv, inv_mul_cancel₀ (abs_ne_zero.2 hr), one_mul] at h'

end Dilation

end TauCeti
