/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Topology.Maps.Proper.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Stationary varifolds: planes and constant plane fields

Let $`E` be a finite-dimensional real inner product space. This file checks that a family of
$`k`-varifolds carried by affine planes have vanishing first variation
$`\delta V(X) = \int \operatorname{tr}(P \circ DX(x)) \, dV(x, P)`
({name}`Euclidean.firstVariation`), that is, are stationary.

For a subspace $`S`, $`a \in E`, an additive Haar measure $`\nu` on $`S`, an open $`W \subseteq E`
and a fixed plane $`P \in G(E, k)` contained in $`S`, let $`\rho` be the image of $`\nu` under
$`s \mapsto a + s`. The varifold $`\rho \llcorner W \otimes \delta_P`, the image of $`\rho` on $`W`
under $`x \mapsto (x, P)`, is stationary
({forward}`Euclidean.firstVariation_map_affinePlane_eq_zero`). Since $`X` vanishes off $`W`, its
first variation is
$`\int_S \operatorname{tr}(P \circ DX(a + s)) \, d\nu(s) = \int_S \operatorname{tr}(Dg(s)) \, d\nu(s) = 0`,
with $`g = P \circ X \circ (a + \cdot) : S \to S` compactly supported, by the cyclicity of the
trace.

* _An affine plane._ For $`P = P_S`, the orthogonal projection onto a $`k`-dimensional $`S`, this is
  the varifold of the affine plane $`a + S` in $`W` with constant multiplicity. Multiplicity one is
  $`\nu = \operatorname{volume}`; for $`k = 1` this is the varifold of a line.
* _A measure with a constant plane field._ For $`S = E`, $`\rho` is any additive Haar measure $`\mu`
  on $`E`, and $`\mu \llcorner W \otimes \delta_P` is stationary for every plane $`P`
  ({forward}`Euclidean.firstVariation_map_prodMk_right_eq_zero`). For $`k = \dim E` the only plane
  is $`E`, and this is the volume of $`W`; for $`E = \mathbb{R}^2` and $`k = 1` it is Lebesgue
  measure lifted with a constant line.

## Main results

* {forward}`Euclidean.firstVariation_map_affinePlane_eq_zero`: a Haar measure on an affine plane,
  with a constant plane field contained in it, is stationary.
* {forward}`Euclidean.firstVariation_map_prodMk_right_eq_zero`: a Haar measure with a constant plane
  field is stationary.

## References

* L. Simon, _Lectures on Geometric Measure Theory_, §39.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Module
open scoped Distributions

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The tangential divergence along a map {lean}`P` with range in {lean}`S` is the trace on
{lean}`S` of the derivative of $`g = P \circ X \circ (a + \cdot) : S \to S`. -/
private theorem tangentialDivergence_eq_traceCLM_fderiv (S : Submodule ℝ E) {P : E →L[ℝ] E}
    (hP : ∀ x, P x ∈ S) {X : E → E} (hX : Differentiable ℝ X) (a : E) (s : S) :
    tangentialDivergence X (a + s) P = TauCeti.traceCLM ℝ S
      (fderiv ℝ (fun s : S => P.codRestrict S hP (X (a + s))) s) := by
  set Q := P.codRestrict S hP
  have hd : HasFDerivAt (fun s : S => Q (X (a + s))) (Q ∘L fderiv ℝ X (a + s) ∘L S.subtypeL) s :=
    Q.hasFDerivAt.comp s ((hX (a + s)).hasFDerivAt.comp s (S.subtypeL.hasFDerivAt.const_add a))
  -- Cyclicity of the trace moves the inclusion `S → E` from the left to the right.
  rw [hd.fderiv, tangentialDivergence_def, TauCeti.traceCLM_apply,
    ← P.subtypeL_comp_codRestrict S hP]
  simpa only [Q, ContinuousLinearMap.toLinearMap_comp, LinearMap.comp_assoc] using
    (LinearMap.trace_comp_comm' (S.subtypeL : S →ₗ[ℝ] E) (Q ∘L fderiv ℝ X (a + s))).symm

/-- *A plane field tangent to an affine plane is stationary.* For a subspace {lean}`S`, $`a \in E`,
an additive Haar measure {lean}`ν` on {lean}`S`, an open set {lean}`W` and a plane $`P \in G(E, k)`
contained in {lean}`S`, the varifold $`\rho \llcorner W \otimes \delta_P`, where $`\rho` is the
image of {lean}`ν` under $`s \mapsto a + s`, has first variation zero. With $`P = P_S` and
$`k = \dim S` this is the varifold of the affine plane $`a + S` in {lean}`W` with constant
multiplicity; multiplicity one is {lean}`ν = volume`. -/
theorem firstVariation_map_affinePlane_eq_zero (S : Submodule ℝ E) (a : E) (ν : Measure S)
    [ν.IsAddHaarMeasure] (W : Opens E) (P : grassmannian ℝ E k)
    (hP : ∀ x, (P : E →L[ℝ] E) x ∈ S) :
    firstVariation (((ν.map fun s : S => a + (s : E)).comap ((↑) : W → E)).map
      fun x => (x, P)) = 0 := by
  -- `s ↦ a + s` is a closed embedding of `S` into `E`.
  have hg : Topology.IsClosedEmbedding fun s : S => a + (s : E) :=
    (Homeomorph.addLeft a).isClosedEmbedding.comp
      S.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal
  have := Measure.isFiniteMeasureOnCompacts_map_of_isProperMap ν hg.isProperMap
  ext X
  rw [firstVariation_map_apply _ (isClosed_singleton (x := P)).isProperMap_prodMk_right, zero_apply]
  refine (integral_subtype_comap W.isOpen.measurableSet
    (fun x => tangentialDivergence X x P)).trans ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      tangentialDivergence_eq_zero_of_notMem_tsupport (fun h => hx (X.tsupport_subset h)) _,
    hg.measurableEmbedding.integral_map]
  have hX : Differentiable ℝ (X : E → E) := X.contDiff.differentiable one_ne_zero
  simp_rw [tangentialDivergence_eq_traceCLM_fderiv S hP hX a]
  -- `g = P ∘ X ∘ (a + ·)` is a compactly supported `C¹` map of `S`.
  set Q := (P : E →L[ℝ] E).codRestrict S hP
  have hgd : ContDiff ℝ 1 fun s : S => Q (X (a + s)) :=
    Q.contDiff.comp (X.contDiff.comp (contDiff_const.add S.subtypeL.contDiff))
  have hgc : HasCompactSupport fun s : S => Q (X (a + s)) :=
    (X.hasCompactSupport.comp_isClosedEmbedding hg).comp_left (map_zero _)
  rw [ContinuousLinearMap.integral_comp_comm _ ((hgd.continuous_fderiv one_ne_zero)
    |>.integrable_of_hasCompactSupport (hgc.fderiv (𝕜 := ℝ))),
    TauCeti.integral_fderiv_eq_zero_of_hasCompactSupport hgd hgc, map_zero]

/-- *A Haar measure with a constant plane field is stationary.* For an additive Haar measure
{lean}`μ`, an open set {lean}`W` and a plane $`P \in G(E, k)`, the varifold
$`\mu \llcorner W \otimes \delta_P` has first variation zero. -/
theorem firstVariation_map_prodMk_right_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (W : Opens E) (P : grassmannian ℝ E k) :
    firstVariation ((μ.comap ((↑) : W → E)).map fun x => (x, P)) = 0 := by
  -- `μ` is the image of a Haar measure on `S = E` under `s ↦ 0 + s`.
  let e : E ≃L[ℝ] (⊤ : Submodule ℝ E) := Submodule.topEquiv.symm.toContinuousLinearEquiv
  have hμ : ((μ.map e).map fun s : (⊤ : Submodule ℝ E) => 0 + (s : E)) = μ := by
    rw [Measure.map_map (by fun_prop) e.continuous.measurable]
    convert Measure.map_id
    ext x
    simp [e]
  rw [← hμ]
  exact firstVariation_map_affinePlane_eq_zero ⊤ 0 (μ.map e) W P fun _ => trivial

end Euclidean
