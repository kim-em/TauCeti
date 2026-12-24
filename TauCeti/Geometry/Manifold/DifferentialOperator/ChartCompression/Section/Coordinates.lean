/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Coordinates
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalFrameCoeff
import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Differential operators between vector bundles in local coordinates

Let $`M` be a Hausdorff manifold modelled on a finite-dimensional real space $`E`, and let $`V` and
$`W` be smooth real vector bundles over $`M` with finite-dimensional model fibres $`F` and $`F'`. A
linear map $`P : \Gamma(V) \to \Gamma(W)` between the smooth sections is a differential operator of
order at most $`m` in Grothendieck's sense ({name}`TauCeti.differentialOperators`) when all its
$`(m + 1)`-fold commutators with multiplication by smooth functions vanish; no continuity of $`P` is
assumed. The classical notion asks instead that in every chart $`e` of the maximal atlas, with
coordinates along a basis $`b` of $`E`, and in all frames $`\operatorname{tV}` of $`V` and
$`\operatorname{tW}` of $`W` over the chart source, $`P` be a finite coordinate expression with
matrix-valued coefficients:

$`\operatorname{tW}(P(s, x)) = \sum_{|\alpha| \le m} c_{\alpha}(e(x)) \left(\partial^{\alpha}(\operatorname{tV}(s) \circ e^{-1})(e(x))\right)`,
for $`x` in the source of $`e`,

where $`\operatorname{tV}(s) \circ e^{-1} : y \mapsto \operatorname{tV}(s(e^{-1}(y)))` reads the
section $`s` in the chart and the frame, $`\partial^{\alpha}` is the iterated derivative along the
basis vectors, each $`b_i` taken $`\alpha_i` times ({name}`TauCeti.multiIndexWord`), and the
coefficients $`c_{\alpha}`, maps from $`E` to the continuous $`\mathbb{R}`-linear maps from $`F` to
$`F'`, are smooth on the chart target. This file proves that the two notions agree
({forward}`Module.Basis.mem_differentialOperators_section_iff_forall_exists_contDiffOn_apply_eq_sum`)
and that the coefficients are unique. It is the bundle version of
{name}`Module.Basis.mem_differentialOperators_iff_forall_exists_contDiffOn_apply_eq_sum`, for
operators on the smooth functions.

* Grothendieck's operators have coordinate expressions in every chart and frames
  ({forward}`OpenPartialHomeomorph.exists_contDiffOn_forall_continuousLinearMapAt_apply_eq_sum`).
  Near each point $`y` of the chart target choose a cutoff $`\theta` equal to $`1` near $`y`. Near
  $`e^{-1} y` a section $`s` is the sum of the sections
  $`\operatorname{tV}^{-1}((\theta f_j) \cdot v_j) \circ e`, where $`(v_j)` is a basis of $`F` and
  $`f_j` is the $`j`-th frame coefficient of $`s` read in the chart and cut off by $`\theta`. So,
  $`P` being local, each coefficient of $`\operatorname{tW}(P(s))` along the dual basis
  $`(\mathcal{l}_i)` of $`F'` near $`e^{-1} y` is a sum of values of the entries
  $`(\mathcal{l}_i, v_j)` of the chart compression of $`P` by $`\theta`
  ({forward}`OpenPartialHomeomorph.continuousLinearMapAt_apply_eq_sum_sectionChartCompression`).
  These entries are differential operators on $`C^{\infty}(E)`
  ({name}`OpenPartialHomeomorph.sectionChartCompression_mem_differentialOperators`), hence
  coordinate expressions with smooth coefficients, and the coefficients for two cutoffs agree near
  every point where both are $`1`, so they glue to smooth matrix-valued coefficients on the whole
  chart target.
* The values $`c_{\alpha}(e x)`, $`|\alpha| \le m`, are determined by the values
  $`\operatorname{tW}(P(s, x))`
  ({forward}`OpenPartialHomeomorph.eq_of_forall_sum_apply_iteratedFDeriv_continuousLinearMapAt_eq`):
  testing on sections $`f \cdot \sigma`, where $`\sigma` has constant frame coefficients $`v` near
  $`x`, reduces this to the uniqueness of scalar coordinate expressions
  ({name}`OpenPartialHomeomorph.eq_of_forall_sum_mul_iteratedFDeriv_comp_symm_eq`).
* Conversely, an operator whose value at each point $`x` only depends on the derivatives of order at
  most $`m` at $`e(x)` of the chart and frame expression $`\operatorname{tV}(s) \circ e^{-1}` of
  $`s`, for some chart $`e` and frame $`\operatorname{tV}` around $`x`, is a differential operator
  of order at most $`m`
  ({name}`TauCeti.mem_differentialOperators_section_of_forall_apply_eq_zero_of_iteratedFDeriv_eq_zero`):
  a section in $`I_x^{m + 1} \Gamma(V)`, for the ideal $`I_x` of smooth functions vanishing at $`x`,
  has such a vanishing jet
  ({name (full := OpenPartialHomeomorph.iteratedFDeriv_continuousLinearMapAt_eq_zero_of_mem_smoothVanishingIdeal_pow_smul_top)}`iteratedFDeriv_continuousLinearMapAt_eq_zero_of_mem_smoothVanishingIdeal_pow_smul_top`
  in the namespace {name}`OpenPartialHomeomorph`), and $`P` has order at most $`m` exactly when it
  kills these sections at $`x`
  ({name}`TauCeti.mem_differentialOperators_section_iff_forall_apply_eq_zero`).

The principal symbol {name}`TauCeti.sectionPrincipalSymbol`, defined by iterated commutators, is the
top-order part of the coordinate expression: if
$`\operatorname{tW}(P(s, x)) = \sum_{|\alpha| \le m} c_{\alpha}\left(\partial^{\alpha}(\operatorname{tV}(s) \circ e^{-1})(e(x))\right)`
at a point $`x` of the chart source, then at a covector $`\xi` at $`x` the principal symbol sends
the vector with frame coefficients $`v` to the vector with frame coefficients

$`\sum_{|\alpha| = m} \left(\prod_i \xi(\partial_i)^{\alpha_i}\right) c_{\alpha} v`,

where $`\partial_i = d(e^{-1})(b_i)` are the coordinate tangent vectors at $`x`
({forward}`OpenPartialHomeomorph.continuousLinearMapAt_sectionPrincipalSymbol_eq_sum_mfderiv_symm`).
Each coefficient of this identity along a functional $`\mathcal{l}` is the scalar identity for the
$`(\mathcal{l}, v)` entry of the compression of $`P` by a cutoff equal to $`1` near $`e(x)`, whose
coordinate expression at $`e(x)` has the numbers $`\ell(c_{\alpha} v)` and whose principal symbol is
that of $`P` read through the chart and the frames
({name}`OpenPartialHomeomorph.smoothPrincipalSymbol_sectionChartCompressionDifferentialOperators`).

## Main results

* {forward}`OpenPartialHomeomorph.exists_contDiffOn_forall_continuousLinearMapAt_apply_eq_sum`: a
  differential operator of order at most $`m` between bundles is a coordinate expression of order
  $`m` with smooth matrix-valued coefficients in every chart and frames.
* {forward}`OpenPartialHomeomorph.eq_of_forall_sum_apply_iteratedFDeriv_continuousLinearMapAt_eq`:
  the coefficients are unique.
* {forward}`Module.Basis.mem_differentialOperators_section_iff_forall_exists_contDiffOn_apply_eq_sum`:
  the differential operators of order at most $`m` between bundles are exactly the operators which
  are coordinate expressions of order $`m` with smooth matrix-valued coefficients in every chart and
  frames.
* {forward}`OpenPartialHomeomorph.continuousLinearMapAt_sectionPrincipalSymbol_comp_mfderiv_eq_sum`,
  {forward}`OpenPartialHomeomorph.continuousLinearMapAt_sectionPrincipalSymbol_eq_sum_mfderiv_symm`:
  in a chart and frames, the principal symbol is the matrix polynomial
  $`\sum_{|\alpha| = m} \xi^{\alpha} c_{\alpha}` in the top-order coefficients of the coordinate
  expression.

## References

* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, §§12, 19.
* R. O. Wells, _Differential Analysis on Complex Manifolds_, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §2 (differential operators between vector bundles in local frames).
-/

public section

noncomputable section

open Set Filter Finset Topology TauCeti Bundle
open scoped ContDiff Manifold Distributions

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W 𝓘(ℝ, E)]
  (tV : Trivialization F (π F V)) [MemTrivializationAtlas tV] (hV : e.source ⊆ tV.baseSet)
  (tW : Trivialization F' (π F' W)) [MemTrivializationAtlas tW] (hW : e.source ⊆ tW.baseSet)

/-! ### Derivatives of sections read in a chart and a frame -/

omit [T2Space M] in
include he hV in
/-- Near a point {lean}`y` such that the cutoff {lean}`φ` is $`1` near {lean}`y`, the derivatives at
{lean}`y` of the {lean}`ℓ`-coefficient
$`\varphi \cdot \mathcal{l}(\operatorname{tV}(s) \circ e^{-1})` of a section {lean}`s` are {lean}`ℓ`
applied to the derivatives of its frame coefficients $`\operatorname{tV}(s) \circ e^{-1}`. -/
theorem iteratedFDeriv_sectionCutoffPushforward {φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {y : E}
    (hy : y ∈ e.target) (hφ : (φ : E → ℝ) =ᶠ[𝓝 y] 1) (ℓ : F →L[ℝ] ℝ) (s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯)
    (k : ℕ) :
    iteratedFDeriv ℝ k (e.sectionCutoffPushforward he tV hV φ ℓ s) y =
      ℓ.compContinuousMultilinearMap (iteratedFDeriv ℝ k
        (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) y) := by
  rw [((e.sectionCutoffPushforward_eventuallyEq he tV hV hφ ℓ s).iteratedFDeriv ℝ k).eq_of_nhds]
  exact ℓ.iteratedFDeriv_comp_left
    (e.contDiffAt_continuousLinearMapAt_symm_apply tV (contMDiffOn_symm_of_mem_maximalAtlas he) s
      hy (hV (e.map_target hy)))
    (by exact_mod_cast le_top)

/-! ### Chart compressions of local operators -/

section Local

variable {P : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', W⟯}
  (hP : ∀ (s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) (x : M), (∀ᶠ y in 𝓝 x, s y = 0) → P s x = 0)
include he hV hW hP

/-- *Chart compressions between bundles agree where their cutoffs are $`1`.* If two cutoffs
{lean}`θ` and {lean}`θ'` are both $`1` near {lean}`y`, the $`(\mathcal{l}, v)` entries of the
compressions of a local operator {lean}`P` by {lean}`θ` and by {lean}`θ'` take the same values near
{lean}`y`. -/
theorem eventually_sectionChartCompression_apply_eq {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {y : E} (hy : y ∈ e.target) (hθ : (θ : E → ℝ) =ᶠ[𝓝 y] 1) (hθ' : (θ' : E → ℝ) =ᶠ[𝓝 y] 1)
    (ℓ : F' →L[ℝ] ℝ) (v : F) :
    ∀ᶠ z in 𝓝 y, ∀ g, e.sectionChartCompression he tV hV tW hW θ θ ℓ v P g z =
      e.sectionChartCompression he tV hV tW hW θ' θ' ℓ v P g z := by
  filter_upwards [e.open_target.mem_nhds hy, hθ.eventually_nhds, hθ'.eventually_nhds]
    with z hz (hθz : (θ : E → ℝ) =ᶠ[𝓝 z] 1) (hθ'z : (θ' : E → ℝ) =ᶠ[𝓝 z] 1) g
  have hzx : e (e.symm z) = z := e.right_inv hz
  have hz' := e.map_target hz
  -- The two pulled back sections agree near `e⁻¹ z`, so `P` takes the same value on them there.
  have hsub := hP (e.sectionCutoffPullback he tV hV θ v g - e.sectionCutoffPullback he tV hV θ' v g)
    (e.symm z) (by
      filter_upwards [e.sectionCutoffPullback_eventuallyEq he tV hV hz' (hzx ▸ hθz) v g,
        e.sectionCutoffPullback_eventuallyEq he tV hV hz' (hzx ▸ hθ'z) v g] with x' h₁ h₂
      rw [ContMDiffSection.coe_sub, Pi.sub_apply, h₁, h₂, sub_self])
  rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub
  rw [sectionChartCompression_apply, sectionChartCompression_apply, hθz.eq_of_nhds,
    hθ'z.eq_of_nhds, hsub]

/-- *A local operator between bundles read through chart compressions.* Let $`(v_j)` be a basis of
the model fibre of {lean}`V`, and let the cutoff {lean}`θ` be $`1` near {lean}`e x`. The coefficient
along {lean}`ℓ`, in the frame {lean}`tW`, of the value of a local operator {lean}`P` on a section
{lean}`s` at {lean}`x` is the sum over $`j` of the values at {lean}`e x` of the
$`(\mathcal{l}, v_j)` entries of the compression of {lean}`P` by {lean}`θ` on the $`j`-th frame
coefficient of {lean}`s`, read in the chart and cut off by {lean}`θ`. -/
theorem continuousLinearMapAt_apply_eq_sum_sectionChartCompression [FiniteDimensional ℝ F]
    {ι : Type*} [Fintype ι] (bF : Module.Basis ι ℝ F) {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    {x : M} (hx : x ∈ e.source) (hθ : (θ : E → ℝ) =ᶠ[𝓝 (e x)] 1) (ℓ : F' →L[ℝ] ℝ)
    (s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    ℓ (tW.continuousLinearMapAt ℝ x (P s x)) =
      ∑ j, e.sectionChartCompression he tV hV tW hW θ θ ℓ (bF j) P
        (e.sectionCutoffPushforward he tV hV θ (bF.coord j).toContinuousLinearMap s) (e x) := by
  -- Near `x`, `s` is the sum of the sections pulled back from its cut-off frame coefficients.
  have hs := hP (s - ∑ j, e.sectionCutoffPullback he tV hV θ (bF j)
      (e.sectionCutoffPushforward he tV hV θ (bF.coord j).toContinuousLinearMap s)) x (by
    filter_upwards [e.open_source.mem_nhds hx, (e.continuousAt hx).eventually hθ,
      eventually_all.2 fun j ↦ e.sectionCutoffPullback_eventuallyEq he tV hV hx hθ (bF j)
        (e.sectionCutoffPushforward he tV hV θ (bF.coord j).toContinuousLinearMap s)]
      with x' hx' hθx' hj
    rw [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
      sub_eq_zero]
    simp only [hj, sectionCutoffPushforward_apply, hθx', Pi.one_apply, one_mul,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, ← map_sum, bF.sum_repr]
    rw [e.left_inv hx']
    exact (tV.symmL_continuousLinearMapAt (R := ℝ) (hV hx') (s x')).symm)
  rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero, map_sum,
    ContMDiffSection.coe_sum, Finset.sum_apply] at hs
  rw [hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sectionChartCompression_apply, e.left_inv hx, hθ.eq_of_nhds, Pi.one_apply, one_mul]

end Local

/-! ### Coordinate expressions in a chart and frames -/

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ} (b : Module.Basis (Fin n) ℝ E)

include he hV hW in
/-- The coordinate expression of a differential operator between bundles at a single point
{lean}`x`, with the coefficients of the compressions by one cutoff {lean}`θ` equal to $`1` near
{lean}`e x`: the matrix of the coefficient of $`\partial^{\alpha}` in the bases {lean}`bF` and
{lean}`bF'` of the model fibres has the entries {name}`TauCeti.coordinateCoeff` applied to
{lean}`b.smoothCoord` of the $`(\operatorname{coord}(bF', i), bF(j))` entries of the compression by
{lean}`θ`. -/
private theorem continuousLinearMapAt_apply_eq_sum_coordinateCoeff {ι κ : Type*} [Fintype ι]
    [Fintype κ] [FiniteDimensional ℝ F] [FiniteDimensional ℝ F']
    (bF : Module.Basis ι ℝ F) (bF' : Module.Basis κ ℝ F')
    {P : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', W⟯} {m : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m) {θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} {x : M}
    (hx : x ∈ e.source) (hθ : (θ : E → ℝ) =ᶠ[𝓝 (e x)] 1) (s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    tW.continuousLinearMapAt ℝ x (P s x) = ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
      (∑ i, ∑ j, coordinateCoeff b.smoothCoord (e.sectionChartCompression he tV hV tW hW θ θ
          (bF'.coord i).toContinuousLinearMap (bF j) P) α (e x) •
            (bF.coord j).toContinuousLinearMap.smulRight (bF' i))
        (iteratedFDeriv ℝ (∑ i, α i)
          (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
            (b ∘ multiIndexWord α)) := by
  classical
  have hy : e x ∈ e.target := e.map_source hx
  refine bF'.ext_elem fun i ↦ ?_
  -- Each entry of the compression by `θ` is a coordinate expression on `C^∞(E)`, evaluated on the
  -- cut-off frame coefficients of `s`.
  have hentry (j) : e.sectionChartCompression he tV hV tW hW θ θ
      (bF'.coord i).toContinuousLinearMap (bF j) P
      (e.sectionCutoffPushforward he tV hV θ (bF.coord j).toContinuousLinearMap s) (e x) =
        ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k, coordinateCoeff b.smoothCoord
          (e.sectionChartCompression he tV hV tW hW θ θ (bF'.coord i).toContinuousLinearMap (bF j)
            P) α (e x) * bF.repr (iteratedFDeriv ℝ (∑ i, α i)
              (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
                (b ∘ multiIndexWord α)) j := by
    conv_lhs => rw [b.eq_coordinateOperator_coordinateCoeff
      (e.sectionChartCompression_mem_differentialOperators he tV hV tW hW θ θ _ (bF j) hP),
      coordinateOperator_apply]
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply, smul_eq_mul, ContMDiffMap.coe_mul,
      Pi.mul_apply, multiIndexDeriv_apply_eq_iteratedFDeriv_multiIndexWord,
      e.iteratedFDeriv_sectionCutoffPushforward he tV hV hy hθ,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  -- The `i`-th coefficient of a value of the matrix.
  have hcoeff (a : κ → ι → ℝ) (w : F) :
      bF'.repr ((∑ i', ∑ j, a i' j • (bF.coord j).toContinuousLinearMap.smulRight (bF' i')) w) i =
        ∑ j, a i j * bF.repr w j := by
    rw [← bF'.coord_apply]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, map_sum, map_smul,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi'.symm]) (by simp)]
    simp
  -- Read the `i`-th coefficient of the left side through the compression by `θ`.
  have hℓ := e.continuousLinearMapAt_apply_eq_sum_sectionChartCompression he tV hV tW hW
    (fun s x hs ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP hs) bF hx hθ
    (bF'.coord i).toContinuousLinearMap s
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] at hℓ
  simp only [hℓ, hentry, map_sum]
  simp only [sum_apply (F := κ →₀ ℝ), hcoeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]

include he hV hW in
/-- *Differential operators between bundles in local coordinates.* In every chart {lean}`e` of the
maximal atlas and frames {lean}`tV` and {lean}`tW` over its source, a differential operator
$`P : \Gamma(V) \to \Gamma(W)` of order at most {lean}`m` is a coordinate expression

$`\operatorname{tW}(P(s, x)) = \sum_{|\alpha| \le m} c_{\alpha}(e(x)) \left(\partial^{\alpha}(\operatorname{tV}(s) \circ e^{-1})(e(x))\right)`,
for $`x` in the source of $`e`,

with coefficients $`c_{\alpha}`, maps from $`E` to the continuous $`\mathbb{R}`-linear maps from
$`F` to $`F'`, smooth on the chart target, where $`\partial^{\alpha}` is the iterated derivative
along the basis vectors $`b_i`, each taken $`\alpha_i` times. -/
theorem exists_contDiffOn_forall_continuousLinearMapAt_apply_eq_sum [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ F'] {P : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', W⟯} {m : ℕ}
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m) :
    ∃ c : (Fin n → ℕ) → E → F →L[ℝ] F', (∀ α, ContDiffOn ℝ ∞ (c α) e.target) ∧
      ∀ x ∈ e.source, ∀ s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
        tW.continuousLinearMapAt ℝ x (P s x) = ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          c α (e x) (iteratedFDeriv ℝ (∑ i, α i)
            (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
              (b ∘ multiIndexWord α)) := by
  classical
  set bF := Module.finBasis ℝ F
  set bF' := Module.finBasis ℝ F'
  -- At every point `y` of the chart target, a cutoff `θ y` equal to `1` near `y`, and the
  -- coordinate coefficients `C y i j` of the `(bF'.coord i, bF j)` entry of the compression by
  -- `θ y`.
  have hθ (y : E) (hy : y ∈ e.target) :
      ∃ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ), (θ : E → ℝ) =ᶠ[𝓝 y] 1 :=
    (TestFunction.exists_eventually_eq_one_nhds (Ω := ⟨e.target, e.open_target⟩) hy).imp
      fun _ h ↦ h
  choose! θ hθ using hθ
  set C : E → Fin (Module.finrank ℝ F') → Fin (Module.finrank ℝ F) → (Fin n → ℕ) →
      C^∞⟮𝓘(ℝ, E), E; ℝ⟯ := fun y i j ↦ coordinateCoeff b.smoothCoord
    (e.sectionChartCompression he tV hV tW hW (θ y) (θ y) (bF'.coord i).toContinuousLinearMap
      (bF j) P)
  -- Near each `y`, the coefficients `C z` at `z` are those of the compression by `θ y`.
  have hCz (y : E) (hy : y ∈ e.target) (i j) (α : Fin n → ℕ) :
      ∀ᶠ z in 𝓝 y, C z i j α z = C y i j α z := by
    filter_upwards [e.open_target.mem_nhds hy, (hθ y hy).eventually_nhds] with z hz hθyz
    exact coordinateCoeff_apply_eq_of_forall_apply_eq _
      (e.eventually_sectionChartCompression_apply_eq he tV hV tW hW
        (fun s x hs ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP hs) hz
        (hθ z hz) hθyz _ (bF j)).self_of_nhds α
  -- The matrix units `U i j = ℓⱼ ⊗ wᵢ`, for `ℓⱼ` the dual basis of `bF` and `wᵢ = bF' i`.
  set U : Fin (Module.finrank ℝ F') → Fin (Module.finrank ℝ F) → F →L[ℝ] F' := fun i j ↦
    (bF.coord j).toContinuousLinearMap.smulRight (bF' i)
  refine ⟨fun α y ↦ ∑ i, ∑ j, C y i j α y • U i j, fun α y hy ↦ ?_, fun x hx s ↦
    e.continuousLinearMapAt_apply_eq_sum_coordinateCoeff he tV hV tW hW b bF bF' hP hx
      (hθ (e x) (e.map_source hx)) s⟩
  -- Near `y`, the coefficient is a finite sum of smooth functions times constant matrices.
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq
    (f := fun z ↦ ∑ i, ∑ j, C y i j α z • U i j) (ContDiff.contDiffAt (ContDiff.sum fun i _ ↦
      ContDiff.sum fun j _ ↦ (contMDiff_iff_contDiff.1 (C y i j α).contMDiff).smul
        contDiff_const)) ?_)
  filter_upwards [eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ hCz y hy i j α] with z hz
  simp only [hz]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
include he hV in
/-- *Uniqueness of coordinate expressions between bundles.* If two families $`a_{\alpha}` and
$`a'_{\alpha}` of linear maps {lean}`F →L[ℝ] F'` give the same value
$`\sum_{|\alpha| \le m} a_{\alpha}\left(\partial^{\alpha}(\operatorname{tV}(s) \circ e^{-1})(e(x))\right)`
for every smooth section $`s` of {lean}`V`, at a point {lean}`x` of the chart source, then
$`a_{\alpha} = a'_{\alpha}` for $`|\alpha| \le m`. In particular the coefficients of the coordinate
expression of a differential operator between bundles in a chart and frames are unique on the chart
target. -/
theorem eq_of_forall_sum_apply_iteratedFDeriv_continuousLinearMapAt_eq {x : M} (hx : x ∈ e.source)
    {m : ℕ} {a a' : (Fin n → ℕ) → F →L[ℝ] F'}
    (h : ∀ s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
      ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          a α (iteratedFDeriv ℝ (∑ i, α i)
            (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
              (b ∘ multiIndexWord α)) =
        ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          a' α (iteratedFDeriv ℝ (∑ i, α i)
            (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
              (b ∘ multiIndexWord α)))
    {β : Fin n → ℕ} (hβ : ∑ i, β i ≤ m) :
    a β = a' β := by
  have hy : e x ∈ e.target := e.map_source hx
  obtain ⟨θ, hθ⟩ := TestFunction.exists_eventually_eq_one_nhds (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) hy
  ext v
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_
  -- The section `σ` has frame coefficients `v` near `x`; test on the sections `f • σ`.
  set σ := e.sectionCutoffPullback he tV hV θ v 1
  -- Near `e x`, the frame coefficients of `f • σ` are `(f ∘ e⁻¹) • v`.
  have hloc (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
      (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) ((f • σ) (e.symm y))) =ᶠ[𝓝 (e x)]
        fun y ↦ ((f : M → ℝ) ∘ e.symm) y • v := by
    filter_upwards [e.sectionCutoffPullback_comp_symm_eventuallyEq he tV hV hy hθ v 1] with z hz
    rw [ContMDiffSection.smul_apply, map_smul, hz]
    simp
  have hder (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (α : Fin n → ℕ) :
      iteratedFDeriv ℝ (∑ i, α i)
          (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) ((f • σ) (e.symm y))) (e x)
          (b ∘ multiIndexWord α) =
        iteratedFDeriv ℝ (∑ i, α i) ((f : M → ℝ) ∘ e.symm) (e x) (b ∘ multiIndexWord α) • v := by
    rw [((hloc f).iteratedFDeriv ℝ _).eq_of_nhds, iteratedFDeriv_smul_const_apply
      ((ContMDiffAt.contDiffAt_comp_symm_of_mem_maximalAtlas (n := ∞) f.contMDiff.contMDiffAt he
        hx).of_le (by exact_mod_cast le_top))]
    simp [ContinuousLinearMap.compContinuousMultilinearMap_coe]
  -- Applying `ℓ` reduces the claim to the uniqueness of scalar coordinate expressions.
  refine e.eq_of_forall_sum_mul_iteratedFDeriv_comp_symm_eq he b hx (a := fun α ↦ ℓ (a α v))
    (a' := fun α ↦ ℓ (a' α v)) (fun f ↦ ?_) hβ
  have hf := congrArg ℓ (h (f • σ))
  simp only [hder, map_smul, map_sum, smul_eq_mul] at hf
  simpa only [mul_comm] using hf

/-! ### The principal symbol in a chart and frames -/

include he hV hW in
/-- *The principal symbol between bundles in local coordinates.* Let $`P : \Gamma(V) \to \Gamma(W)`
be a differential operator of order at most {lean}`m`, and let {lean}`x` be a point of the source of
a chart {lean}`e` at which {lean}`P` is, in frames {lean}`tV` and {lean}`tW` over the chart source,
the coordinate expression

$`\operatorname{tW}(P(s, x)) = \sum_{|\alpha| \le m} c_{\alpha}\left(\partial^{\alpha}(\operatorname{tV}(s) \circ e^{-1})(e(x))\right)`

with linear maps $`c_{\alpha}` from $`F` to $`F'` (continuous and $`\mathbb{R}`-linear), as the
values at {lean}`e x` of the coefficients of
{name}`OpenPartialHomeomorph.exists_contDiffOn_forall_continuousLinearMapAt_apply_eq_sum` are. Then
the principal symbol of {lean}`P` at {lean}`x`, defined by iterated commutators, is the matrix
polynomial in the top-order coefficients: at the covector $`\eta \circ de_x`, for a covector
{lean}`η` on the model space read through the differential of the chart, it sends the vector with
frame coefficients {lean}`v` to the vector with frame coefficients
$`\sum_{|\alpha| = m} \eta^{\alpha} c_{\alpha} v`, $`\eta^{\alpha} = \prod_i \eta(b_i)^{\alpha_i}`.
-/
theorem continuousLinearMapAt_sectionPrincipalSymbol_comp_mfderiv_eq_sum [FiniteDimensional ℝ F]
    {m : ℕ} (P : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m)
    {x : M} (hx : x ∈ e.source) {c : (Fin n → ℕ) → F →L[ℝ] F'}
    (hc : ∀ s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
      tW.continuousLinearMapAt ℝ x
          ((P : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', W⟯) s x) =
        ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          c α (iteratedFDeriv ℝ (∑ i, α i)
            (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
              (b ∘ multiIndexWord α)))
    (η : TangentSpace 𝓘(ℝ, E) (e x) →L[ℝ] ℝ) (v : F) :
    tW.continuousLinearMapAt ℝ x (sectionPrincipalSymbol 𝓘(ℝ, E)
        BoundarylessManifold.isInteriorPoint P (η.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x))
          (tV.symmL ℝ x v)) =
      ∑ α ∈ piAntidiag univ m, (∏ i, η (b i) ^ α i) • c α v := by
  have hy : e x ∈ e.target := e.map_source hx
  obtain ⟨θ, hθ⟩ := TestFunction.exists_eventually_eq_one_nhds (n := ⊤)
    (Ω := ⟨e.target, e.open_target⟩) hy
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun ℓ ↦ ?_
  -- The `(ℓ, v)` entry of the compression of `P` by `θ` is, at `e x`, the coordinate expression
  -- with the numbers `ℓ (c_α v)`: near `e x` the frame coefficients of the section pulled back
  -- from `g` are `g • v`.
  have hC (g : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) :
      (e.sectionChartCompressionDifferentialOperators he tV hV tW hW θ θ ℓ v m P :
          C^∞⟮𝓘(ℝ, E), E; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, E), E; ℝ⟯) g (e x) =
        ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          ℓ (c α v) * multiIndexDeriv (fun i ↦ lineDerivation ℝ (b i))
            (fun i j ↦ commute_lineDerivation (b i) (b j)) α g (e x) := by
    rw [sectionChartCompressionDifferentialOperators_apply, hθ.self_of_nhds, one_mul,
      e.left_inv hx, hc, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [((e.sectionCutoffPullback_comp_symm_eventuallyEq he tV hV hy hθ v g).iteratedFDeriv ℝ
        _).eq_of_nhds, iteratedFDeriv_smul_const_apply
      ((contMDiff_iff_contDiff.1 g.contMDiff).contDiffAt.of_le (by exact_mod_cast le_top)),
      multiIndexDeriv_apply_eq_iteratedFDeriv_multiIndexWord]
    simp [ContinuousLinearMap.compContinuousMultilinearMap_coe, mul_comm]
  -- So is its principal symbol, which is the `ℓ`-coefficient of that of `P` read through the
  -- chart and the frames.
  have h := e.smoothPrincipalSymbol_sectionChartCompressionDifferentialOperators he tV hV tW hW θ θ
    ℓ v P hy η
  rw [b.smoothPrincipalSymbol_eq_sum_of_forall_apply_eq_sum _ hC, hθ.self_of_nhds, one_mul,
    one_mul, e.left_inv hx] at h
  rw [← h, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

include he hV hW in
/-- *The principal symbol between bundles in local coordinates*, at every covector. Let
$`P : \Gamma(V) \to \Gamma(W)` be a differential operator of order at most {lean}`m`, and let
{lean}`x` be a point of the source of a chart {lean}`e` at which {lean}`P` is, in frames {lean}`tV`
and {lean}`tW` over the chart source, the coordinate expression
$`\operatorname{tW}(P(s, x)) = \sum_{|\alpha| \le m} c_{\alpha}\left(\partial^{\alpha}(\operatorname{tV}(s) \circ e^{-1})(e(x))\right)`
with linear maps $`c_{\alpha}` from $`F` to $`F'` (continuous and $`\mathbb{R}`-linear). Then the
principal symbol of {lean}`P` at a covector {lean}`ξ` at {lean}`x` sends the vector with frame
coefficients {lean}`v` to the vector with frame coefficients
$`\sum_{|\alpha| = m} \left(\prod_i \xi(\partial_i)^{\alpha_i}\right) c_{\alpha} v`, where
$`\partial_i = d(e^{-1})(b_i)` are the coordinate tangent vectors of the chart at {lean}`x`: the
covector {lean}`ξ` is read in the chart as $`\xi \circ d(e^{-1})`. -/
theorem continuousLinearMapAt_sectionPrincipalSymbol_eq_sum_mfderiv_symm [FiniteDimensional ℝ F]
    {m : ℕ} (P : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m)
    {x : M} (hx : x ∈ e.source) {c : (Fin n → ℕ) → F →L[ℝ] F'}
    (hc : ∀ s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
      tW.continuousLinearMapAt ℝ x
          ((P : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', W⟯) s x) =
        ∑ k ∈ range (m + 1), ∑ α ∈ piAntidiag univ k,
          c α (iteratedFDeriv ℝ (∑ i, α i)
            (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
              (b ∘ multiIndexWord α)))
    (ξ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) (v : F) :
    tW.continuousLinearMapAt ℝ x (sectionPrincipalSymbol 𝓘(ℝ, E)
        BoundarylessManifold.isInteriorPoint P ξ (tV.symmL ℝ x v)) =
      ∑ α ∈ piAntidiag univ m,
        (∏ i, (ξ ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x)) (b i) ^ α i) • c α v := by
  -- `ξ` is the covector `ξ ∘ d(e⁻¹)` on the model space read through the differential of `e`.
  have hξ := (mdifferentiable_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (by simp) he)).comp_mfderiv_symm_comp_mfderiv hx ξ
  have h := e.continuousLinearMapAt_sectionPrincipalSymbol_comp_mfderiv_eq_sum he tV hV tW hW b P
    hx hc (ξ ∘L mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x)) v
  rwa [hξ] at h

end OpenPartialHomeomorph

namespace Module.Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W 𝓘(ℝ, E)]
  {P : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', W⟯} {m : ℕ}

/-- *Differential operators between bundles in local coordinates.* A linear map
$`P : \Gamma(V) \to \Gamma(W)` between the smooth sections of bundles of finite rank is a
differential operator of order at most {lean}`m`, in the sense of iterated commutators with
multiplication operators, if and only if in every chart $`e` of the maximal atlas and all frames
$`\operatorname{tV}` and $`\operatorname{tW}` over its source it is a coordinate expression

$`\operatorname{tW}(P(s, x)) = \sum_{|\alpha| \le m} c_{\alpha}(e(x)) \left(\partial^{\alpha}(\operatorname{tV}(s) \circ e^{-1})(e(x))\right)`,
for $`x` in the source of $`e`,

with coefficients $`c_{\alpha}`, maps from $`E` to the continuous $`\mathbb{R}`-linear maps from
$`F` to $`F'`, smooth on the chart target, where $`\partial^{\alpha}` is the iterated derivative
along the basis vectors $`b_i`, each taken $`\alpha_i` times. No continuity of {lean}`P` is assumed.
-/
theorem mem_differentialOperators_section_iff_forall_exists_contDiffOn_apply_eq_sum {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) :
    P ∈ TauCeti.differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
        Cₛ^∞⟮𝓘(ℝ, E); F', W⟯ m ↔
      ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M,
        ∀ (tV : Trivialization F (π F V)) [MemTrivializationAtlas tV], e.source ⊆ tV.baseSet →
        ∀ (tW : Trivialization F' (π F' W)) [MemTrivializationAtlas tW], e.source ⊆ tW.baseSet →
        ∃ c : (Fin n → ℕ) → E → F →L[ℝ] F', (∀ α, ContDiffOn ℝ ∞ (c α) e.target) ∧
          ∀ x ∈ e.source, ∀ s : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
            tW.continuousLinearMapAt ℝ x (P s x) =
              ∑ k ∈ Finset.range (m + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
                c α (e x) (iteratedFDeriv ℝ (∑ i, α i)
                  (fun y ↦ tV.continuousLinearMapAt ℝ (e.symm y) (s (e.symm y))) (e x)
                    (b ∘ TauCeti.multiIndexWord α)) := by
  refine ⟨fun hP e he tV _ hV tW _ hW ↦ ?_, fun h ↦ ?_⟩
  · exact e.exists_contDiffOn_forall_continuousLinearMapAt_apply_eq_sum he tV hV tW hW b hP
  refine TauCeti.mem_differentialOperators_section_of_forall_apply_eq_zero_of_iteratedFDeriv_eq_zero
    fun x ↦ ?_
  -- The chart at `x`, restricted to the base sets of the frames at `x`.
  set tV := trivializationAt F V x
  set tW := trivializationAt F' W x
  have hopen : IsOpen (tV.baseSet ∩ tW.baseSet) := tV.open_baseSet.inter tW.open_baseSet
  set e := (chartAt E x).restr (tV.baseSet ∩ tW.baseSet)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas x) hopen
  have hsource : e.source = (chartAt E x).source ∩ (tV.baseSet ∩ tW.baseSet) :=
    (chartAt E x).restr_source' _ hopen
  have hx : x ∈ e.source := by
    rw [hsource]
    exact ⟨mem_chart_source E x, FiberBundle.mem_baseSet_trivializationAt F V x,
      FiberBundle.mem_baseSet_trivializationAt F' W x⟩
  obtain ⟨c, -, hc⟩ := h e he tV (fun y hy ↦ (hsource ▸ hy).2.1) tW
    (fun y hy ↦ (hsource ▸ hy).2.2)
  refine ⟨e, he, hx, tV, inferInstance,
    FiberBundle.mem_baseSet_trivializationAt F V x, fun s hs ↦ ?_⟩
  -- The frame coefficients of `P s` at `x` vanish, and so does `P s x`.
  have h0 : tW.continuousLinearMapAt ℝ x (P s x) = 0 := by
    rw [hc x hx s]
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun α hα ↦ ?_
    have hαm : ∑ i, α i ≤ m := (Finset.mem_piAntidiag.1 hα).1 ▸ Nat.lt_succ_iff.1
      (Finset.mem_range.1 hk)
    rw [hs _ hαm]
    simp
  rw [← tW.symmL_continuousLinearMapAt (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt F' W x)
    (P s x), h0, map_zero]

end Module.Basis
