/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Calculus.GraphFlattening.Volume
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.Gradient.Prod
import TauCeti.Analysis.Normed.Lp.ProdLp.Lipschitz
import scripts.DocRoles

set_option doc.verso true

/-!
# Sobolev functions under Lipschitz shears

Let $`E` be a finite-dimensional real inner product space with an additive Haar measure $`\mu`, let
$`\nu \in E` with $`\|\nu\| \le 1`, and let $`\gamma : E \to \mathbb{R}` be $`K`-Lipschitz and
invariant along $`\nu`. The shear

$`\Phi` the shear {name}`TauCeti.shearAlong` of $`\gamma` along $`\nu`,
$`\Phi z = z + \gamma z \cdot \nu`,

is a bijection of $`E` with inverse the shear by $`-\gamma`; both are $`(1 + K)`-Lipschitz and
preserve $`\mu` ({name}`TauCeti.measurePreserving_shearAlong`), and the Jacobian determinant of
$`\Phi` is $`1` almost everywhere ({name}`TauCeti.ae_det_fderiv_shearAlong_eq_one`). For open sets
$`U` and $`V = \Phi(U)`, that is $`U = \Phi^{-1}(V)`, this file proves that precomposition with
$`\Phi` is an isomorphism of Banach spaces

{forward}`TauCeti.W1p.compShearAlongEquivL`, a continuous linear equivalence
$`W^{1,p}(V) \simeq W^{1,p}(U)`, $`u \mapsto u \circ \Phi`,

for every $`1 \le p \le \infty`, of norm at most $`1 + K` in both directions, whose inverse is
precomposition with the inverse shear ({forward}`TauCeti.W1p.compShearAlongEquivL_symm`). The weak
gradient obeys the chain rule $`\nabla(u \circ \Phi) = D\Phi^T (\nabla u \circ \Phi)` almost
everywhere, which for $`D\Phi = \operatorname{id} + \nu \otimes D\gamma` reads

$`\nabla(u \circ \Phi)(z) = \nabla u(\Phi z) + \langle \nu, \nabla u(\Phi z) \rangle \nabla\gamma(z)`

({forward}`TauCeti.W1p.gradient_compShearAlongEquivL_ae`). With $`E = \mathbb{R}^n`, $`\nu` a
standard basis vector and $`\gamma` a Lipschitz function of the other $`n - 1` coordinates, this is
the shear that moves one coordinate by a Lipschitz function of the others. Separately, when
$`\gamma` is differentiable with $`\|D\gamma\| \le K`, any $`v \in W^{1,p}(U')` whose gradient is
$`D\Phi^* (\nabla u \circ \Phi)` a.e. on $`U'` satisfies the $`L^q` gradient transfer
$`\nabla v \in L^q(t)` and $`\|\nabla v\|_{L^q(t)} \le (1 + K) \|\nabla u\|_{L^q(S)}` on every
$`t \subseteq U' \cap \Phi^{-1}(S)`
({forward}`TauCeti.W1p.memLp_gradient_and_eLpNorm_le_of_shearAlong`).

On the product $`\mathbb{R} \times E`, graph flattening $`\Phi (t, y) = (t - \gamma y, y)`
({name}`TauCeti.graphFlattening`) is the shear along the normal direction $`(1, 0)` by
$`(t, y) \mapsto -\gamma(y)` ({name}`TauCeti.coe_graphFlattening_eq_shearAlong`), so precomposition
with it is an isomorphism {forward}`TauCeti.W1p.compGraphFlatteningEquivL`, a continuous linear
equivalence $`W^{1,p}(V) \simeq W^{1,p}(U)`, for $`U = \Phi^{-1}(V)` and every
$`K`-Lipschitz $`\gamma`, with inverse precomposition with $`(t, y) \mapsto (t + \gamma y, y)`
({forward}`TauCeti.W1p.compGraphFlatteningEquivL_symm`) and weak gradient

$`\nabla(u \circ \Phi)(t, y) = (\partial_t u(\Phi(t, y)), \nabla_y u(\Phi(t, y)) - \partial_t u(\Phi(t, y)) \nabla\gamma(y))`

({forward}`TauCeti.W1p.gradient_compGraphFlatteningEquivL_ae`). These are the changes of variables
that flatten the boundary of a Lipschitz domain near a boundary point, and that straighten, inside
the flattened boundary, the interface between two parts of it. For $`U` the region above the graph
of $`\gamma` and $`V` the half-space $`\{0 < t\}`, the inverse of this isomorphism is the flattening
isomorphism
{name (scope := "TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic")}`TauCeti.W1p.normalEpigraphEquivL`
of the trace theory.

## The argument

The shear is Lipschitz and measure-preserving, so {name}`TauCeti.W1p.compMeasurePreservingL` applies
to it and to its inverse, with the derivative bound $`\|D\Phi\| \le 1 + K` coming from the Lipschitz
constant; the two composites are the identity because the two shears are mutually inverse. The weak
gradient given there is $`(D\Phi)^\dagger (\nabla u \circ \Phi)`; at the points where $`\gamma` is
differentiable, almost every point by Rademacher's theorem
({name}`LipschitzWith.ae_differentiableAt`), $`D\Phi = \operatorname{id} + \nu \otimes D\gamma`
({name}`TauCeti.fderiv_shearAlong`), whose adjoint is
$`g \mapsto g + \langle \nu, g \rangle \nabla\gamma`. For graph flattening the height
$`(t, y) \mapsto -\gamma(y)` has gradient $`(t, y) \mapsto (0, -\nabla\gamma(y))` at every point.

## Main declarations

* {forward}`TauCeti.W1p.compShearAlongEquivL`: precomposition with a Lipschitz shear, with
  {forward}`TauCeti.W1p.value_compShearAlongEquivL_ae`,
  {forward}`TauCeti.W1p.gradient_compShearAlongEquivL_ae`,
  {forward}`TauCeti.W1p.norm_compShearAlongEquivL_le` and
  {forward}`TauCeti.W1p.compShearAlongEquivL_symm`.
* {forward}`TauCeti.W1p.memLp_gradient_and_eLpNorm_le_of_shearAlong`: for a differentiable shear
  with $`\|D\gamma\| \le K`, transfers $`\nabla u \in L^q(S)` to $`\nabla v \in L^q(t)` with factor
  $`1 + K` for any $`v` whose gradient is $`D\Phi^* (\nabla u \circ \Phi)` a.e. on $`U'`.
* {forward}`TauCeti.W1p.compGraphFlatteningEquivL`: precomposition with graph flattening, with
  {forward}`TauCeti.W1p.value_compGraphFlatteningEquivL_ae`,
  {forward}`TauCeti.W1p.gradient_compGraphFlatteningEquivL_ae`,
  {forward}`TauCeti.W1p.norm_compGraphFlatteningEquivL_le` and
  {forward}`TauCeti.W1p.compGraphFlatteningEquivL_symm`.

## References

* W. P. Ziemer, _Weakly Differentiable Functions_, §2.2 (Sobolev functions under bi-Lipschitz
  changes of variables).
* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.4 and §5.5 (flattening the boundary).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace Gradient

/-! ### Shears along a direction -/

section ShearAlong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : E → ℝ} {ν : E} {K : ℝ≥0} {U V : Opens E}

/-- Precomposition with the shear by a {lean}`K`-Lipschitz function, as a bounded operator of norm
at most $`1 + K`. -/
private def compShearAlongL (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V) :
    W1p μ V p →L[ℝ] W1p μ U p :=
  W1p.compMeasurePreservingL (M := 1 + K)
    (measurePreserving_shearAlong μ hγ.continuous.measurable hγν) hUV
    (lipschitzWith_shearAlong hν hγ).locallyLipschitz.locallyLipschitzOn fun x _ =>
      (norm_fderiv_le_of_lipschitz ℝ (x₀ := x) (lipschitzWith_shearAlong hν hγ)).trans_eq
        (NNReal.coe_add 1 K)

/-- *Lipschitz shears act on $`W^{1,p}`.* For $`\|\nu\| \le 1`, a {lean}`K`-Lipschitz {lean}`γ`
invariant along {lean}`ν` and open sets with $`U = \Phi^{-1}(V)` for the shear
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)`, precomposition $`u \mapsto u \circ \Phi` is an
isomorphism from $`W^{1,p}(V)` onto $`W^{1,p}(U)`, with inverse precomposition with the inverse
shear {lean}`shearAlong (-γ) ν` ({forward}`TauCeti.W1p.compShearAlongEquivL_symm`). Both directions
have norm at most $`1 + K` ({forward}`TauCeti.W1p.norm_compShearAlongEquivL_le`). -/
def W1p.compShearAlongEquivL (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V) :
    W1p μ V p ≃L[ℝ] W1p μ U p :=
  .ofContinuousLinearMap (compShearAlongL μ hν hγ hγν hUV)
    (compShearAlongL μ hν hγ.neg (neg_apply_add_smul_eq hγν)
      (eq_preimage_shearAlong_neg_of_eq_preimage hγν hUV))
    (ContinuousLinearMap.ext fun u => W1p.compMeasurePreservingL_compMeasurePreservingL _ _ _ _
      _ _ _ _ (fun x _ => shearAlong_neg_shearAlong hγν x) u)
    (ContinuousLinearMap.ext fun v => W1p.compMeasurePreservingL_compMeasurePreservingL _ _ _ _
      _ _ _ _ (fun x _ => shearAlong_shearAlong_neg hγν x) v)

private theorem compShearAlongEquivL_apply (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V)
    (u : W1p μ V p) :
    W1p.compShearAlongEquivL μ hν hγ hγν hUV u = compShearAlongL μ hν hγ hγν hUV u :=
  congrFun (ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _) u

/-- The value of $`u \circ \Phi` is the value of {lean}`u` composed with the shear
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)`. -/
theorem W1p.value_compShearAlongEquivL_ae (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V)
    (u : W1p μ V p) :
    W1p.value (W1p.compShearAlongEquivL μ hν hγ hγν hUV u) =ᵐ[μ.restrict U]
      fun x => W1p.value u (shearAlong γ ν x) := by
  rw [compShearAlongEquivL_apply, compShearAlongL]
  exact W1p.value_compMeasurePreservingL_ae _ _ _ _ u

/-- *The chain rule for a Lipschitz shear.* The weak gradient of $`u \circ \Phi`,
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)`, is $`D\Phi^T (\nabla u \circ \Phi)`, that is
$`\nabla u(\Phi x) + \langle \nu, \nabla u(\Phi x) \rangle \nabla\gamma(x)` at almost every
$`x \in U`. -/
theorem W1p.gradient_compShearAlongEquivL_ae (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V)
    (u : W1p μ V p) :
    W1p.gradient (W1p.compShearAlongEquivL μ hν hγ hγν hUV u) =ᵐ[μ.restrict U] fun x =>
      W1p.gradient u (shearAlong γ ν x) + ⟪ν, W1p.gradient u (shearAlong γ ν x)⟫_ℝ • ∇ γ x := by
  rw [compShearAlongEquivL_apply, compShearAlongL]
  filter_upwards [W1p.gradient_compMeasurePreservingL_ae _ _ _ _ u,
    ae_restrict_of_ae (hγ.ae_differentiableAt (μ := μ))] with x hx hγx
  refine hx.trans ?_
  rw [fderiv_shearAlong hγx]
  -- The adjoint of `id + ν ⊗ Dγ(x)` is `g ↦ g + ⟪ν, g⟫ ∇γ(x)`, tested against every `h`.
  refine ext_inner_right ℝ fun h => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left, real_inner_smul_left,
    inner_gradient_left]
  simp only [add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_right, real_inner_smul_right,
    real_inner_comm ν]
  ring

/-- Precomposition with the shear multiplies the $`W^{1,p}` norm by at most $`1 + K`. -/
theorem W1p.norm_compShearAlongEquivL_le (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V)
    (u : W1p μ V p) :
    ‖W1p.compShearAlongEquivL μ hν hγ hγν hUV u‖ ≤ (1 + K) * ‖u‖ := by
  rw [compShearAlongEquivL_apply]
  -- Naming the exponent `p` lets the norm instances of `W1p` be found without a metavariable.
  refine ((compShearAlongL (p := p) μ hν hγ hγν hUV).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  exact (W1p.norm_compMeasurePreservingL_le _ _ _ _).trans_eq
    (max_eq_right (le_add_of_nonneg_right K.coe_nonneg))

/-- The inverse of precomposition with the shear by {lean}`γ` is precomposition with the shear by
$`-\gamma`.
-/
theorem W1p.compShearAlongEquivL_symm (hν : ‖ν‖ ≤ 1) (hγ : LipschitzWith K γ)
    (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x) (hUV : (U : Set E) = shearAlong γ ν ⁻¹' V) :
    (W1p.compShearAlongEquivL (p := p) μ hν hγ hγν hUV).symm =
      W1p.compShearAlongEquivL μ hν hγ.neg (neg_apply_add_smul_eq hγν)
        (eq_preimage_shearAlong_neg_of_eq_preimage hγν hUV) := by
  ext v
  rw [W1p.compShearAlongEquivL, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap, compShearAlongEquivL_apply]

end ShearAlong

/-- *The flattened gradient in $`L^q`.* If $`v \in W^{1,p}(U')` has gradient
$`D\Phi^* (\nabla u \circ \Phi)` on {lean}`U'`, for the shear
$`\Phi = \operatorname{shearAlong}(\gamma, \nu)` with $`\|\nu\| \le 1` by a differentiable function
{lean}`γ` invariant along {lean}`ν` with $`\|D\gamma\| \le K`, and $`\nabla u \in L^q(S)`, then
$`\nabla v \in L^q(t)` and $`\|\nabla v\|_{L^q(t)} \le (1 + K) \|\nabla u\|_{L^q(S)}` for every
$`t \subseteq U' \cap \Phi^{-1}(S)`, since $`\|D\Phi^*\| \le 1 + K` and $`\Phi` preserves {lean}`μ`.
-/
theorem W1p.memLp_gradient_and_eLpNorm_le_of_shearAlong {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)] {γ : E → ℝ} {ν : E} {K : ℝ≥0}
    (hν : ‖ν‖ ≤ 1) (hγ : Differentiable ℝ γ) (hγν : ∀ x (t : ℝ), γ (x + t • ν) = γ x)
    (hK : ∀ x, ‖fderiv ℝ γ x‖ ≤ K) {Ω U' : Opens E} {S t : Set E} (hS : MeasurableSet S)
    (htU' : t ⊆ U') (htS : t ⊆ shearAlong γ ν ⁻¹' S) {u : W1p μ Ω p} {v : W1p μ U' p}
    (hv : ∀ᵐ y ∂μ.restrict U', W1p.gradient v y =
      (fderiv ℝ (shearAlong γ ν) y).adjoint (W1p.gradient u (shearAlong γ ν y))) {q : ℝ≥0∞}
    (hu : MemLp (W1p.gradient u) q (μ.restrict S)) :
    MemLp (W1p.gradient v) q (μ.restrict t) ∧
      eLpNorm (W1p.gradient v) q (μ.restrict t) ≤
        ENNReal.ofReal (1 + K) * eLpNorm (W1p.gradient u) q (μ.restrict S) :=
  memLp_and_eLpNorm_restrict_le_of_ae_norm_le_comp_shearAlong hγ.continuous.measurable hγν hS htS
    hu ((Lp.aestronglyMeasurable (W1p.gradient v)).mono_measure
      (Measure.restrict_mono htU' le_rfl)) (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset htU' hv] with y hy
      rw [hy]
      exact norm_adjoint_fderiv_shearAlong_apply_le hν (hγ y) (hK y) _)

/-! ### Graph flattening -/

section GraphFlattening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ : E → ℝ} {K : ℝ≥0}

/-- The height {lean}`fun x : WithLp 2 (ℝ × E) => -γ x.snd` of graph flattening is invariant along
the normal direction. -/
private theorem neg_comp_snd_add_smul (x : WithLp 2 (ℝ × E)) (t : ℝ) :
    -γ (x + t • WithLp.toLp 2 ((1 : ℝ), (0 : E))).snd = -γ x.snd := by
  simp

omit [InnerProductSpace ℝ E] in
/-- The normal direction $`(1, 0)` is a unit vector. -/
private theorem norm_toLp_one_zero : ‖WithLp.toLp 2 ((1 : ℝ), (0 : E))‖ ≤ 1 := by
  rw [WithLp.norm_toLp_fst, norm_one]

omit [InnerProductSpace ℝ E] in
/-- The height {lean}`fun x : WithLp 2 (ℝ × E) => -γ x.snd` of graph flattening is
{lean}`K`-Lipschitz when {lean}`γ` is. -/
private theorem lipschitzWith_neg_comp_snd (hγ : LipschitzWith K γ) :
    LipschitzWith K fun x : WithLp 2 (ℝ × E) => -γ x.snd :=
  (hγ.comp WithLp.prod_lipschitzWith_snd).neg.weaken (mul_one K).le

/-- A preimage under graph flattening is the preimage under the corresponding shear. -/
private theorem eq_preimage_shearAlong_of_eq_preimage_graphFlattening (hγ : Continuous γ)
    {U V : Set (WithLp 2 (ℝ × E))} (hUV : U = graphFlattening γ hγ ⁻¹' V) :
    U = shearAlong (fun x : WithLp 2 (ℝ × E) => -γ x.snd)
      (WithLp.toLp 2 ((1 : ℝ), (0 : E))) ⁻¹' V := by
  rwa [← coe_graphFlattening_eq_shearAlong γ hγ]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure (WithLp 2 (ℝ × E))) [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U V : Opens (WithLp 2 (ℝ × E))}

/-- *Flattening a Lipschitz graph acts on $`W^{1,p}`.* For a {lean}`K`-Lipschitz {lean}`γ` and open
sets with $`U = \Phi^{-1}(V)` for graph flattening $`\Phi (t, y) = (t - \gamma y, y)`,
precomposition $`u \mapsto u \circ \Phi` is an isomorphism from $`W^{1,p}(V)` onto $`W^{1,p}(U)`,
with inverse precomposition with $`(t, y) \mapsto (t + \gamma y, y)`
({forward}`TauCeti.W1p.compGraphFlatteningEquivL_symm`). Both directions have norm at most $`1 + K`
({forward}`TauCeti.W1p.norm_compGraphFlatteningEquivL_le`). -/
def W1p.compGraphFlatteningEquivL (hγ : LipschitzWith K γ)
    (hUV : (U : Set (WithLp 2 (ℝ × E))) = graphFlattening γ hγ.continuous ⁻¹' V) :
    W1p μ V p ≃L[ℝ] W1p μ U p :=
  W1p.compShearAlongEquivL μ norm_toLp_one_zero
    (lipschitzWith_neg_comp_snd hγ) neg_comp_snd_add_smul
    (eq_preimage_shearAlong_of_eq_preimage_graphFlattening hγ.continuous hUV)

/-- The value of $`u \circ \Phi` is the value of {lean}`u` composed with graph flattening $`\Phi`.
-/
theorem W1p.value_compGraphFlatteningEquivL_ae (hγ : LipschitzWith K γ)
    (hUV : (U : Set (WithLp 2 (ℝ × E))) = graphFlattening γ hγ.continuous ⁻¹' V)
    (u : W1p μ V p) :
    W1p.value (W1p.compGraphFlatteningEquivL μ hγ hUV u) =ᵐ[μ.restrict U]
      fun x => W1p.value u (graphFlattening γ hγ.continuous x) := by
  rw [W1p.compGraphFlatteningEquivL, coe_graphFlattening_eq_shearAlong]
  exact W1p.value_compShearAlongEquivL_ae μ _ _ _ _ u

/-- *The chain rule for graph flattening.* For $`\Phi (t, y) = (t - \gamma y, y)`, the weak gradient
of $`u \circ \Phi` at almost every $`x = (t, y) \in U` is
$`D\Phi^T (\nabla u(\Phi x)) = (g_0, g_1 - g_0 \nabla\gamma(y))`, where
$`(g_0, g_1) = \nabla u(\Phi x)`. -/
theorem W1p.gradient_compGraphFlatteningEquivL_ae (hγ : LipschitzWith K γ)
    (hUV : (U : Set (WithLp 2 (ℝ × E))) = graphFlattening γ hγ.continuous ⁻¹' V)
    (u : W1p μ V p) :
    W1p.gradient (W1p.compGraphFlatteningEquivL μ hγ hUV u) =ᵐ[μ.restrict U] fun x =>
      WithLp.toLp 2 ((W1p.gradient u (graphFlattening γ hγ.continuous x)).fst,
        (W1p.gradient u (graphFlattening γ hγ.continuous x)).snd -
          (W1p.gradient u (graphFlattening γ hγ.continuous x)).fst • ∇ γ x.snd) := by
  filter_upwards [W1p.gradient_compShearAlongEquivL_ae μ norm_toLp_one_zero
    (lipschitzWith_neg_comp_snd hγ) neg_comp_snd_add_smul
    (eq_preimage_shearAlong_of_eq_preimage_graphFlattening hγ.continuous hUV) u] with x hx
  have hgrad := gradient_comp_snd (𝕜 := ℝ) (E := ℝ) (-γ) x
  simp only [Pi.neg_apply] at hgrad
  rw [W1p.compGraphFlatteningEquivL, hx, hgrad, ← coe_graphFlattening_eq_shearAlong γ hγ.continuous]
  apply (WithLp.ext_iff 2).2
  apply Prod.ext <;> simp [WithLp.prod_inner_apply, sub_eq_add_neg]

/-- Precomposition with graph flattening multiplies the $`W^{1,p}` norm by at most $`1 + K`. -/
theorem W1p.norm_compGraphFlatteningEquivL_le (hγ : LipschitzWith K γ)
    (hUV : (U : Set (WithLp 2 (ℝ × E))) = graphFlattening γ hγ.continuous ⁻¹' V)
    (u : W1p μ V p) :
    ‖W1p.compGraphFlatteningEquivL μ hγ hUV u‖ ≤ (1 + K) * ‖u‖ := by
  rw [W1p.compGraphFlatteningEquivL]
  exact W1p.norm_compShearAlongEquivL_le μ _ _ _ _ u

/-- The inverse of precomposition with graph flattening by {lean}`γ` is precomposition with graph
flattening by $`-\gamma`, the inverse homeomorphism $`(t, y) \mapsto (t + \gamma y, y)`. -/
theorem W1p.compGraphFlatteningEquivL_symm (hγ : LipschitzWith K γ)
    (hUV : (U : Set (WithLp 2 (ℝ × E))) = graphFlattening γ hγ.continuous ⁻¹' V) :
    (W1p.compGraphFlatteningEquivL (p := p) μ hγ hUV).symm =
      W1p.compGraphFlatteningEquivL μ hγ.neg (by
        rw [← graphFlattening_symm γ hγ.continuous, hUV, Homeomorph.preimage_symm,
          Homeomorph.image_preimage]) := by
  -- The shear by `-(-γ (·).snd)` is graph flattening by `-γ`, up to unfolding `Pi.neg`.
  rw [W1p.compGraphFlatteningEquivL, W1p.compShearAlongEquivL_symm]
  rfl

end GraphFlattening

end TauCeti
