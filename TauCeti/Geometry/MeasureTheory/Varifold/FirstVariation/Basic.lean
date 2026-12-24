/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.Topology.Grassmannian.StarProjection.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.InnerProductSpace.Trace.OpNorm
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# The first variation of a varifold on an open subset of a Euclidean space

Let $`E` be a finite-dimensional real inner product space, $`W \subseteq E` open and
$`k : \mathbb{N}`. A $`k`-varifold on $`W` is a Radon measure $`V` on $`W \times G(E, k)`, where
$`G(E, k)` is the Grassmannian $`\operatorname{grassmannian}(\mathbb{R}, E, k)` of orthogonal
projections onto the $`k`-planes of $`E`; in Lean, a {name}`MeasureTheory.Measure` on
$`W \times \operatorname{grassmannian}(\mathbb{R}, E, k)` (for ℝ, $`E`, $`k`) with
{name}`MeasureTheory.IsFiniteMeasureOnCompacts`.

For a vector field $`X : E \to E` and a plane recorded by its orthogonal projection $`P`, the
*tangential divergence* of $`X` at $`x` along $`P` is
$`\operatorname{div}_P X(x) = \operatorname{tr}(P \circ DX(x))`
({forward}`Euclidean.tangentialDivergence`). The *first variation* of $`V` is the linear functional

$`\delta V(X) = \int \operatorname{div}_P X(x) \, dV(x, P)`

on the $`C^1` vector fields $`X` with compact support in $`W` ({forward}`Euclidean.firstVariation`),
bundled as a continuous linear map on the test functions $`\mathcal{D}^1(W, E)`. Classically
$`\delta V(X)` is the derivative at $`t = 0` of the mass of $`V` moved by the flow of $`X`, and the
stationary varifolds, those with $`\delta V = 0`, generalise minimal submanifolds. This file defines
the functional and proves its basic properties; the characterisation through flows is not proved
here.

The integrand $`(x, P) \mapsto \operatorname{div}_P X(x)` is continuous with compact support in
$`W \times G(E, k)`, so $`\delta V(X)` is finite. It satisfies
$`|\operatorname{div}_P X(x)| \le k \|DX(x)\|` for $`P \in G(E, k)`, which gives the bound
$`|\delta V(X)| \le k V(\pi^{-1} K) \sup \|DX\|` for $`X` supported in a compact $`K \subseteq W`;
the order-one bound makes $`\delta V` continuous on $`\mathcal{D}^1(W, E)`. The first variation is
additive and positively homogeneous in $`V`, and it passes to limits under varifold convergence
(convergence against every compactly supported continuous function on $`W \times G(E, k)`). In the
degenerate dimensions, $`\delta V = 0` for $`k = 0`, and for $`k = \dim E` the only plane is $`E`
itself, so that $`\delta V(X) = \int \operatorname{tr}(DX(x)) \, dV`.

## Main definitions

* {forward}`Euclidean.tangentialDivergence` X x P: the tangential divergence
  $`\operatorname{tr}(P \circ DX(x))`.
* {forward}`Euclidean.tangentialDivergenceCc` X: the integrand
  $`(x, P) \mapsto \operatorname{div}_P X(x)` of a $`C^1` test vector field, as a compactly
  supported continuous function on $`W \times G(E, k)`.
* {forward}`Euclidean.firstVariation` V: the first variation $`\delta V`, a continuous
  $`\mathbb{R}`-linear map from $`\mathcal{D}^1(W, E)` to $`\mathbb{R}`, of a varifold $`V` on $`W`.
  It is $`0` by convention when $`V` is not finite on compact sets.

## Main results

* {forward}`Euclidean.abs_tangentialDivergence_le`: $`|\operatorname{div}_P X(x)| \le k \|DX(x)\|`
  for $`P \in G(E, k)`.
* {forward}`Euclidean.tangentialDivergence_spanLine`: along the line $`\operatorname{span}\{w\}` of
  a unit vector $`w`, $`\operatorname{div}_P X(x) = \langle w, DX(x) w \rangle`.
* {forward}`Euclidean.tangentialDivergence_comp_sub`,
  {forward}`Euclidean.tangentialDivergence_comp_smul`: the tangential divergence of a translated or
  rescaled vector field.
* {forward}`Euclidean.tangentialDivergence_smul`: the product rule
  $`\operatorname{div}_P (g X)(x) = g(x) \operatorname{div}_P X(x) + Dg(x)(P X(x))`.
* {forward}`Euclidean.tangentialDivergence_sub_const`: the position field $`y \mapsto y - a` has
  tangential divergence $`k` along every plane of $`G(E, k)`.
* {forward}`Euclidean.firstVariation_apply`:
  $`\delta V(X) = \int \operatorname{div}_P X(x) \, dV(x, P)`.
* {forward}`Euclidean.firstVariation_map_apply`: the first variation of the image
  {name}`MeasureTheory.Measure.map` f ν of a measure under a proper map $`f`, as an integral against
  $`\nu`.
* {forward}`Euclidean.abs_firstVariation_le`: $`|\delta V(X)| \le k V(\pi^{-1} K) \sup \|DX\|` for
  $`X` supported in a compact $`K \subseteq W`.
* {forward}`Euclidean.firstVariation_add_measure`, {forward}`Euclidean.firstVariation_smul_measure`:
  additivity and positive homogeneity in $`V`.
* {forward}`Euclidean.tendsto_firstVariation`: varifold convergence $`V_i \to V` implies
  $`\delta V_i(X) \to \delta V(X)`.
* {forward}`Euclidean.firstVariation_zero_dim`, {forward}`Euclidean.firstVariation_apply_finrank`:
  the cases $`k = 0` and $`k = \dim E`.

## References

* W. K. Allard, _On the first variation of a varifold_, Ann. of Math. 95 (1972), Section 4.
* L. Simon, _Lectures on Geometric Measure Theory_, §39.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Module
open scoped Distributions Topology NNReal CompactlySupported InnerProductSpace

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}

/-! ### The tangential divergence -/

/-- The *tangential divergence* $`\operatorname{div}_P X(x) = \operatorname{tr}(P \circ DX(x))` of a
vector field $`X : E \to E` at {lean}`x` along a continuous endomorphism {lean}`P` of {lean}`E`.
When {lean}`P` is the orthogonal projection onto a $`k`-plane $`S`, a point of $`G(E, k)`, this is
the divergence of {lean}`X` along $`S` (Simon, *Lectures on Geometric Measure Theory*, §39). -/
def tangentialDivergence (X : E → E) (x : E) (P : E →L[ℝ] E) : ℝ :=
  LinearMap.trace ℝ E ((P ∘L fderiv ℝ X x : E →L[ℝ] E) : E →ₗ[ℝ] E)

/-- The tangential divergence unfolds to the trace of $`P \circ DX(x)`. -/
theorem tangentialDivergence_def (X : E → E) (x : E) (P : E →L[ℝ] E) :
    tangentialDivergence X x P =
      LinearMap.trace ℝ E ((P ∘L fderiv ℝ X x : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
  (rfl)

/-- The zero vector field has tangential divergence $`0`. -/
@[simp]
theorem tangentialDivergence_zero (x : E) (P : E →L[ℝ] E) :
    tangentialDivergence (0 : E → E) x P = 0 := by
  simp [tangentialDivergence_def]

/-- The tangential divergence of $`-X` is the negative of that of {lean}`X`. -/
@[simp]
theorem tangentialDivergence_neg (X : E → E) (x : E) (P : E →L[ℝ] E) :
    tangentialDivergence (-X) x P = -tangentialDivergence X x P := by
  simp [tangentialDivergence_def, fderiv_neg]

/-- The tangential divergence is additive in the vector field, at a point where both fields are
differentiable. -/
theorem tangentialDivergence_add {X Y : E → E} {x : E} (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (P : E →L[ℝ] E) :
    tangentialDivergence (X + Y) x P = tangentialDivergence X x P + tangentialDivergence Y x P := by
  simp [tangentialDivergence_def, fderiv_add hX hY]

/-- The tangential divergence of $`X - Y` is the difference of those of {lean}`X` and {lean}`Y`, at
a point where both fields are differentiable. -/
theorem tangentialDivergence_sub {X Y : E → E} {x : E} (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (P : E →L[ℝ] E) :
    tangentialDivergence (X - Y) x P = tangentialDivergence X x P - tangentialDivergence Y x P := by
  simp [tangentialDivergence_def, fderiv_sub hX hY]

/-- The tangential divergence is homogeneous in the vector field. -/
@[simp]
theorem tangentialDivergence_const_smul (c : ℝ) (X : E → E) (x : E) (P : E →L[ℝ] E) :
    tangentialDivergence (c • X) x P = c * tangentialDivergence X x P := by
  simp [tangentialDivergence_def, fderiv_const_smul_field]

/-- The tangential divergence of a translated vector field $`y \mapsto X (y - a)` at {lean}`x` is
that of {lean}`X` at $`x - a`. -/
@[simp]
theorem tangentialDivergence_comp_sub (X : E → E) (a x : E) (P : E →L[ℝ] E) :
    tangentialDivergence (fun y ↦ X (y - a)) x P = tangentialDivergence X (x - a) P := by
  simp [tangentialDivergence_def, fderiv_comp_sub]

/-- The tangential divergence of a rescaled vector field $`y \mapsto X (c \cdot y)` at {lean}`x` is
{lean}`c` times that of {lean}`X` at $`c \cdot x`. -/
@[simp]
theorem tangentialDivergence_comp_smul (X : E → E) (c : ℝ) (x : E) (P : E →L[ℝ] E) :
    tangentialDivergence (fun y ↦ X (c • y)) x P = c * tangentialDivergence X (c • x) P := by
  simp [tangentialDivergence_def, fderiv_comp_smul]

/-- The tangential divergence vanishes outside the closed support of the vector field. -/
theorem tangentialDivergence_eq_zero_of_notMem_tsupport {X : E → E} {x : E} (hx : x ∉ tsupport X)
    (P : E →L[ℝ] E) : tangentialDivergence X x P = 0 := by
  rw [tangentialDivergence_def,
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)]
  simp

variable [FiniteDimensional ℝ E]

/-- For a $`C^1` vector field, the tangential divergence is jointly continuous in the point and the
endomorphism. -/
theorem continuous_tangentialDivergence {X : E → E} (hX : ContDiff ℝ 1 X) :
    Continuous fun q : E × (E →L[ℝ] E) ↦ tangentialDivergence X q.1 q.2 := by
  simp_rw [tangentialDivergence_def, ← TauCeti.traceCLM_apply]
  exact (TauCeti.traceCLM ℝ E).continuous.comp
    (continuous_snd.clm_comp ((hX.continuous_fderiv one_ne_zero).comp continuous_fst))

/-- Along a plane of $`G(E, k)`, the tangential divergence is bounded by {lean}`k` times the
operator norm of the derivative: $`|\operatorname{div}_P X(x)| \le k \|DX(x)\|`. -/
theorem abs_tangentialDivergence_le {P : E →L[ℝ] E} (hP : P ∈ grassmannian ℝ E k) (X : E → E)
    (x : E) : |tangentialDivergence X x P| ≤ k * ‖fderiv ℝ X x‖ := by
  rw [tangentialDivergence_def, ← Real.norm_eq_abs]
  exact grassmannian.norm_trace_comp_le hP _

/-- Along the zero plane, the only point of $`G(E, 0)`, the tangential divergence vanishes. -/
theorem tangentialDivergence_eq_zero_of_mem_grassmannian_zero {P : E →L[ℝ] E}
    (hP : P ∈ grassmannian ℝ E 0) (X : E → E) (x : E) : tangentialDivergence X x P = 0 := by
  simpa using abs_tangentialDivergence_le hP X x

/-- Along the whole space, the only point of $`G(E, \dim E)`, the tangential divergence is the
divergence $`\operatorname{tr}(DX(x))`. -/
theorem tangentialDivergence_of_mem_grassmannian_finrank {P : E →L[ℝ] E}
    (hP : P ∈ grassmannian ℝ E (finrank ℝ E)) (X : E → E) (x : E) :
    tangentialDivergence X x P = LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E) := by
  have hP1 : P = 1 := by rwa [grassmannian_finrank, mem_singleton_iff] at hP
  simp [tangentialDivergence_def, hP1, Module.End.one_eq_id]

/-- Along the line $`\operatorname{span}\{w\}` of a unit vector {lean}`w`, the tangential divergence
is $`\langle w, DX(x) w \rangle`. -/
theorem tangentialDivergence_spanLine (X : E → E) (x : E) {w : E} (hw : w ≠ 0) (h : ‖w‖ = 1) :
    tangentialDivergence X x (grassmannian.spanLine ℝ w hw) = ⟪w, fderiv ℝ X x w⟫_ℝ := by
  rw [tangentialDivergence_def, grassmannian.coe_spanLine_of_norm_eq_one hw h,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
    ← ContinuousLinearMap.toLinearMap_comp, InnerProductSpace.comp_rankOne,
    InnerProductSpace.trace_rankOne]

/-- *The product rule for the tangential divergence*: for a scalar function {lean}`g` and a vector
field {lean}`X`, both differentiable at {lean}`x`,
$`\operatorname{div}_P (g X)(x) = g(x) \operatorname{div}_P X(x) + Dg(x)(P X(x))`. -/
theorem tangentialDivergence_smul {g : E → ℝ} {X : E → E} {x : E} (hg : DifferentiableAt ℝ g x)
    (hX : DifferentiableAt ℝ X x) (P : E →L[ℝ] E) :
    tangentialDivergence (fun y ↦ g y • X y) x P =
      g x * tangentialDivergence X x P + fderiv ℝ g x (P (X x)) := by
  rw [tangentialDivergence_def, tangentialDivergence_def, fderiv_fun_smul hg hX]
  have h : P ∘L (g x • fderiv ℝ X x + (fderiv ℝ g x).smulRight (X x)) =
      g x • (P ∘L fderiv ℝ X x) + (fderiv ℝ g x).smulRight (P (X x)) := by
    ext v
    simp
  rw [h]
  simp

/-- Along a plane of $`G(E, k)`, the position field $`y \mapsto y - a` has tangential divergence
{lean}`k`. -/
theorem tangentialDivergence_sub_const {P : E →L[ℝ] E} (hP : P ∈ grassmannian ℝ E k) (a x : E) :
    tangentialDivergence (fun y ↦ y - a) x P = k := by
  rw [tangentialDivergence_def, fderiv_sub_const, fderiv_fun_id, ContinuousLinearMap.comp_id,
    grassmannian.trace_eq hP]

/-! ### The first variation -/

section FirstVariation

variable [MeasurableSpace E] [BorelSpace E] {W : Opens E}
  {V V₁ V₂ : Measure (W × grassmannian ℝ E k)}

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a vector field with compact support in {lean}`W`, the tangential divergence has compact
support as a function on $`W \times G(E, k)`. -/
theorem hasCompactSupport_tangentialDivergence {X : E → E} (hX : HasCompactSupport X)
    (hXW : tsupport X ⊆ W) :
    HasCompactSupport fun p : W × grassmannian ℝ E k ↦ tangentialDivergence X p.1 p.2 :=
  HasCompactSupport.intro (isProperMap_fst_of_compactSpace.isCompact_preimage
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hX (by simpa using hXW))) fun _ hp ↦
    tangentialDivergence_eq_zero_of_notMem_tsupport hp _

/-- The tangential divergence of a $`C^1` test vector field, as a compactly supported continuous
function on $`W \times G(E, k)`, the test function through which varifold convergence acts on the
first variation. -/
def tangentialDivergenceCc (X : 𝓓^{1}(W, E)) : C_c(W × grassmannian ℝ E k, ℝ) where
  toFun p := tangentialDivergence X p.1 p.2
  continuous_toFun := (continuous_tangentialDivergence X.contDiff).comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  hasCompactSupport' := hasCompactSupport_tangentialDivergence X.hasCompactSupport X.tsupport_subset

omit [MeasurableSpace E] [BorelSpace E] in
/-- The compactly supported function {lean}`tangentialDivergenceCc X` is
$`(x, P) \mapsto \operatorname{div}_P X(x)`. -/
@[simp]
theorem coe_tangentialDivergenceCc (X : 𝓓^{1}(W, E)) :
    ⇑(tangentialDivergenceCc (k := k) X) = fun p ↦ tangentialDivergence X p.1 p.2 :=
  (rfl)

/-- The integrand of the first variation of a $`C^1` test vector field is integrable. -/
theorem integrable_tangentialDivergence [IsFiniteMeasureOnCompacts V] (X : 𝓓^{1}(W, E)) :
    Integrable (fun p : W × grassmannian ℝ E k ↦ tangentialDivergence X p.1 p.2) V := by
  simpa only [coe_tangentialDivergenceCc] using
    (map_continuous (tangentialDivergenceCc X)).integrable_of_hasCompactSupport (μ := V)
      (tangentialDivergenceCc X).hasCompactSupport

omit [BorelSpace E] in
/-- The order-one bound on the integral of the tangential divergence. -/
private theorem abs_integral_tangentialDivergence_le [IsFiniteMeasureOnCompacts V] {X : E → E}
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W) (hXK : tsupport X ⊆ K) {c : ℝ}
    (hc : ∀ x, ‖fderiv ℝ X x‖ ≤ c) :
    |∫ p, tangentialDivergence X p.1 p.2 ∂V| ≤ k * V.real {p | (p.1 : E) ∈ K} * c := by
  set S := {p : W × grassmannian ℝ E k | (p.1 : E) ∈ K}
  have hS : ∫ p in S, tangentialDivergence X p.1 p.2 ∂V = ∫ p, tangentialDivergence X p.1 p.2 ∂V :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
      tangentialDivergence_eq_zero_of_notMem_tsupport (fun h ↦ hp (hXK h)) _
  rw [← hS, ← Real.norm_eq_abs]
  have hSc : IsCompact S := isProperMap_fst_of_compactSpace.isCompact_preimage
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKW))
  refine (norm_setIntegral_le_of_norm_le_const (C := k * c) hSc.measure_lt_top
    fun p _ ↦ ?_).trans_eq (by ring)
  exact (abs_tangentialDivergence_le p.2.property _ _).trans
    (mul_le_mul_of_nonneg_left (hc _) (Nat.cast_nonneg _))

/-- The first variation of a varifold that is finite on compact sets, as a linear map. -/
private def firstVariationLinearMap (V : Measure (W × grassmannian ℝ E k))
    [IsFiniteMeasureOnCompacts V] : 𝓓^{1}(W, E) →ₗ[ℝ] ℝ where
  toFun X := ∫ p, tangentialDivergence X p.1 p.2 ∂V
  map_add' X Y := by
    rw [← integral_add (integrable_tangentialDivergence X) (integrable_tangentialDivergence Y)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    exact tangentialDivergence_add (X.contDiff.differentiable one_ne_zero _)
      (Y.contDiff.differentiable one_ne_zero _) _
  map_smul' c X := by
    simp [← integral_const_mul]

/-- The linear first variation integrates the tangential divergence against the varifold. -/
private theorem firstVariationLinearMap_apply (V : Measure (W × grassmannian ℝ E k))
    [IsFiniteMeasureOnCompacts V] (X : 𝓓^{1}(W, E)) :
    firstVariationLinearMap V X = ∫ p, tangentialDivergence X p.1 p.2 ∂V :=
  rfl

/-- The first variation is continuous on $`\mathcal{D}^1(W, E)`: on the tests supported in a compact
$`K` it is bounded by the seminorm $`\sup \|DX\|`. -/
private theorem continuous_firstVariationLinearMap (V : Measure (W × grassmannian ℝ E k))
    [IsFiniteMeasureOnCompacts V] : Continuous (firstVariationLinearMap V) := by
  refine (TestFunction.continuous_iff_continuous_comp _).2 fun K hK ↦ ?_
  let L := firstVariationLinearMap V ∘ₗ (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
  set C := k * V.real {p : W × grassmannian ℝ E k | (p.1 : E) ∈ K}
  have hL (ψ : 𝓓^{1}_{K}(E, E)) :
      ‖L ψ‖ ≤ C * (({1} : Finset ℕ).sup fun i ↦ N[ℝ]_{K, 1, i}) ψ := by
    simp only [L, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      TestFunction.coe_ofSupportedInCLM, firstVariationLinearMap_apply,
      TestFunction.coe_ofSupportedIn, Finset.sup_singleton, Real.norm_eq_abs]
    refine abs_integral_tangentialDivergence_le K.isCompact hK ψ.tsupport_subset fun x ↦ ?_
    rw [← norm_iteratedFDeriv_one]
    exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ le_rfl
  exact (ContDiffMapSupportedIn.withSeminorms ℝ E E 1 K).continuous_normedSpace_rng ℝ L
    ⟨{1}, ⟨C, by positivity⟩, hL⟩

open scoped Classical in
/-- The *first variation* $`\delta V(X) = \int \operatorname{div}_P X(x) \, dV(x, P)` of a varifold
{lean}`V` on an open set {lean}`W` of a Euclidean space, as a continuous linear functional on the
$`C^1` vector fields with compact support in {lean}`W` (Allard, _On the first variation of a
varifold_, Section 4; Simon, *Lectures on Geometric Measure Theory*, §39). It is $`0` by convention
when {lean}`V` is not finite on compact sets. -/
def firstVariation (V : Measure (W × grassmannian ℝ E k)) : 𝓓^{1}(W, E) →L[ℝ] ℝ :=
  if _ : IsFiniteMeasureOnCompacts V then
    ⟨firstVariationLinearMap V, continuous_firstVariationLinearMap V⟩
  else 0

/-- The first variation integrates the tangential divergence against the varifold. -/
@[simp]
theorem firstVariation_apply [IsFiniteMeasureOnCompacts V] (X : 𝓓^{1}(W, E)) :
    firstVariation V X = ∫ p, tangentialDivergence X p.1 p.2 ∂V := by
  rw [firstVariation, dite_eq_left ‹_›, ContinuousLinearMap.coe_mk', firstVariationLinearMap_apply]

/-- The first variation of the image of a measure {lean}`ν` that is finite on compact sets under a
proper map {lean}`f` is $`\int \operatorname{div}_{f(a)_2} X(f(a)_1) \, d\nu(a)`. -/
theorem firstVariation_map_apply {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (ν : Measure α) [IsFiniteMeasureOnCompacts ν]
    {f : α → W × grassmannian ℝ E k} (hf : IsProperMap f) (X : 𝓓^{1}(W, E)) :
    firstVariation (ν.map f) X = ∫ a, tangentialDivergence X (f a).1 (f a).2 ∂ν := by
  have := Measure.isFiniteMeasureOnCompacts_map_of_isProperMap ν hf
  rw [firstVariation_apply, integral_map hf.continuous.aemeasurable
    (integrable_tangentialDivergence X).aestronglyMeasurable]

/-- A measure that is not finite on compact sets has first variation $`0` by convention. -/
theorem firstVariation_of_not_isFiniteMeasureOnCompacts (hV : ¬IsFiniteMeasureOnCompacts V) :
    firstVariation V = 0 :=
  dite_eq_right hV

/-- *The first variation is a distribution of order one.* If {lean}`X` is supported in a compact
$`K \subseteq W` and $`\|DX\| \le c`, then $`|\delta V(X)| \le k V(\pi^{-1} K) c`. -/
theorem abs_firstVariation_le [IsFiniteMeasureOnCompacts V] (X : 𝓓^{1}(W, E)) {K : Set E}
    (hK : IsCompact K) (hKW : K ⊆ W) (hXK : tsupport X ⊆ K) {c : ℝ}
    (hc : ∀ x, ‖fderiv ℝ X x‖ ≤ c) :
    |firstVariation V X| ≤ k * V.real {p | (p.1 : E) ∈ K} * c := by
  rw [firstVariation_apply]
  exact abs_integral_tangentialDivergence_le hK hKW hXK hc

/-- The first variation is additive in the varifold. -/
theorem firstVariation_add_measure [IsFiniteMeasureOnCompacts V₁] [IsFiniteMeasureOnCompacts V₂] :
    firstVariation (V₁ + V₂) = firstVariation V₁ + firstVariation V₂ := by
  ext X
  simp only [add_apply, firstVariation_apply]
  exact integral_add_measure (integrable_tangentialDivergence X) (integrable_tangentialDivergence X)

/-- The first variation is positively homogeneous in the varifold. -/
theorem firstVariation_smul_measure (c : ℝ≥0) (V : Measure (W × grassmannian ℝ E k)) :
    firstVariation (c • V) = (c : ℝ) • firstVariation V := by
  by_cases hV : IsFiniteMeasureOnCompacts V
  · ext X
    simp [integral_smul_nnreal_measure, NNReal.smul_def]
  · obtain rfl | hc := eq_or_ne c 0
    · ext X
      simp
    rw [firstVariation_of_not_isFiniteMeasureOnCompacts
        (by rwa [isFiniteMeasureOnCompacts_smul_nnreal_iff hc]),
      firstVariation_of_not_isFiniteMeasureOnCompacts hV, smul_zero]

/-- The zero varifold has first variation $`0`. -/
@[simp]
theorem firstVariation_zero_measure :
    firstVariation (0 : Measure (W × grassmannian ℝ E k)) = 0 := by
  simpa using firstVariation_smul_measure 0 (0 : Measure (W × grassmannian ℝ E k))

/-- A varifold of $`0`-planes has first variation $`0`. -/
@[simp]
theorem firstVariation_zero_dim (V : Measure (W × grassmannian ℝ E 0)) : firstVariation V = 0 := by
  by_cases hV : IsFiniteMeasureOnCompacts V
  · ext X
    rw [firstVariation_apply, zero_apply]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun p ↦
      tangentialDivergence_eq_zero_of_mem_grassmannian_zero p.2.property _ _)
  · exact firstVariation_of_not_isFiniteMeasureOnCompacts hV

/-- For a varifold of $`(\dim E)`-planes, every plane is {lean}`E` itself and the first variation
integrates the divergence: $`\delta V(X) = \int \operatorname{tr}(DX(x)) \, dV(x, P)`. -/
theorem firstVariation_apply_finrank (V : Measure (W × grassmannian ℝ E (finrank ℝ E)))
    [IsFiniteMeasureOnCompacts V] (X : 𝓓^{1}(W, E)) :
    firstVariation V X = ∫ p, LinearMap.trace ℝ E (fderiv ℝ X p.1 : E →ₗ[ℝ] E) ∂V := by
  rw [firstVariation_apply]
  exact integral_congr_ae (Eventually.of_forall fun p ↦
    tangentialDivergence_of_mem_grassmannian_finrank p.2.property _ _)

/-- *Continuity of the first variation under varifold convergence.* If
$`\int f \, dV_i \to \int f \, dV` for every compactly supported continuous function $`f` on
$`W \times G(E, k)`, then $`\delta V_i(X) \to \delta V(X)` for every $`C^1` vector field {lean}`X`
with compact support in {lean}`W`. -/
theorem tendsto_firstVariation {ι : Type*} {l : Filter ι} {V : ι → Measure (W × grassmannian ℝ E k)}
    {V₀ : Measure (W × grassmannian ℝ E k)} [∀ i, IsFiniteMeasureOnCompacts (V i)]
    [IsFiniteMeasureOnCompacts V₀]
    (h : ∀ f : C_c(W × grassmannian ℝ E k, ℝ),
      Tendsto (fun i ↦ ∫ p, f p ∂V i) l (𝓝 (∫ p, f p ∂V₀)))
    (X : 𝓓^{1}(W, E)) : Tendsto (fun i ↦ firstVariation (V i) X) l (𝓝 (firstVariation V₀ X)) := by
  simpa only [firstVariation_apply, coe_tangentialDivergenceCc] using h (tangentialDivergenceCc X)

end FirstVariation

end Euclidean
