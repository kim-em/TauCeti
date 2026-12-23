/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.PDE.Incompressible.Solenoidal
public import TauCeti.Analysis.Sobolev.GraphStep.WholeSpace
public import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Embedding
public import TauCeti.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.PDE.Incompressible.Convolution
import TauCeti.Analysis.Sobolev.GraphStep.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.GradientEnergy
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Solenoidal Sobolev spaces and the Gelfand triple of $`H^1_{\sigma}`

Let $`E` be a real Hilbert space with a measure $`\mu`. The solenoidal Sobolev space
$`W^{1,p}_{\sigma}(E) = W^{1,p}(E; E) \cap L^p_{\sigma}(E)` consists of the vector fields in $`L^p`
that have a weak derivative in $`L^p` and weak divergence zero. It is a closed subspace of
$`W^{1,p}(E; E)`, the weak-derivative graph {name}`TauCeti.WeakDerivStep` over $`L^p`. The case
$`p = 2` is the space $`H^1_{\sigma}(E)` in which weak solutions of the incompressible Navier–Stokes
equations take their values at almost every time.

Forgetting the weak derivative embeds $`W^{1,p}_{\sigma}(E)` into $`L^p_{\sigma}(E)`. If $`E` is
finite-dimensional, this embedding is injective. If moreover $`\mu` is an additive Haar measure and
$`1 \le p < \infty`, then it has dense range, because mollification preserves solenoidality and maps
$`L^p` into $`W^{1,p}`. For $`p = 2` this gives the Gelfand triple

$`H^1_{\sigma}(E) \hookrightarrow L^2_{\sigma}(E) \hookrightarrow (H^1_{\sigma}(E))^*`,

in which $`u \in L^2_{\sigma}(E)` acts on $`v \in H^1_{\sigma}(E)` by $`\int \langle u, v \rangle`.
This is the setting of the energy identity for functions in $`L^2(a, b; H^1_{\sigma}(E))` whose time
derivative lies in $`L^2(a, b; (H^1_{\sigma}(E))^*)`.

## Main declarations

* {forward}`TauCeti.solenoidalW1pSubmodule`: the closed subspace of solenoidal fields in
  $`W^{1,p}(E; E)`. Membership means that the weak divergence is zero
  ({forward}`TauCeti.mem_solenoidalW1pSubmodule_iff_isSolenoidalOn`), or equivalently that the trace
  of the weak derivative vanishes almost everywhere
  ({forward}`TauCeti.mem_solenoidalW1pSubmodule_iff_trace_ae_eq_zero`).
* {forward}`TauCeti.SolenoidalW1p`: the Banach space $`W^{1,p}_{\sigma}(E)`, with its isometric
  inclusion {forward}`TauCeti.SolenoidalW1p.subtypeₗᵢ` into $`W^{1,p}(E; E)`.
* {forward}`TauCeti.SolenoidalW1p.toLpL`: the embedding into $`L^p_{\sigma}(E)`, which is injective
  ({forward}`TauCeti.SolenoidalW1p.toLpL_injective`) and has dense range for $`p < \infty`
  ({forward}`TauCeti.SolenoidalW1p.denseRange_toLpL`).
* {forward}`TauCeti.SolenoidalW1p.exists_toLpL_eq_and_weakFDerivL_eq`: every solenoidal field in
  $`L^p` with a weak derivative in $`L^p` is the field of an element of $`W^{1,p}_{\sigma}(E)`.
* {forward}`TauCeti.SolenoidalW1p.weakFDerivL`: the weak derivative as a class in
  $`L^p(\mu; E \to_{L}[\mathbb{R}] E)`. The squared norm of $`W^{1,p}_{\sigma}(E)` is the sum of
  the squared $`L^p` norms of the field and of its weak derivative
  ({forward}`TauCeti.SolenoidalW1p.norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq`), so the norm
  is at most their sum ({forward}`TauCeti.SolenoidalW1p.norm_le_norm_toLpL_add_norm_weakFDerivL`).
  For finite-dimensional $`E` and $`p < \infty`, it follows that $`W^{1,p}_{\sigma}(E)` is separable
  ({forward}`TauCeti.SolenoidalW1p.separableSpace`).
* {forward}`TauCeti.SolenoidalW1p.mapL`: an operator on $`L^p` that preserves $`L^p_{\sigma}(E)` and
  carries weak derivatives along restricts to a bounded operator on $`W^{1,p}_{\sigma}(E)`, for
  finite-dimensional $`E`.
* {forward}`TauCeti.SolenoidalW1p.weakFDerivL_ae_eq_fderiv`: the weak derivative of a field
  represented by a $`C^1` field $`W` is $`\nabla W`.
* {forward}`TauCeti.SolenoidalW1p.coeFn_toLpL_ae_eq_toLpFourL`: in dimension $`d \in \{2, 3, 4\}`, a
  field of $`H^1_{\sigma}(E)` is represented by its image under the Ladyzhenskaya embedding into
  $`L^4`.
* {forward}`TauCeti.exists_memLp_top_six_of_memLp_weakFDerivL`: in dimension three, by Sobolev's
  inequality, a time-dependent field of $`H^1_{\sigma}(E)` with gradient in $`L^{\infty}(L^2)` lies
  in $`L^{\infty}(L^6)`.
* {forward}`TauCeti.SolenoidalW1p.gelfandDual_toLpL_apply` and
  {forward}`TauCeti.SolenoidalW1p.gelfandDual_toLpL_injective`: the second embedding of the Gelfand
  triple.
* {forward}`TauCeti.SolenoidalW1p.integral_sq_hilbertSchmidtNorm_weakFDeriv_eq_sub_adjoint_div_two`:
  on $`H^1_{\sigma}(E)`,
  $`\|\nabla u\|_{L^2}^2 = \frac{1}{2} \|\nabla u - (\nabla u)^{\dagger}\|_{L^2}^2`.

## References

* R. Temam, _Navier–Stokes Equations: Theory and Numerical Analysis_, AMS Chelsea, 2001,
  Chapter I, §1 and Chapter III, §1.
* G. P. Galdi, _An Introduction to the Mathematical Theory of the Navier–Stokes Equations_,
  2nd ed., Springer, 2011, Chapter III.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap Filter
open scoped ENNReal InnerProductSpace

section Definition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure E}
  [IsFiniteMeasureOnCompacts μ]
  {u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp E p (μ.restrict (⊤ : Opens E))))}

variable (E p μ) in
/-- The fields of $`W^{1,p}(E; E)` that lie in $`L^p_{\sigma}(E)`, as a closed subspace of
$`W^{1,p}(E; E)`. -/
def solenoidalW1pSubmodule : ClosedSubmodule ℝ (WeakDerivStep μ ⊤ p
    (ContinuousLinearMap.id ℝ (Lp E p (μ.restrict (⊤ : Opens E))))) :=
  (solenoidalLp E p μ).comap (WeakDerivStep.topBaseL _)

/-- A field in $`W^{1,p}(E; E)` belongs to the solenoidal subspace exactly when its class in $`L^p`
lies in $`L^p_{\sigma}(E)`. -/
theorem mem_solenoidalW1pSubmodule_iff :
    u ∈ solenoidalW1pSubmodule E p μ ↔ WeakDerivStep.topBaseL _ u ∈ solenoidalLp E p μ :=
  (Iff.rfl)

/-- A field in $`W^{1,p}(E; E)` belongs to the solenoidal subspace exactly when it has weak
divergence zero. -/
theorem mem_solenoidalW1pSubmodule_iff_isSolenoidalOn [IsLocallyFiniteMeasure μ] :
    u ∈ solenoidalW1pSubmodule E p μ ↔ IsSolenoidalOn μ ⊤ ⇑(WeakDerivStep.prev _ u) := by
  rw [mem_solenoidalW1pSubmodule_iff, mem_solenoidalLp_iff, WeakDerivStep.coeFn_topBaseL,
    ContinuousLinearMap.id_apply]

-- A separate type, so that its topology comes only from its norm. On the nested subtype, instance
-- search has to compare two topologies and fails to find the normed structure of the dual.
variable (E p μ) in
/-- The *solenoidal Sobolev space* $`W^{1,p}_{\sigma}(E) = W^{1,p}(E; E) \cap L^p_{\sigma}(E)`, with
the norm of $`W^{1,p}(E; E)`. For $`p = 2` this is $`H^1_{\sigma}(E)`.

The isometric inclusion {forward}`TauCeti.SolenoidalW1p.subtypeₗᵢ` identifies it with the closed
subspace {name}`TauCeti.solenoidalW1pSubmodule`. -/
def SolenoidalW1p : Type _ := (solenoidalW1pSubmodule E p μ).toSubmodule

namespace SolenoidalW1p

/-- The norm that $`W^{1,p}_{\sigma}(E)` inherits from $`W^{1,p}(E; E)`. -/
instance : NormedAddCommGroup (SolenoidalW1p E p μ) :=
  inferInstanceAs (NormedAddCommGroup (solenoidalW1pSubmodule E p μ).toSubmodule)

/-- The scalar action that $`W^{1,p}_{\sigma}(E)` inherits from $`W^{1,p}(E; E)`. -/
instance : NormedSpace ℝ (SolenoidalW1p E p μ) :=
  inferInstanceAs (NormedSpace ℝ (solenoidalW1pSubmodule E p μ).toSubmodule)

/-- $`W^{1,p}_{\sigma}(E)` is complete, since it is a closed subspace of $`W^{1,p}(E; E)`. -/
instance : CompleteSpace (SolenoidalW1p E p μ) :=
  inferInstanceAs (CompleteSpace (solenoidalW1pSubmodule E p μ).toSubmodule)

variable (E p μ) in
/-- The isometric inclusion of $`W^{1,p}_{\sigma}(E)` into $`W^{1,p}(E; E)`. -/
def subtypeₗᵢ : SolenoidalW1p E p μ →ₗᵢ[ℝ]
    WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp E p (μ.restrict (⊤ : Opens E)))) :=
  (solenoidalW1pSubmodule E p μ).toSubmodule.subtypeₗᵢ

/-- The inclusion of $`W^{1,p}_{\sigma}(E)` takes values in the solenoidal subspace of
$`W^{1,p}(E; E)`. -/
theorem subtypeₗᵢ_mem (u : SolenoidalW1p E p μ) :
    subtypeₗᵢ E p μ u ∈ solenoidalW1pSubmodule E p μ :=
  u.property

/-- The element of $`W^{1,p}_{\sigma}(E)` given by a solenoidal field in $`W^{1,p}(E; E)`. -/
def mk (u : WeakDerivStep μ ⊤ p
    (ContinuousLinearMap.id ℝ (Lp E p (μ.restrict (⊤ : Opens E)))))
    (hu : u ∈ solenoidalW1pSubmodule E p μ) : SolenoidalW1p E p μ :=
  ⟨u, hu⟩

/-- Including the element given by a solenoidal field returns that field. -/
theorem subtypeₗᵢ_mk (hu : u ∈ solenoidalW1pSubmodule E p μ) :
    subtypeₗᵢ E p μ (mk u hu) = u :=
  (rfl)

/-- An element of $`W^{1,p}_{\sigma}(E)` is the one given by its image in $`W^{1,p}(E; E)`. -/
theorem mk_subtypeₗᵢ (u : SolenoidalW1p E p μ) :
    mk (subtypeₗᵢ E p μ u) u.subtypeₗᵢ_mem = u :=
  (rfl)

/-- Two elements of $`W^{1,p}_{\sigma}(E)` are equal when they are equal in $`W^{1,p}(E; E)`. -/
@[ext]
theorem ext {u v : SolenoidalW1p E p μ} (h : subtypeₗᵢ E p μ u = subtypeₗᵢ E p μ v) : u = v :=
  (subtypeₗᵢ E p μ).injective h

/-- The inclusion identifies $`W^{1,p}_{\sigma}(E)` with the solenoidal subspace of
$`W^{1,p}(E; E)`.
-/
theorem range_subtypeₗᵢ :
    Set.range (subtypeₗᵢ E p μ) = (solenoidalW1pSubmodule E p μ : Set _) :=
  Set.Subset.antisymm (Set.range_subset_iff.2 subtypeₗᵢ_mem)
    fun u hu ↦ ⟨mk u hu, subtypeₗᵢ_mk hu⟩

variable (E p μ) in
/-- The embedding of $`W^{1,p}_{\sigma}(E)` into $`L^p_{\sigma}(E)`, which forgets the weak
derivative. -/
def toLpL : SolenoidalW1p E p μ →L[ℝ] (solenoidalLp E p μ).toSubmodule :=
  ((WeakDerivStep.topBaseL _).comp (subtypeₗᵢ E p μ).toContinuousLinearMap).codRestrict _
    fun u ↦ mem_solenoidalW1pSubmodule_iff.1 u.subtypeₗᵢ_mem

/-- The embedding of $`W^{1,p}_{\sigma}(E)` into $`L^p_{\sigma}(E)` does not change the field. -/
@[simp]
theorem coe_toLpL_apply (u : SolenoidalW1p E p μ) :
    (toLpL E p μ u : Lp E p μ) = WeakDerivStep.topBaseL _ (subtypeₗᵢ E p μ u) :=
  (rfl)

/-- The $`L^p` norm of a field of $`W^{1,p}_{\sigma}(E)`, read in $`W^{1,p}(E; E)`, is the norm of
its class in $`L^p_{\sigma}(E)`. -/
@[simp]
theorem norm_prev_subtypeₗᵢ (u : SolenoidalW1p E p μ) :
    ‖WeakDerivStep.prev _ (subtypeₗᵢ E p μ u)‖ = ‖toLpL E p μ u‖ := by
  rw [← Submodule.norm_coe, coe_toLpL_apply, WeakDerivStep.norm_topBaseL,
    ContinuousLinearMap.id_apply]

/-- The embedding of $`W^{1,p}_{\sigma}(E)` into $`L^p_{\sigma}(E)` has operator norm at most one.
-/
theorem norm_toLpL_le : ‖toLpL E p μ‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, ← norm_prev_subtypeₗᵢ, ← (subtypeₗᵢ E p μ).norm_map u]
    exact WeakDerivStep.norm_prev_le _ _

variable (E p μ) in
/-- The weak derivative of a field in $`W^{1,p}_{\sigma}(E)`, as a class in
{lean}`MeasureTheory.Lp (E →L[ℝ] E) p μ`. -/
def weakFDerivL : SolenoidalW1p E p μ →L[ℝ] Lp (E →L[ℝ] E) p μ :=
  (WeakDerivStep.topWeakFDerivL _).comp (subtypeₗᵢ E p μ).toContinuousLinearMap

/-- The weak derivative on $`W^{1,p}_{\sigma}(E)` is that of $`W^{1,p}(E; E)`. -/
@[simp]
theorem weakFDerivL_apply (u : SolenoidalW1p E p μ) :
    weakFDerivL E p μ u = WeakDerivStep.topWeakFDerivL _ (subtypeₗᵢ E p μ u) :=
  (rfl)

/-- The field of $`u \in W^{1,p}_{\sigma}(E)`, transported back to the restriction of {lean}`μ` to
{lean}`(⊤ : Opens E)`, is the field of {lean}`u` in $`W^{1,p}(E; E)`. -/
theorem castLpₗᵢ_symm_toLpL (u : SolenoidalW1p E p μ) :
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).symm (toLpL E p μ u : Lp E p μ) =
      WeakDerivStep.prev _ (subtypeₗᵢ E p μ u) := by
  rw [coe_toLpL_apply, WeakDerivStep.topBaseL_apply, LinearIsometryEquiv.symm_apply_apply,
    ContinuousLinearMap.id_apply]

/-- The weak derivative of $`u \in W^{1,p}_{\sigma}(E)`, transported back to the restriction of
{lean}`μ` to {lean}`(⊤ : Opens E)`, is the weak derivative of {lean}`u` in $`W^{1,p}(E; E)`. -/
theorem castLpₗᵢ_symm_weakFDerivL (u : SolenoidalW1p E p μ) :
    (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top μ)).symm (weakFDerivL E p μ u) =
      WeakDerivStep.weakFDeriv _ (subtypeₗᵢ E p μ u) := by
  rw [weakFDerivL_apply, WeakDerivStep.topWeakFDerivL_apply, LinearIsometryEquiv.symm_apply_apply]

/-- The field in $`W^{1,p}(E; E)` of an element of $`W^{1,p}_{\sigma}(E)` is its field in
$`L^p_{\sigma}(E)`. -/
theorem coeFn_prev_subtypeₗᵢ (u : SolenoidalW1p E p μ) :
    ⇑(WeakDerivStep.prev _ (subtypeₗᵢ E p μ u)) = ⇑(toLpL E p μ u : Lp E p μ) := by
  rw [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply]

/-- The weak derivative in $`W^{1,p}(E; E)` of an element of $`W^{1,p}_{\sigma}(E)` is
{name}`TauCeti.SolenoidalW1p.weakFDerivL`. -/
theorem coeFn_weakFDeriv_subtypeₗᵢ (u : SolenoidalW1p E p μ) :
    ⇑(WeakDerivStep.weakFDeriv _ (subtypeₗᵢ E p μ u)) = ⇑(weakFDerivL E p μ u) := by
  rw [weakFDerivL_apply, WeakDerivStep.coeFn_topWeakFDerivL]

/-- The $`L^p` norm of the weak derivative of a field of $`W^{1,p}_{\sigma}(E)`, read in
$`W^{1,p}(E; E)`, is the norm of {name}`TauCeti.SolenoidalW1p.weakFDerivL`. -/
@[simp]
theorem norm_weakFDeriv_subtypeₗᵢ (u : SolenoidalW1p E p μ) :
    ‖WeakDerivStep.weakFDeriv _ (subtypeₗᵢ E p μ u)‖ = ‖weakFDerivL E p μ u‖ := by
  rw [weakFDerivL_apply, WeakDerivStep.norm_topWeakFDerivL]

/-- The field of an element of $`W^{1,p}_{\sigma}(E)` is divergence-free on the whole space. -/
theorem isSolenoidalOn [IsLocallyFiniteMeasure μ] (u : SolenoidalW1p E p μ) :
    IsSolenoidalOn μ ⊤ ⇑(WeakDerivStep.prev _ (subtypeₗᵢ E p μ u)) :=
  mem_solenoidalW1pSubmodule_iff_isSolenoidalOn.1 u.subtypeₗᵢ_mem

/-- A field of $`W^{1,p}_{\sigma}(E)` has the weak derivative
{name}`TauCeti.SolenoidalW1p.weakFDerivL` on the whole space. -/
theorem hasWeakFDerivOn [IsLocallyFiniteMeasure μ] (u : SolenoidalW1p E p μ) :
    HasWeakFDerivOn μ ⊤ (toLpL E p μ u : Lp E p μ) (weakFDerivL E p μ u) := by
  rw [coe_toLpL_apply, weakFDerivL_apply, WeakDerivStep.coeFn_topBaseL,
    WeakDerivStep.coeFn_topWeakFDerivL, ContinuousLinearMap.id_apply]
  exact WeakDerivStep.hasWeakFDerivOn_base_prev _ (subtypeₗᵢ E p μ u)

/-- *Elements of $`W^{1,p}_{\sigma}(E)` from solenoidal fields.* A solenoidal field $`g \in L^p`
with a weak derivative $`D \in L^p` on the whole space is the field of an element of
$`W^{1,p}_{\sigma}(E)` whose weak derivative is {lean}`D`. -/
theorem exists_toLpL_eq_and_weakFDerivL_eq {g : Lp E p μ}
    (hg : g ∈ solenoidalLp E p μ) {D : Lp (E →L[ℝ] E) p μ} (h : HasWeakFDerivOn μ ⊤ g D) :
    ∃ v : SolenoidalW1p E p μ, (toLpL E p μ v : Lp E p μ) = g ∧ weakFDerivL E p μ v = D := by
  -- Transport `g` and `D` from `μ` to `μ.restrict ⊤`, where the graph space lives.
  set c := castLpₗᵢ (𝕜 := ℝ) (E := E) (p := p) (Measure.restrict_coe_opens_top μ)
  set c' := castLpₗᵢ (𝕜 := ℝ) (E := E →L[ℝ] E) (p := p) (Measure.restrict_coe_opens_top μ)
  have hxD : HasWeakFDerivOn μ ⊤
      (ContinuousLinearMap.id ℝ (Lp E p (μ.restrict (⊤ : Opens E))) (c.symm g)) (c'.symm D) := by
    have hx : ⇑(c.symm g) = ⇑g := funext fun _ ↦ by simp only [c, castLpₗᵢ_symm, coeFn_castLpₗᵢ]
    have hD : ⇑(c'.symm D) = ⇑D := funext fun _ ↦ by simp only [c', castLpₗᵢ_symm, coeFn_castLpₗᵢ]
    rw [ContinuousLinearMap.id_apply, hx, hD]
    exact h
  have hw : WeakDerivStep.topBaseL _
      (WeakDerivStep.mk (ContinuousLinearMap.id ℝ _) (c.symm g) (c'.symm D) hxD) = g := by
    rw [WeakDerivStep.topBaseL_apply, WeakDerivStep.prev_mk, ContinuousLinearMap.id_apply,
      LinearIsometryEquiv.apply_symm_apply]
  refine ⟨mk (WeakDerivStep.mk _ (c.symm g) (c'.symm D) hxD)
    (mem_solenoidalW1pSubmodule_iff.2 (by rw [hw]; exact hg)), ?_, ?_⟩
  · rw [coe_toLpL_apply, subtypeₗᵢ_mk, hw]
  · rw [weakFDerivL_apply, subtypeₗᵢ_mk, WeakDerivStep.topWeakFDerivL_apply,
      WeakDerivStep.weakFDeriv_mk, LinearIsometryEquiv.apply_symm_apply]

/-- The squared norm of $`W^{1,p}_{\sigma}(E)` is the sum of the squared $`L^p` norms of the field
and of its weak derivative, the latter with pointwise operator norms. -/
theorem norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq (u : SolenoidalW1p E p μ) :
    ‖u‖ ^ 2 = ‖toLpL E p μ u‖ ^ 2 + ‖weakFDerivL E p μ u‖ ^ 2 := by
  rw [← (subtypeₗᵢ E p μ).norm_map u,
    WeakDerivStep.norm_sq_eq_norm_prev_sq_add_norm_weakFDeriv_sq, norm_prev_subtypeₗᵢ,
    norm_weakFDeriv_subtypeₗᵢ]

/-- The norm of $`W^{1,p}_{\sigma}(E)` is at most the sum of the $`L^p` norms of the field and of
its weak derivative. -/
theorem norm_le_norm_toLpL_add_norm_weakFDerivL (u : SolenoidalW1p E p μ) :
    ‖u‖ ≤ ‖toLpL E p μ u‖ + ‖weakFDerivL E p μ u‖ := by
  rw [← norm_prev_subtypeₗᵢ, ← norm_weakFDeriv_subtypeₗᵢ, ← (subtypeₗᵢ E p μ).norm_map u]
  exact WeakDerivStep.norm_le_norm_prev_add_norm_weakFDeriv _ _

/-- The weak derivative of a field of $`W^{1,p}_{\sigma}(E)` has $`L^p` norm at most the norm of the
field. -/
theorem norm_weakFDerivL_apply_le (u : SolenoidalW1p E p μ) : ‖weakFDerivL E p μ u‖ ≤ ‖u‖ := by
  rw [weakFDerivL_apply, WeakDerivStep.norm_topWeakFDerivL, ← (subtypeₗᵢ E p μ).norm_map u]
  exact WeakDerivStep.norm_weakFDeriv_le _ _

/-- In the Gelfand triple
$`H^1_{\sigma}(E) \hookrightarrow L^2_{\sigma}(E) \hookrightarrow (H^1_{\sigma}(E))^*`, a field
$`u \in L^2_{\sigma}(E)` acts on $`v \in H^1_{\sigma}(E)` by $`\int \langle u, v \rangle`. -/
theorem gelfandDual_toLpL_apply
    (u : (solenoidalLp E 2 μ).toSubmodule) (v : SolenoidalW1p E 2 μ) :
    (toLpL E 2 μ).gelfandDual u v =
      ∫ x, ⟪(u : Lp E 2 μ) x, WeakDerivStep.prev _ (subtypeₗᵢ E 2 μ v) x⟫_ℝ ∂μ := by
  rw [gelfandDual_apply, Submodule.coe_inner, coe_toLpL_apply, L2.inner_def,
    WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply]

/-! ### Families in $`W^{1,p}_{\sigma}(E)` -/

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {q : ℝ≥0∞}
  {w : α → SolenoidalW1p E p μ}

/-- If the fields of a family $`w(t)` in $`W^{1,p}_{\sigma}(E)` lie in $`L^q(L^p)`, so do its fields
in $`W^{1,p}(E; E)`. -/
theorem memLp_prev_subtypeₗᵢ_comp (hw : AEStronglyMeasurable w ν)
    (hq : MemLp (fun t ↦ (toLpL E p μ (w t) : Lp E p μ)) q ν) :
    MemLp (fun t ↦ WeakDerivStep.prev _ (subtypeₗᵢ E p μ (w t))) q ν := by
  have hm := (WeakDerivStep.prevL _).continuous.comp_aestronglyMeasurable
    ((subtypeₗᵢ E p μ).continuous.comp_aestronglyMeasurable hw)
  simp only [WeakDerivStep.prevL_apply] at hm
  exact hq.of_le hm (.of_forall fun t ↦ by rw [Submodule.norm_coe, norm_prev_subtypeₗᵢ])

/-- If the weak derivatives of a family $`w(t)` in $`W^{1,p}_{\sigma}(E)` lie in $`L^q(L^p)`, so do
its weak derivatives in $`W^{1,p}(E; E)`. -/
theorem memLp_weakFDeriv_subtypeₗᵢ_comp (hw : AEStronglyMeasurable w ν)
    (hq : MemLp (fun t ↦ weakFDerivL E p μ (w t)) q ν) :
    MemLp (fun t ↦ WeakDerivStep.weakFDeriv _ (subtypeₗᵢ E p μ (w t))) q ν := by
  have hm := (WeakDerivStep.weakFDerivL _).continuous.comp_aestronglyMeasurable
    ((subtypeₗᵢ E p μ).continuous.comp_aestronglyMeasurable hw)
  simp only [WeakDerivStep.weakFDerivL_apply] at hm
  exact hq.of_le hm (.of_forall fun t ↦ by rw [norm_weakFDeriv_subtypeₗᵢ])

end SolenoidalW1p

end Definition

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure E}

/-- A field in $`W^{1,p}(E; E)` belongs to the solenoidal subspace exactly when the trace of its
weak derivative vanishes almost everywhere. -/
theorem mem_solenoidalW1pSubmodule_iff_trace_ae_eq_zero [IsFiniteMeasureOnCompacts μ]
    {u : WeakDerivStep μ ⊤ p (ContinuousLinearMap.id ℝ (Lp E p (μ.restrict (⊤ : Opens E))))} :
    u ∈ solenoidalW1pSubmodule E p μ ↔
      ∀ᵐ x ∂μ, LinearMap.trace ℝ E (WeakDerivStep.weakFDeriv _ u x) = 0 := by
  have hu := (WeakDerivStep.hasWeakFDerivOn_base_prev _ u).hasWeakDivergenceOn
  rw [mem_solenoidalW1pSubmodule_iff_isSolenoidalOn, isSolenoidalOn_iff_hasWeakDivergenceOn,
    ← Measure.ae_restrict_coe_opens_top μ]
  exact ⟨fun h ↦ hu.ae_eq h, fun h ↦ hu.congr_ae .rfl h⟩

namespace SolenoidalW1p

/-- The embedding of $`W^{1,p}_{\sigma}(E)` into $`L^p_{\sigma}(E)` is injective: the field
determines its weak derivative. -/
theorem toLpL_injective [IsFiniteMeasureOnCompacts μ] :
    Function.Injective (toLpL E p μ) := fun u v h ↦
  ext <| WeakDerivStep.topBaseL_injective Function.injective_id <| by
    simpa only [coe_toLpL_apply] using congrArg Subtype.val h

section MapL

variable [IsFiniteMeasureOnCompacts μ] {T : Lp E p μ →L[ℝ] Lp E p μ}
  {D : Lp (E →L[ℝ] E) p μ →L[ℝ] Lp (E →L[ℝ] E) p μ}

/-- An operator {lean}`T` on $`L^p` that preserves $`L^p_{\sigma}(E)` and carries weak derivatives
along through {lean}`D` maps each field of $`W^{1,p}_{\sigma}(E)` to a field of
$`W^{1,p}_{\sigma}(E)`. -/
private theorem exists_mapL (hT : ∀ g ∈ solenoidalLp E p μ, T g ∈ solenoidalLp E p μ)
    (hD : ∀ (g : Lp E p μ) (G : Lp (E →L[ℝ] E) p μ),
      HasWeakFDerivOn μ ⊤ g G → HasWeakFDerivOn μ ⊤ (T g) (D G))
    (u : SolenoidalW1p E p μ) :
    ∃ v : SolenoidalW1p E p μ, (toLpL E p μ v : Lp E p μ) = T (toLpL E p μ u) ∧
      weakFDerivL E p μ v = D (weakFDerivL E p μ u) :=
  exists_toLpL_eq_and_weakFDerivL_eq (hT _ (toLpL E p μ u).property) (hD _ _ (hasWeakFDerivOn u))

/-- The field of $`W^{1,p}_{\sigma}(E)` chosen by {name}`TauCeti.SolenoidalW1p.exists_mapL`. -/
private def mapAux (hT : ∀ g ∈ solenoidalLp E p μ, T g ∈ solenoidalLp E p μ)
    (hD : ∀ (g : Lp E p μ) (G : Lp (E →L[ℝ] E) p μ),
      HasWeakFDerivOn μ ⊤ g G → HasWeakFDerivOn μ ⊤ (T g) (D G))
    (u : SolenoidalW1p E p μ) : SolenoidalW1p E p μ :=
  (exists_mapL hT hD u).choose

private theorem coe_toLpL_mapAux (hT : ∀ g ∈ solenoidalLp E p μ, T g ∈ solenoidalLp E p μ)
    (hD : ∀ (g : Lp E p μ) (G : Lp (E →L[ℝ] E) p μ),
      HasWeakFDerivOn μ ⊤ g G → HasWeakFDerivOn μ ⊤ (T g) (D G))
    (u : SolenoidalW1p E p μ) :
    (toLpL E p μ (mapAux hT hD u) : Lp E p μ) = T (toLpL E p μ u) :=
  (exists_mapL hT hD u).choose_spec.1

private theorem weakFDerivL_mapAux (hT : ∀ g ∈ solenoidalLp E p μ, T g ∈ solenoidalLp E p μ)
    (hD : ∀ (g : Lp E p μ) (G : Lp (E →L[ℝ] E) p μ),
      HasWeakFDerivOn μ ⊤ g G → HasWeakFDerivOn μ ⊤ (T g) (D G))
    (u : SolenoidalW1p E p μ) :
    weakFDerivL E p μ (mapAux hT hD u) = D (weakFDerivL E p μ u) :=
  (exists_mapL hT hD u).choose_spec.2

/-- The norm of {name}`TauCeti.SolenoidalW1p.mapAux` is at most $`\max \|T\| \|D\|` times the norm
of the field. -/
private theorem norm_mapAux_le (hT : ∀ g ∈ solenoidalLp E p μ, T g ∈ solenoidalLp E p μ)
    (hD : ∀ (g : Lp E p μ) (G : Lp (E →L[ℝ] E) p μ),
      HasWeakFDerivOn μ ⊤ g G → HasWeakFDerivOn μ ⊤ (T g) (D G))
    (u : SolenoidalW1p E p μ) :
    ‖mapAux hT hD u‖ ≤ max ‖T‖ ‖D‖ * ‖u‖ := by
  have h₁ : ‖(toLpL E p μ (mapAux hT hD u) : Lp E p μ)‖ ≤
      max ‖T‖ ‖D‖ * ‖(toLpL E p μ u : Lp E p μ)‖ := by
    rw [coe_toLpL_mapAux]
    exact (T.le_opNorm _).trans (by gcongr; exact le_max_left _ _)
  have h₂ : ‖weakFDerivL E p μ (mapAux hT hD u)‖ ≤ max ‖T‖ ‖D‖ * ‖weakFDerivL E p μ u‖ := by
    rw [weakFDerivL_mapAux]
    exact (D.le_opNorm _).trans (by gcongr; exact le_max_right _ _)
  have e₁ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have e₂ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  rw [mul_pow, Submodule.norm_coe, Submodule.norm_coe] at e₁
  rw [mul_pow] at e₂
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq, mul_pow,
    norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq u, mul_add]
  exact add_le_add e₁ e₂

variable (T D) in
/-- *The operator on $`W^{1,p}_{\sigma}(E)` induced by operators on $`L^p`.* If {lean}`T` maps
$`L^p_{\sigma}(E)` into itself and carries weak derivatives along through {lean}`D` (whenever $`G`
is the weak derivative of $`g`, $`D(G)` is that of $`T(g)`), then {lean}`T` restricts to a bounded
operator on $`W^{1,p}_{\sigma}(E)`. Its class in $`L^p` is {lean}`T` of the class
({forward}`TauCeti.SolenoidalW1p.coe_toLpL_mapL`) and its weak derivative is {lean}`D` of the weak
derivative ({forward}`TauCeti.SolenoidalW1p.weakFDerivL_mapL`). -/
def mapL (hT : ∀ g ∈ solenoidalLp E p μ, T g ∈ solenoidalLp E p μ)
    (hD : ∀ (g : Lp E p μ) (G : Lp (E →L[ℝ] E) p μ),
      HasWeakFDerivOn μ ⊤ g G → HasWeakFDerivOn μ ⊤ (T g) (D G)) :
    SolenoidalW1p E p μ →L[ℝ] SolenoidalW1p E p μ :=
  LinearMap.mkContinuous
    { toFun := mapAux hT hD
      map_add' u v := toLpL_injective (Subtype.ext (by
        simp only [map_add, Submodule.coe_add, coe_toLpL_mapAux]))
      map_smul' c u := toLpL_injective (Subtype.ext (by
        simp only [map_smul, Submodule.coe_smul, coe_toLpL_mapAux, RingHom.id_apply])) }
    (max ‖T‖ ‖D‖) fun u ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk] using norm_mapAux_le hT hD u

/-- The class in $`L^p` of {lean}`TauCeti.SolenoidalW1p.mapL T D hT hD u` is {lean}`T` of the class
of {lean}`u`. -/
theorem coe_toLpL_mapL (hT : ∀ g ∈ solenoidalLp E p μ, T g ∈ solenoidalLp E p μ)
    (hD : ∀ (g : Lp E p μ) (G : Lp (E →L[ℝ] E) p μ),
      HasWeakFDerivOn μ ⊤ g G → HasWeakFDerivOn μ ⊤ (T g) (D G))
    (u : SolenoidalW1p E p μ) :
    (toLpL E p μ (mapL T D hT hD u) : Lp E p μ) = T (toLpL E p μ u) :=
  coe_toLpL_mapAux hT hD u

/-- The weak derivative of {lean}`TauCeti.SolenoidalW1p.mapL T D hT hD u` is {lean}`D` of the weak
derivative of {lean}`u`. -/
theorem weakFDerivL_mapL (hT : ∀ g ∈ solenoidalLp E p μ, T g ∈ solenoidalLp E p μ)
    (hD : ∀ (g : Lp E p μ) (G : Lp (E →L[ℝ] E) p μ),
      HasWeakFDerivOn μ ⊤ g G → HasWeakFDerivOn μ ⊤ (T g) (D G))
    (u : SolenoidalW1p E p μ) :
    weakFDerivL E p μ (mapL T D hT hD u) = D (weakFDerivL E p μ u) :=
  weakFDerivL_mapAux hT hD u

end MapL

/-- $`W^{1,p}_{\sigma}(E)` is separable for $`p < \infty`: the field and its weak derivative embed
it into a product of two separable $`L^p` spaces. -/
theorem separableSpace [IsFiniteMeasureOnCompacts μ] (hp : p ≠ ∞) :
    SeparableSpace (SolenoidalW1p E p μ) := by
  have : Fact (p ≠ ∞) := ⟨hp⟩
  let L := (toLpL E p μ).prod (weakFDerivL E p μ)
  have hL : AntilipschitzWith 2 L := AddMonoidHomClass.antilipschitz_of_bound L fun u ↦ by
    have h₁ : ‖toLpL E p μ u‖ ≤ ‖L u‖ := norm_fst_le (L u)
    have h₂ : ‖weakFDerivL E p μ u‖ ≤ ‖L u‖ := norm_snd_le (L u)
    rw [NNReal.coe_ofNat]
    linarith [norm_le_norm_toLpL_add_norm_weakFDerivL u]
  have : SecondCountableTopology (SolenoidalW1p E p μ) :=
    (hL.isUniformInducing L.uniformContinuous).isInducing.secondCountableTopology
  infer_instance

/-- $`H^1_{\sigma}(E)` is separable. -/
instance [IsFiniteMeasureOnCompacts μ] : SeparableSpace (SolenoidalW1p E 2 μ) :=
  separableSpace ENNReal.ofNat_ne_top

/-- *$`W^{1,p}_{\sigma}(E)` is dense in $`L^p_{\sigma}(E)`.* For $`1 \le p < \infty`, every
solenoidal field in $`L^p` is an $`L^p` limit of solenoidal fields with a weak derivative in $`L^p`.
-/
theorem denseRange_toLpL [μ.IsAddHaarMeasure] (hp : p ≠ ∞) : DenseRange (toLpL E p μ) := by
  intro u
  -- The mollifications of `u` are solenoidal, converge to `u`, and lie in `W^{1,p}`.
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  have hmem (n : ℕ) : normedBumpLp hp (φ n) μ u.val ∈ solenoidalLp E p μ := by
    rw [normedBumpLp_eq_convolutionLp]
    exact convolutionLp_mem_solenoidalLp hp _ u.property
  have hlim : Tendsto (fun n ↦ normedBumpLp hp (φ n) μ u.val) atTop (nhds u.val) :=
    tendsto_normedBumpLp hp (ContDiffBump.tendsto_rOut_shrinking one_pos) u.val
  refine mem_closure_of_tendsto
    (f := fun n ↦ (⟨_, hmem n⟩ : (solenoidalLp E p μ).toSubmodule))
    (tendsto_subtype_rng.2 hlim) (.of_forall fun n ↦ ?_)
  obtain ⟨w, hw, -⟩ := WeakDerivStep.exists_topBaseL_eq_convolutionLp hp (ρ := (φ n).normed μ)
    (φ n).hasCompactSupport_normed (φ n).contDiff_normed u.val
  rw [← normedBumpLp_eq_convolutionLp] at hw
  refine ⟨mk w (mem_solenoidalW1pSubmodule_iff.2 (hw ▸ hmem n)), Subtype.ext ?_⟩
  rw [coe_toLpL_apply, subtypeₗᵢ_mk, hw]

/-- *The weak derivative of a classical field.* If a field of $`W^{1,p}_{\sigma}(E)` is represented
by a $`C^1` field {lean}`W`, then its weak derivative is $`\nabla W`. -/
theorem weakFDerivL_ae_eq_fderiv [μ.IsAddHaarMeasure] {u : SolenoidalW1p E p μ} {W : E → E}
    (hW : ContDiff ℝ 1 W) (hu : (toLpL E p μ u : E → E) =ᵐ[μ] W) :
    (weakFDerivL E p μ u : E → E →L[ℝ] E) =ᵐ[μ] fderiv ℝ W := by
  have h := ((hasWeakFDerivOn u).congr_ae (ae_restrict_of_ae hu)).ae_eq_fderiv
    ((hW.continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
    fun x _ ↦ hW.differentiable one_ne_zero x
  rwa [Opens.coe_top, Measure.restrict_univ] at h

/-! ### The Gelfand triple -/

/-- *The Gelfand triple
$`H^1_{\sigma}(E) \hookrightarrow L^2_{\sigma}(E) \hookrightarrow (H^1_{\sigma}(E))^*`.* The
embedding {name}`TauCeti.SolenoidalW1p.toLpL` of $`H^1_{\sigma}(E)` into $`L^2_{\sigma}(E)` is
injective ({name}`TauCeti.SolenoidalW1p.toLpL_injective`) with dense range
({name}`TauCeti.SolenoidalW1p.denseRange_toLpL`). Hence the $`L^2` pairing embeds $`L^2_{\sigma}(E)`
into the dual of $`H^1_{\sigma}(E)`. -/
theorem gelfandDual_toLpL_injective [μ.IsAddHaarMeasure] :
    Function.Injective (toLpL E 2 μ).gelfandDual :=
  gelfandDual_injective _ (denseRange_toLpL ENNReal.ofNat_ne_top)

/-! ### The gradient energy -/

/-- *The gradient energy on $`H^1_{\sigma}(E)`.* For $`u \in H^1_{\sigma}(E)`,
$`\|\nabla u\|_{L^2}^2 = \frac{1}{2} \|\nabla u - (\nabla u)^{\dagger}\|_{L^2}^2`, with pointwise
Hilbert–Schmidt norms. -/
theorem integral_sq_hilbertSchmidtNorm_weakFDeriv_eq_sub_adjoint_div_two [μ.IsAddHaarMeasure]
    (u : SolenoidalW1p E 2 μ) :
    ∫ x, (WeakDerivStep.weakFDeriv _ (subtypeₗᵢ E 2 μ u) x).hilbertSchmidtNorm ^ 2 ∂μ =
      (∫ x, (WeakDerivStep.weakFDeriv _ (subtypeₗᵢ E 2 μ u) x -
        adjoint (WeakDerivStep.weakFDeriv _ (subtypeₗᵢ E 2 μ u) x)).hilbertSchmidtNorm ^ 2 ∂μ) /
          2 :=
  u.isSolenoidalOn.integral_sq_hilbertSchmidtNorm_eq_sub_adjoint_div_two
    (WeakDerivStep.hasWeakFDerivOn_base_prev _ (subtypeₗᵢ E 2 μ u))
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _)

/-- *$`H^1_{\sigma}(E)` embeds into $`L^4`* in dimension $`d \in \{2, 3, 4\}`: a field of
$`H^1_{\sigma}(E)` is represented almost everywhere by its image under the Ladyzhenskaya embedding
{name}`TauCeti.WeakDerivStep.toLpFourL`. -/
theorem coeFn_toLpL_ae_eq_toLpFourL (hd : Module.finrank ℝ E ∈ Set.Icc 2 4)
    (v : SolenoidalW1p E 2 (volume : Measure E)) :
    ⇑(toLpL E 2 volume v : Lp E 2 volume) =ᵐ[volume]
      ⇑(WeakDerivStep.toLpFourL hd (subtypeₗᵢ E 2 volume v)) := by
  rw [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply]
  exact (WeakDerivStep.coeFn_toLpFourL hd _).symm

end SolenoidalW1p

open SolenoidalW1p in
/-- *Sobolev's inequality along a time-dependent field.* In dimension three, a time-dependent field
{lean}`u` of $`H^1_{\sigma}` whose gradient lies in $`L^{\infty}(L^2)` agrees at every time with a
function in $`L^{\infty}(L^6)`, by Sobolev's inequality $`\|u\|_6 \le C \|\nabla u\|_2`
({name}`TauCeti.WeakDerivStep.norm_sobolevEmbeddingTopL_apply_le`). -/
theorem exists_memLp_top_six_of_memLp_weakFDerivL (hd : Module.finrank ℝ E = 3) {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {u : α → SolenoidalW1p E 2 (volume : Measure E)}
    (hu : AEStronglyMeasurable u μ) (hDu : MemLp (fun t ↦ weakFDerivL E 2 volume (u t)) ∞ μ) :
    ∃ w : α → Lp E 6 (volume : Measure E), MemLp w ∞ μ ∧
      ∀ t, ⇑(toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) =ᵐ[volume] w t := by
  have hexp : (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹ := by
    rw [hd, ← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  set S := WeakDerivStep.sobolevEmbeddingTopL (F := E) ENNReal.ofNat_ne_top hexp
  refine ⟨fun t ↦ S (subtypeₗᵢ E 2 volume (u t)),
    hDu.of_le_mul (c := sobolevConst (Module.finrank ℝ E) (2 : ℝ≥0∞).toReal)
      ((S.continuous.comp (subtypeₗᵢ E 2 volume).continuous).comp_aestronglyMeasurable hu)
      (.of_forall fun t ↦ ?_), fun t ↦ ?_⟩
  · have h := WeakDerivStep.norm_sobolevEmbeddingTopL_apply_le ENNReal.ofNat_ne_top hexp
      (subtypeₗᵢ E 2 volume (u t))
    rwa [norm_weakFDeriv_subtypeₗᵢ] at h
  · rw [← coeFn_prev_subtypeₗᵢ]
    exact (WeakDerivStep.coeFn_sobolevEmbeddingTopL _ _ _).symm

end FiniteDimensional

end TauCeti
