/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RingOpNorm
import Mathlib.Topology.Baire.CompleteMetrizable
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform boundedness over Tate rings

Mathlib proves the Banach–Steinhaus theorem
({forward (full := TauCeti.NormedRing.IsTate.banach_steinhaus)}`banach_steinhaus`) for continuous
semilinear maps over a nontrivially normed field via barrelled locally convex spaces. For modules
over a general Tate normed ring ({name}`TauCeti.NormedRing.IsTate`), the locally convex machinery
does not apply, because the scalar ring need not be a field. Instead, the Baire category theorem on
the complete pseudometrizable domain produces an open ball on which the family is uniformly bounded
by an integer constant, and rescaling into that ball by powers of a multiplicative
pseudo-uniformiser converts that local constant bound into a global operator-norm bound.

This file establishes:
* the *Banach–Steinhaus theorem* ({forward}`TauCeti.NormedRing.IsTate.banach_steinhaus`) for
  pointwise bounded families of continuous linear maps from a complete seminormed module over a Tate
  ring;
* continuity and operator-norm bounds for pointwise limits of continuous linear maps along a
  filter ({forward}`LinearMap.continuous_of_tendsto_of_pointwise_bounded`,
  {forward}`LinearMap.continuous_of_tendsto_of_isCountablyGenerated`,
  {forward}`ContinuousLinearMap.ofTendstoOfPointwiseBounded`,
  {forward}`ContinuousLinearMap.ofTendstoOfIsCountablyGenerated`, and
  {forward}`ContinuousLinearMap.ringOpNorm_le_of_tendsto`).

No commutativity or ultrametric hypothesis on the Tate ring is required in this file.

## Main results

* {forward}`TauCeti.NormedRing.IsTate.banach_steinhaus`: a pointwise bounded family of continuous
  linear maps from a complete seminormed module over a Tate ring is uniformly bounded in operator
  norm.
* {forward}`ContinuousLinearMap.ofTendstoOfPointwiseBounded`,
  {forward}`ContinuousLinearMap.ofTendstoOfIsCountablyGenerated`:
  pointwise limits of continuous linear maps from a complete seminormed module over a Tate ring
  are continuous linear maps when the family is pointwise bounded or the filter is countably
  generated (in particular, for sequences).

The pointwise-limit constructors follow
{name (scope := "Mathlib.Analysis.LocallyConvex.Barrelled")}`continuousLinearMapOfTendsto` in
{module -checked}`Mathlib.Analysis.LocallyConvex.Barrelled` and
{name (scope := "Mathlib.Analysis.Normed.Operator.Completeness")}`ContinuousLinearMap.ofTendstoOfBoundedRange`
in {module -checked}`Mathlib.Analysis.Normed.Operator.Completeness`, using
{name}`linearMapOfTendsto` and a uniform-boundedness continuity proof.

## References

* K. Buzzard, _The Analytic Continuation of p-adic Modular Forms_ (eigenbook), §2.
* C. Johansson and J. Newton, _Extended eigenvarieties for overconvergent cohomology_,
  arXiv:1604.07739, §2.1.
* P. Schneider, _Nonarchimedean Functional Analysis_, Springer, 2002, Proposition 6.2.
-/

public section

open Filter Metric Set
open scoped Topology TauCeti.RingOpNorm

namespace TauCeti

namespace NormedRing.IsTate

variable {R E F : Type*} [SeminormedRing R] [IsTate R]
  [SeminormedAddCommGroup E] [Module R E] [IsBoundedSMul R E]
  [SeminormedAddCommGroup F] [Module R F] [IsBoundedSMul R F]

/-- *Banach–Steinhaus theorem (Uniform Boundedness Principle) over a Tate ring.* If a family
{lean}`g : ι → E →L[R] F` of continuous linear maps from a complete seminormed module {lean}`E` over
a Tate ring {lean}`R` is pointwise bounded, then the operator norms $`\|g i\|` are uniformly
bounded. -/
theorem banach_steinhaus [CompleteSpace E] {ι : Type*} (g : ι → E →L[R] F)
    (h : ∀ x : E, ∃ C : ℝ, ∀ i : ι, ‖g i x‖ ≤ C) :
    ∃ C : ℝ, ∀ i : ι, ‖g i‖ ≤ C := by
  obtain ⟨ϖ⟩ := nonempty_pseudoUniformizer (R := R)
  have hclosed : ∀ n : ℕ, IsClosed {x : E | ∀ i : ι, ‖g i x‖ ≤ n} := fun n ↦ by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le (g i).continuous.norm continuous_const
  have hcover : (⋃ n : ℕ, {x : E | ∀ i : ι, ‖g i x‖ ≤ n}) = univ := by
    refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr ?_
    obtain ⟨C, hC⟩ := h x
    obtain ⟨n, hn⟩ := exists_nat_ge C
    exact ⟨n, fun i ↦ (hC i).trans hn⟩
  obtain ⟨n, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖(ϖ.unit : R)‖ ^ k < ε :=
    exists_pow_lt_of_lt_one hε ϖ.norm_lt_one
  refine ⟨2 * n * (‖(ϖ.unit : R)‖ ^ ((k : ℤ) + 1))⁻¹, fun i ↦ ?_⟩
  refine ϖ.ringOpNorm_le_of_forall_norm_lt (g i) k (by simpa using hk)
    fun x hx ↦ ?_
  have hmem : x + x₀ ∈ ball x₀ ε := by simpa [mem_ball, dist_eq_norm] using hx
  have hx1 : ‖g i (x + x₀)‖ ≤ n := hball hmem i
  have hx0 : ‖g i x₀‖ ≤ n := hball (mem_ball_self hε) i
  calc ‖g i x‖ = ‖g i (x + x₀) - g i x₀‖ := by rw [map_add, add_sub_cancel_right]
    _ ≤ ‖g i (x + x₀)‖ + ‖g i x₀‖ := norm_sub_le _ _
    _ ≤ n + n := add_le_add hx1 hx0
    _ = 2 * n := by ring

/-- Pointwise form of {name}`TauCeti.NormedRing.IsTate.banach_steinhaus`: a pointwise bounded family
of continuous linear maps from a complete seminormed module over a Tate ring satisfies a uniform
linear bound $`\|g(i)(x)\| \le C \cdot \|x\|` with $`C > 0`. -/
theorem banach_steinhaus_bound [CompleteSpace E] {ι : Type*} (g : ι → E →L[R] F)
    (h : ∀ x : E, ∃ C : ℝ, ∀ i : ι, ‖g i x‖ ≤ C) :
    ∃ C > 0, ∀ (i : ι) (x : E), ‖g i x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC⟩ := banach_steinhaus g h
  refine ⟨max C 1, by positivity, fun i x ↦ ?_⟩
  exact (g i).le_of_ringOpNorm_le ((hC i).trans (le_max_left C 1)) x

end NormedRing.IsTate

end TauCeti

namespace LinearMap

variable {R E F : Type*} [SeminormedRing R] [TauCeti.NormedRing.IsTate R]
  [SeminormedAddCommGroup E] [Module R E] [IsBoundedSMul R E]
  [SeminormedAddCommGroup F] [Module R F] [IsBoundedSMul R F]

/-- If a family {lean}`g : α → E →L[R] F` of continuous linear maps on a complete seminormed module
over a Tate ring is pointwise bounded and converges pointwise along a nontrivial filter {lean}`l` to
a linear map {lean}`f`, then {lean}`f` is continuous. -/
theorem continuous_of_tendsto_of_pointwise_bounded [CompleteSpace E] {α : Type*} {l : Filter α}
    [l.NeBot] (f : E →ₗ[R] F) (g : α → E →L[R] F)
    (hf : ∀ x : E, Tendsto (fun a ↦ g a x) l (𝓝 (f x)))
    (hb : ∀ x : E, ∃ C : ℝ, ∀ a : α, ‖g a x‖ ≤ C) :
    Continuous f := by
  obtain ⟨C, -, hC⟩ := TauCeti.NormedRing.IsTate.banach_steinhaus_bound g hb
  refine AddMonoidHomClass.continuous_of_bound f C fun x ↦ ?_
  exact le_of_tendsto (hf x).norm (Eventually.of_forall fun a ↦ hC a x)

/-- If a family {lean}`g : α → E →L[R] F` of continuous linear maps on a complete seminormed module
over a Tate ring converges pointwise along a countably generated nontrivial filter {lean}`l` (for
instance, a sequence along {name}`atTop`) to a linear map {lean}`f`, then {lean}`f` is continuous.
-/
theorem continuous_of_tendsto_of_isCountablyGenerated [CompleteSpace E] {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] [l.NeBot] (f : E →ₗ[R] F) (g : α → E →L[R] F)
    (hf : ∀ x : E, Tendsto (fun a ↦ g a x) l (𝓝 (f x))) :
    Continuous f := by
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  refine f.continuous_of_tendsto_of_pointwise_bounded (g ∘ u) (fun x ↦ (hf x).comp hu) fun x ↦ ?_
  obtain ⟨C, hC⟩ := ((hf x).comp hu).norm.bddAbove_range
  exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩

end LinearMap

namespace ContinuousLinearMap

variable {R E F : Type*} [SeminormedRing R] [TauCeti.NormedRing.IsTate R]
  [SeminormedAddCommGroup E] [Module R E] [IsBoundedSMul R E]

section Seminormed

variable [SeminormedAddCommGroup F] [Module R F] [IsBoundedSMul R F]

/-- If a family {lean}`g : α → E →L[R] F` converges pointwise to {lean}`f : E →L[R] F` along a
nontrivial filter {lean}`l` and eventually satisfies $`\|g a\| \le C`, then $`\|f\| \le C`. -/
theorem ringOpNorm_le_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    (f : E →L[R] F) (g : α → E →L[R] F) {C : ℝ}
    (hf : ∀ x : E, Tendsto (fun a ↦ g a x) l (𝓝 (f x)))
    (hg : ∀ᶠ a in l, ‖g a‖ ≤ C) :
    ‖f‖ ≤ C := by
  obtain ⟨a, ha⟩ := hg.exists
  exact f.ringOpNorm_le_bound ((g a).ringOpNorm_nonneg.trans ha) fun x ↦
    le_of_tendsto (hf x).norm (hg.mono fun a ha ↦ (g a).le_of_ringOpNorm_le ha x)

end Seminormed

section Normed

variable [NormedAddCommGroup F] [Module R F] [IsBoundedSMul R F]

/-- Construct a bundled continuous linear map from the pointwise limit of a pointwise bounded
family of continuous linear maps on a complete seminormed module over a Tate ring. -/
def ofTendstoOfPointwiseBounded [CompleteSpace E] {α : Type*} {l : Filter α} [l.NeBot]
    (f : E → F) (g : α → E →L[R] F)
    (hf : Tendsto (fun a x ↦ g a x) l (𝓝 f))
    (hb : ∀ x : E, ∃ C : ℝ, ∀ a : α, ‖g a x‖ ≤ C) :
    E →L[R] F where
  toLinearMap := linearMapOfTendsto f (fun a ↦ (g a).toLinearMap) hf
  cont := LinearMap.continuous_of_tendsto_of_pointwise_bounded
    (linearMapOfTendsto f (fun a ↦ (g a).toLinearMap) hf) g (tendsto_pi_nhds.mp hf) hb

@[simp]
theorem coeFn_ofTendstoOfPointwiseBounded [CompleteSpace E] {α : Type*} {l : Filter α} [l.NeBot]
    (f : E → F) (g : α → E →L[R] F)
    (hf : Tendsto (fun a x ↦ g a x) l (𝓝 f))
    (hb : ∀ x : E, ∃ C : ℝ, ∀ a : α, ‖g a x‖ ≤ C) :
    ⇑(ofTendstoOfPointwiseBounded f g hf hb) = f :=
  (rfl)

@[simp]
theorem ofTendstoOfPointwiseBounded_apply [CompleteSpace E] {α : Type*} {l : Filter α} [l.NeBot]
    (f : E → F) (g : α → E →L[R] F)
    (hf : Tendsto (fun a x ↦ g a x) l (𝓝 f))
    (hb : ∀ x : E, ∃ C : ℝ, ∀ a : α, ‖g a x‖ ≤ C) (x : E) :
    ofTendstoOfPointwiseBounded f g hf hb x = f x :=
  (rfl)

@[simp]
theorem toLinearMap_ofTendstoOfPointwiseBounded [CompleteSpace E] {α : Type*} {l : Filter α}
    [l.NeBot] (f : E → F) (g : α → E →L[R] F)
    (hf : Tendsto (fun a x ↦ g a x) l (𝓝 f))
    (hb : ∀ x : E, ∃ C : ℝ, ∀ a : α, ‖g a x‖ ≤ C) :
    (ofTendstoOfPointwiseBounded f g hf hb).toLinearMap =
      linearMapOfTendsto f (fun a ↦ (g a).toLinearMap) hf :=
  (rfl)

/-- Construct a bundled continuous linear map from the pointwise limit along a countably generated
nontrivial filter (in particular, a pointwise convergent sequence) of continuous linear maps on a
complete seminormed module over a Tate ring. -/
def ofTendstoOfIsCountablyGenerated [CompleteSpace E] {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] [l.NeBot] (f : E → F) (g : α → E →L[R] F)
    (hf : Tendsto (fun a x ↦ g a x) l (𝓝 f)) :
    E →L[R] F where
  toLinearMap := linearMapOfTendsto f (fun a ↦ (g a).toLinearMap) hf
  cont := LinearMap.continuous_of_tendsto_of_isCountablyGenerated
    (linearMapOfTendsto f (fun a ↦ (g a).toLinearMap) hf) g (tendsto_pi_nhds.mp hf)

@[simp]
theorem coeFn_ofTendstoOfIsCountablyGenerated [CompleteSpace E] {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] [l.NeBot] (f : E → F) (g : α → E →L[R] F)
    (hf : Tendsto (fun a x ↦ g a x) l (𝓝 f)) :
    ⇑(ofTendstoOfIsCountablyGenerated f g hf) = f :=
  (rfl)

@[simp]
theorem ofTendstoOfIsCountablyGenerated_apply [CompleteSpace E] {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] [l.NeBot] (f : E → F) (g : α → E →L[R] F)
    (hf : Tendsto (fun a x ↦ g a x) l (𝓝 f)) (x : E) :
    ofTendstoOfIsCountablyGenerated f g hf x = f x :=
  (rfl)

@[simp]
theorem toLinearMap_ofTendstoOfIsCountablyGenerated [CompleteSpace E] {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] [l.NeBot] (f : E → F) (g : α → E →L[R] F)
    (hf : Tendsto (fun a x ↦ g a x) l (𝓝 f)) :
    (ofTendstoOfIsCountablyGenerated f g hf).toLinearMap =
      linearMapOfTendsto f (fun a ↦ (g a).toLinearMap) hf :=
  (rfl)

end Normed

end ContinuousLinearMap
