/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.L2Space
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential weights across the $`L^2` pairing

Let $`\varphi` be a real function on a measure space. The weights $`\exp(c \varphi)` and
$`\exp(-c \varphi)` are reciprocal, so either can be moved across the $`L^2` pairing:
$`|\langle e, f \rangle| \le \|\exp(-c \varphi) e\|_2 \, \|\exp(c \varphi) f\|_2`
({forward}`TauCeti.abs_inner_le_of_memLp_exp_mul_smul`). So if
$`\|u\|_2^2 \le |\langle e, A \rangle|`, where the weight $`\exp(-c \varphi)` costs at most
$`q \|u\|_2` on $`e` and the weight $`\exp(c \varphi)` at most $`a` on $`u`, then
$`\|\exp(c \varphi) u\|_2 \le a q \|\exp(c \varphi) A\|_2`
({forward}`TauCeti.eLpNorm_exp_mul_smul_le_of_sq_le_abs_inner`). More generally, if
$`\|u\|_2^2 \le \sum_i |\langle e_i, A_i \rangle|` with
$`\|\exp(-c \varphi) e_i\|_2 \le q_i \|u\|_2`, then
$`\|\exp(c \varphi) u\|_2 \le a \sum_i q_i \|\exp(c \varphi) A_i\|_2`
({forward}`TauCeti.eLpNorm_exp_mul_smul_le_of_sq_le_sum_abs_inner`).

Typically $`u` lies in a space of decaying functions on which every weight costs a bounded factor,
and the pairing inequality comes from an orthogonality relation. The basic instance is the
orthogonal projection $`\Pi` onto a subspace $`V` of $`L^2`: if $`\varphi \ge 0` and the weight
$`\exp(|c| \varphi)` costs at most $`K` on every element of $`V`, then $`p = \Pi f` satisfies
$`\|p\|_2^2 = \langle p, f \rangle`, and of the weights $`\exp(\pm c \varphi)` on $`p` one is at
most one while the other costs at most $`K`. Hence projection onto $`V` and onto its orthogonal
complement preserve decay at the rate $`c`:
$`\|\exp(c \varphi) \Pi f\|_2 \le K \|\exp(c \varphi) f\|_2`
({forward}`Submodule.eLpNorm_exp_mul_smul_starProjection_le`) and
$`\|\exp(c \varphi) (f - \Pi f)\|_2 \le (1 + K) \|\exp(c \varphi) f\|_2`
({forward}`Submodule.eLpNorm_exp_mul_smul_sub_starProjection_le`). Elliptic operators on noncompact
spaces whose essential spectrum avoids zero, such as gauge-fixed vortex operators, have
finite-dimensional kernels of exponentially decaying functions, and these estimates carry the decay
of the kernel to the projections that split off the kernel; the weight $`\varphi` may be the
distance to a finite set, centred where the kernel functions concentrate.

The radial weights $`\exp(c \sqrt{b + \|z\|^2})` are the case $`\varphi(z) = \sqrt{b + \|z\|^2}`,
studied in {module -checked}`TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Exp`.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace TauCeti

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → ℝ}

/-- *Moving an exponential weight across the $`L^2` pairing.* Let {lean}`φ` be a real function and
let {lean}`e`, {lean}`f` be $`L^2` functions such that $`\exp(-c \varphi) e` and
$`\exp(c \varphi) f` are square integrable. Then the $`L^2` pairing satisfies
$`|\langle e, f \rangle| \le \|\exp(-c \varphi) e\|_2 \, \|\exp(c \varphi) f\|_2`. -/
theorem abs_inner_le_of_memLp_exp_mul_smul {c : ℝ} {e f : Lp F 2 μ}
    (he : MemLp (fun z ↦ Real.exp (-c * φ z) • e z) 2 μ)
    (hf : MemLp (fun z ↦ Real.exp (c * φ z) • f z) 2 μ) :
    |⟪e, f⟫| ≤ (eLpNorm (fun z ↦ Real.exp (-c * φ z) • e z) 2 μ).toReal *
      (eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ).toReal := by
  -- Moving the weight across the pairing: `⟪e, f⟫ = ⟪exp(-c φ) e, exp(c φ) f⟫` in `L²`.
  have hinner : ⟪e, f⟫ = ⟪he.toLp _, hf.toLp _⟫ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [he.coeFn_toLp, hf.coeFn_toLp] with z hez hfz
    simp only [hez, hfz, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← Real.exp_add,
      ← add_mul, add_neg_cancel, zero_mul, Real.exp_zero, one_mul]
  rw [hinner, ← Lp.norm_toLp _ he, ← Lp.norm_toLp _ hf]
  exact abs_real_inner_le_norm _ _

/-- *Moving an exponential weight across the $`L^2` pairing, in $`\mathbb{R}\ge0\infty`.* Let
{lean}`φ` be a real function. For $`L^2` functions {lean}`e` and {lean}`f`,
$`|\langle e, f \rangle| \le \|\exp(-c \varphi) e\|_2 \, \|\exp(c \varphi) f\|_2`, where the right
side may be infinite. -/
theorem ofReal_abs_inner_le_eLpNorm_exp_mul_smul_mul (c : ℝ) (e f : Lp F 2 μ) :
    ENNReal.ofReal |⟪e, f⟫| ≤ eLpNorm (fun z ↦ Real.exp (-c * φ z) • e z) 2 μ *
      eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ := by
  set Ne := eLpNorm (fun z ↦ Real.exp (-c * φ z) • e z) 2 μ
  set Nf := eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ
  -- A weighted norm vanishes only for the zero function, since the weight is positive.
  have hzero : ∀ (c' : ℝ) (g : Lp F 2 μ),
      eLpNorm (fun z ↦ Real.exp (c' * φ z) • g z) 2 μ = 0 → g = 0 := fun c' g hg ↦
    Lp.eq_zero_iff_ae_eq_zero.2 (((eLpNorm_eq_zero_iff two_ne_zero).1 hg).mono
      fun z hz ↦ (smul_eq_zero.1 hz).resolve_left (Real.exp_pos _).ne')
  rcases eq_or_ne Ne 0 with he | he
  · rw [hzero _ e he, inner_zero_left, abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  rcases eq_or_ne Nf 0 with hf | hf
  · rw [hzero _ f hf, inner_zero_right, abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  rcases eq_or_ne Ne ⊤ with he' | he'
  · rw [he', ENNReal.top_mul hf]
    exact le_top
  rcases eq_or_ne Nf ⊤ with hf' | hf'
  · rw [hf', ENNReal.mul_top he]
    exact le_top
  calc ENNReal.ofReal |⟪e, f⟫| ≤ ENNReal.ofReal (Ne.toReal * Nf.toReal) :=
        ENNReal.ofReal_le_ofReal (abs_inner_le_of_memLp_exp_mul_smul
          ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 he'.lt_top)
          ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hf'.lt_top))
    _ = Ne * Nf := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal he',
        ENNReal.ofReal_toReal hf']

/-- *A weighted bound from several pairing inequalities.* Let {lean}`φ` be a real function and let
{lean}`u`, $`e(i)`, $`A(i)` be $`L^2` functions with
$`\|u\|_2^2 \le \sum_{i \in s} |\langle e(i), A(i) \rangle|`. Suppose that the weight
$`\exp(c \varphi)` costs at most {lean}`a` on {lean}`u` and that
$`\|\exp(-c \varphi) e(i)\|_2 \le q(i) \|u\|_2` for every $`i \in s`. Then
$`\|\exp(c \varphi) u\|_2 \le a \sum_{i \in s} q(i) \|\exp(c \varphi) A(i)\|_2`, where either side
may be infinite. -/
theorem eLpNorm_exp_mul_smul_le_of_sq_le_sum_abs_inner {ι : Type*} {s : Finset ι} {c : ℝ}
    {u : Lp F 2 μ} {e A : ι → Lp F 2 μ} {a : ℝ≥0} {q : ι → ℝ≥0}
    (hu : eLpNorm (fun z ↦ Real.exp (c * φ z) • u z) 2 μ ≤ a * eLpNorm u 2 μ)
    (hqe : ∀ i ∈ s, eLpNorm (fun z ↦ Real.exp (-c * φ z) • e i z) 2 μ ≤ q i * eLpNorm u 2 μ)
    (hinner : ‖u‖ ^ 2 ≤ ∑ i ∈ s, |⟪e i, A i⟫|) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • u z) 2 μ ≤
      a * ∑ i ∈ s, q i * eLpNorm (fun z ↦ Real.exp (c * φ z) • A i z) 2 μ := by
  set S := ∑ i ∈ s, (q i : ℝ≥0∞) * eLpNorm (fun z ↦ Real.exp (c * φ z) • A i z) 2 μ
  set U := eLpNorm u 2 μ
  have hU : U = ENNReal.ofReal ‖u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]
  -- From `‖u‖₂² ≤ ∑ ‖exp(-c φ) e i‖₂ ‖exp(c φ) A i‖₂ ≤ ‖u‖₂ S`, `‖u‖₂ ≤ S`.
  have h₁ : U * U ≤ U * S := by
    calc U * U = ENNReal.ofReal (‖u‖ ^ 2) := by
          rw [hU, sq, ENNReal.ofReal_mul (norm_nonneg u)]
      _ ≤ ENNReal.ofReal (∑ i ∈ s, |⟪e i, A i⟫|) := ENNReal.ofReal_le_ofReal hinner
      _ = ∑ i ∈ s, ENNReal.ofReal |⟪e i, A i⟫| :=
          ENNReal.ofReal_sum_of_nonneg (f := fun i ↦ |⟪e i, A i⟫|) fun i _ ↦ abs_nonneg _
      _ ≤ ∑ i ∈ s, q i * U * eLpNorm (fun z ↦ Real.exp (c * φ z) • A i z) 2 μ :=
          Finset.sum_le_sum fun i hi ↦
            (ofReal_abs_inner_le_eLpNorm_exp_mul_smul_mul (φ := φ) c (e i) (A i)).trans
              (by gcongr; exact hqe i hi)
      _ = U * S := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h₂ : U ≤ S := by
    rcases eq_or_ne U 0 with h | h
    · rw [h]
      exact zero_le
    · exact (ENNReal.mul_le_mul_iff_right h (Lp.eLpNorm_ne_top u)).1 h₁
  exact hu.trans (by gcongr)

/-- *A weighted bound from a pairing inequality.* Let {lean}`φ` be a real function and let
{lean}`u`, {lean}`e`, {lean}`A` be $`L^2` functions with $`\|u\|_2^2 \le |\langle e, A \rangle|`.
Suppose that the weight $`\exp(c \varphi)` costs at most {lean}`a` on {lean}`u` and that
$`\|\exp(-c \varphi) e\|_2 \le q \|u\|_2`. Then
$`\|\exp(c \varphi) u\|_2 \le a q \|\exp(c \varphi) A\|_2`, where either side may be infinite.

Typically {lean}`u` lies in a finite-dimensional space of decaying functions, on which every weight
costs a bounded factor, and the pairing inequality comes from an orthogonality relation. -/
theorem eLpNorm_exp_mul_smul_le_of_sq_le_abs_inner {c : ℝ} {u e A : Lp F 2 μ} {a q : ℝ≥0}
    (hu : eLpNorm (fun z ↦ Real.exp (c * φ z) • u z) 2 μ ≤ a * eLpNorm u 2 μ)
    (hqe : eLpNorm (fun z ↦ Real.exp (-c * φ z) • e z) 2 μ ≤ q * eLpNorm u 2 μ)
    (hinner : ‖u‖ ^ 2 ≤ |⟪e, A⟫|) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • u z) 2 μ ≤
      (a * q : ℝ≥0) * eLpNorm (fun z ↦ Real.exp (c * φ z) • A z) 2 μ := by
  simpa [mul_assoc] using eLpNorm_exp_mul_smul_le_of_sq_le_sum_abs_inner (s := Finset.univ)
    (e := fun _ : Unit ↦ e) (A := fun _ ↦ A) (q := fun _ ↦ q) hu (fun _ _ ↦ hqe)
    (by simpa using hinner)

/-- For a nonnegative weight {lean}`φ`, the weighted norm $`\|\exp(c \varphi) g\|_2` is
nondecreasing in the rate {lean}`c`. -/
theorem eLpNorm_exp_mul_smul_mono (hφ : AEStronglyMeasurable φ μ) (hφ₀ : 0 ≤ᵐ[μ] φ)
    {c c' : ℝ} (hc : c ≤ c') (g : Lp F 2 μ) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • g z) 2 μ ≤
      eLpNorm (fun z ↦ Real.exp (c' * φ z) • g z) 2 μ := by
  refine eLpNorm_mono_ae ((Real.continuous_exp.comp_aestronglyMeasurable
    (hφ.const_mul c)).smul (Lp.aestronglyMeasurable g)) (hφ₀.mono fun z hz ↦ ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  gcongr

end TauCeti

namespace Submodule

open TauCeti

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {φ : X → ℝ}

/-- *Projection onto a subspace of decaying functions preserves decay.* Let $`\varphi \ge 0` be a
weight and {lean}`V` a subspace of $`L^2(\mu; F)` with an orthogonal projection $`\Pi`, on which the
weight $`\exp(|c| \varphi)` costs at most {lean}`K`: $`\|\exp(|c| \varphi) u\|_2 \le K \|u\|_2` for
$`u \in V`. Then every {lean}`f` satisfies

$`\|\exp(c \varphi) \Pi f\|_2 \le K \|\exp(c \varphi) f\|_2`,

where either side may be infinite. For $`c \ge 0` the projection maps functions decaying like
$`\exp(-c \varphi)` in $`L^2` to functions decaying at the same rate; for $`c \le 0` it bounds
$`\|\exp(-|c| \varphi) \Pi f\|_2` by $`K \|\exp(-|c| \varphi) f\|_2`, which is control in the weaker
weighted norm. -/
theorem eLpNorm_exp_mul_smul_starProjection_le (V : Submodule ℝ (Lp F 2 μ))
    [V.HasOrthogonalProjection] (hφ : AEStronglyMeasurable φ μ) (hφ₀ : 0 ≤ᵐ[μ] φ) {c : ℝ}
    {K : ℝ≥0} (hK : ∀ u ∈ V, eLpNorm (fun z ↦ Real.exp (|c| * φ z) • u z) 2 μ ≤ K * eLpNorm u 2 μ)
    (f : Lp F 2 μ) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • V.starProjection f z) 2 μ ≤
      K * eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ := by
  set p := V.starProjection f
  -- `‖p‖₂² = ⟪p, f⟫`, since `f - p` is orthogonal to `V`.
  have hpf : ‖p‖ ^ 2 ≤ |⟪p, f⟫| := by
    have h := V.re_inner_starProjection_eq_normSq f
    rw [RCLike.re_to_real, ← Submodule.norm_coe, ← Submodule.starProjection_apply] at h
    exact h ▸ le_abs_self _
  have hKp := hK p (V.starProjection_apply_mem f)
  -- Weights of rate at most `|c|` cost at most `K` on `p`, those of rate at most `0` at most `1`.
  have hw (c' : ℝ) (h : c' ≤ |c|) :
      eLpNorm (fun z ↦ Real.exp (c' * φ z) • p z) 2 μ ≤ K * eLpNorm p 2 μ :=
    (eLpNorm_exp_mul_smul_mono hφ hφ₀ h p).trans hKp
  have hw₀ (c' : ℝ) (h : c' ≤ 0) :
      eLpNorm (fun z ↦ Real.exp (c' * φ z) • p z) 2 μ ≤ (1 : ℝ≥0) * eLpNorm p 2 μ := by
    simpa using eLpNorm_exp_mul_smul_mono hφ hφ₀ h p
  rcases le_total 0 c with h0 | h0
  · simpa using eLpNorm_exp_mul_smul_le_of_sq_le_abs_inner (hw c (le_abs_self c))
      (hw₀ (-c) (by linarith)) hpf
  · simpa using eLpNorm_exp_mul_smul_le_of_sq_le_abs_inner (hw₀ c h0) (hw (-c) (neg_le_abs c))
      hpf

/-- *Projection onto the orthogonal complement of a subspace of decaying functions preserves decay.*
Under the hypotheses of {name}`Submodule.eLpNorm_exp_mul_smul_starProjection_le`, the component
$`f - \Pi f` orthogonal to {lean}`V` satisfies
$`\|\exp(c \varphi) (f - \Pi f)\|_2 \le (1 + K) \|\exp(c \varphi) f\|_2`, where either side may be
infinite. -/
theorem eLpNorm_exp_mul_smul_sub_starProjection_le (V : Submodule ℝ (Lp F 2 μ))
    [V.HasOrthogonalProjection] (hφ : AEStronglyMeasurable φ μ) (hφ₀ : 0 ≤ᵐ[μ] φ) {c : ℝ}
    {K : ℝ≥0} (hK : ∀ u ∈ V, eLpNorm (fun z ↦ Real.exp (|c| * φ z) • u z) 2 μ ≤ K * eLpNorm u 2 μ)
    (f : Lp F 2 μ) :
    eLpNorm (fun z ↦ Real.exp (c * φ z) • (f - V.starProjection f) z) 2 μ ≤
      (1 + K) * eLpNorm (fun z ↦ Real.exp (c * φ z) • f z) 2 μ := by
  have hw : (fun z ↦ Real.exp (c * φ z) • (f - V.starProjection f) z) =ᵐ[μ]
      (fun z ↦ Real.exp (c * φ z) • f z) -
        fun z ↦ Real.exp (c * φ z) • V.starProjection f z := by
    filter_upwards [Lp.coeFn_sub f (V.starProjection f)] with z hz
    rw [hz, Pi.sub_apply, Pi.sub_apply, smul_sub]
  rw [eLpNorm_congr_ae hw, add_mul, one_mul]
  exact (eLpNorm_sub_le one_le_two).trans
    (add_le_add le_rfl (V.eLpNorm_exp_mul_smul_starProjection_le hφ hφ₀ hK f))

end Submodule
