/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Frame
public import TauCeti.Analysis.PDE.Vortex.ParameterDerivative
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.PDE.Vortex.FramedGauge.UniformDerivativeDecay
import TauCeti.Analysis.PDE.Vortex.FramedGauge.WindowBound
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.IteratedDeriv
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev
import TauCeti.Analysis.PDE.Vortex.ParameterDerivative.IteratedDeriv
import TauCeti.Analysis.Polynomial.Monic.OfCoeff
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted estimates along curves of divisors

For $`c \in \mathbb{C}^m`, $`m \ge 1`, let $`y_c` be the normalized plane vortex whose zero divisor
has the symmetric coordinates $`c` ({name}`TauCeti.Vortex.normalizedVortex`), collisions of zeros
included, and let $`L_c : H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)` be the realization of
the gauge-fixed operator at its $`L^\infty` class ({name}`TauCeti.Vortex.normalizedVortexLp`). It is
Fredholm and onto, with right inverse $`Q_c` with values $`L^2`-orthogonal to its kernel and kernel
projection $`\pi_c` along that complement. Gluing plane vortices into solutions of the
four-dimensional equations moves the divisor along a curve $`\sigma` in $`\mathbb{C}^m`, and uses
the parameter derivatives of every finite order of $`t \mapsto Q_{\sigma t}`,
$`t \mapsto \pi_{\sigma t}` and of the adjoint $`t \mapsto Q_{\sigma t}^\dagger` on errors that
decay exponentially away from the vortex cores, measured with the weight $`\exp(c \rho)`,
$`\rho(z) = \sqrt{1 + |z|^2}`, $`|c| < 1/2`.

This file proves these estimates with one constant for every curve through a compact window
$`S \subseteq \mathbb{C}^m` of divisors, collisions included. If $`\sigma t_0 \in S` and
$`\|\sigma^{(j)}(t_0)\| \le N^j` for $`1 \le j \le n`, then

$`\|\exp(c \rho) Q_n f\|_2 \le K N^n \|\exp(c \rho) f\|_2`,
$`\|\exp(c \rho) \pi_n e\|_2 \le K N^n \|\exp(c \rho) e\|_2`,
$`\|\exp(c \rho) (Q^\dagger)_n g\|_2 \le K N^n \|\exp(c \rho) g\|_2`,

where $`Q_n`, $`\pi_n` and $`(Q^\dagger)_n` are the $`n`-th derivatives at $`t_0`, and $`K` depends
only on $`m`, $`S`, $`c` and $`n`; and, for every order $`k`, with $`K` depending also on $`k`,

$`\|\exp(c \rho) Q_n f\|_{H^{k+1}} \le K N^n \|\exp(c \rho) f\|_{H^k}`,
$`\|\exp(c \rho) \pi_n e\|_{H^{k+1}} \le K N^n \|\exp(c \rho) e\|_2`,
$`\|\exp(c \rho) (Q^\dagger)_n g\|_{H^{k+1}} \le K N^n \|\exp(c \rho) g\|_{H^k}`.

For a line $`\sigma t = c_0 + t v` with $`\|v\| \le 1` the hypothesis holds with $`N = 1`, so these
bound the directional derivatives of every order at every divisor of the window.

These are the estimates of {module}`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.IteratedDeriv`,
{module}`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.Sobolev` and
{module}`TauCeti.Analysis.PDE.Vortex.ParameterDerivative.Adjoint.IteratedDeriv`, stated there for an
abstract curve of $`L^\infty` coefficients $`a` through a vortex with zeros in a fixed disc and with
derivatives normalized by $`\|a_j\|\infty \le M^j`, and, for the Sobolev estimates, with $`a_j` the
classes of smooth fields whose derivatives through order $`k` are bounded by $`M^j`. Here they are
applied to the actual family $`a t = [y_{\sigma t}]`:

* every normalized vortex $`y_c` is a smooth vortex with the degree-$`m` end framing and bounded
  derivatives, whose zeros, the roots of the monic polynomial with lower coefficients $`c`, lie in
  the disc of radius $`\|c\| + 1` ({name}`TauCeti.Polynomial.norm_lt_of_isRoot_monicOfCoeff`);
* the $`L^\infty` class of $`y_c` is smooth in $`c`
  ({name}`TauCeti.Vortex.contDiff_normalizedVortexLp`), so by the Faà di Bruno bound over the
  compact window ({name}`IsCompact.exists_norm_iteratedDeriv_comp_le_mul_pow`) the normalization
  $`\|\sigma^{(j)}(t_0)\| \le N^j` gives $`\|a_j\|\infty \le (A N)^j` with one constant $`A` for the
  whole window;
* for $`s > 1`, $`y_c` is the reference field plus the field of continuous representatives of its
  real coordinates in $`A_m^s`, which are smooth in $`c`
  ({name}`TauCeti.Vortex.normalizedVortex_eq_referenceField_add_continuousRepField`,
  {name}`TauCeti.Vortex.contDiff_normalizedVortexRealCoords`). So $`a_j` is the class of the
  pointwise derivative $`\partial_t^j y_{\sigma t}`, the field of continuous representatives of the
  $`j`-th derivative of the coordinates; it is smooth, since this holds for every $`s`, and with
  $`s = k + 2` the Sobolev embedding
  ({name}`TauCeti.Vortex.exists_norm_iteratedFDeriv_continuousRepField_apply_le`) and the Faà di
  Bruno bound for the coordinates bound its derivatives through order $`k` by $`(A N)^j`.

## Main results

* {forward (full := TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le_of_isCompact)}`exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le_of_isCompact`:
  the weighted $`L^2` estimate for the derivatives along a curve of divisors of the orthogonal right
  inverses.
* {forward (full := TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_isCompact)}`exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_isCompact`:
  the same for the orthogonal kernel projections.
* {forward (full := TauCeti.Vortex.exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le_of_isCompact)}`exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le_of_isCompact`:
  the same for the adjoints of the right inverses.
* {forward (full := TauCeti.Vortex.exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le_of_isCompact)}`exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le_of_isCompact`:
  the weighted Sobolev estimate for the derivatives along a curve of divisors of the orthogonal
  right inverses.
* {forward (full := TauCeti.Vortex.exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_isCompact)}`exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_isCompact`:
  the same for the orthogonal kernel projections.
* {forward (full := TauCeti.Vortex.exists_forall_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le_of_isCompact)}`exists_forall_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le_of_isCompact`:
  the same for the adjoints of the right inverses.

## References

* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open Complex MeasureTheory Filter TopologicalSpace ContinuousLinearMap BesselPotentialSpace
  TauCeti.Polynomial
open scoped ENNReal NNReal Topology ContDiff BesselPotentialSpace

namespace TauCeti.Vortex

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

variable {m : ℕ}

/-! ### The normalized vortices as inputs of the weighted estimates -/

/-- *The normalized vortices over a compact window as inputs of the weighted estimates.* For a
compact window {lean}`S` of divisors there is a radius $`R_0` with the following properties. For
each order $`k`, the derivatives of order at most $`k` of the normalized vortices $`y_c`,
$`c \in S`, are bounded by one constant. For every curve $`\sigma` that is $`C^n` at $`t_0` with
$`\sigma t_0 \in S`, the normalized vortex $`y_{\sigma t_0}` is a smooth vortex with bounded
derivatives and the degree-{lean}`m` end framing, whose zero divisor is the multiset of roots of
$`P_{\sigma t_0}`, all of norm at most $`R_0`; and $`t \mapsto [y_{\sigma t}]` is a curve of
$`L^\infty` classes, $`C^n` at $`t_0`, through the class of $`y_{\sigma t_0}`. -/
private theorem normalizedVortex_spec (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) :
    ∃ R₀ : ℝ, (∀ k, ∃ B, ∀ c ∈ S, ∀ i, ∀ l ≤ k, ∀ z,
        ‖iteratedFDeriv ℝ l (fun z ↦ normalizedVortex c z i) z‖ ≤ B) ∧
      ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ) (n : ℕ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
        ContDiff ℝ ∞ (normalizedVortex (σ t₀)) ∧
        (∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ normalizedVortex (σ t₀) z i) z‖ ≤ C) ∧
        (∀ z, equation (normalizedVortex (σ t₀)) z = 0) ∧
        Tendsto (fun z ↦ sectionValue (normalizedVortex (σ t₀)) z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹)
          (cocompact ℂ) (𝓝 1) ∧
        IsZeroMultiplicity (sectionValue (normalizedVortex (σ t₀)))
          (fun z ↦ (monicOfCoeff (σ t₀)).roots.count z) ∧
        (∀ b ∈ (monicOfCoeff (σ t₀)).roots, ‖b‖ ≤ R₀) ∧
        normalizedVortexLp hm (σ t₀) =ᵐ[μ⊤] normalizedVortex (σ t₀) ∧
        ContDiffAt ℝ n (fun t ↦ normalizedVortexLp hm (σ t)) t₀ := by
  obtain ⟨r, hr⟩ := hS.isBounded.exists_norm_le
  refine ⟨r + 1, fun k ↦ ?_, fun σ t₀ n hσS hσ ↦ ?_⟩
  · obtain ⟨B, hB⟩ := exists_norm_iteratedFDeriv_gaugeTransform_apply_le_of_isBounded hm
      hS.isBounded k
    simp only [← normalizedVortex_def] at hB
    exact ⟨B, hB⟩
  obtain ⟨hx, hsol, hframe, hD⟩ := gaugeTransform_polynomialGauge_polynomialVortex_spec hm (σ t₀)
  rw [← normalizedVortex_def] at hx hsol hframe hD
  exact ⟨hx, exists_bound_iteratedFDeriv_normalizedVortex hm (σ t₀), hsol, hframe, hD,
    fun b hb ↦ (norm_lt_of_isRoot_monicOfCoeff (σ t₀)
      (_root_.Polynomial.isRoot_of_mem_roots hb)).le.trans (by linarith [hr _ hσS]),
    normalizedVortexLp_ae_eq hm (σ t₀),
    ((contDiff_normalizedVortexLp hm).of_le (by exact_mod_cast le_top)).contDiffAt.comp t₀ hσ⟩

/-- *The derivatives of the coefficient along a curve of divisors.* Over a compact window {lean}`S`
of divisors, there is a constant $`A` such that, along every curve $`\sigma` that is $`C^n` at
$`t_0` with $`\sigma t_0 \in S` and $`\|\sigma^{(j)}(t_0)\| \le N^j` for $`1 \le j \le n`, the
$`L^\infty` classes of the normalized vortices satisfy
$`\|(d/dt)^j [y_{\sigma t}]\|\infty \le (A N)^j` at $`t_0` for $`1 \le j \le n`. -/
private theorem exists_forall_nnnorm_iteratedDeriv_normalizedVortexLp_le (hm : 0 < m)
    {S : Set (Fin m → ℂ)} (hS : IsCompact S) (n : ℕ) :
    ∃ A : ℝ≥0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖₊ ≤ N ^ j) →
      ∀ j ∈ Finset.Icc 1 n,
        ‖iteratedDeriv j (fun t ↦ normalizedVortexLp hm (σ t)) t₀‖₊ ≤ (A * N) ^ j := by
  obtain ⟨A, hA₁, hA⟩ := hS.exists_norm_iteratedDeriv_comp_le_mul_pow isOpen_univ
    (Set.subset_univ S)
    ((contDiff_normalizedVortexLp hm).of_le (m := n) (by exact_mod_cast le_top)).contDiffOn
  refine ⟨A.toNNReal, fun σ t₀ hσS hσ N hN j hj ↦ ?_⟩
  obtain ⟨hj₁, hjn⟩ := Finset.mem_Icc.1 hj
  have h := hA σ t₀ hσS hσ N (fun i hi₁ hin ↦ by
    exact_mod_cast hN i (Finset.mem_Icc.2 ⟨hi₁, hin⟩)) j hj₁ hjn
  rw [← Real.coe_toNNReal A (zero_le_one.trans hA₁)] at h
  exact_mod_cast h

/-! ### The parameter derivatives of the normalized vortices as fields -/

section Fields

variable {s : ℝ}

/-- Along a curve {lean}`σ` of divisors, $`C^j` at {lean}`t₀`, $`j \ge 1`, the {lean}`j`-th
derivative of $`y_{\sigma t}` at each point is the field of continuous representatives of the
{lean}`j`-th derivative of the real coordinates of $`y_{\sigma t}` in $`A_m^s`, $`s > 1`. -/
private theorem iteratedDeriv_normalizedVortex_apply (hm : 0 < m) (hs : 1 < s) (h : 0 ≤ s)
    {σ : ℝ → Fin m → ℂ} {t₀ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hσ : ContDiffAt ℝ j σ t₀) (z : ℂ) :
    iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀ = continuousRepField
      (iteratedDeriv j (fun t ↦ normalizedVortexRealCoords hm h (σ t)) t₀) z := by
  set T := (BoundedContinuousFunction.evalCLM ℝ z).comp (continuousRepFieldBCF (h := h) hs)
  have hfun : (fun t ↦ normalizedVortex (σ t) z) =
      fun t ↦ referenceField default m z +
        (T ∘ fun t ↦ normalizedVortexRealCoords hm h (σ t)) t := by
    funext t
    simp [T, continuousRepFieldBCF_apply,
      normalizedVortex_eq_referenceField_add_continuousRepField hm hs h (σ t)]
  have hψ : ContDiffAt ℝ j (fun t ↦ normalizedVortexRealCoords hm h (σ t)) t₀ :=
    ((contDiff_normalizedVortexRealCoords hm h).of_le (by exact_mod_cast le_top)).contDiffAt.comp
      t₀ hσ
  rw [hfun, iteratedDeriv_const_add hj, T.iteratedDeriv_comp_left hψ le_rfl]
  simp [T, continuousRepFieldBCF_apply]

/-- Along a curve {lean}`σ` of divisors, $`C^j` at {lean}`t₀`, $`j \ge 1`, the {lean}`j`-th
derivative of the $`L^\infty` classes $`[y_{\sigma t}]` at {lean}`t₀` is the class of the pointwise
{lean}`j`-th derivative of $`y_{\sigma t}`. -/
private theorem iteratedDeriv_normalizedVortexLp_ae_eq (hm : 0 < m) {σ : ℝ → Fin m → ℂ}
    {t₀ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hσ : ContDiffAt ℝ j σ t₀) :
    iteratedDeriv j (fun t ↦ normalizedVortexLp hm (σ t)) t₀ =ᵐ[μ⊤]
      fun z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀ := by
  set T := (BoundedContinuousFunction.toLpTop μ⊤ ℝ).comp (continuousRepFieldBCF (h :=
    (zero_le_two : (0 : ℝ) ≤ 2)) one_lt_two)
  -- `[y_(σ t)]` is a constant plus `T` applied to the real coordinates of `y_(σ t)`.
  have hfun : (fun t ↦ normalizedVortexLp hm (σ t)) = fun t ↦
      (normalizedVortexLp hm (σ t₀) - T (normalizedVortexRealCoords hm zero_le_two (σ t₀))) +
        (T ∘ fun t ↦ normalizedVortexRealCoords hm zero_le_two (σ t)) t := by
    funext t
    rw [eq_add_of_sub_eq' (normalizedVortexLp_sub_normalizedVortexLp hm one_lt_two zero_le_two
      (σ t) (σ t₀))]
    simp only [T, Function.comp_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hψ : ContDiffAt ℝ j (fun t ↦ normalizedVortexRealCoords hm zero_le_two (σ t)) t₀ :=
    ((contDiff_normalizedVortexRealCoords hm _).of_le (by exact_mod_cast le_top)).contDiffAt.comp
      t₀ hσ
  rw [hfun, iteratedDeriv_const_add hj, T.iteratedDeriv_comp_left hψ le_rfl]
  filter_upwards [BoundedContinuousFunction.coeFn_toLpTop μ⊤ (𝕜 := ℝ) (continuousRepFieldBCF
    one_lt_two (iteratedDeriv j (fun t ↦ normalizedVortexRealCoords hm zero_le_two (σ t)) t₀))]
    with z hz
  rw [ContinuousLinearMap.comp_apply, hz, continuousRepFieldBCF_apply,
    iteratedDeriv_normalizedVortex_apply hm one_lt_two zero_le_two hj hσ]

/-- Along a curve {lean}`σ` of divisors, $`C^j` at {lean}`t₀`, $`j \ge 1`, the pointwise
{lean}`j`-th derivative of $`y_{\sigma t}` at {lean}`t₀` is a smooth field. -/
private theorem contDiff_iteratedDeriv_normalizedVortex (hm : 0 < m) {σ : ℝ → Fin m → ℂ}
    {t₀ : ℝ} {j : ℕ} (hj : 1 ≤ j) (hσ : ContDiffAt ℝ j σ t₀) :
    ContDiff ℝ ∞ fun z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀ := by
  -- In `A_m^(k+2)` the derivative is the field of continuous representatives of `H^(k+2)`
  -- coordinates, which is `Cᵏ`.
  refine contDiff_infty.2 fun k ↦ ?_
  have hs : (1 : ℝ) < k + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h : (0 : ℝ) ≤ k + 2 := by positivity
  rw [funext (iteratedDeriv_normalizedVortex_apply hm hs h hj hσ)]
  exact contDiff_continuousRepField (by linarith) _

/-- *The parameter derivatives along a curve of divisors as fields.* Over a compact window {lean}`S`
of divisors, there is $`A \ge 0` such that, along every curve $`\sigma` that is $`C^n` at $`t_0`
with $`\sigma t_0 \in S` and $`\|\sigma^{(j)}(t_0)\| \le N^j` for $`1 \le j \le n`, the derivatives
of order at most {lean}`k` of the coordinates of the pointwise $`j`-th derivative of $`y_{\sigma t}`
at $`t_0`, $`1 \le j \le n`, are bounded by $`(A N)^j`. -/
private theorem exists_forall_norm_iteratedFDeriv_iteratedDeriv_normalizedVortex_apply_le
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) (k n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖ ≤ N ^ j) →
      ∀ j ∈ Finset.Icc 1 n, ∀ i, ∀ l ≤ k, ∀ z, ‖iteratedFDeriv ℝ l
        (fun z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀ i) z‖ ≤ (A * N) ^ j := by
  have hs : (k : ℝ) + 1 < k + 2 := by linarith
  have h : (0 : ℝ) ≤ k + 2 := by positivity
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_continuousRepField_apply_le hs (h := h)
  obtain ⟨A, hA₁, hA⟩ := hS.exists_norm_iteratedDeriv_comp_le_mul_pow isOpen_univ
    (Set.subset_univ S)
    ((contDiff_normalizedVortexRealCoords hm h).of_le (m := n)
      (by exact_mod_cast le_top)).contDiffOn
  refine ⟨max 1 C * A, by positivity, fun σ t₀ hσS hσ N hN j hj i l hl z ↦ ?_⟩
  obtain ⟨hj₁, hjn⟩ := Finset.mem_Icc.1 hj
  have hσj : ContDiffAt ℝ j σ t₀ := hσ.of_le (by exact_mod_cast hjn)
  -- The derivative is the field of the `j`-th derivative `w` of the coordinates in `A_m^(k+2)`.
  have hw : ‖iteratedDeriv j (fun t ↦ normalizedVortexRealCoords hm h (σ t)) t₀‖ ≤ (A * N) ^ j :=
    hA σ t₀ hσS hσ N (fun i hi₁ hin ↦ hN i (Finset.mem_Icc.2 ⟨hi₁, hin⟩)) j hj₁ hjn
  simp only [iteratedDeriv_normalizedVortex_apply hm (by linarith) h hj₁ hσj]
  calc _ ≤ C * ‖iteratedDeriv j (fun t ↦ normalizedVortexRealCoords hm h (σ t)) t₀‖ :=
        hC _ i l hl z
    _ ≤ max 1 C ^ j * (A * N) ^ j := by
        gcongr
        exact (le_max_right 1 C).trans (le_self_pow₀ (le_max_left 1 C) (by omega))
    _ = (max 1 C * A * N) ^ j := by ring

/-- Along a curve {lean}`σ` of divisors, $`C^n` at {lean}`t₀`, the pointwise derivatives of orders
$`1, \ldots, n` of $`y_{\sigma t}` at {lean}`t₀` are smooth fields representing the derivatives of
the $`L^\infty` classes. -/
private theorem iteratedDeriv_normalizedVortex_spec (hm : 0 < m) {σ : ℝ → Fin m → ℂ} {t₀ : ℝ}
    {n : ℕ} (hσ : ContDiffAt ℝ n σ t₀) :
    (∀ j ∈ Finset.Icc 1 n, iteratedDeriv j (fun t ↦ normalizedVortexLp hm (σ t)) t₀ =ᵐ[μ⊤]
      fun z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀) ∧
    ∀ j ∈ Finset.Icc 1 n,
      ContDiff ℝ ∞ fun z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀ :=
  ⟨fun j hj ↦ iteratedDeriv_normalizedVortexLp_ae_eq hm (Finset.mem_Icc.1 hj).1
      (hσ.of_le (by exact_mod_cast (Finset.mem_Icc.1 hj).2)),
    fun j hj ↦ contDiff_iteratedDeriv_normalizedVortex hm (Finset.mem_Icc.1 hj).1
      (hσ.of_le (by exact_mod_cast (Finset.mem_Icc.1 hj).2))⟩

end Fields

/-! ### The weighted $`L^2` estimates -/

/-- *The weighted estimate for the derivatives of the orthogonal right inverses along a curve of
divisors.* For $`m \ge 1`, a compact window $`S \subseteq \mathbb{C}^m` of divisors, a rate
$`|c| < 1/2` and an order {lean}`n` there is a constant $`K` with the following property, where
$`\rho(z) = \sqrt{1 + |z|^2}`. Let $`\sigma` be a curve in $`\mathbb{C}^m`, $`C^n` at $`t_0`, with
$`\sigma t_0 \in S` and $`\|\sigma^{(j)}(t_0)\| \le N^j` for $`1 \le j \le n`, and let $`Q t` be the
right inverse of the realization $`L_{\sigma t}` at the normalized vortex $`y_{\sigma t}` with
values $`L^2`-orthogonal to its kernel. Then the {lean}`n`-th derivative $`Q_n` of $`Q` at $`t_0`
satisfies

$`\|\exp(c \rho) Q_n f\|_2 \le K N^n \|\exp(c \rho) f\|_2`

for every $`f \in L^2`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le_of_isCompact
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) {c : ℝ} (hc : |c| < 1 / 2) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖₊ ≤ N ^ j) →
      ∀ f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
          (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
            (sobolevGaugeFixedOperator (normalizedVortexLp hm (σ t)))) t₀ f) z) 2 volume ≤
          K * N ^ n * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) 2 volume := by
  obtain ⟨R₀, -, hspec⟩ := normalizedVortex_spec hm hS
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le
    m R₀ hc n
  obtain ⟨A, hA⟩ := exists_forall_nnnorm_iteratedDeriv_normalizedVortexLp_le hm hS n
  refine ⟨K * A ^ n, fun σ t₀ hσS hσ N hN f ↦ ?_⟩
  obtain ⟨hx, hbound, hsol, hframe, hD, hD₀, hae, hσ'⟩ := hspec σ t₀ n hσS hσ
  refine (hK _ _ hx hbound hsol hframe hD hD₀ _ t₀ hae hσ' (A * N) (hA σ t₀ hσS hσ N hN)
    f).trans_eq ?_
  push_cast
  ring

/-- *The weighted estimate for the derivatives of the orthogonal kernel projections along a curve of
divisors.* For $`m \ge 1`, a compact window $`S \subseteq \mathbb{C}^m` of divisors, a rate
$`|c| < 1/2` and an order {lean}`n` there is a constant $`K` with the following property, where
$`\rho(z) = \sqrt{1 + |z|^2}`. Let $`\sigma` be a curve in $`\mathbb{C}^m`, $`C^n` at $`t_0`, with
$`\sigma t_0 \in S` and $`\|\sigma^{(j)}(t_0)\| \le N^j` for $`1 \le j \le n`, and let $`\pi t` be
the projection of $`H^1(\mathbb{C})^4` onto the kernel of the realization $`L_{\sigma t}` at the
normalized vortex $`y_{\sigma t}` along its $`L^2`-orthogonal complement. Then the {lean}`n`-th
derivative $`\pi_n` of $`\pi` at $`t_0` satisfies

$`\|\exp(c \rho) \pi_n e\|_2 \le K N^n \|\exp(c \rho) e\|_2`

for every $`e \in H^1(\mathbb{C})^4`, where either side may be infinite. -/
theorem exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_isCompact
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) {c : ℝ} (hc : |c| < 1 / 2) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖₊ ≤ N ^ j) →
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
          (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
            (sobolevGaugeFixedOperator (normalizedVortexLp hm (σ t)))) t₀ e) z) 2 volume ≤
          K * N ^ n * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues e z) 2
            volume := by
  obtain ⟨R₀, -, hspec⟩ := normalizedVortex_spec hm hS
  obtain ⟨K, hK⟩ := exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le
    m R₀ hc n
  obtain ⟨A, hA⟩ := exists_forall_nnnorm_iteratedDeriv_normalizedVortexLp_le hm hS n
  refine ⟨K * A ^ n, fun σ t₀ hσS hσ N hN e ↦ ?_⟩
  obtain ⟨hx, hbound, hsol, hframe, hD, hD₀, hae, hσ'⟩ := hspec σ t₀ n hσS hσ
  refine (hK _ _ hx hbound hsol hframe hD hD₀ _ t₀ hae hσ' (A * N) (hA σ t₀ hσS hσ N hN)
    e).trans_eq ?_
  push_cast
  ring

/-- *The weighted estimate for the derivatives of the adjoint right inverses along a curve of
divisors.* For $`m \ge 1`, a compact window $`S \subseteq \mathbb{C}^m` of divisors, a rate
$`|c| < 1/2` and an order {lean}`n` there is a constant $`K` with the following property, where
$`\rho(z) = \sqrt{1 + |z|^2}`. Let $`\sigma` be a curve in $`\mathbb{C}^m`, $`C^n` at $`t_0`, with
$`\sigma t_0 \in S` and $`\|\sigma^{(j)}(t_0)\| \le N^j` for $`1 \le j \le n`, and let
$`Q t^\dagger : L^2(\mathbb{C}; \mathbb{R}^4) \to L^2(\mathbb{C}; \mathbb{R}^4)` be the Hilbert
space adjoint of the right inverse of the realization $`L_{\sigma t}` at the normalized vortex
$`y_{\sigma t}` with values $`L^2`-orthogonal to its kernel, read through the values of the fields.
Then the {lean}`n`-th derivative $`(Q^\dagger)_n` of $`Q^\dagger` at $`t_0` satisfies

$`\|\exp(c \rho) (Q^\dagger)_n g\|_2 \le K N^n \|\exp(c \rho) g\|_2`

for every $`g \in L^2`, where either side may be infinite. -/
theorem
    exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le_of_isCompact
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) {c : ℝ} (hc : |c| < 1 / 2) (n : ℕ) :
    ∃ K : ℝ≥0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ≥0, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖₊ ≤ N ^ j) →
      ∀ g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤,
        eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
          iteratedDeriv n (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
            orthogonalRightInverse sobolevFieldValues
              (sobolevGaugeFixedOperator (normalizedVortexLp hm (σ t))))) t₀ g z) 2 volume ≤
          K * N ^ n * eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) 2 volume := by
  obtain ⟨R₀, -, hspec⟩ := normalizedVortex_spec hm hS
  obtain ⟨K, hK⟩ :=
    exists_forall_eLpNorm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le m R₀ hc n
  obtain ⟨A, hA⟩ := exists_forall_nnnorm_iteratedDeriv_normalizedVortexLp_le hm hS n
  refine ⟨K * A ^ n, fun σ t₀ hσS hσ N hN g ↦ ?_⟩
  obtain ⟨hx, hbound, hsol, hframe, hD, hD₀, hae, hσ'⟩ := hspec σ t₀ n hσS hσ
  refine (hK _ _ hx hbound hsol hframe hD hD₀ _ t₀ hae hσ' (A * N) (hA σ t₀ hσS hσ N hN)
    g).trans_eq ?_
  push_cast
  ring

/-! ### The weighted Sobolev estimates -/

/-- *The weighted Sobolev estimate for the derivatives of the orthogonal right inverses along a
curve of divisors.* For $`m \ge 1`, a compact window $`S \subseteq \mathbb{C}^m` of divisors, a rate
$`|c| < 1/2` and orders {lean}`k` and {lean}`n` there is a constant $`K` with the following
property, where $`\rho(z) = \sqrt{1 + |z|^2}`. Let $`\sigma` be a curve in $`\mathbb{C}^m`, $`C^n`
at $`t_0`, with $`\sigma t_0 \in S` and $`\|\sigma^{(j)}(t_0)\| \le N^j` for $`1 \le j \le n`, and
let $`Q t` be the right inverse of the realization $`L_{\sigma t}` at the normalized vortex
$`y_{\sigma t}` with values $`L^2`-orthogonal to its kernel. If the coordinates of $`\exp(c \rho) f`
are given by $`w : \operatorname{Fin} 4 \to H^k(\mathbb{C})`, then those of $`\exp(c \rho) Q_n f`,
for the {lean}`n`-th derivative $`Q_n` of $`Q` at $`t_0`, are given by some
$`u : \operatorname{Fin} 4 \to H^{k+1}(\mathbb{C})` with $`\|u\| \le K N^n \|w\|`. That is,

$`\|\exp(c \rho) Q_n f\|_{H^{k+1}} \le K N^n \|\exp(c \rho) f\|_{H^k}`. -/
theorem exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le_of_isCompact
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) {c : ℝ} (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖ ≤ N ^ j) →
      ∀ (f : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • f z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
            (iteratedDeriv n (fun t ↦ orthogonalRightInverse sobolevFieldValues
              (sobolevGaugeFixedOperator (normalizedVortexLp hm (σ t)))) t₀ f) z) i : ℂ)) ∧
        ‖u‖ ≤ K * N ^ n * ‖w‖ := by
  obtain ⟨R₀, hB, hspec⟩ := normalizedVortex_spec hm hS
  obtain ⟨B, hB⟩ := hB k
  obtain ⟨K, hK₀, hK⟩ :=
    exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalRightInverse_le m R₀ B hc k n
  obtain ⟨A, hA₀, hA⟩ :=
    exists_forall_norm_iteratedFDeriv_iteratedDeriv_normalizedVortex_apply_le hm hS k n
  refine ⟨K * A ^ n, by positivity, fun σ t₀ hσS hσ N hN f w hw ↦ ?_⟩
  obtain ⟨hx, hbound, hsol, hframe, hD, hD₀, hae, hσ'⟩ := hspec σ t₀ n hσS hσ
  obtain ⟨hβ, hβs⟩ := iteratedDeriv_normalizedVortex_spec hm hσ
  obtain ⟨u, hu, hnorm⟩ := hK _ _ hx hbound (hB _ hσS) hsol hframe hD hD₀ _ t₀ hae hσ'
    (fun j z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀) (A * N) hβ hβs
    (hA σ t₀ hσS hσ N hN) f w hw
  exact ⟨u, hu, hnorm.trans_eq (by ring)⟩

/-- *The weighted Sobolev estimate for the derivatives of the orthogonal kernel projections along a
curve of divisors.* For $`m \ge 1`, a compact window $`S \subseteq \mathbb{C}^m` of divisors, a rate
$`|c| < 1/2` and orders {lean}`k` and {lean}`n` there is a constant $`K` with the following
property, where $`\rho(z) = \sqrt{1 + |z|^2}`. Let $`\sigma` be a curve in $`\mathbb{C}^m`, $`C^n`
at $`t_0`, with $`\sigma t_0 \in S` and $`\|\sigma^{(j)}(t_0)\| \le N^j` for $`1 \le j \le n`, and
let $`\pi t` be the projection of $`H^1(\mathbb{C})^4` onto the kernel of the realization
$`L_{\sigma t}` at the normalized vortex $`y_{\sigma t}` along its $`L^2`-orthogonal complement. If
$`\exp(c \rho) e` is square integrable, then the coordinates of $`\exp(c \rho) \pi_n e`, for the
{lean}`n`-th derivative $`\pi_n` of $`\pi` at $`t_0`, are given by some
$`u : \operatorname{Fin} 4 \to H^{k+1}(\mathbb{C})` with $`\|u\| \le K N^n \|\exp(c \rho) e\|_2`.
That is,

$`\|\exp(c \rho) \pi_n e\|_{H^{k+1}} \le K N^n \|\exp(c \rho) e\|_2`. -/
theorem exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le_of_isCompact
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) {c : ℝ} (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖ ≤ N ^ j) →
      ∀ e : Fin 4 → W1p (volume : Measure ℂ) ⊤ 2,
      MemLp (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues e z) 2 volume →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • sobolevFieldValues
            (iteratedDeriv n (fun t ↦ orthogonalKerProjection sobolevFieldValues
              (sobolevGaugeFixedOperator (normalizedVortexLp hm (σ t)))) t₀ e) z) i : ℂ)) ∧
        ‖u‖ ≤ K * N ^ n * (eLpNorm (fun z ↦ Real.exp (c * √(1 + ‖z‖ ^ 2)) •
          sobolevFieldValues e z) 2 volume).toReal := by
  obtain ⟨R₀, hB, hspec⟩ := normalizedVortex_spec hm hS
  obtain ⟨B, hB⟩ := hB k
  obtain ⟨K, hK₀, hK⟩ :=
    exists_forall_norm_exp_mul_smul_iteratedDeriv_orthogonalKerProjection_le m R₀ B hc k n
  obtain ⟨A, hA₀, hA⟩ :=
    exists_forall_norm_iteratedFDeriv_iteratedDeriv_normalizedVortex_apply_le hm hS k n
  refine ⟨K * A ^ n, by positivity, fun σ t₀ hσS hσ N hN e he ↦ ?_⟩
  obtain ⟨hx, hbound, hsol, hframe, hD, hD₀, hae, hσ'⟩ := hspec σ t₀ n hσS hσ
  obtain ⟨hβ, hβs⟩ := iteratedDeriv_normalizedVortex_spec hm hσ
  obtain ⟨u, hu, hnorm⟩ := hK _ _ hx hbound (hB _ hσS) hsol hframe hD hD₀ _ t₀ hae hσ'
    (fun j z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀) (A * N) hβ hβs
    (hA σ t₀ hσS hσ N hN) e he
  exact ⟨u, hu, hnorm.trans_eq (by ring)⟩

/-- *The weighted Sobolev estimate for the derivatives of the adjoint right inverses along a curve
of divisors.* For $`m \ge 1`, a compact window $`S \subseteq \mathbb{C}^m` of divisors, a rate
$`|c| < 1/2` and orders {lean}`k` and {lean}`n` there is a constant $`K` with the following
property, where $`\rho(z) = \sqrt{1 + |z|^2}`. Let $`\sigma` be a curve in $`\mathbb{C}^m`, $`C^n`
at $`t_0`, with $`\sigma t_0 \in S` and $`\|\sigma^{(j)}(t_0)\| \le N^j` for $`1 \le j \le n`, and
let $`Q t^\dagger` be the Hilbert space adjoint of the right inverse of the realization
$`L_{\sigma t}` at the normalized vortex $`y_{\sigma t}` with values $`L^2`-orthogonal to its
kernel, read through the values of the fields. If the coordinates of $`\exp(c \rho) g` are given by
$`w : \operatorname{Fin} 4 \to H^k(\mathbb{C})`, then those of $`\exp(c \rho) (Q^\dagger)_n g`, for
the {lean}`n`-th derivative $`(Q^\dagger)_n` of $`Q^\dagger` at $`t_0`, are given by some
$`u : \operatorname{Fin} 4 \to H^{k+1}(\mathbb{C})` with $`\|u\| \le K N^n \|w\|`. That is,

$`\|\exp(c \rho) (Q^\dagger)_n g\|_{H^{k+1}} \le K N^n \|\exp(c \rho) g\|_{H^k}`. -/
theorem
    exists_forall_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le_of_isCompact
    (hm : 0 < m) {S : Set (Fin m → ℂ)} (hS : IsCompact S) {c : ℝ} (hc : |c| < 1 / 2) (k n : ℕ) :
    ∃ K ≥ 0, ∀ (σ : ℝ → Fin m → ℂ) (t₀ : ℝ), σ t₀ ∈ S → ContDiffAt ℝ n σ t₀ →
      ∀ N : ℝ, (∀ j ∈ Finset.Icc 1 n, ‖iteratedDeriv j σ t₀‖ ≤ N ^ j) →
      ∀ (g : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) (w : Fin 4 → H^{(k : ℝ)}(ℂ)),
      (∀ i, ⇑(inclusionLp (Nat.cast_nonneg k) (w i)) =ᵐ[volume]
        fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) • g z) i : ℂ)) →
      ∃ u : Fin 4 → H^{(k : ℝ) + 1}(ℂ),
        (∀ i, ⇑(inclusionLp (by positivity) (u i)) =ᵐ[volume]
          fun z ↦ ((Real.exp (c * √(1 + ‖z‖ ^ 2)) •
            iteratedDeriv n (fun t ↦ ContinuousLinearMap.adjoint (sobolevFieldValues ∘L
              orthogonalRightInverse sobolevFieldValues
                (sobolevGaugeFixedOperator (normalizedVortexLp hm (σ t))))) t₀ g z) i : ℂ)) ∧
        ‖u‖ ≤ K * N ^ n * ‖w‖ := by
  obtain ⟨R₀, hB, hspec⟩ := normalizedVortex_spec hm hS
  obtain ⟨B, hB⟩ := hB k
  obtain ⟨K, hK₀, hK⟩ :=
    exists_forall_norm_exp_mul_smul_iteratedDeriv_adjoint_orthogonalRightInverse_le m R₀ B hc k n
  obtain ⟨A, hA₀, hA⟩ :=
    exists_forall_norm_iteratedFDeriv_iteratedDeriv_normalizedVortex_apply_le hm hS k n
  refine ⟨K * A ^ n, by positivity, fun σ t₀ hσS hσ N hN g w hw ↦ ?_⟩
  obtain ⟨hx, hbound, hsol, hframe, hD, hD₀, hae, hσ'⟩ := hspec σ t₀ n hσS hσ
  obtain ⟨hβ, hβs⟩ := iteratedDeriv_normalizedVortex_spec hm hσ
  obtain ⟨u, hu, hnorm⟩ := hK _ _ hx hbound (hB _ hσS) hsol hframe hD hD₀ _ t₀ hae hσ'
    (fun j z ↦ iteratedDeriv j (fun t ↦ normalizedVortex (σ t) z) t₀) (A * N) hβ hβs
    (hA σ t₀ hσS hσ N hN) g w hw
  exact ⟨u, hu, hnorm.trans_eq (by ring)⟩

end TauCeti.Vortex
