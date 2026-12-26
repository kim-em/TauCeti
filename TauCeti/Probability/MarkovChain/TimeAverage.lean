/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.DirichletForm
public import TauCeti.Probability.MarkovChain.Mixing
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.Data.Nat.Dist
import TauCeti.Algebra.Order.Ring.GeomSum
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.Probability.Kernel.Matrix.Spectral
import TauCeti.Probability.MarkovChain.Mixing.PathLaw
import TauCeti.Probability.MarkovChain.Cylinder
import TauCeti.Probability.Moments.Variance
import scripts.DocRoles

set_option doc.verso true

/-!
# The error of time averages of a finite Markov chain

A Markov chain Monte Carlo method estimates the mean $`E_{\pi} f = \int f \, d\pi` of a function
$`f` under the stationary law $`\pi` of a chain $`(X(s))` by the time average
$`(f(X(r)) + \cdots + f(X(r + t - 1))) / t` after a burn-in of $`r` steps. This file bounds the
error of this estimate through the spectral gap $`\gamma = \operatorname{spectralGap}(\kappa, \pi)`
of a chain reversible with respect to $`\pi`.

The first bound concerns the chain started from $`\pi`. Its correlations are
$`E[f (X n) g (X (n + k))] = \langle f, P^k g\rangle_{\pi}`, where $`P` is the transition matrix and
$`\langle u, v\rangle_{\pi} = \Sigma_x \pi\{x\} u(x) v(x)`, so the second moment of the centred sum
$`Y = \Sigma_{s < t} (f(X(s)) - E_{\pi} f)` is a double sum of these correlations. For a reversible
chain, the symmetrized transition matrix $`A(x, y) = \sqrt{\pi\{x\}} P(x, y) / \sqrt{\pi\{y\}}` is
symmetric and intertwines $`P` with multiplication by $`\sqrt{\pi}`, so an orthonormal eigenbasis of
$`A` that contains $`\sqrt{\pi}` diagonalizes all the correlations. An eigenvector $`\varphi`
orthogonal to $`\sqrt{\pi}`, with eigenvalue $`\lambda`, gives the function
$`u = \varphi / \sqrt{\pi}` of $`\pi`-mean zero with Dirichlet form
$`(1 - \lambda) \operatorname{Var}_{\pi} u`. If $`\varphi` does not vanish on the support of $`\pi`,
so that it can contribute to the expansion, the Poincaré inequality gives $`\gamma \le 1 - \lambda`,
and the bound of the Dirichlet form by twice the variance gives $`-1 \le \lambda`. Summing the
geometric series $`(1 - \lambda) \Sigma_{s < t} \lambda^{|r - s|} \le 2` then gives

  $`\gamma E[Y^2] \le 2 t \operatorname{Var}_{\pi} f`.

No positivity of $`\pi` is needed: the states with $`\pi\{x\} = 0` are never visited by the
stationary chain, and the symmetrized matrix vanishes on their rows and columns.

The second bound concerns the chain started from a state $`x`. The path after time $`r` is a chain
started from $`\kappa^r x`, and two chains with the same kernel are as far apart in total variation
as their initial laws. So after a burn-in of $`r` steps the probability of an event of the path
differs from its probability for the chain started from $`\pi` by at most $`d(r)`
({name}`ProbabilityTheory.Kernel.abs_measureReal_preimage_shift_iterate_sub_le_tvToStationary`),
which is at most $`\varepsilon / 2` when $`r \ge t_{\mathrm{mix}}(\varepsilon / 2)`. For the chain
started from $`\pi`, Chebyshev's inequality for $`Y` bounds the probability that the time average
misses $`E_{\pi} f` by $`\eta` or more by $`2 \operatorname{Var}_{\pi} f / (\gamma t \eta^2)`, which
is at most $`\varepsilon / 2` when $`4 \operatorname{Var}_{\pi} f \le \eta^2 \varepsilon \gamma t`.

## Main declarations

* {forward}`ProbabilityTheory.Kernel.Invariant.integral_mul_markovChainLaw_add`: the correlations
  $`E[f (X n) g (X (n + k))] = \langle f, P^k g\rangle_{\pi}` of the chain started from an invariant
  $`\pi`.
* {forward}`ProbabilityTheory.Kernel.Invariant.integral_sq_sum_markovChainLaw`: the second moment of
  a sum along that chain as a double sum of correlations.
* {forward}`ProbabilityTheory.Kernel.Invariant.integral_sq_sum_markovChainLaw_eq_zero_of_variance_eq_zero`:
  a function of variance zero has centred sums of second moment zero along that chain.
* {forward}`ProbabilityTheory.Kernel.IsReversible.spectralGap_mul_integral_sq_sum_le`: the spectral
  bound $`\gamma E[Y^2] \le 2 t \operatorname{Var}_{\pi} f` for the stationary chain.
* {forward}`ProbabilityTheory.Kernel.IsReversible.spectralGap_mul_measureReal_timeAverage_deviation_le`:
  Chebyshev's inequality
  $`\gamma t \eta^2 P(|\text{time average} - E_{\pi} f| \ge \eta) \le 2 \operatorname{Var}_{\pi} f`
  for the stationary chain.
* {forward}`ProbabilityTheory.Kernel.IsReversible.measureReal_timeAverage_deviation_le`: the error
  bound for the time average after a burn-in, from every starting state.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, _Markov Chains and Mixing Times_,
  second edition, American Mathematical Society, 2017, Lemma 12.22 and Theorem 12.21.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped Matrix

namespace ProbabilityTheory.Kernel

open TauCeti.Probability

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}

/-! ### Correlations of the stationary chain -/

section Correlation

variable [DecidableEq S] [IsFiniteMeasure π]

/-- *Correlations of the stationary chain.* For the chain started from an invariant finite measure
{lean}`π`, the mean of $`f(X(n)) g(X(n + k))` is
$`\langle f, P^k g\rangle_{\pi} = \Sigma_x \pi\{x\} f(x) (P^k g)(x)`, where $`P` is the transition
matrix. -/
theorem Invariant.integral_mul_markovChainLaw_add (hπ : κ.Invariant π) (f g : S → ℝ) (n k : ℕ) :
    ∫ ω, f (ω n) * g (ω (n + k)) ∂markovChainLaw π κ =
      ∑ x, π.real {x} * f x * ((κ.transitionMatrix ^ k) *ᵥ g) x := by
  have hmap := Measure.markovChainLaw_map_pair_add π κ n k
  rw [hπ.pow_comp] at hmap
  calc ∫ ω, f (ω n) * g (ω (n + k)) ∂markovChainLaw π κ
      = ∫ p, f p.1 * g p.2 ∂((markovChainLaw π κ).map fun ω => (ω n, ω (n + k))) := by
        rw [integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ x, ∫ y, f x * g y ∂(κ ^ k) x ∂π := by
        rw [hmap, Measure.integral_compProd Integrable.of_finite]
    _ = ∑ x, π.real {x} * f x * ((κ.transitionMatrix ^ k) *ᵥ g) x := by
        rw [integral_fintype Integrable.of_finite, ← transitionMatrix_pow, transitionMatrix_mulVec]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [integral_const_mul, smul_eq_mul, mul_assoc]

/-- *The second moment of a sum along the stationary chain.* For the chain started from an invariant
finite measure {lean}`π`, the mean square of $`g (X 0) + \cdots + g (X (t - 1))` is the double sum
of the correlations $`\langle g, P^{|r - s|} g\rangle_{\pi}` over the pairs of times $`r, s < t`. -/
theorem Invariant.integral_sq_sum_markovChainLaw (hπ : κ.Invariant π) (g : S → ℝ) (t : ℕ) :
    ∫ ω, (∑ s ∈ range t, g (ω s)) ^ 2 ∂markovChainLaw π κ =
      ∑ r ∈ range t, ∑ s ∈ range t,
        ∑ x, π.real {x} * g x * ((κ.transitionMatrix ^ Nat.dist r s) *ᵥ g) x := by
  -- Each product `g (X r) g (X s)` is a bounded function of the pair `(X r, X s)`.
  have hint (r s : ℕ) : Integrable (fun ω => g (ω r) * g (ω s)) (markovChainLaw π κ) :=
    (Integrable.of_finite (μ := (markovChainLaw π κ).map fun ω => (ω r, ω s))
      (f := fun p : S × S => g p.1 * g p.2)).comp_measurable (by fun_prop)
  have hcorr (r s : ℕ) : ∫ ω, g (ω r) * g (ω s) ∂markovChainLaw π κ =
      ∑ x, π.real {x} * g x * ((κ.transitionMatrix ^ Nat.dist r s) *ᵥ g) x := by
    rcases le_total r s with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hπ.integral_mul_markovChainLaw_add, Nat.dist_eq_sub_of_le h, Nat.add_sub_cancel_left]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.dist_eq_sub_of_le_right h, Nat.add_sub_cancel_left,
        ← hπ.integral_mul_markovChainLaw_add]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint r s]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_finsetSum _ fun s _ => hint r s]
  exact Finset.sum_congr rfl fun s _ => hcorr r s

omit [Fintype S] [DecidableEq S] in
/-- *Centred sums of a function of variance zero.* If $`\operatorname{Var}_{\pi} f = 0` for an
invariant finite measure {lean}`π`, then the chain started from {lean}`π` satisfies
$`E[(\Sigma_{s < t} (f (X s) - E_{\pi} f))^2] = 0`. -/
theorem Invariant.integral_sq_sum_markovChainLaw_eq_zero_of_variance_eq_zero [Finite S]
    (hπ : κ.Invariant π) {f : S → ℝ} (hf : Var[f; π] = 0) (t : ℕ) :
    ∫ ω, (∑ s ∈ range t, (f (ω s) - ∫ x, f x ∂π)) ^ 2 ∂markovChainLaw π κ = 0 := by
  classical
  have := Fintype.ofFinite S
  -- `f` equals its mean at every atom of `π`.
  have hae := ae_iff_of_countable.1 (ae_eq_integral_of_variance_eq_zero MemLp.of_discrete hf)
  have hzero (y : S) : π.real {y} * (f y - ∫ x, f x ∂π) = 0 := by
    by_cases hy : π {y} = 0
    · rw [measureReal_def, hy, ENNReal.toReal_zero, zero_mul]
    · rw [hae y hy, sub_self, mul_zero]
  rw [hπ.integral_sq_sum_markovChainLaw (fun y => f y - ∫ x, f x ∂π)]
  simp [hzero]

end Correlation

/-! ### The spectral bound for the stationary chain -/

section Spectral

omit [IsMarkovKernel κ] in
/-- For a complete family {lean}`φ` of eigenvectors of the symmetrized transition matrix of a kernel
reversible for {lean}`π` ($`\Sigma_j \varphi j z \varphi j y = [z = y]`), with eigenvalues
{lean}`l`, the correlation $`\langle g, P^k g\rangle_{\pi}` is $`\Sigma_j (c j)^2 (l j)^k`, where
$`c(j) = \Sigma_x \varphi(j, x) \sqrt{\pi\{x\}} g(x)` are the coordinates of $`\sqrt{\pi} g`. -/
private theorem sum_mul_pow_mulVec_eq_sum_sq_mul_pow [DecidableEq S] (hrev : κ.IsReversible π)
    {l : S → ℝ} {φ : S → S → ℝ} (hφ : ∀ j, κ.symmetrizedTransitionMatrix π *ᵥ φ j = l j • φ j)
    (hcompl : ∀ z y, ∑ j, φ j z * φ j y = if z = y then 1 else 0) (g : S → ℝ) (k : ℕ) :
    ∑ x, π.real {x} * g x * ((κ.transitionMatrix ^ k) *ᵥ g) x =
      ∑ j, (∑ x, φ j x * (√(π.real {x}) * g x)) ^ 2 * l j ^ k := by
  set h : S → ℝ := fun x => √(π.real {x}) * g x with hh
  obtain ⟨c, hc⟩ : ∃ c : S → ℝ, ∀ j, ∑ x, φ j x * h x = c j := ⟨_, fun _ => rfl⟩
  -- By completeness `h = Σ_j c j φ j`, and `A ^ k` acts on `φ j` by `l j ^ k`.
  have hsum : h = ∑ j, c j • φ j := by
    funext y
    calc h y = ∑ x, h x * ∑ j, φ j x * φ j y := by simp [hcompl]
      _ = (∑ j, c j • φ j) y := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hc, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
  have hpow (j : S) : (κ.symmetrizedTransitionMatrix π ^ k) *ᵥ φ j = l j ^ k • φ j :=
    Matrix.pow_mulVec_eq_pow_smul (hφ j) k
  -- `⟨g, P ^ k g⟩_π = ⟨h, A ^ k h⟩`, since `A ^ k` intertwines `P ^ k` with `√π`.
  calc ∑ x, π.real {x} * g x * ((κ.transitionMatrix ^ k) *ᵥ g) x
      = ∑ x, h x * ((κ.symmetrizedTransitionMatrix π ^ k) *ᵥ h) x := by
        rw [hh, hrev.symmetrizedTransitionMatrix_pow_mulVec_sqrt_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Real.mul_self_sqrt (measureReal_nonneg (μ := π) (s := {x}))]
        ring
    _ = ∑ j, c j * l j ^ k * ∑ x, φ j x * h x := by
        have hAk : (κ.symmetrizedTransitionMatrix π ^ k) *ᵥ h =
            fun y => ∑ j, c j * l j ^ k * φ j y := by
          rw [hsum, Matrix.mulVec_sum]
          funext y
          simp only [Matrix.mulVec_smul, hpow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hAk]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ j, (∑ x, φ j x * (√(π.real {x}) * g x)) ^ 2 * l j ^ k :=
        Finset.sum_congr rfl fun j _ => by rw [hc]; ring

variable [IsProbabilityMeasure π]

/-- An eigenvector {lean}`φ` of the symmetrized transition matrix of a kernel reversible for
{lean}`π`, orthogonal to $`\sqrt{\pi}`, gives the function $`u = \varphi / \sqrt{\pi}` of
{lean}`π`-mean zero, of variance $`N = \Sigma_x \pi\{x\} (u(x))^2` and of Dirichlet form
$`(1 - \mu) N`. -/
private theorem variance_eq_and_dirichletForm_eq (hrev : κ.IsReversible π) {φ : S → ℝ} {μ : ℝ}
    (hφ : κ.symmetrizedTransitionMatrix π *ᵥ φ = μ • φ) (horth : ∑ x, φ x * √(π.real {x}) = 0) :
    Var[fun x => φ x / √(π.real {x}); π] = ∑ x, π.real {x} * (φ x / √(π.real {x})) ^ 2 ∧
      κ.dirichletForm π (fun x => φ x / √(π.real {x})) =
        (1 - μ) * ∑ x, π.real {x} * (φ x / √(π.real {x})) ^ 2 := by
  set u : S → ℝ := fun x => φ x / √(π.real {x})
  have hmean : ∫ x, u x ∂π = 0 := by
    rw [integral_fintype Integrable.of_finite, ← horth]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_eq_mul, mul_div_left_comm, Real.div_sqrt]
  -- The eigenvalue equation `A φ = μ φ` reads `√(π {x}) (P u) x = μ φ x`.
  have hPu (x : S) :
      u x * (κ.transitionMatrix *ᵥ u) x * π.real {x} = μ * (π.real {x} * u x ^ 2) := by
    have h := congrFun hφ x
    rw [symmetrizedTransitionMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
    rcases eq_or_ne √(π.real {x}) 0 with h0 | h0
    · simp [u, h0]
    · simp only [u] at h ⊢
      have hπ : π.real {x} = √(π.real {x}) * √(π.real {x}) :=
        (Real.mul_self_sqrt measureReal_nonneg).symm
      generalize √(π.real {x}) = a at h h0 hπ ⊢
      rw [hπ]
      field_simp
      linear_combination φ x * h
  refine ⟨?_, ?_⟩
  · rw [TauCeti.variance_fintype, hmean]
    simp only [sub_zero, u]
  · rw [hrev.invariant.dirichletForm_eq_sum_sub_sum_mulVec, Finset.sum_congr rfl fun x _ => hPu x,
      ← Finset.mul_sum, sub_mul, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring

/-- The contribution of one eigenvector to the correlation sums: if {lean}`φ` is an eigenvector of
the symmetrized transition matrix for {lean}`μ`, orthogonal to $`\sqrt{\pi}`, and
$`c = \Sigma_x \varphi(x) \sqrt{\pi\{x\}} g(x)`, then
$`\gamma c^2 \Sigma_{r, s < t} \mu^{|r - s|} \le 2 t c^2`. -/
private theorem spectralGap_mul_sq_mul_sum_sum_pow_le (hrev : κ.IsReversible π) {φ : S → ℝ}
    {μ : ℝ} (hφ : κ.symmetrizedTransitionMatrix π *ᵥ φ = μ • φ)
    (horth : ∑ x, φ x * √(π.real {x}) = 0) (g : S → ℝ) (t : ℕ) :
    κ.spectralGap π * ((∑ x, φ x * (√(π.real {x}) * g x)) ^ 2 *
        ∑ r ∈ range t, ∑ s ∈ range t, μ ^ Nat.dist r s) ≤
      2 * t * (∑ x, φ x * (√(π.real {x}) * g x)) ^ 2 := by
  obtain ⟨hvar, hdir⟩ := variance_eq_and_dirichletForm_eq hrev hφ horth
  set c := ∑ x, φ x * (√(π.real {x}) * g x)
  set N := ∑ x, π.real {x} * (φ x / √(π.real {x})) ^ 2
  have hN : 0 ≤ N := Finset.sum_nonneg fun x _ => by positivity
  rcases hN.eq_or_lt with hN0 | hNpos
  · -- If `φ` vanishes on the support of `π`, then `c = 0`.
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by positivity).1 hN0.symm
    have hc : c = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rcases eq_or_ne √(π.real {x}) 0 with h0 | h0
      · rw [h0, zero_mul, mul_zero]
      · have hπ : π.real {x} ≠ 0 := (Real.sqrt_ne_zero'.1 h0).ne'
        have hφx : φ x = 0 := by simpa [hπ, h0] using hzero x hx
        rw [hφx, zero_mul]
    simp [hc]
  -- Otherwise `γ ≤ 1 - μ` by the Poincaré inequality, and `-1 ≤ μ`.
  have hγ : κ.spectralGap π ≤ 1 - μ := by
    have := spectralGap_mul_variance_le_dirichletForm (κ := κ) (π := π)
      (fun x => φ x / √(π.real {x}))
    rw [hvar, hdir] at this
    exact le_of_mul_le_mul_right this hNpos
  have hge : -1 ≤ μ := by
    have := hrev.invariant.dirichletForm_le_two_mul_variance fun x => φ x / √(π.real {x})
    rw [hvar, hdir] at this
    nlinarith
  have hsum : (1 - μ) * ∑ r ∈ range t, ∑ s ∈ range t, μ ^ Nat.dist r s ≤ 2 * t := by
    rw [Finset.mul_sum]
    calc ∑ r ∈ range t, (1 - μ) * ∑ s ∈ range t, μ ^ Nat.dist r s
        ≤ ∑ _r ∈ range t, (2 : ℝ) := Finset.sum_le_sum fun r _ =>
          TauCeti.one_sub_mul_sum_pow_dist_le_two hge r t
      _ = 2 * t := by rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_comm]
  have hγS : κ.spectralGap π * ∑ r ∈ range t, ∑ s ∈ range t, μ ^ Nat.dist r s ≤ 2 * t := by
    rcases le_or_gt 0 (∑ r ∈ range t, ∑ s ∈ range t, μ ^ Nat.dist r s) with hS | hS
    · exact (mul_le_mul_of_nonneg_right hγ hS).trans hsum
    · exact (mul_nonpos_of_nonneg_of_nonpos spectralGap_nonneg hS.le).trans (by positivity)
  calc κ.spectralGap π * (c ^ 2 * ∑ r ∈ range t, ∑ s ∈ range t, μ ^ Nat.dist r s)
      = c ^ 2 * (κ.spectralGap π * ∑ r ∈ range t, ∑ s ∈ range t, μ ^ Nat.dist r s) := by ring
    _ ≤ c ^ 2 * (2 * t) := mul_le_mul_of_nonneg_left hγS (sq_nonneg _)
    _ = 2 * t * c ^ 2 := by ring

/-- *The spectral bound on correlation sums.* For a Markov kernel reversible for a probability
measure {lean}`π` and a function {lean}`g` of {lean}`π`-mean zero,
$`\gamma \Sigma_{r, s < t} \langle g, P^{|r - s|} g\rangle_{\pi} \le 2 t \langle g, g\rangle_{\pi}`.
-/
private theorem spectralGap_mul_sum_sum_le [DecidableEq S] (hrev : κ.IsReversible π) {g : S → ℝ}
    (hg : ∑ x, π.real {x} * g x = 0) (t : ℕ) :
    κ.spectralGap π * ∑ r ∈ range t, ∑ s ∈ range t,
        ∑ x, π.real {x} * g x * ((κ.transitionMatrix ^ Nat.dist r s) *ᵥ g) x ≤
      2 * t * ∑ x, π.real {x} * (g x) ^ 2 := by
  obtain ⟨l, φ, j₀, hφ, horth, hcompl, -, hφ₀⟩ :=
    hrev.exists_eigenvectors_symmetrizedTransitionMatrix
  have hcorr := sum_mul_pow_mulVec_eq_sum_sq_mul_pow hrev hφ hcompl g
  -- The coordinate of `√π g` along `φ j₀ = √π` is its `π`-mean, `0`.
  have hc₀ : ∑ x, φ j₀ x * (√(π.real {x}) * g x) = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hφ₀, ← mul_assoc, Real.mul_self_sqrt measureReal_nonneg]
  have hnorm : ∑ x, π.real {x} * (g x) ^ 2 = ∑ j, (∑ x, φ j x * (√(π.real {x}) * g x)) ^ 2 := by
    simpa [sq, mul_assoc] using hcorr 0
  calc κ.spectralGap π * ∑ r ∈ range t, ∑ s ∈ range t,
        ∑ x, π.real {x} * g x * ((κ.transitionMatrix ^ Nat.dist r s) *ᵥ g) x
      = ∑ j, κ.spectralGap π * ((∑ x, φ j x * (√(π.real {x}) * g x)) ^ 2 *
          ∑ r ∈ range t, ∑ s ∈ range t, l j ^ Nat.dist r s) := by
        simp only [hcorr, Finset.mul_sum]
        exact (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans Finset.sum_comm
    _ ≤ ∑ j, 2 * t * (∑ x, φ j x * (√(π.real {x}) * g x)) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rcases eq_or_ne j j₀ with rfl | hj
        · simp [hc₀]
        refine spectralGap_mul_sq_mul_sum_sum_pow_le hrev (hφ j) ?_ g t
        simpa [hφ₀, hj] using horth j j₀
    _ = 2 * t * ∑ x, π.real {x} * (g x) ^ 2 := by rw [hnorm, Finset.mul_sum]

/-- *Second moment of a centred sum along a reversible chain* (Levin–Peres, Lemma 12.22). For a
Markov kernel reversible for a probability measure {lean}`π` with spectral gap $`\gamma`, the chain
started from {lean}`π` satisfies
$`\gamma E[(\Sigma_{s < t} (f(X(s)) - E_{\pi} f))^2] \le 2 t \operatorname{Var}_{\pi} f`. -/
theorem IsReversible.spectralGap_mul_integral_sq_sum_le (hrev : κ.IsReversible π) (f : S → ℝ)
    (t : ℕ) :
    κ.spectralGap π * ∫ ω, (∑ s ∈ range t, (f (ω s) - ∫ x, f x ∂π)) ^ 2 ∂markovChainLaw π κ ≤
      2 * t * Var[f; π] := by
  classical
  set g : S → ℝ := fun x => f x - ∫ y, f y ∂π
  have hg : ∑ x, π.real {x} * g x = 0 := TauCeti.sum_measureReal_mul_sub_integral f
  rw [hrev.invariant.integral_sq_sum_markovChainLaw g t, TauCeti.variance_fintype]
  exact spectralGap_mul_sum_sum_le hrev hg t

end Spectral

/-! ### The error of the time average after a burn-in -/

section Deviation

variable [IsProbabilityMeasure π]

omit [Fintype S] in
/-- Markov's inequality for the square of the centred sum: for $`\eta \ge 0` and $`t \ge 1`, the
probability that the average of {lean}`f` over the first {lean}`t` steps misses $`E_{\pi} f` by
{lean}`η` or more, times $`(\eta t)^2`, is at most the second moment of
$`\Sigma_{s < t} (f(X(s)) - E_{\pi} f)`. -/
private theorem sq_mul_measureReal_timeAverage_deviation_le [Finite S] (f : S → ℝ) {η : ℝ}
    (hη : 0 ≤ η) {t : ℕ} (ht : 0 < t) :
    (η * t) ^ 2 * (markovChainLaw π κ).real
        {ω | η ≤ |(∑ s ∈ range t, f (ω s)) / t - ∫ y, f y ∂π|} ≤
      ∫ ω, (∑ s ∈ range t, (f (ω s) - ∫ y, f y ∂π)) ^ 2 ∂markovChainLaw π κ := by
  have htR : (0 : ℝ) < t := Nat.cast_pos.2 ht
  set Y : (ℕ → S) → ℝ := fun ω => ∑ s ∈ range t, (f (ω s) - ∫ y, f y ∂π)
  have hsub : {ω | η ≤ |(∑ s ∈ range t, f (ω s)) / t - ∫ y, f y ∂π|} ⊆
      {ω | (η * t) ^ 2 ≤ Y ω ^ 2} := by
    intro ω hω
    have hY : (∑ s ∈ range t, f (ω s)) / t - ∫ y, f y ∂π = Y ω / t := by
      rw [eq_div_iff htR.ne', sub_mul, div_mul_cancel₀ _ htR.ne']
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    simp only [Set.mem_ofPred_eq, hY, abs_div, abs_of_pos htR, le_div_iff₀ htR] at hω ⊢
    rw [← sq_abs (Y ω)]
    exact pow_le_pow_left₀ (by positivity) hω 2
  -- `Y ^ 2` is a function of the finitely many states `X 0, …, X (t - 1)`.
  have hYint : Integrable (fun ω => Y ω ^ 2) (markovChainLaw π κ) :=
    ((Integrable.of_finite (μ := (markovChainLaw π κ).map fun ω (i : Fin t) => ω i)
      (f := fun w : Fin t → S => (∑ i, (f (w i) - ∫ y, f y ∂π)) ^ 2)).comp_measurable
        (by fun_prop)).congr
      (Filter.Eventually.of_forall fun ω => by simp [Y, Finset.sum_range])
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _) hYint _)

/-- *Chebyshev's inequality for the stationary chain.* For a Markov kernel reversible for a
probability measure {lean}`π`, with spectral gap $`\gamma`, the chain started from {lean}`π`
satisfies
$`\gamma t \eta^2 P(|(f(X(0)) + \cdots + f(X(t - 1))) / t - E_{\pi} f| \ge \eta) \le 2 \operatorname{Var}_{\pi} f`
for every $`\eta \ge 0`. -/
theorem IsReversible.spectralGap_mul_measureReal_timeAverage_deviation_le
    (hrev : κ.IsReversible π) (f : S → ℝ) {η : ℝ} (hη : 0 ≤ η) (t : ℕ) :
    κ.spectralGap π * (t * η ^ 2) * (markovChainLaw π κ).real
        {ω | η ≤ |(∑ s ∈ range t, f (ω s)) / t - ∫ y, f y ∂π|} ≤ 2 * Var[f; π] := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have htR : (0 : ℝ) < t := Nat.cast_pos.2 ht
  refine le_of_mul_le_mul_left ?_ htR
  calc (t : ℝ) * (κ.spectralGap π * (t * η ^ 2) * (markovChainLaw π κ).real
        {ω | η ≤ |(∑ s ∈ range t, f (ω s)) / t - ∫ y, f y ∂π|})
      = κ.spectralGap π * ((η * t) ^ 2 * (markovChainLaw π κ).real
          {ω | η ≤ |(∑ s ∈ range t, f (ω s)) / t - ∫ y, f y ∂π|}) := by ring
    _ ≤ κ.spectralGap π *
          ∫ ω, (∑ s ∈ range t, (f (ω s) - ∫ y, f y ∂π)) ^ 2 ∂markovChainLaw π κ :=
        mul_le_mul_of_nonneg_left (sq_mul_measureReal_timeAverage_deviation_le f hη ht)
          spectralGap_nonneg
    _ ≤ 2 * t * Var[f; π] := hrev.spectralGap_mul_integral_sq_sum_le f t
    _ = t * (2 * Var[f; π]) := by ring

/-- *The error of a Markov chain Monte Carlo average* (Levin–Peres, Theorem 12.21). Let {lean}`κ` be
a Markov kernel reversible for a probability measure {lean}`π`, with spectral gap $`\gamma`, and let
$`\eta > 0`. After a burn-in of $`r \ge t_{\mathrm{mix}}(\varepsilon / 2)` steps, the average of
{lean}`f` over $`t \ge 1` steps misses the stationary mean $`E_{\pi} f` by {lean}`η` or more with
probability at most {lean}`ε`, from every starting state, as soon as
$`4 \operatorname{Var}_{\pi} f \le \eta^2 \varepsilon \gamma t`. -/
theorem IsReversible.measureReal_timeAverage_deviation_le (hrev : κ.IsReversible π) (f : S → ℝ)
    {η ε : ℝ} (hη : 0 < η) {r t : ℕ} (ht : 0 < t) (hr : κ.mixingTime π (ε / 2) ≤ r)
    (hlen : 4 * Var[f; π] ≤ η ^ 2 * ε * κ.spectralGap π * t) (x : S) :
    (markovChainLaw (Measure.dirac x) κ).real
      {ω | η ≤ |(∑ s ∈ range t, f (ω (r + s))) / t - ∫ y, f y ∂π|} ≤ ε := by
  set B : Set (ℕ → S) := {ω | η ≤ |(∑ s ∈ range t, f (ω s)) / t - ∫ y, f y ∂π|}
  have hB : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
  -- The tolerance is nonnegative, since the mixing time at a negative level is infinite.
  have hε : 0 ≤ ε := by
    by_contra! hε
    rw [mixingTime_eq_top_of_neg (by linarith)] at hr
    exact ENat.natCast_ne_top r (top_le_iff.1 hr)
  -- For the chain started from `π`, the event `B` has probability at most `ε / 2`.
  have hstat : (markovChainLaw π κ).real B ≤ ε / 2 := by
    rcases (spectralGap_nonneg (κ := κ) (π := π)).eq_or_lt with hγ | hγ
    · -- A zero spectral gap forces `Var_π f = 0`, and then the centred sum vanishes.
      have hvar : Var[f; π] = 0 := by
        rw [← hγ] at hlen
        exact le_antisymm (by linarith) (variance_nonneg _ _)
      have h := sq_mul_measureReal_timeAverage_deviation_le (κ := κ) (π := π) f hη.le ht
      rw [hrev.invariant.integral_sq_sum_markovChainLaw_eq_zero_of_variance_eq_zero hvar] at h
      have hpos : 0 < (η * t) ^ 2 := by positivity
      nlinarith [measureReal_nonneg (μ := markovChainLaw π κ) (s := B)]
    · have h := hrev.spectralGap_mul_measureReal_timeAverage_deviation_le f hη.le t
      have hpos : 0 < κ.spectralGap π * (t * η ^ 2) := by positivity
      refine le_of_mul_le_mul_left ?_ hpos
      nlinarith
  -- After the burn-in, the event is `B` for the shifted path, within `d(r) ≤ ε / 2` of `π`.
  have hpre : {ω : ℕ → S | η ≤ |(∑ s ∈ range t, f (ω (r + s))) / t - ∫ y, f y ∂π|} =
      (shift S)^[r] ⁻¹' B := by
    ext ω
    simp [B, add_comm r]
  have hburn :=
    abs_measureReal_preimage_shift_iterate_sub_le_tvToStationary (κ := κ) (π := π) hB x r
  have hd : κ.tvToStationary π r ≤ ε / 2 := mixingTime_le_iff.1 hr
  rw [hpre]
  linarith [(abs_le.1 hburn).2]

end Deviation

end ProbabilityTheory.Kernel
