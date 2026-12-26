/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Topology.Algebra.InfiniteSum.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# Random walks on groups: convolution powers, return probabilities and the spectral radius

A step distribution on a group $`G` is a real function $`\mu : G \to \mathbb{R}`, with arbitrary
support. The random walk with steps of law $`\mu` starts at $`1` and multiplies its position on the
left by an independent step at each time, so its position after $`n` steps has law the $`n`-th
convolution power of $`\mu` for Mathlib's discrete convolution $`\mu \star_r \nu`, whose value at
$`g` is $`\sum_a \mu(a) \nu(a^{-1} g)`
({name}`DiscreteConvolution.ringConvolution_eq_tsum_inv_mul`). This file sets up the objects through
which the walk is studied:

* {forward}`TauCeti.convPow` applied to $`\mu` and $`n`, the convolution power $`\mu^{\cdot n}`:
  the point mass at $`1` for $`n = 0`, and $`\mu \star_r \mu^{*n}` after it;
* {forward}`TauCeti.returnProb` applied to $`\mu` and $`n`, that is $`\mu^{*n}(1)`, the probability
  $`p_n` of being back at $`1` after $`n` steps;
* {forward}`TauCeti.walkSpectralRadius` applied to $`\mu`, that is
  $`\rho(\mu) = \limsup_n p_n^{1/n}`, the exponential decay rate of the return probabilities;
* {forward}`TauCeti.IsSymmetricStep` applied to $`\mu`: $`\mu` is nonnegative, has sum $`1`, and
  $`\mu g^{-1} = \mu g`.

For summable $`\mu` with sum $`m` the convolution powers satisfy
$`\mu^{*(j+n)} = \mu^{*j} \star_r \mu^{*n}` ({forward}`TauCeti.convPow_add`) and $`\mu^{\cdot n}`
has sum $`m^n` ({forward}`HasSum.convPow`). For nonnegative $`\mu` the return probabilities are then
supermultiplicative ({forward}`TauCeti.returnProb_mul_returnProb_le`) and satisfy
$`0 \le p_n \le m^n`, so that $`p_n^{1/n}` is bounded and $`0 \le \rho(\mu) \le m`
({forward}`TauCeti.walkSpectralRadius_nonneg`, {forward}`TauCeti.walkSpectralRadius_le`), and the
$`\limsup` of the even roots $`p_{2n}^{1/(2n)}` is at most $`\rho(\mu)`
({forward}`TauCeti.limsup_returnProb_two_mul_rpow_le_walkSpectralRadius`); conversely, a bound
$`r^{2n} \le K p_{2n}` for all large $`n` gives $`r \le \rho(\mu)`
({forward}`TauCeti.le_walkSpectralRadius_of_pow_le_mul_returnProb`). Moreover $`p_j^n \le p_{j n}`
({forward}`TauCeti.pow_returnProb_le_returnProb_mul`), in particular
$`p_n^{1/n} \le p_{2n}^{1/(2n)}`
({forward}`TauCeti.returnProb_rpow_inv_le_returnProb_two_mul_rpow_inv`). For symmetric $`\mu` the
convolution powers are symmetric ({forward}`TauCeti.convPow_apply_inv`), so that
$`p_{2n} = \sum_g \mu^{*n}(g)^2` ({forward}`TauCeti.returnProb_two_mul`), more generally
$`p_{j+n} = \sum_g \mu^{*j}(g)\, \mu^{*n}(g)` ({forward}`TauCeti.tsum_convPow_mul_convPow`), and
$`p_n^2 \le p_{2n}` ({forward}`TauCeti.sq_returnProb_le`); if moreover $`\mu` is nonnegative and
nonzero, then $`p_{2n} > 0` ({forward}`TauCeti.returnProb_two_mul_pos`). A symmetric step measure
has symmetric step measures as convolution powers, and spectral radius in $`[0, 1]`.

For an element $`x` of the monoid algebra {forward_lean}`MonoidAlgebra ℝ M`, whose product is
convolution of finitely supported functions, the convolution powers of the coefficient function are
the coefficient functions of the powers of $`x` ({forward}`MonoidAlgebra.convPow_coeff`), so walks
with finitely supported steps can be computed with ring powers.

## References

* R. Lyons and Y. Peres, _Probability on Trees and Networks_, Cambridge University Press, 2016,
  §6.1 and the proof of Proposition 6.6.
* H. Kesten, _Symmetric random walks on groups_, Trans. Amer. Math. Soc. 92 (1959), 336–354.
-/

public section

open Filter DiscreteConvolution
open scoped DiscreteConvolution Topology

namespace TauCeti

section Monoid

variable {M : Type*} [Monoid M]

/-! ### Convolution powers -/

/-- The convolution powers $`\mu^{\cdot n}` of a real function on a monoid: the point mass at $`1`
for $`n = 0`, and $`\mu^{*(n+1)} = \mu \star_r \mu^{*n}`. For a probability {lean}`μ`,
$`\mu^{\cdot n}` is the law of the product $`s_n \cdots s_1` of $`n` independent steps of law
{lean}`μ`. -/
noncomputable def convPow (μ : M → ℝ) : ℕ → M → ℝ
  | 0 => Set.indicator {1} 1
  | n + 1 => μ ⋆ᵣ convPow μ n

@[simp]
theorem convPow_zero (μ : M → ℝ) : convPow μ 0 = Set.indicator {1} 1 :=
  (rfl)

theorem convPow_succ' (μ : M → ℝ) (n : ℕ) : convPow μ (n + 1) = μ ⋆ᵣ convPow μ n :=
  (rfl)

@[simp]
theorem convPow_one (μ : M → ℝ) : convPow μ 1 = μ := by
  classical
  simp [convPow_succ', Set.indicator_singleton]

theorem convPow_nonneg {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g) (n : ℕ) (g : M) : 0 ≤ convPow μ n g := by
  induction n generalizing g with
  | zero => by_cases hg : g = 1 <;> simp [hg]
  | succ n ih => exact ringConvolution_nonneg h0 ih g

/-- The {lean}`n`-th convolution power of a summable function with sum {lean}`m` has sum $`m^n`. -/
theorem _root_.HasSum.convPow {μ : M → ℝ} {m : ℝ} (hμ : HasSum μ m) (n : ℕ) :
    HasSum (convPow μ n) (m ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, convPow_zero]
    have h1 : Set.indicator ({1} : Set M) (1 : M → ℝ) 1 = 1 := by simp
    exact h1 ▸ hasSum_single 1 fun b hb ↦ Set.indicator_of_notMem hb _
  | succ n ih =>
    have h := hasSum_ringConvolution (f := μ) (g := TauCeti.convPow μ n)
      (by simpa using hμ.summable.abs) (by simpa using ih.summable.abs)
    rwa [hμ.tsum_eq, ih.tsum_eq, ← pow_succ', ← convPow_succ'] at h

theorem _root_.Summable.convPow {μ : M → ℝ} (hμ : Summable μ) (n : ℕ) :
    Summable (convPow μ n) :=
  (hμ.hasSum.convPow n).summable

/-- The convolution powers of a summable function multiply:
$`\mu^{*(j+n)} = \mu^{*j} \star_r \mu^{*n}`. -/
theorem convPow_add {μ : M → ℝ} (hμ : Summable μ) (j n : ℕ) :
    convPow μ (j + n) = convPow μ j ⋆ᵣ convPow μ n := by
  induction j with
  | zero =>
    classical
    simp [Set.indicator_singleton]
  | succ j ih =>
    rw [Nat.add_right_comm, convPow_succ', ih, convPow_succ',
      ringConvolution_assoc_of_summable_norm (by simpa using hμ.abs)
        (by simpa using (hμ.convPow j).abs) (by simpa using (hμ.convPow n).abs)]

theorem convPow_succ {μ : M → ℝ} (hμ : Summable μ) (n : ℕ) :
    convPow μ (n + 1) = convPow μ n ⋆ᵣ μ := by
  rw [convPow_add hμ, convPow_one]

theorem convPow_le_pow {μ : M → ℝ} {m : ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : HasSum μ m) (n : ℕ)
    (g : M) : convPow μ n g ≤ m ^ n :=
  le_hasSum (hμ.convPow n) g fun b _ ↦ convPow_nonneg h0 n b

/-! ### Return probabilities -/

/-- The return probability $`p_n = \mu^{\cdot n}(1)` of the walk with steps of law {lean}`μ`: the
probability that $`s_n \cdots s_1 = 1` for independent steps $`s_i` of law {lean}`μ`. -/
noncomputable def returnProb (μ : M → ℝ) (n : ℕ) : ℝ :=
  convPow μ n 1

theorem returnProb_def (μ : M → ℝ) (n : ℕ) : returnProb μ n = convPow μ n 1 :=
  (rfl)

@[simp]
theorem returnProb_zero (μ : M → ℝ) : returnProb μ 0 = 1 := by
  simp [returnProb_def]

@[simp]
theorem returnProb_one (μ : M → ℝ) : returnProb μ 1 = μ 1 := by
  simp [returnProb_def]

theorem returnProb_nonneg {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g) (n : ℕ) : 0 ≤ returnProb μ n :=
  convPow_nonneg h0 n 1

theorem returnProb_le_pow {μ : M → ℝ} {m : ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : HasSum μ m) (n : ℕ) :
    returnProb μ n ≤ m ^ n :=
  convPow_le_pow h0 hμ n 1

/-- The return probabilities of a nonnegative summable function are supermultiplicative:
$`p_j p_n \le p_{j+n}`, since returning at time {lean}`j` and again {lean}`n` steps later is one way
of returning at time $`j + n`. -/
theorem returnProb_mul_returnProb_le {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ)
    (j n : ℕ) : returnProb μ j * returnProb μ n ≤ returnProb μ (j + n) := by
  rw [returnProb_def μ (j + n), convPow_add hμ, ringConvolution_apply]
  -- the term `(1, 1)` of the sum over the factorizations of `1`
  have hsum := convolutionExists_mul_of_summable_norm (f := convPow μ j) (g := convPow μ n)
    (by simpa using (hμ.convPow j).abs)
    (by simpa using (hμ.convPow n).abs) (1 : M)
  simpa [returnProb_def] using hsum.le_tsum ⟨(1, 1), mulFiber_one_mem⟩ fun ab _ ↦
    mul_nonneg (convPow_nonneg h0 j _) (convPow_nonneg h0 n _)

/-- For nonnegative summable {lean}`μ`, $`p_j^n \le p_{j n}`: returning at each of the times
$`j, 2 j, \ldots, n j` is one way of returning at time {lean}`j * n`. -/
theorem pow_returnProb_le_returnProb_mul {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ)
    (j n : ℕ) : returnProb μ j ^ n ≤ returnProb μ (j * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc returnProb μ j ^ (n + 1) ≤ returnProb μ (j * n) * returnProb μ j := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right ih (returnProb_nonneg h0 j)
      _ ≤ returnProb μ (j * (n + 1)) := by
          rw [mul_add_one]
          exact returnProb_mul_returnProb_le h0 hμ _ _

/-- For nonnegative summable {lean}`μ`, $`p_n^{1/n} \le p_{2n}^{1/(2n)}`, since $`p_n^2 \le p_{2n}`.
-/
theorem returnProb_rpow_inv_le_returnProb_two_mul_rpow_inv {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g)
    (hμ : Summable μ) (n : ℕ) :
    returnProb μ n ^ (n : ℝ)⁻¹ ≤ returnProb μ (2 * n) ^ (((2 * n : ℕ) : ℝ))⁻¹ := by
  have hp := returnProb_nonneg h0 n
  calc returnProb μ n ^ (n : ℝ)⁻¹ = (returnProb μ n ^ (2 : ℝ)) ^ (((2 * n : ℕ) : ℝ))⁻¹ := by
        rw [← Real.rpow_mul hp]
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · congr 1
          push_cast
          field_simp
    _ ≤ returnProb μ (2 * n) ^ (((2 * n : ℕ) : ℝ))⁻¹ := by
        gcongr
        rw [Real.rpow_two, sq, two_mul]
        exact returnProb_mul_returnProb_le h0 hμ n n

/-! ### The spectral radius -/

/-- The spectral radius $`\rho(\mu) = \limsup_n p_n^{1/n}` of the walk with steps of law {lean}`μ`,
the exponential decay rate of its return probabilities. It is the real {name}`limsup`, which is $`0`
for a sequence that is not bounded above; for nonnegative summable {lean}`μ` the sequence is bounded
({forward}`TauCeti.isBoundedUnder_returnProb_rpow`). -/
noncomputable def walkSpectralRadius (μ : M → ℝ) : ℝ :=
  limsup (fun n : ℕ ↦ returnProb μ n ^ (n : ℝ)⁻¹) atTop

theorem walkSpectralRadius_def (μ : M → ℝ) :
    walkSpectralRadius μ = limsup (fun n : ℕ ↦ returnProb μ n ^ (n : ℝ)⁻¹) atTop :=
  (rfl)

/-- For nonnegative {lean}`μ` with sum {lean}`m`, $`p_n^{1/n} \le m` for every $`n \ne 0`. -/
theorem returnProb_rpow_inv_le {μ : M → ℝ} {m : ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : HasSum μ m)
    {n : ℕ} (hn : n ≠ 0) : returnProb μ n ^ (n : ℝ)⁻¹ ≤ m :=
  calc returnProb μ n ^ (n : ℝ)⁻¹ ≤ (m ^ n) ^ (n : ℝ)⁻¹ := by
        gcongr
        · exact returnProb_nonneg h0 n
        · exact returnProb_le_pow h0 hμ n
    _ = m := Real.pow_rpow_inv_natCast (hμ.nonneg h0) hn

/-- For nonnegative summable {lean}`μ`, the sequence $`p_n^{1/n}` is bounded above. -/
theorem isBoundedUnder_returnProb_rpow {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ) :
    IsBoundedUnder (· ≤ ·) atTop fun n : ℕ ↦ returnProb μ n ^ (n : ℝ)⁻¹ :=
  ⟨∑' g, μ g, eventually_map.2 <| (eventually_ne_atTop 0).mono fun _ hn ↦
    returnProb_rpow_inv_le h0 hμ.hasSum hn⟩

/-- The spectral radius of a nonnegative function is nonnegative. -/
theorem walkSpectralRadius_nonneg {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g) : 0 ≤ walkSpectralRadius μ := by
  rw [walkSpectralRadius_def, limsup_eq]
  refine Real.sInf_nonneg fun a ha ↦ ?_
  obtain ⟨n, hn⟩ := ha.exists
  exact (Real.rpow_nonneg (returnProb_nonneg h0 n) _).trans hn

/-- The spectral radius of a nonnegative function is at most its total mass. -/
theorem walkSpectralRadius_le {μ : M → ℝ} {m : ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : HasSum μ m) :
    walkSpectralRadius μ ≤ m :=
  limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n ↦
      Real.rpow_nonneg (returnProb_nonneg h0 n) _)
    ((eventually_ne_atTop 0).mono fun _ hn ↦ returnProb_rpow_inv_le h0 hμ hn)

/-- For nonnegative summable {lean}`μ`, the {name}`limsup` of the even roots $`p_{2n}^{1/(2n)}` is
at most $`\rho(\mu)`, since the even times are a subsequence. -/
theorem limsup_returnProb_two_mul_rpow_le_walkSpectralRadius {μ : M → ℝ} (h0 : ∀ g, 0 ≤ μ g)
    (hμ : Summable μ) :
    limsup (fun n : ℕ ↦ returnProb μ (2 * n) ^ (((2 * n : ℕ) : ℝ)⁻¹)) atTop ≤
      walkSpectralRadius μ := by
  rw [walkSpectralRadius_def]
  exact Tendsto.limsup_comp_le_limsup (u := fun n : ℕ ↦ returnProb μ n ^ (n : ℝ)⁻¹)
    (v := fun n : ℕ ↦ 2 * n) (tendsto_id.const_mul_atTop' two_pos)
    (isCoboundedUnder_le_of_le _ fun n ↦ Real.rpow_nonneg (returnProb_nonneg h0 n) _)
    (isBoundedUnder_returnProb_rpow h0 hμ)

/-- *Lower bounds on the spectral radius.* For nonnegative summable {lean}`μ` on a monoid, if
$`r^{2n} \le K p_{2n}` for all large $`n`, then $`r \le \rho(\mu)`. -/
theorem le_walkSpectralRadius_of_pow_le_mul_returnProb {μ : M → ℝ}
    (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ) {r K : ℝ}
    (h : ∀ᶠ n in atTop, r ^ (2 * n) ≤ K * returnProb μ (2 * n)) :
    r ≤ walkSpectralRadius μ := by
  rcases lt_or_ge r 0 with hr | hr
  · exact hr.le.trans (walkSpectralRadius_nonneg h0)
  set u : ℕ → ℝ := fun n ↦ returnProb μ n ^ (n : ℝ)⁻¹
  -- with `K' = max K 1 > 0`, `K'^(-1/(2n)) r ≤ p_{2n}^(1/(2n))` for large `n`, and the left side
  -- tends to `r`
  set K' := max K 1
  have hK' : 0 < K' := lt_max_of_lt_right one_pos
  have hv : Tendsto (fun n : ℕ ↦ K'⁻¹ ^ (((2 * n : ℕ) : ℝ)⁻¹) * r) atTop (𝓝 r) := by
    have h2 : Tendsto (fun n : ℕ ↦ (((2 * n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
        (tendsto_id.const_mul_atTop' two_pos))
    have hc := (Real.continuousAt_const_rpow (a := K'⁻¹) (b := 0) (by positivity)).tendsto.comp h2
    simpa only [Real.rpow_zero, one_mul, Function.comp_def] using hc.mul_const r
  have hle : ∀ᶠ n in atTop, K'⁻¹ ^ (((2 * n : ℕ) : ℝ)⁻¹) * r ≤ u (2 * n) :=
    (h.and (eventually_gt_atTop 0)).mono fun n ⟨hn, hn0⟩ ↦ by
      have hp := returnProb_nonneg h0 (2 * n)
      rw [Real.inv_rpow hK'.le, inv_mul_le_iff₀ (by positivity)]
      calc r = (r ^ (2 * n)) ^ (((2 * n : ℕ) : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast hr (by omega)).symm
        _ ≤ (K' * returnProb μ (2 * n)) ^ (((2 * n : ℕ) : ℝ)⁻¹) := by
            gcongr
            exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
        _ = _ := Real.mul_rpow hK'.le hp
  -- `r` is at most the `limsup` along the even times, which is at most `ρ(μ)`
  calc r = limsup (fun n : ℕ ↦ K'⁻¹ ^ (((2 * n : ℕ) : ℝ)⁻¹) * r) atTop := hv.limsup_eq.symm
    _ ≤ limsup (fun n ↦ u (2 * n)) atTop :=
        limsup_le_limsup hle hv.isCoboundedUnder_le ((tendsto_id.const_mul_atTop'
          two_pos).isBoundedUnder_comp (isBoundedUnder_returnProb_rpow h0 hμ))
    _ ≤ walkSpectralRadius μ := limsup_returnProb_two_mul_rpow_le_walkSpectralRadius h0 hμ

end Monoid

section Group

variable {G : Type*} [Group G]

/-! ### Symmetric walks -/

/-- The convolution powers of a summable symmetric function are symmetric. -/
theorem convPow_apply_inv {μ : G → ℝ} (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (n : ℕ)
    (g : G) : convPow μ n g⁻¹ = convPow μ n g := by
  induction n generalizing g with
  | zero => by_cases hg : g = 1 <;> simp [hg]
  | succ n ih =>
    rw [convPow_succ', ringConvolution_apply_inv]
    simp only [ih, hs]
    rw [← convPow_succ hμ, convPow_succ']

/-- For summable symmetric {lean}`μ`, the pairing of the convolution powers $`\mu^{\cdot j}` and
$`\mu^{\cdot n}` is the return probability $`p_{j+n}`. -/
theorem tsum_convPow_mul_convPow {μ : G → ℝ} (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g)
    (j n : ℕ) : ∑' g, convPow μ j g * convPow μ n g = returnProb μ (j + n) := by
  rw [returnProb_def, convPow_add hμ, ringConvolution_eq_tsum_inv_mul]
  simp [convPow_apply_inv hμ hs]

/-- For summable symmetric {lean}`μ`, the return probability at an even time is a sum of squares:
$`p_{2n} = \sum_g \mu^{*n}(g)^2`. -/
theorem returnProb_two_mul {μ : G → ℝ} (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (n : ℕ) :
    returnProb μ (2 * n) = ∑' g, convPow μ n g ^ 2 := by
  rw [two_mul, ← tsum_convPow_mul_convPow hμ hs n n]
  simp [sq]

/-- For summable symmetric {lean}`μ`, $`p_n^2 \le p_{2n}`: $`p_n^2` is the term $`g = 1` of
$`p_{2n} = \sum_g \mu^{*n}(g)^2`. -/
theorem sq_returnProb_le {μ : G → ℝ} (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (n : ℕ) :
    returnProb μ n ^ 2 ≤ returnProb μ (2 * n) := by
  rw [returnProb_two_mul hμ hs]
  exact (hμ.convPow n).sq.le_tsum 1 fun _ _ ↦ sq_nonneg _

/-- For nonnegative summable symmetric {lean}`μ` with $`\mu \ne 0`, the return probabilities at even
times are positive: $`p_2 = \sum_g \mu(g)^2 > 0` and $`p_{2n} \ge p_2^n`. -/
theorem returnProb_two_mul_pos {μ : G → ℝ} (h0 : ∀ g, 0 ≤ μ g) (hμ : Summable μ)
    (hs : ∀ g, μ g⁻¹ = μ g) (hμ0 : μ ≠ 0) (n : ℕ) : 0 < returnProb μ (2 * n) := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hμ0
  have h2 : 0 < returnProb μ (2 * 1) := by
    rw [returnProb_two_mul hμ hs, convPow_one]
    exact hμ.sq.tsum_pos (fun _ ↦ sq_nonneg _) g (pow_pos (lt_of_le_of_ne (h0 g) (Ne.symm hg)) 2)
  simpa only [mul_one] using
    (pow_pos h2 n).trans_le (pow_returnProb_le_returnProb_mul h0 hμ (2 * 1) n)

/-! ### Symmetric step measures -/

/-- A symmetric step measure on a group: a nonnegative function {lean}`μ` with sum $`1` and
$`\mu g^{-1} = \mu g` for every $`g`, the law of the steps of a symmetric random walk. -/
structure IsSymmetricStep (μ : G → ℝ) : Prop where
  nonneg : ∀ g, 0 ≤ μ g
  hasSum : HasSum μ 1
  apply_inv : ∀ g, μ g⁻¹ = μ g

namespace IsSymmetricStep

variable {μ : G → ℝ}

theorem summable (hμ : IsSymmetricStep μ) : Summable μ :=
  hμ.hasSum.summable

/-- The convolution powers of a symmetric step measure are symmetric step measures. -/
theorem convPow (hμ : IsSymmetricStep μ) (n : ℕ) : IsSymmetricStep (convPow μ n) where
  nonneg := convPow_nonneg hμ.nonneg n
  hasSum := by simpa using hμ.hasSum.convPow n
  apply_inv := convPow_apply_inv hμ.summable hμ.apply_inv n

theorem returnProb_le_one (hμ : IsSymmetricStep μ) (n : ℕ) : returnProb μ n ≤ 1 := by
  simpa using returnProb_le_pow hμ.nonneg hμ.hasSum n

theorem walkSpectralRadius_le_one (hμ : IsSymmetricStep μ) : walkSpectralRadius μ ≤ 1 :=
  walkSpectralRadius_le hμ.nonneg hμ.hasSum

end IsSymmetricStep

end Group

end TauCeti

/-! ### Finitely supported steps -/

namespace MonoidAlgebra

open TauCeti

variable {M : Type*} [Monoid M]

/-- The convolution powers of the coefficient function of {lean}`x` are the coefficient functions of
the powers of {lean}`x`. -/
@[simp]
theorem convPow_coeff (x : MonoidAlgebra ℝ M) (n : ℕ) : convPow ⇑x.coeff n = ⇑(x ^ n).coeff := by
  induction n with
  | zero =>
    funext g
    rw [convPow_zero, pow_zero, one_def]
    by_cases hg : g = 1 <;> simp [hg]
  | succ n ih => rw [convPow_succ', ih, ringConvolution_coeff, pow_succ']

/-- The return probability of a finitely supported step distribution is the coefficient at $`1`
of a power in the monoid algebra. -/
@[simp]
theorem returnProb_coeff (x : MonoidAlgebra ℝ M) (n : ℕ) :
    returnProb ⇑x.coeff n = (x ^ n).coeff 1 := by
  rw [returnProb_def, convPow_coeff]

end MonoidAlgebra
