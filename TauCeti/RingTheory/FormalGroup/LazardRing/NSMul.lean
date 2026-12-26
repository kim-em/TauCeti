/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LazardRing.Hurewicz
-- Proof-only: primes of `ℕ` are prime in `ℤ`, and multiplication series under base change.
import Mathlib.Data.Nat.Prime.Int
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplication series of the universal formal group law modulo decomposables

Let $`[k](X) = \sum_m a_m X^m` be multiplication by $`k` on the universal formal group law over the
Lazard ring $`L`, and let $`I` be the augmentation ideal of $`L`. The coefficient $`a_m` has degree
$`2 (m - 1)`. For $`m \ge 2` it lies in $`I`, and this file computes its class in the
indecomposables $`I / I^2`, which are free over $`\mathbb{Z}` on the classes of the generators
$`x_n \in L_{2n}` ({name}`TauCeti.LazardRing.cotangentBasis`):

  $`a_{n+1} \equiv ((k^{n + 1} - k) / d_{n+1}) \cdot x_n(\operatorname{mod}(I^2))`,

where $`d_{n+1}` is $`p` if $`n + 1` is a power of a prime $`p` and $`1` otherwise
({name}`TauCeti.lazardGcd`). The class is read off with the Hurewicz homomorphism from $`L` to
$`\mathbb{Z}[b_1, b_2, \ldots]`, whose coefficient of $`b_n` is $`d_{n+1}` times the $`n`-th
coordinate in $`I / I^2`. Evaluated at $`b_n = \varepsilon`, $`\varepsilon^2 = 0`, the Hurewicz
image of the universal law is the additive law transported along $`X + \varepsilon X^{n + 1}`, on
which multiplication by $`k` is $`k X + \varepsilon (k^{n + 1} - k) X^{n + 1}`
({name}`FormalGroup.nsmulSeries_ofStrictCoeffs_single_smul_𝔾ₐ`).

For a prime $`p`, the coefficient $`v_j` of $`X^{p^j}` in the $`p`-series generates the height ideal
$`I_{j+1} = (p, v_1, \ldots, v_j)` over $`I_j`
({name (scope := "TauCeti.RingTheory.FormalGroup.Height.Ideal")}`FormalGroup.heightIdeal_succ`).
With $`k = p` and $`n + 1 = p^j` the formula reads $`v_j \equiv (p^n - 1) \cdot x_n` modulo $`I^2`,
so modulo $`p` and decomposables $`v_j \equiv -x_{p^j - 1}`: Landweber's element $`v_j` is, up to
sign, the generator $`x_{p^j - 1}` of the polynomial ring $`L / p = \mathbb{F}_p[x_1, x_2, \ldots]`
modulo decomposables. In all other degrees $`m \ge 2` the coefficient $`a_m` of the $`p`-series lies
in $`(p) + I^2`. Hence, coefficientwise, in $`(L / ((p) + I^2))[[X]]`

  $`[p](X) = -\sum_{j \ge 1} x_{p^j - 1} X^{p^j}`.

This is the input for replacing the generators $`x_{p^j - 1}` by the $`v_j`, from which the sequence
$`p, v_1, v_2, \ldots` is regular in $`L` and the ideals $`I_n` are prime, as used in Landweber's
exact functor theorem.

## Main results

* {forward}`TauCeti.LazardRing.coeff_nsmulSeries_mem_grading`: the coefficient of $`X^m` in $`[k]`
  has degree $`2 (m - 1)`.
* {forward}`TauCeti.LazardRing.coeff_nsmulSeries_mem_augmentationIdeal`: the coefficients of $`[k]`
  other than the linear one lie in the augmentation ideal.
* {forward}`TauCeti.LazardRing.coeff_single_hurewicz_coeff_nsmulSeries`: the coefficient of $`b_n`
  in the Hurewicz image of $`a_m` is $`k^m - k` if $`m = n + 1`, and $`0` otherwise.
* {forward}`TauCeti.LazardRing.toCotangent_coeff_nsmulSeries`: the class of $`a_{n+1}` in $`I / I^2`
  is $`((k^{n + 1} - k) / d_{n+1}) \cdot x_n`.
* {forward}`TauCeti.LazardRing.coeff_nsmulSeries_sub_smul_generator_mem_sq`: the same congruence in
  $`L`.
* {forward}`TauCeti.LazardRing.coeff_prime_pow_nsmulSeries_sub_smul_generator_mem_sq`:
  $`v_j \equiv (p^n - 1) \cdot x_n` modulo $`I^2`, where $`n + 1 = p^j`.
* {forward}`TauCeti.LazardRing.coeff_prime_pow_nsmulSeries_add_generator_mem`: $`v_j \equiv -x_n`
  modulo $`p` and decomposables.
* {forward}`TauCeti.LazardRing.coeff_nsmulSeries_mem_of_ne_prime_pow`: the other nonlinear
  coefficients of the $`p`-series vanish modulo $`p` and decomposables.

## References

* P. S. Landweber, _Annihilator ideals and primitive elements in complex bordism_, Illinois J.
  Math. 17 (1973), 273–284.
* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Appendix A2.1 and
  Chapter 4.
* J. F. Adams, _Stable Homotopy and Generalised Homology_, Part II, §§6–7.
-/

public section

noncomputable section

open Finsupp

namespace TauCeti.LazardRing

/-- The coefficients of multiplication by {lean}`k` on the universal formal group law, other than
the linear one, lie in the augmentation ideal: the augmentation sends $`[k](X)` to $`k X`. -/
theorem coeff_nsmulSeries_mem_augmentationIdeal (k : ℕ) {m : ℕ} (hm : m ≠ 1) :
    PowerSeries.coeff m (formalGroup.nsmulSeries k) ∈ augmentationIdeal := by
  rw [mem_augmentationIdeal, ← FormalGroup.coeff_nsmulSeries_map, map_augmentation,
    FormalGroup.nsmulSeries_𝔾ₐ]
  simp [PowerSeries.coeff_X, hm]

/-- The coefficient of $`X^m` in multiplication by {lean}`k` on the universal formal group law has
degree $`2 (m - 1)`. In particular Landweber's $`v_j`, the coefficient of $`X^{p^j}` in the
$`p`-series, has degree $`2 (p^j - 1)`. -/
theorem coeff_nsmulSeries_mem_grading (k m : ℕ) :
    PowerSeries.coeff m (formalGroup.nsmulSeries k) ∈ grading (2 * (m - 1)) :=
  FormalGroup.coeff_nsmulSeries_mem formalGroup coeff_formalGroup_mem_grading k m

/-- *The Hurewicz image of multiplication by {lean}`k`, to first order.* The coefficient of $`b_n`
in the image under the Hurewicz homomorphism of the coefficient of $`X^m` in $`[k](X)` is $`k^m - k`
when $`m = n + 1`, and $`0` otherwise. -/
theorem coeff_single_hurewicz_coeff_nsmulSeries (k m : ℕ) (n : ℕ+) :
    (hurewicz (PowerSeries.coeff m (formalGroup.nsmulSeries k))).coeff (single n 1) =
      if m = n + 1 then (k : ℤ) ^ m - k else 0 := by
  -- Evaluate at `bₙ = ε`, `bᵢ = 0` for `i ≠ n`: this reads off the coefficient of `bₙ`, and turns
  -- the Hurewicz image of the universal law into `X + Y` transported along `X + ε X^(n + 1)`.
  have hval : MvPolynomial.aeval (Pi.single n (DualNumber.eps : DualNumber ℤ))
      (hurewicz (PowerSeries.coeff m (formalGroup.nsmulSeries k))) =
      PowerSeries.coeff m ((FormalCoordinate.ofStrictCoeffs
        (Pi.single n (DualNumber.eps : DualNumber ℤ)) • FormalGroup.𝔾ₐ).nsmulSeries k) := by
    rw [← map_aeval_single_eps_comp_hurewicz, FormalGroup.coeff_nsmulSeries_map,
      RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  -- The `ε`-components: `ε (k^(n + 1) - k)` in degree `n + 1` against the coefficient of `bₙ`.
  rw [← snd_aeval_single_eps_hurewicz, hval,
    FormalGroup.nsmulSeries_ofStrictCoeffs_single_smul_𝔾ₐ n DualNumber.eps_mul_eps, map_add,
    PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  simp only [TrivSqZeroExt.snd_add, apply_ite TrivSqZeroExt.snd, TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.snd_zero, DualNumber.snd_eps]
  split_ifs with hm₁ hm₂ hm₂
  · exact absurd (hm₁.symm.trans hm₂) (by simp)
  · simp
  · subst hm₂
    simp
  · simp

/-- *The class of $`[k](X)` in the indecomposables.* The coefficient $`a_{n+1}` of $`X^{n + 1}` in
multiplication by {lean}`k` on the universal formal group law has class
$`((k^{n + 1} - k) / d_{n+1}) \cdot x_n` in $`I / I^2`, where the division is exact. -/
theorem toCotangent_coeff_nsmulSeries (k : ℕ) (n : ℕ+) :
    augmentationIdeal.toCotangent
        ⟨PowerSeries.coeff (n + 1) (formalGroup.nsmulSeries k),
          coeff_nsmulSeries_mem_augmentationIdeal k (by simp)⟩ =
      (((k : ℤ) ^ ((n : ℕ) + 1) - k) / lazardGcd ((n : ℕ) + 1)) • cotangentBasis n := by
  refine (toCotangent_eq_smul_cotangentBasis_iff_coeff_hurewicz
    (by simpa using coeff_nsmulSeries_mem_grading k (n + 1)) _ _).2 ?_
  simp only [coeff_single_hurewicz_coeff_nsmulSeries, ↓reduceIte]
  rw [Int.ediv_mul_cancel (lazardGcd_dvd_pow_succ_sub k n)]

/-- *$`[k](X)` modulo decomposables.* The coefficient of $`X^{n + 1}` in multiplication by {lean}`k`
on the universal formal group law is $`((k^{n + 1} - k) / d_{n+1}) \cdot x_n` modulo the square of
the augmentation ideal, where the division is exact. -/
theorem coeff_nsmulSeries_sub_smul_generator_mem_sq (k : ℕ) (n : ℕ+) :
    PowerSeries.coeff (n + 1) (formalGroup.nsmulSeries k) -
        (((k : ℤ) ^ ((n : ℕ) + 1) - k) / lazardGcd ((n : ℕ) + 1)) • generator n ∈
      augmentationIdeal ^ 2 := by
  have h := toCotangent_coeff_nsmulSeries k n
  rw [cotangentBasis_apply, ← map_zsmul, Ideal.toCotangent_eq] at h
  simpa using h

variable {p : ℕ} (hp : p.Prime)
include hp

/-- *Landweber's $`v_j` modulo decomposables.* For a prime {lean}`p` and $`n + 1 = p^j` with
$`j \ge 1`, the coefficient $`v_j` of $`X^{p^j}` in the {lean}`p`-series of the universal formal
group law is $`(p^n - 1) \cdot x_n` modulo the square of the augmentation ideal. -/
theorem coeff_prime_pow_nsmulSeries_sub_smul_generator_mem_sq {j : ℕ} {n : ℕ+}
    (hn : (n : ℕ) + 1 = p ^ j) :
    PowerSeries.coeff (p ^ j) (formalGroup.nsmulSeries p) - ((p : ℤ) ^ (n : ℕ) - 1) • generator n ∈
      augmentationIdeal ^ 2 := by
  -- `j ≠ 0`, since `n + 1 ≥ 2`.
  have hj : j ≠ 0 := by
    rintro rfl
    simp at hn
  have h := coeff_nsmulSeries_sub_smul_generator_mem_sq p n
  -- `d_(pʲ) = p`, and `(p^(n + 1) - p) / p = p^n - 1`.
  have hq : ((p : ℤ) ^ ((n : ℕ) + 1) - p) / lazardGcd ((n : ℕ) + 1) = (p : ℤ) ^ (n : ℕ) - 1 := by
    rw [hn, lazardGcd_prime_pow hp hj, ← hn,
      show (p : ℤ) ^ ((n : ℕ) + 1) - p = ((p : ℤ) ^ (n : ℕ) - 1) * p by ring,
      Int.mul_ediv_cancel _ (Nat.cast_ne_zero.2 hp.ne_zero)]
  rwa [hq, hn] at h

/-- *Landweber's $`v_j` is $`-x_{p^j - 1}` modulo {lean}`p` and decomposables.* For a prime
{lean}`p` and $`n + 1 = p^j` with $`j \ge 1`, the coefficient $`v_j` of $`X^{p^j}` in the
{lean}`p`-series of the universal formal group law satisfies $`v_j \equiv -x_n` modulo $`p L + I^2`.
-/
theorem coeff_prime_pow_nsmulSeries_add_generator_mem {j : ℕ} {n : ℕ+}
    (hn : (n : ℕ) + 1 = p ^ j) :
    PowerSeries.coeff (p ^ j) (formalGroup.nsmulSeries p) + generator n ∈
      Ideal.span {(p : LazardRing)} ⊔ augmentationIdeal ^ 2 := by
  -- `vⱼ + xₙ = (vⱼ - (p^n - 1) xₙ) + p (p^(n - 1) xₙ)`.
  have hp' : (p : LazardRing) ∣ ((p : ℤ) ^ (n : ℕ) : ℤ) • generator n :=
    ⟨(p : LazardRing) ^ ((n : ℕ) - 1) * generator n, by
      rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, ← mul_assoc, ← pow_succ',
        Nat.sub_add_cancel n.pos]⟩
  have h := Ideal.add_mem _
    (Ideal.mem_sup_right (coeff_prime_pow_nsmulSeries_sub_smul_generator_mem_sq hp hn))
    (Ideal.mem_sup_left (Ideal.mem_span_singleton.2 hp'))
  convert h using 1
  rw [sub_smul, one_smul]
  abel

/-- *The {lean}`p`-series modulo {lean}`p` and decomposables away from the powers of {lean}`p`.* For
a prime {lean}`p` and {lean}`m` not of the form $`p^j` with $`j \ge 1`, the coefficient of $`X^m` in
the {lean}`p`-series of the universal formal group law lies in $`p L + I^2`. -/
theorem coeff_nsmulSeries_mem_of_ne_prime_pow {m : ℕ} (hpm : ∀ j ≠ 0, m ≠ p ^ j) :
    PowerSeries.coeff m (formalGroup.nsmulSeries p) ∈
      Ideal.span {(p : LazardRing)} ⊔ augmentationIdeal ^ 2 := by
  -- The constant coefficient is `0` and the linear one is `p`.
  rcases lt_or_ge m 2 with hm | hm
  · refine Ideal.mem_sup_left ?_
    interval_cases m <;> simp
  obtain ⟨n, rfl⟩ : ∃ n : ℕ+, (n : ℕ) + 1 = m := ⟨⟨m - 1, by omega⟩, by simp; omega⟩
  set d : ℤ := ((lazardGcd ((n : ℕ) + 1) : ℕ) : ℤ)
  set c : ℤ := ((p : ℤ) ^ ((n : ℕ) + 1) - p) / d
  -- `p` is prime to `d_m`, which is `1` or a prime other than `p`, and `d_m c = p (p^n - 1)`.
  have hpd : ¬ (p : ℤ) ∣ d := by
    rw [Int.natCast_dvd_natCast, prime_dvd_lazardGcd_iff hp (by omega)]
    rintro ⟨j, hj⟩
    rcases eq_or_ne j 0 with rfl | hj₀
    · simp at hj
    · exact hpm j hj₀ hj
  have hdc : d * c = p * ((p : ℤ) ^ (n : ℕ) - 1) := by
    rw [Int.mul_ediv_cancel' (lazardGcd_dvd_pow_succ_sub p n)]
    ring
  obtain ⟨c', hc'⟩ : (p : ℤ) ∣ c :=
    ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd (hdc ▸ dvd_mul_right _ _)).resolve_left hpd
  have hp' : (p : LazardRing) ∣ c • generator n :=
    ⟨c' • generator n, by rw [hc', mul_smul, zsmul_eq_mul, Int.cast_natCast]⟩
  have h := Ideal.add_mem _
    (Ideal.mem_sup_right (coeff_nsmulSeries_sub_smul_generator_mem_sq p n))
    (Ideal.mem_sup_left (Ideal.mem_span_singleton.2 hp'))
  rwa [sub_add_cancel] at h

end TauCeti.LazardRing
