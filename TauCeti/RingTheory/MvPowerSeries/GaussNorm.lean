/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.GaussNorm
public import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted coefficient bounds for products, powers and substitutions of power series

Let $`R` be an ultrametric seminormed commutative ring and $`c : \sigma \to \mathbb{R}` nonnegative
radii. The weighted coefficient norms $`\|\operatorname{coeff}(n, f)\| \cdot \prod_i c_i^{n_i}` of a
multivariate power series $`f` are the terms whose supremum is Mathlib's Gauss norm
{name}`MvPowerSeries.gaussNorm` of $`f` at radii $`c`. This file bounds them for products
$`f \cdot g` and $`\prod_{i \in s} g_i`, for powers $`g^j` and for substitutions. For a series
$`g` substituted into a series $`f` in one variable: if the weighted coefficients of $`g` are at
most $`\rho` and $`\|f_j\| \rho^j \le s` for every $`j`, then those of $`f(g)` are at most $`s`.
For a family
$`a : \sigma \to \operatorname{MvPowerSeries}(\tau, R)` substituted into a series $`f` in the
variables $`\sigma`: if the weighted coefficients of each $`a(i)` at radii $`c` are at most
$`\rho i`, and those of $`f` at radii $`\rho` are at most $`s`, then those of $`f(a)` at radii $`c`
are at most $`s`.

The bounds hold coefficient by coefficient, by the ultrametric inequality applied to the coefficient
formulas. The coefficient at $`n` of a product, a power or a substitution involves only coefficients
at exponents $`m \le n`, so each bound at $`n` assumes the bounds on the inputs only at the
exponents $`m \le n`. This gives at once the forms truncated up to an exponent $`\kappa` (all
$`n \le \kappa`) and up to a total degree. For a substitution $`f(a)` the coefficient at $`n` also
involves the coefficients of $`f`: at the exponents $`d` of total degree at most that of $`n` when
the $`a(i)` have no constant term, and at the exponents $`d \le n` when each $`a(i)` is divisible by
$`X_i`. Without the divisibility the truncation below an exponent fails for $`f`: substituting
$`X_1 + X_2` for $`X_1` in $`X_1^2` gives the coefficient $`2` at $`X_1 X_2`, although every
coefficient of $`X_1^2` at an exponent below that of $`X_1 X_2` vanishes.

In Gauss-norm form: if $`g` has a Gauss norm at $`c` (its weighted coefficients are bounded), of
size at most $`\rho`, and $`f` has a Gauss norm at radius $`\rho`, then $`f(g)` has a Gauss norm at
$`c`, and $`\|f(g)\|_c \le \|f\|_{\rho}`, and likewise $`\|f(a)\|_c \le \|f\|_{\rho}` when
$`\|a i\|_c \le \rho i` for every $`i`. Unlike for restricted series, the weighted coefficients need
not tend to zero. The Gauss norm is monotone in the radii: bounded weighted coefficients at radii
$`c` stay bounded at smaller radii $`c'`, with $`\|f\|_c' \le \|f\|_c`.

## Main results

* {forward}`MvPowerSeries.norm_coeff_mul_mul_prod_le`: the weighted coefficients of $`f \cdot g` at
  $`n` are at most $`r \cdot s` when those of $`f` and $`g` at the exponents $`m \le n` are at most
  $`r` and $`s`.
* {forward}`MvPowerSeries.norm_coeff_pow_mul_prod_le`: the same for $`g^j`, with the bound
  $`\rho^j`.
* {forward}`MvPowerSeries.norm_coeff_pow_succ_mul_prod_le`: the positive-power bound without an
  assumption on $`\|1\|`.
* {forward}`MvPowerSeries.norm_coeff_pow_le_rpow_sub`: the bound for powers of a zero-constant
  series from bounds at strictly lower degrees.
* {forward}`MvPowerSeries.norm_coeff_prod_mul_prod_le`,
  {forward}`MvPowerSeries.norm_coeff_prod_pow_mul_prod_le`: the same for nonempty finite products
  $`\prod_{i \in s} g_i` and for monomials $`\prod_i a_i^{d_i}`, $`d \ne 0`.
* {forward}`PowerSeries.norm_coeff_subst_mul_prod_le`: the same for the substitution $`f(g)`.
* {forward}`PowerSeries.hasGaussNorm_subst`, {forward}`PowerSeries.gaussNorm_subst_le`: the
  Gauss-norm form.
* {forward}`MvPowerSeries.norm_coeff_subst_mul_prod_le`: the same for the substitution $`f(a)` of a
  family into a multivariate series, with the forms read up to a total degree
  ({forward}`MvPowerSeries.norm_coeff_subst_mul_prod_le_of_constantCoeff_eq_zero`) and up to an
  exponent ({forward}`MvPowerSeries.norm_coeff_subst_mul_prod_le_of_X_dvd`).
* {forward}`MvPowerSeries.hasGaussNorm_subst`, {forward}`MvPowerSeries.gaussNorm_subst_le`: its
  Gauss-norm form.
* {forward}`MvPowerSeries.HasGaussNorm.of_le`,
  {forward}`MvPowerSeries.gaussNorm_le_gaussNorm_of_le`: monotonicity in the radii.

## Provenance

{forward}`MvPowerSeries.norm_coeff_pow_mul_prod_le` and the substitution bound
{forward}`MvPowerSeries.norm_coeff_subst_mul_prod_le` (through its private core, from which
{forward}`PowerSeries.norm_coeff_subst_mul_prod_le` is derived) are adapted from
the source's power-bound lemma and the source's substitution-bound lemma (file
src/Lib/General/Algebra/SeriesBounds.lean) in grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), which treat $`\mathbb{C}_p` at radius $`1`, with
one-variable substitution and the bounds read up to a total degree; the generalisation to
ultrametric seminormed rings, to arbitrary radii, to the substitution of a family into a
multivariate series and to the truncation below an exponent (with its truncated forms
{forward}`MvPowerSeries.norm_coeff_subst_mul_prod_le_of_constantCoeff_eq_zero` and
{forward}`MvPowerSeries.norm_coeff_subst_mul_prod_le_of_X_dvd`), the product bound and the
Gauss-norm form are new here.

## References

* S. Bosch, U. Güntzer, R. Remmert, _Non-Archimedean Analysis_, §5.1.
-/

public section

namespace MvPowerSeries

variable {σ R : Type*} [SeminormedCommRing R] [IsUltrametricDist R] {c : σ → ℝ}

/-- If the weighted coefficients $`\|\operatorname{coeff}(m, f)\| \cdot \prod_i c_i^{m_i}` of
{lean}`f` are at most {lean}`r` and those of {lean}`g` at most {lean}`s` for $`m \le n`, then the
weighted coefficient of $`f \cdot g` at {lean}`n` is at most $`r \cdot s`. -/
theorem norm_coeff_mul_mul_prod_le (hc : 0 ≤ c) {f g : MvPowerSeries σ R} {n : σ →₀ ℕ}
    {r s : ℝ} (hf : ∀ m ≤ n, ‖coeff m f‖ * m.prod (c · ^ ·) ≤ r)
    (hg : ∀ m ≤ n, ‖coeff m g‖ * m.prod (c · ^ ·) ≤ s) :
    ‖coeff n (f * g)‖ * n.prod (c · ^ ·) ≤ r * s := by
  classical
  have hw (t : σ →₀ ℕ) : 0 ≤ t.prod (c · ^ ·) :=
    Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc i) _
  have hr : 0 ≤ r := (mul_nonneg (norm_nonneg _) (hw 0)).trans (hf 0 zero_le)
  rw [coeff_mul]
  -- By the ultrametric inequality one term of the sum over the antidiagonal dominates.
  obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    ⟨(n, 0), Finset.mem_antidiagonal.2 (add_zero n)⟩ fun x ↦ coeff x.1 f * coeff x.2 g
  rw [Finset.mem_antidiagonal] at hx
  have hprod : n.prod (c · ^ ·) = x.1.prod (c · ^ ·) * x.2.prod (c · ^ ·) := by
    rw [← hx, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _]
  calc ‖∑ x ∈ Finset.antidiagonal n, coeff x.1 f * coeff x.2 g‖ * n.prod (c · ^ ·)
      ≤ ‖coeff x.1 f‖ * ‖coeff x.2 g‖ * (x.1.prod (c · ^ ·) * x.2.prod (c · ^ ·)) := by
        rw [hprod]
        gcongr
        · exact mul_nonneg (hw _) (hw _)
        · exact hle.trans (norm_mul_le _ _)
    _ = (‖coeff x.1 f‖ * x.1.prod (c · ^ ·)) * (‖coeff x.2 g‖ * x.2.prod (c · ^ ·)) := by ring
    _ ≤ r * s := by
        gcongr
        · exact mul_nonneg (norm_nonneg _) (hw _)
        · exact hf _ (hx ▸ le_self_add)
        · exact hg _ (hx ▸ le_add_self)

/-- The bound of {forward}`norm_coeff_pow_mul_prod_le` for positive powers, which needs no
assumption on $`\|1\|`. -/
theorem norm_coeff_pow_succ_mul_prod_le (hc : 0 ≤ c) {g : MvPowerSeries σ R}
    {n : σ →₀ ℕ} {ρ : ℝ} (hg : ∀ m ≤ n, ‖coeff m g‖ * m.prod (c · ^ ·) ≤ ρ) (j : ℕ) :
    ‖coeff n (g ^ (j + 1))‖ * n.prod (c · ^ ·) ≤ ρ ^ (j + 1) := by
  induction j generalizing n with
  | zero => simpa using hg n le_rfl
  | succ j ih =>
    rw [pow_succ g, pow_succ ρ]
    exact norm_coeff_mul_mul_prod_le hc (fun m hm ↦ ih fun m' hm' ↦ hg m' (hm'.trans hm)) hg

/-- If $`r \le 1` and every coefficient of {lean}`g` through degree {lean}`B` has norm at most
{lean}`r`, then every coefficient of $`g^j` ($`j \ne 0`) through degree {lean}`B` has norm at most
{lean}`r`. -/
theorem norm_coeff_pow_le_of_degree_le {g : MvPowerSeries σ R} {r : ℝ}
    (hr1 : r ≤ 1) {B : ℕ} (hg : ∀ d : σ →₀ ℕ, d.degree ≤ B → ‖coeff d g‖ ≤ r) {j : ℕ}
    (hj : j ≠ 0) {d : σ →₀ ℕ} (hd : d.degree ≤ B) :
    ‖coeff d (g ^ j)‖ ≤ r := by
  have hr0 : 0 ≤ r := (norm_nonneg (coeff 0 g)).trans (hg 0 (by simp))
  rcases Nat.exists_eq_succ_of_ne_zero hj with ⟨k, rfl⟩
  have h1 := norm_coeff_pow_succ_mul_prod_le (c := fun _ : σ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) (g := g) (n := d) (ρ := r) (fun m hm ↦ by
      simpa [Finsupp.prod] using hg m ((Finsupp.degree_mono hm).trans hd)) k
  exact (by simpa [Finsupp.prod] using h1 : ‖coeff d (g ^ (k + 1))‖ ≤ r ^ (k + 1)).trans
    (pow_le_of_le_one hr0 hr1 (Nat.succ_ne_zero k))

/-- In a power of exponent $`k \ge 2` of a series without constant term, only coefficients
of degree below {lean}`n.degree` contribute. Bounds $`r^{d - 1}` on those coefficients give
the bound {lean}`r ^ (n.degree - k)` on the coefficient of the power. -/
theorem norm_coeff_pow_le_rpow_sub
    {f : MvPowerSeries σ R} (hf₀ : constantCoeff f = 0) {r : ℝ} (hr : 0 < r) (n : σ →₀ ℕ)
    {k : ℕ} (hk : 2 ≤ k)
    (hf : ∀ t : σ →₀ ℕ, t.degree < n.degree → t ≠ 0 →
      ‖coeff t f‖ ≤ r ^ ((t.degree : ℝ) - 1)) :
    ‖coeff n (f ^ k)‖ ≤ r ^ ((n.degree : ℝ) - k) := by
  let f' : MvPowerSeries σ R := fun t ↦ if t.degree < n.degree then coeff t f else 0
  have hcoeff (t : σ →₀ ℕ) : coeff t f' = if t.degree < n.degree then coeff t f else 0 :=
    coeff_apply f' t
  have hf'₀ : constantCoeff f' = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hcoeff]
    simp [hf₀]
  have hdiff : (n.degree : ℕ∞) ≤ (f - f').order := by
    refine nat_le_order fun t ht ↦ ?_
    rw [map_sub, hcoeff, ite_eq_left ht, sub_self]
  have hlt : (n.degree : ℕ∞) < ((n.degree + k - 1 : ℕ) : ℕ∞) := by
    exact_mod_cast (by omega : n.degree < n.degree + k - 1)
  have h := coeff_eq_of_lt_order_sub (d := n) (hlt.trans_le (le_order_pow_sub_pow hf₀ hf'₀ hdiff))
  have hscale (d j : ℕ) : (r⁻¹) ^ j / (r⁻¹) ^ d = r ^ ((d : ℝ) - j) := by
    rw [inv_pow, inv_pow, inv_div_inv, Real.rpow_sub_natCast hr.ne', Real.rpow_natCast]
  have hweight (t : σ →₀ ℕ) : t.prod ((fun _ ↦ r⁻¹) · ^ ·) = (r⁻¹) ^ t.degree := by
    simp only [Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]
  have hbound (t : σ →₀ ℕ) : ‖coeff t f'‖ * (r⁻¹) ^ t.degree ≤ r⁻¹ := by
    by_cases ht : t = 0
    · simp [ht, hf'₀, hr.le]
    rw [hcoeff]
    split_ifs with ht'
    · apply (le_div_iff₀ (pow_pos (inv_pos.mpr hr) _)).mp
      have hone : r⁻¹ / (r⁻¹) ^ t.degree = r ^ ((t.degree : ℝ) - 1) := by
        simpa only [pow_one, Nat.cast_one] using hscale t.degree 1
      rw [hone]
      exact hf t ht' ht
    · simp [hr.le]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hpow := norm_coeff_pow_succ_mul_prod_le (c := fun _ ↦ r⁻¹) (fun _ ↦ inv_nonneg.mpr hr.le)
    (n := n) (g := f') (fun t _ ↦ by simpa only [hweight] using hbound t) j
  rw [h, ← hscale n.degree (j + 1)]
  exact (le_div_iff₀ (pow_pos (inv_pos.mpr hr) n.degree)).mpr
    (by simpa only [hweight] using hpow)

/-- If the weighted coefficients $`\|\operatorname{coeff}(m, g)\| \cdot \prod_i c_i^{m_i}` of
{lean}`g` are at most {lean}`ρ` for $`m \le n`, then the weighted coefficient of $`g^j` at {lean}`n`
is at most $`\rho^j`. -/
theorem norm_coeff_pow_mul_prod_le [NormOneClass R] (hc : 0 ≤ c) {g : MvPowerSeries σ R}
    {n : σ →₀ ℕ} {ρ : ℝ} (hg : ∀ m ≤ n, ‖coeff m g‖ * m.prod (c · ^ ·) ≤ ρ) (j : ℕ) :
    ‖coeff n (g ^ j)‖ * n.prod (c · ^ ·) ≤ ρ ^ j := by
  classical
  rcases j with _ | j
  · rw [pow_zero, pow_zero, coeff_one]
    split_ifs with h <;> simp [h]
  · exact norm_coeff_pow_succ_mul_prod_le hc hg j

/-- If, for every $`i` in a nonempty finite set {lean}`s`, the weighted coefficients
$`\|\operatorname{coeff}(m, g(i))\| \cdot \prod_j c_j^{m_j}` of $`g(i)` are at most $`\rho i` for
$`m \le n`, then the weighted coefficient of {lean}`∏ i ∈ s, g i` at {lean}`n` is at most
{lean}`∏ i ∈ s, ρ i`. -/
theorem norm_coeff_prod_mul_prod_le {ι : Type*} (hc : 0 ≤ c) {s : Finset ι} (hs : s.Nonempty)
    {g : ι → MvPowerSeries σ R} {n : σ →₀ ℕ} {ρ : ι → ℝ}
    (hg : ∀ i ∈ s, ∀ m ≤ n, ‖coeff m (g i)‖ * m.prod (c · ^ ·) ≤ ρ i) :
    ‖coeff n (∏ i ∈ s, g i)‖ * n.prod (c · ^ ·) ≤ ∏ i ∈ s, ρ i := by
  induction hs using Finset.Nonempty.cons_induction generalizing n with
  | singleton i => simpa using hg i (Finset.mem_singleton_self i) n le_rfl
  | cons i s _ _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact norm_coeff_mul_mul_prod_le hc (hg i (Finset.mem_cons_self i s)) fun m hm ↦
      ih fun j hj m' hm' ↦ hg j (Finset.mem_cons_of_mem hj) m' (hm'.trans hm)

/-- If the weighted coefficients $`\|\operatorname{coeff}(m, a(i))\| \cdot \prod_j c_j^{m_j}` of
$`a(i)` are at most $`\rho i` for $`m \le n` and every $`i` in the support of $`d \ne 0`, then the
weighted coefficient of the monomial $`\prod_i a(i)^{d_i}` at {lean}`n` is at most
$`\prod_i \rho(i)^{d_i}`. -/
theorem norm_coeff_prod_pow_mul_prod_le {ι : Type*} (hc : 0 ≤ c) {a : ι → MvPowerSeries σ R}
    {d : ι →₀ ℕ} (hd : d ≠ 0) {n : σ →₀ ℕ} {ρ : ι → ℝ}
    (ha : ∀ i ∈ d.support, ∀ m ≤ n, ‖coeff m (a i)‖ * m.prod (c · ^ ·) ≤ ρ i) :
    ‖coeff n (d.prod fun i e ↦ a i ^ e)‖ * n.prod (c · ^ ·) ≤ d.prod (ρ · ^ ·) := by
  refine norm_coeff_prod_mul_prod_le hc (Finsupp.support_nonempty_iff.2 hd) fun i hi m hm ↦ ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 hi)
  rw [hk]
  exact norm_coeff_pow_succ_mul_prod_le hc (fun m' hm' ↦ ha i hi m' (hm'.trans hm)) k

end MvPowerSeries

/-! ### Change of radii -/

namespace MvPowerSeries

variable {σ S : Type*} [Semiring S] {v : S → ℝ} {c c' : σ → ℝ} {f : MvPowerSeries σ S}

/-- Shrinking the radii decreases each weighted coefficient. -/
private theorem mul_prod_pow_le_mul_prod_pow (hv : ∀ x, 0 ≤ v x) (hc' : 0 ≤ c') (hcc' : c' ≤ c)
    (t : σ →₀ ℕ) : v (coeff t f) * t.prod (c' · ^ ·) ≤ v (coeff t f) * t.prod (c · ^ ·) :=
  mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (hc' i) _)
    fun i _ ↦ pow_le_pow_left₀ (hc' i) (hcc' i) _) (hv _)

/-- Bounded nonnegative weighted coefficients at radii {lean}`c` remain bounded at all radii
$`0 \le c' \le c`. -/
theorem HasGaussNorm.of_le (hf : HasGaussNorm v c f) (hv : ∀ x, 0 ≤ v x) (hc' : 0 ≤ c')
    (hcc' : c' ≤ c) : HasGaussNorm v c' f :=
  ⟨gaussNorm v c f, Set.forall_mem_range.2 fun t ↦
    (mul_prod_pow_le_mul_prod_pow hv hc' hcc' t).trans (le_gaussNorm v c f hf t)⟩

/-- *The Gauss norm is monotone in the radii*: if the weighted coefficients of {lean}`f` at radii
{lean}`c` are bounded, the Gauss norm at radii $`0 \le c' \le c` is at most the one at {lean}`c`. -/
theorem gaussNorm_le_gaussNorm_of_le (hv : ∀ x, 0 ≤ v x) (hc' : 0 ≤ c') (hcc' : c' ≤ c)
    (hf : HasGaussNorm v c f) : gaussNorm v c' f ≤ gaussNorm v c f :=
  ciSup_le fun t ↦ (mul_prod_pow_le_mul_prod_pow hv hc' hcc' t).trans (le_gaussNorm v c f hf t)

end MvPowerSeries

/-! ### Substitution into a multivariate power series -/

namespace MvPowerSeries

variable {σ τ R : Type*} [SeminormedCommRing R] [IsUltrametricDist R] {c : τ → ℝ} {ρ : σ → ℝ}

/-- The substitution bound with the bound on {lean}`f` asked only at the exponents $`d` whose
monomial $`\prod_i a(i)^{d_i}` has a nonzero coefficient at {lean}`n`, the only ones contributing to
$`f(a)` there. -/
private theorem norm_coeff_subst_mul_prod_le_of_coeff_ne_zero (hc : 0 ≤ c)
    {a : σ → MvPowerSeries τ R} (ha : HasSubst a) {n : τ →₀ ℕ} {s : ℝ} (hs : 0 ≤ s)
    (han : ∀ i, ∀ m ≤ n, ‖coeff m (a i)‖ * m.prod (c · ^ ·) ≤ ρ i) {f : MvPowerSeries σ R}
    (hf : ∀ d, coeff n (d.prod fun i e ↦ a i ^ e) ≠ 0 → ‖coeff d f‖ * d.prod (ρ · ^ ·) ≤ s) :
    ‖coeff n (subst a f)‖ * n.prod (c · ^ ·) ≤ s := by
  classical
  have hw : 0 ≤ n.prod (c · ^ ·) := Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc i) _
  rw [coeff_subst ha]
  -- The bound is preserved by sums, by the ultrametric inequality, and holds for each term.
  refine finsum_induction (fun x ↦ ‖x‖ * n.prod (c · ^ ·) ≤ s) (by simpa using hs)
    (fun x y hx hy ↦ ?_) fun d ↦ ?_
  · grw [IsUltrametricDist.norm_add_le_max, max_mul_of_nonneg _ _ hw]
    exact max_le hx hy
  by_cases hd : coeff n (d.prod fun i e ↦ a i ^ e) = 0
  · simpa [hd] using hs
  rcases eq_or_ne d 0 with rfl | hd0
  · obtain rfl : n = 0 := by
      by_contra hn
      simp [coeff_one, hn] at hd
    simpa using hf 0 hd
  · grw [smul_eq_mul, norm_mul_le, mul_assoc,
      norm_coeff_prod_pow_mul_prod_le hc hd0 fun i _ ↦ han i]
    exact hf d hd

/-- *Substitution at weighted radii.* Let {lean}`a : σ → MvPowerSeries τ R` be substitutable, with
the weighted coefficients $`\|\operatorname{coeff}(m, a(i))\| \cdot \prod_j c_j^{m_j}` of each
$`a(i)` at most $`\rho i` for $`m \le n`, and let the weighted coefficients
$`\|\operatorname{coeff}(d, f)\| \cdot \prod_i \rho_i^{d_i}` of {lean}`f` be at most {lean}`s`. Then
the weighted coefficient of $`f(a)` at {lean}`n` is at most {lean}`s`. -/
theorem norm_coeff_subst_mul_prod_le (hc : 0 ≤ c) {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    {n : τ →₀ ℕ} {s : ℝ} (han : ∀ i, ∀ m ≤ n, ‖coeff m (a i)‖ * m.prod (c · ^ ·) ≤ ρ i)
    {f : MvPowerSeries σ R} (hf : ∀ d, ‖coeff d f‖ * d.prod (ρ · ^ ·) ≤ s) :
    ‖coeff n (subst a f)‖ * n.prod (c · ^ ·) ≤ s :=
  norm_coeff_subst_mul_prod_le_of_coeff_ne_zero hc ha
    ((norm_nonneg _).trans (by simpa using hf 0)) han fun d _ ↦ hf d

/-- The substitution bound read up to a total degree: if the series $`a(i)` have no constant term,
the bound on {lean}`f` is needed only at the exponents $`d` of total degree at most that of
{lean}`n`.
-/
theorem norm_coeff_subst_mul_prod_le_of_constantCoeff_eq_zero (hc : 0 ≤ c)
    {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (ha₀ : ∀ i, constantCoeff (a i) = 0)
    {n : τ →₀ ℕ} {s : ℝ} (han : ∀ i, ∀ m ≤ n, ‖coeff m (a i)‖ * m.prod (c · ^ ·) ≤ ρ i)
    {f : MvPowerSeries σ R} (hf : ∀ d, d.degree ≤ n.degree → ‖coeff d f‖ * d.prod (ρ · ^ ·) ≤ s) :
    ‖coeff n (subst a f)‖ * n.prod (c · ^ ·) ≤ s := by
  refine norm_coeff_subst_mul_prod_le_of_coeff_ne_zero hc ha
    ((norm_nonneg _).trans (by simpa using hf 0 (by simp))) han fun d hd ↦ hf d ?_
  -- The monomial `∏ᵢ (a i) ^ dᵢ` has order at least the degree of `d`.
  by_contra! hlt
  refine hd (coeff_of_lt_order ?_)
  calc (n.degree : ℕ∞) < ∑ i ∈ d.support, (d i : ℕ∞) := by
        rw [← Nat.cast_sum, ← Finsupp.degree_apply]
        exact_mod_cast hlt
    _ ≤ ∑ i ∈ d.support, (a i ^ d i).order :=
        Finset.sum_le_sum fun i _ ↦ le_order_pow_of_constantCoeff_eq_zero _ (ha₀ i)
    _ ≤ (d.prod fun i e ↦ a i ^ e).order := le_order_prod _ _

/-- The substitution bound read up to an exponent: if each $`a(i)` is divisible by the variable
$`X_i`, for instance if $`a(i)` is a series in $`X_i` alone without constant term, the bounds on
{lean}`f` and on the $`a(i)` are needed only at the exponents $`d \le n` and $`m \le n`. -/
theorem norm_coeff_subst_mul_prod_le_of_X_dvd {c : σ → ℝ} (hc : 0 ≤ c)
    {a : σ → MvPowerSeries σ R} (ha : ∀ i, X i ∣ a i) {n : σ →₀ ℕ} {s : ℝ}
    (han : ∀ i, ∀ m ≤ n, ‖coeff m (a i)‖ * m.prod (c · ^ ·) ≤ ρ i)
    {f : MvPowerSeries σ R} (hf : ∀ d ≤ n, ‖coeff d f‖ * d.prod (ρ · ^ ·) ≤ s) :
    ‖coeff n (subst a f)‖ * n.prod (c · ^ ·) ≤ s := by
  classical
  refine norm_coeff_subst_mul_prod_le_of_coeff_ne_zero hc (.of_X_dvd ha)
    ((norm_nonneg _).trans (by simpa using hf 0 zero_le)) han fun d hd ↦ hf d ?_
  -- The monomial `∏ᵢ (a i) ^ dᵢ` is divisible by the monomial `∏ᵢ (X i) ^ dᵢ`.
  obtain ⟨q, hq⟩ : monomial d (1 : R) ∣ d.prod fun i e ↦ a i ^ e := by
    rw [monomial_one_eq]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow_of_dvd (ha i) _
  rw [hq, coeff_monomial_mul] at hd
  by_contra h
  simp [h] at hd

/-- If the substitutable family {lean}`a` has Gauss norms $`\|a i\|_c \le \rho i` at radii
{lean}`c`, and {lean}`f` has a Gauss norm at radii {lean}`ρ`, then $`f(a)` has a Gauss norm at
{lean}`c`. -/
theorem hasGaussNorm_subst (hc : 0 ≤ c) {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (ha' : ∀ i, HasGaussNorm norm c (a i)) (haρ : ∀ i, gaussNorm norm c (a i) ≤ ρ i)
    {f : MvPowerSeries σ R} (hf : HasGaussNorm norm ρ f) : HasGaussNorm norm c (subst a f) :=
  ⟨_, Set.forall_mem_range.2 fun _ ↦ norm_coeff_subst_mul_prod_le hc ha
    (fun i m _ ↦ (le_gaussNorm _ _ _ (ha' i) m).trans (haρ i)) (le_gaussNorm _ _ _ hf)⟩

/-- If the substitutable family {lean}`a` has Gauss norms $`\|a i\|_c \le \rho i` at radii
{lean}`c`, and {lean}`f` has a Gauss norm at radii {lean}`ρ`, then $`\|f(a)\|_c \le \|f\|_{\rho}`.
-/
theorem gaussNorm_subst_le (hc : 0 ≤ c) {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (ha' : ∀ i, HasGaussNorm norm c (a i)) (haρ : ∀ i, gaussNorm norm c (a i) ≤ ρ i)
    {f : MvPowerSeries σ R} (hf : HasGaussNorm norm ρ f) :
    gaussNorm norm c (subst a f) ≤ gaussNorm norm ρ f :=
  ciSup_le fun _ ↦ norm_coeff_subst_mul_prod_le hc ha
    (fun i m _ ↦ (le_gaussNorm _ _ _ (ha' i) m).trans (haρ i)) (le_gaussNorm _ _ _ hf)

end MvPowerSeries

namespace PowerSeries

variable {σ R : Type*} [SeminormedCommRing R] [IsUltrametricDist R] {c : σ → ℝ}

/-- Let the weighted coefficients $`\|\operatorname{coeff}(m, g)\| \cdot \prod_i c_i^{m_i}` of a
substitutable series {lean}`g` be at most {lean}`ρ` for $`m \le n`, and let $`f = \sum_j f_j X^j`
satisfy $`\|f_j\| \rho^j \le s` for every $`j`. Then the weighted coefficient of $`f(g)` at
{lean}`n` is at most {lean}`s`. -/
theorem norm_coeff_subst_mul_prod_le (hc : 0 ≤ c) {g : MvPowerSeries σ R} (hg : HasSubst g)
    {n : σ →₀ ℕ} {ρ s : ℝ} (hgn : ∀ m ≤ n, ‖MvPowerSeries.coeff m g‖ * m.prod (c · ^ ·) ≤ ρ)
    {f : R⟦X⟧} (hf : ∀ j, ‖coeff j f‖ * ρ ^ j ≤ s) :
    ‖MvPowerSeries.coeff n (f.subst g)‖ * n.prod (c · ^ ·) ≤ s := by
  rw [subst_def]
  exact MvPowerSeries.norm_coeff_subst_mul_prod_le hc hg.const (fun _ ↦ hgn) fun d ↦ by
    simpa [Finsupp.prod_unique, coeff_def rfl] using hf (d ())

/-- If {lean}`g` is substitutable and has a Gauss norm at radii {lean}`c`, of size at most
{lean}`ρ`, and {lean}`f` has a Gauss norm at radius {lean}`ρ`, then $`f(g)` has a Gauss norm at
{lean}`c`. -/
theorem hasGaussNorm_subst (hc : 0 ≤ c) {g : MvPowerSeries σ R} (hg : HasSubst g)
    (hg' : MvPowerSeries.HasGaussNorm norm c g) {ρ : ℝ}
    (hgρ : MvPowerSeries.gaussNorm norm c g ≤ ρ) {f : R⟦X⟧} (hf : f.HasGaussNorm norm ρ) :
    MvPowerSeries.HasGaussNorm norm c (f.subst g) :=
  ⟨_, Set.forall_mem_range.2 fun _ ↦ norm_coeff_subst_mul_prod_le hc hg
    (fun m _ ↦ (MvPowerSeries.le_gaussNorm _ _ _ hg' m).trans hgρ)
    (fun j ↦ le_gaussNorm _ _ _ hf j)⟩

/-- If {lean}`g` is substitutable and has a Gauss norm at radii {lean}`c`, of size at most
{lean}`ρ`, and {lean}`f` has a Gauss norm at radius {lean}`ρ`, then $`\|f(g)\|_c \le \|f\|_{\rho}`.
-/
theorem gaussNorm_subst_le (hc : 0 ≤ c) {g : MvPowerSeries σ R} (hg : HasSubst g)
    (hg' : MvPowerSeries.HasGaussNorm norm c g) {ρ : ℝ}
    (hgρ : MvPowerSeries.gaussNorm norm c g ≤ ρ) {f : R⟦X⟧} (hf : f.HasGaussNorm norm ρ) :
    MvPowerSeries.gaussNorm norm c (f.subst g) ≤ f.gaussNorm norm ρ :=
  ciSup_le fun _ ↦ norm_coeff_subst_mul_prod_le hc hg
    (fun m _ ↦ (MvPowerSeries.le_gaussNorm _ _ _ hg' m).trans hgρ)
    (fun j ↦ le_gaussNorm _ _ _ hf j)

end PowerSeries
