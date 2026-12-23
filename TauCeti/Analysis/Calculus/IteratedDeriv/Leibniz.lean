/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Leibniz's rule at a zero of a power, and for continuous bilinear maps

The $`n`-th derivative of $`z \mapsto (z - a)^n \cdot h z` at $`a` is $`n! \cdot h a`: in Leibniz's
rule every other term differentiates $`(z - a)^n` fewer than $`n` times and so vanishes at $`a`. If
an analytic function $`f` factors as $`f z = (z - a)^n \cdot h z` (for instance through
{name (scope := "TauCeti.Analysis.Analytic.ExtractZeros")}`AnalyticOnNhd.exists_eq_prod_pow_smul`),
this recovers its first possibly nonzero derivative at $`a` from the value of the quotient $`h`.

More generally, multiplying by $`(z - a)^p` shifts the Taylor coefficients at $`a` up by $`p`
without changing them.

For a continuous bilinear map $`B` and functions $`f` and $`g` that are $`C^n` at a point (within a
set with unique derivatives), Leibniz's rule
$`(B(f(\cdot), g(\cdot)))^{(n)} = \sum_i \binom{n}{i} B(f^{(i)}, g^{(n-i)})` holds there. Taking
$`B` to be {name}`ContinuousLinearMap.compL` gives the rule for pointwise compositions of continuous
linear maps.

## Main results

* {forward}`TauCeti.iteratedDeriv_pow_sub_smul`: the $`n`-th derivative of
  $`z \mapsto (z - a)^p \cdot h z` at $`a` equals
  $`\operatorname{descFactorial}(n, p) \cdot \operatorname{iteratedDeriv}(n - p, h, a)`,
  unconditionally for all $`n p : \mathbb{N}` (vanishing automatically when $`n < p`).
* {forward}`TauCeti.iteratedDeriv_pow_sub_smul_iteratedDeriv`: the $`k`-th derivative of
  $`z \mapsto (z - a)^p \cdot \operatorname{iteratedDeriv}(q, h, z)` at $`a` equals
  $`\operatorname{descFactorial}(k, p) \cdot \operatorname{iteratedDeriv}(k + q - p, h, a)`,
  unconditionally for all $`k p q : \mathbb{N}`.
* {forward}`TauCeti.iteratedDeriv_pow_sub_smul_self`: the $`n = p` specialization.
* {forward}`TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul`: the $`(p + i)`-th Taylor
  coefficient of $`z \mapsto (z - a)^p \cdot h z` at $`a` is the $`i`-th Taylor coefficient of $`h`.
* {forward}`ContDiffAt.iteratedDeriv_pow_sub_smul_eq_zero` and
  {forward}`TauCeti.iteratedDeriv_prod_pow_sub_smul_eq_zero`: derivatives of order $`< m(a)` at $`a`
  vanish when a $`C^k` function is multiplied by $`(z - a)^n` or $`\prod_{b \in S} (z - b)^{m(b)}`.
* {forward}`TauCeti.iteratedDeriv_two_fun_mul`: the second-order case of Leibniz's rule,
  $`(f g)'' = f'' g + 2 f' g' + f g''` for $`f`, $`g` that are $`C^2` at $`x`.
* {forward}`TauCeti.iteratedDeriv_three_fun_mul`, {forward}`TauCeti.iteratedDeriv_four_fun_mul`: the
  third- and fourth-order cases.
* {forward}`TauCeti.iteratedDeriv_succ_id_smul`: Leibniz's rule for $`z \mapsto z \cdot h z`,
  $`(z \cdot h z)^{(n+1)} = x \cdot h^{(n+1)} + (n + 1) \cdot h^{(n)}`.
* {forward}`TauCeti.inv_factorial_smul_iteratedDeriv_succ_pow_smul`: Leibniz's rule for
  $`z \mapsto z^n \cdot h z` at order $`n + 1`,
  $`\frac{1}{n!} (z^n \cdot h(z))^{(n+1)} = \sum_{k \le n} \binom{n+1}{k+1} \frac{x^k}{k!} \cdot h^{(k+1)}`.
* {forward}`ContinuousLinearMap.iteratedDerivWithin_of_bilinear`: Leibniz's rule within a set for a
  continuous bilinear map.
* {forward}`ContinuousLinearMap.iteratedDeriv_of_bilinear`: the same rule for the plain iterated
  derivative.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {a : 𝕜}

/-- The {lean}`n`-th derivative of $`z \mapsto (z - a)^p \cdot h z` at {lean}`a` is
{lean}`n.descFactorial p • iteratedDeriv (n - p) h a`: in Leibniz's rule every term other than
$`j = p` differentiates $`(z - a)^p` the wrong number of times and vanishes at {lean}`a`. When
$`n < p`, {lean}`n.descFactorial p = 0`, so both sides vanish with no $`p \le n` hypothesis. -/
theorem iteratedDeriv_pow_sub_smul (n p : ℕ) {h : 𝕜 → E} (hh : ContDiffAt 𝕜 n h a) :
    iteratedDeriv n (fun z ↦ (z - a) ^ p • h z) a =
      n.descFactorial p • iteratedDeriv (n - p) h a := by
  have hpow (j : ℕ) : iteratedDeriv j (fun z : 𝕜 ↦ (z - a) ^ p) a =
      if j = p then (p.factorial : 𝕜) else 0 := by
    simpa only [sub_self, iteratedDeriv_fun_pow_zero, Nat.cast_ite, Nat.cast_zero] using
      congrFun (iteratedDeriv_comp_sub_const j (fun w : 𝕜 ↦ w ^ p) a) a
  have hL := iteratedDerivWithin_smul (Set.mem_univ a) uniqueDiffOn_univ (n := n)
    (f := fun z : 𝕜 ↦ (z - a) ^ p) (by fun_prop) hh.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hL
  have hfun : (fun z ↦ (z - a) ^ p • h z) = (fun z : 𝕜 ↦ (z - a) ^ p) • h := by
    ext z
    simp only [Pi.smul_apply']
  rw [hfun, hL]
  rcases lt_or_ge n p with hnp | hpn
  · rw [Nat.descFactorial_of_lt hnp, zero_smul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjp : j ≠ p := by
      have := Finset.mem_range.mp hj
      omega
    simp [hpow j, hjp]
  · rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (by omega))
      fun j _ hj ↦ by simp [hpow j, hj]]
    simp only [hpow, ↓reduceIte, Nat.cast_smul_eq_nsmul, smul_smul,
      Nat.descFactorial_eq_factorial_mul_choose, mul_comm (n.choose p)]

/-- The {lean}`k`-th derivative of
$`z \mapsto (z - a)^p \cdot \operatorname{iteratedDeriv}(q, h, z)` at {lean}`a` equals
{lean}`k.descFactorial p • iteratedDeriv (k + q - p) h a`, unconditionally for all
$`k p q : \mathbb{N}`. When $`k < p`, {lean}`k.descFactorial p = 0`, so both sides vanish
automatically. -/
theorem iteratedDeriv_pow_sub_smul_iteratedDeriv (k p q : ℕ) {h : 𝕜 → E}
    (hh : ContDiffAt 𝕜 k (iteratedDeriv q h) a) :
    iteratedDeriv k (fun z ↦ (z - a) ^ p • iteratedDeriv q h z) a =
      k.descFactorial p • iteratedDeriv (k + q - p) h a := by
  rw [iteratedDeriv_pow_sub_smul k p hh]
  rcases lt_or_ge k p with hkp | hpk
  · simp [Nat.descFactorial_of_lt hkp]
  · congr 1
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
    rw [Nat.sub_add_comm hpk]

/-- The {lean}`n`-th derivative of $`z \mapsto (z - a)^n \cdot h z` at {lean}`a` is $`n! \cdot h a`:
in Leibniz's rule every other term differentiates $`(z - a)^n` fewer than {lean}`n` times and so
vanishes at {lean}`a`. -/
theorem iteratedDeriv_pow_sub_smul_self {h : 𝕜 → E} {n : ℕ} (hh : ContDiffAt 𝕜 n h a) :
    iteratedDeriv n (fun z ↦ (z - a) ^ n • h z) a = n.factorial • h a := by
  simpa [Nat.descFactorial_self] using iteratedDeriv_pow_sub_smul n n hh

/-- *Taylor-shift invariance.* Multiplying {lean}`h` by $`(z - a)^p` shifts its Taylor coefficients
at {lean}`a` up by {lean}`p` without changing them: the $`(p + i)`-th Taylor coefficient at
{lean}`a` of $`z \mapsto (z - a)^p \cdot h z` is the {lean}`i`-th Taylor coefficient of {lean}`h`.
In Leibniz's rule only the term that differentiates $`(z - a)^p` exactly {lean}`p` times survives at
{lean}`a`. -/
theorem inv_factorial_smul_iteratedDeriv_pow_sub_smul [CharZero 𝕜] (p i : ℕ) {h : 𝕜 → E}
    (hh : ContDiffAt 𝕜 (p + i) h a) :
    ((p + i).factorial : 𝕜)⁻¹ • iteratedDeriv (p + i) (fun z ↦ (z - a) ^ p • h z) a =
      (i.factorial : 𝕜)⁻¹ • iteratedDeriv i h a := by
  rw [iteratedDeriv_pow_sub_smul (p + i) p hh, Nat.add_sub_cancel_left,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
  congr 1
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p i)
  rw [Nat.add_sub_cancel_left, mul_comm ((p + i).choose p),
    ← Nat.descFactorial_eq_factorial_mul_choose] at h
  have hd : ((p + i).descFactorial p : 𝕜) ≠ 0 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero p.factorial_ne_zero
      (Nat.choose_pos (Nat.le_add_right p i)).ne')
  rw [← h]
  push_cast
  field_simp

/-- All derivatives of order $`k < n` of $`z \mapsto (z - a)^n \cdot h z` vanish at {lean}`a`
whenever {lean}`h` is $`C^k` at {lean}`a`. -/
theorem _root_.ContDiffAt.iteratedDeriv_pow_sub_smul_eq_zero {h : 𝕜 → E} {n k : ℕ}
    (hh : ContDiffAt 𝕜 k h a) (hk : k < n) :
    iteratedDeriv k (fun z ↦ (z - a) ^ n • h z) a = 0 := by
  rw [iteratedDeriv_pow_sub_smul k n hh, Nat.descFactorial_of_lt hk, zero_smul]

/-- Multiplying a function $`C^k` at $`a \in S` by $`\prod_{b \in S} (z - b)^{m(b)}` annihilates all
derivatives of order {lean}`k < m a` at {lean}`a`. -/
theorem iteratedDeriv_prod_pow_sub_smul_eq_zero (S : Finset 𝕜) (m : 𝕜 → ℕ) {r : 𝕜 → E}
    {a : 𝕜} (ha : a ∈ S) {k : ℕ} (hra : ContDiffAt 𝕜 k r a) (hk : k < m a) :
    iteratedDeriv k (fun z ↦ (∏ b ∈ S, (z - b) ^ m b) • r z) a = 0 := by
  classical
  have hfactor : (fun z ↦ (∏ b ∈ S, (z - b) ^ m b) • r z) =
      fun z ↦ (z - a) ^ m a • ((∏ b ∈ S.erase a, (z - b) ^ m b) • r z) := by
    ext z
    rw [← Finset.mul_prod_erase S (fun b ↦ (z - b) ^ m b) ha, mul_smul]
  rw [hfactor]
  have hr' : ContDiffAt 𝕜 k (fun z ↦ (∏ b ∈ S.erase a, (z - b) ^ m b) • r z) a :=
    (by fun_prop : ContDiffAt 𝕜 k (fun z : 𝕜 ↦ ∏ b ∈ S.erase a, (z - b) ^ m b) a).smul hra
  exact hr'.iteratedDeriv_pow_sub_smul_eq_zero hk

/-- *The second-order product rule*: for {lean}`f`, {lean}`g` that are $`C^2` at {lean}`x`,
$`(f g)'' = f'' g + 2 f' g' + f g''` at {lean}`x`. -/
theorem iteratedDeriv_two_fun_mul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] {f g : 𝕜 → A}
    {x : 𝕜} (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) :
    iteratedDeriv 2 (fun t => f t * g t) x =
      iteratedDeriv 2 f x * g x + 2 * (deriv f x * deriv g x) + f x * iteratedDeriv 2 g x := by
  rw [iteratedDeriv_fun_mul hf hg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, iteratedDeriv_zero,
    iteratedDeriv_one, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, zero_add, one_mul, mul_assoc]
  abel

/-- *The third-order product rule*: for {lean}`f`, {lean}`g` that are $`C^3` at {lean}`x`,
$`(f g)''' = f''' g + 3 f'' g' + 3 f' g'' + f g'''` at {lean}`x`. -/
theorem iteratedDeriv_three_fun_mul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] {f g : 𝕜 → A}
    {x : 𝕜} (hf : ContDiffAt 𝕜 3 f x) (hg : ContDiffAt 𝕜 3 g x) :
    iteratedDeriv 3 (fun t => f t * g t) x =
      iteratedDeriv 3 f x * g x + 3 * (iteratedDeriv 2 f x * deriv g x) +
        3 * (deriv f x * iteratedDeriv 2 g x) + f x * iteratedDeriv 3 g x := by
  rw [iteratedDeriv_fun_mul hf hg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, iteratedDeriv_zero,
    iteratedDeriv_one, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, zero_add, one_mul, mul_assoc]
  norm_num [Nat.choose]
  abel

/-- *The fourth-order product rule*: for {lean}`f`, {lean}`g` that are $`C^4` at {lean}`x`,
$`(f g)^{(4)} = f^{(4)} g + 4 f''' g' + 6 f'' g'' + 4 f' g''' + f g^{(4)}` at {lean}`x`. -/
theorem iteratedDeriv_four_fun_mul {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] {f g : 𝕜 → A}
    {x : 𝕜} (hf : ContDiffAt 𝕜 4 f x) (hg : ContDiffAt 𝕜 4 g x) :
    iteratedDeriv 4 (fun t => f t * g t) x =
      iteratedDeriv 4 f x * g x + 4 * (iteratedDeriv 3 f x * deriv g x) +
        6 * (iteratedDeriv 2 f x * iteratedDeriv 2 g x) +
        4 * (deriv f x * iteratedDeriv 3 g x) + f x * iteratedDeriv 4 g x := by
  rw [iteratedDeriv_fun_mul hf hg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, iteratedDeriv_zero,
    iteratedDeriv_one, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, zero_add, one_mul, mul_assoc]
  norm_num [Nat.choose]
  abel

/-- *Leibniz's rule for multiplication by the variable*: for {lean}`h` that is $`C^{n+1}` at
{lean}`x`, $`(z \cdot h z)^{(n+1)} = x \cdot h^{(n+1)} + (n + 1) \cdot h^{(n)}` at {lean}`x`. -/
theorem iteratedDeriv_succ_id_smul (n : ℕ) {h : 𝕜 → E} {x : 𝕜}
    (hh : ContDiffAt 𝕜 (n + 1) h x) :
    iteratedDeriv (n + 1) (fun z ↦ z • h z) x =
      x • iteratedDeriv (n + 1) h x + (n + 1) • iteratedDeriv n h x := by
  have hL := iteratedDerivWithin_smul (Set.mem_univ x) uniqueDiffOn_univ (n := n + 1)
    (f := fun z : 𝕜 ↦ z) (by fun_prop) (by exact_mod_cast hh.contDiffWithinAt)
  simp only [iteratedDerivWithin_univ] at hL
  have hfun : (fun z ↦ z • h z) = (fun z : 𝕜 ↦ z) • h := by
    ext z
    simp only [Pi.smul_apply']
  -- only the terms differentiating `z` zero times and once survive
  rw [hfun, hL, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero fun i _ ↦ by simp [iteratedDeriv_fun_id]]
  simp [iteratedDeriv_fun_id, add_comm]

/-- *Leibniz's rule for multiplication by $`z^n`, in Li's normalization*: for {lean}`h` that is
$`C^{n+1}` at {lean}`x`,
$`\frac{1}{n!} (z^n \cdot h(z))^{(n+1)} = \sum_{k \le n} \binom{n+1}{k+1} \frac{x^k}{k!} \cdot h^{(k+1)}`
at {lean}`x`. The term differentiating $`z^n` more than {lean}`n` times vanishes, and {lean}`h`
itself never appears undifferentiated. -/
theorem inv_factorial_smul_iteratedDeriv_succ_pow_smul [CharZero 𝕜] (n : ℕ) {h : 𝕜 → E}
    {x : 𝕜} (hh : ContDiffAt 𝕜 (n + 1) h x) :
    (n.factorial : 𝕜)⁻¹ • iteratedDeriv (n + 1) (fun z ↦ z ^ n • h z) x =
      ∑ k ∈ Finset.range (n + 1),
        ((n + 1).choose (k + 1) * x ^ k / k.factorial : 𝕜) • iteratedDeriv (k + 1) h x := by
  have hL := iteratedDerivWithin_smul (Set.mem_univ x) uniqueDiffOn_univ (n := n + 1)
    (f := fun z : 𝕜 ↦ z ^ n) (by fun_prop) hh.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hL
  have hfun : (fun z ↦ z ^ n • h z) = (fun z : 𝕜 ↦ z ^ n) • h := by
    ext z
    simp only [Pi.smul_apply']
  -- `zⁿ` differentiated `n + 1` times vanishes
  have htop : iteratedDeriv (n + 1) (fun z : 𝕜 ↦ z ^ n) x = 0 := by
    simp [iteratedDeriv_pow]
  -- drop the term `i = n + 1`, then reindex `i = n - k`
  rw [hfun, hL, Finset.sum_range_succ, htop]
  simp only [zero_smul, smul_zero, add_zero]
  rw [← Finset.sum_range_reflect, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hi : n + 1 - 1 - k = n - k := by omega
  have hj : n + 1 - (n - k) = k + 1 := by omega
  have hc : (n + 1).choose (n - k) = (n + 1).choose (k + 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  -- `(zⁿ)⁽ⁿ⁻ᵏ⁾ = n!/k! zᵏ`
  have hd : (n.descFactorial (n - k) : 𝕜) = n.factorial / k.factorial := by
    have hk0 : (k.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hf := Nat.factorial_mul_descFactorial (Nat.sub_le n k)
    rw [Nat.sub_sub_self hkn] at hf
    rw [eq_div_iff hk0, ← hf]
    push_cast
    ring
  rw [hi, hj, hc, iteratedDeriv_pow, Nat.sub_sub_self hkn, hd]
  simp only [← Nat.cast_smul_eq_nsmul 𝕜, smul_smul]
  congr 1
  have hn0 : (n.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

end TauCeti

namespace ContinuousLinearMap

section Bilinear

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- *Leibniz's rule for a continuous bilinear map* within a set. If {lean}`f` and {lean}`g` are
$`C^n` at {lean}`x` within a set {lean}`s` with unique derivatives, the {lean}`n`-th derivative
within {lean}`s` at {lean}`x` of {lean}`fun y ↦ B (f y) (g y)` is
$`\sum_i \binom{n}{i} B(f^{(i)}(x), g^{(n-i)}(x))`. -/
theorem iteratedDerivWithin_of_bilinear (B : E →L[𝕜] F →L[𝕜] G) {s : Set 𝕜} {f : 𝕜 → E}
    {g : 𝕜 → F} {n : ℕ} {x : 𝕜} (hx : x ∈ s) (h : UniqueDiffOn 𝕜 s)
    (hf : ContDiffWithinAt 𝕜 n f s x) (hg : ContDiffWithinAt 𝕜 n g s x) :
    iteratedDerivWithin n (fun y ↦ B (f y) (g y)) s x =
      ∑ i ∈ Finset.range (n + 1),
        n.choose i • B (iteratedDerivWithin i f s x) (iteratedDerivWithin (n - i) g s x) := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    have hf' : ContDiffWithinAt 𝕜 n (derivWithin f s) s x := hf.derivWithin h le_rfl hx
    have hg' : ContDiffWithinAt 𝕜 n (derivWithin g s) s x := hg.derivWithin h le_rfl hx
    have hle : (n : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by norm_cast; omega
    -- Near `x` within `s`, the derivative of `y ↦ B (f y) (g y)` is given by the product rule.
    rw [iteratedDerivWithin_succ', Filter.EventuallyEq.iteratedDerivWithin_eq_of_nhds_insert
        (g := (fun y ↦ B (derivWithin f s y) (g y)) + fun y ↦ B (f y) (derivWithin g s y))]
    · have hB {u : 𝕜 → E} {v : 𝕜 → F} (hu : ContDiffWithinAt 𝕜 n u s x)
          (hv : ContDiffWithinAt 𝕜 n v s x) : ContDiffWithinAt 𝕜 n (fun y ↦ B (u y) (v y)) s x :=
        (B.contDiff.comp_contDiffWithinAt hu).clm_apply hv
      rw [iteratedDerivWithin_add hx h (hB hf' (hg.of_le hle)) (hB (hf.of_le hle) hg'),
        ih hf' (hg.of_le hle), ih (hf.of_le hle) hg']
      simp only [← iteratedDerivWithin_succ']
      refine Eq.trans ?_ (Finset.sum_choose_succ_nsmul
        (fun i k ↦ B (iteratedDerivWithin i f s x) (iteratedDerivWithin k g s x)) n).symm
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [show n - i + 1 = n + 1 - i by omega]
    · filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
      rw [Pi.add_apply, derivWithin_of_bilinear (hfy.differentiableWithinAt (by simp))
        (hgy.differentiableWithinAt (by simp)), add_comm]

/-- *Leibniz's rule for a continuous bilinear map.* If {lean}`f` and {lean}`g` are $`C^n` at
{lean}`x`, the {lean}`n`-th derivative at {lean}`x` of {lean}`fun y ↦ B (f y) (g y)` is
$`\sum_i \binom{n}{i} B(f^{(i)}(x), g^{(n-i)}(x))`. -/
theorem iteratedDeriv_of_bilinear (B : E →L[𝕜] F →L[𝕜] G) {f : 𝕜 → E} {g : 𝕜 → F} {n : ℕ}
    {x : 𝕜} (hf : ContDiffAt 𝕜 n f x) (hg : ContDiffAt 𝕜 n g x) :
    iteratedDeriv n (fun y ↦ B (f y) (g y)) x =
      ∑ i ∈ Finset.range (n + 1),
        n.choose i • B (iteratedDeriv i f x) (iteratedDeriv (n - i) g x) := by
  simpa only [iteratedDerivWithin_univ] using B.iteratedDerivWithin_of_bilinear (Set.mem_univ x)
    uniqueDiffOn_univ hf.contDiffWithinAt hg.contDiffWithinAt

end Bilinear

end ContinuousLinearMap
