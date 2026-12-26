/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.CoordinateChange.Basic
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.Rat
import Mathlib.Data.Nat.Log
import TauCeti.Algebra.Module.Rat
import TauCeti.RingTheory.FormalGroup.BaseChange
import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Hazewinkel's logarithm

Fix a natural number $`p` (in applications a prime) and a family $`v = (v_1, v_2, \ldots)` of
elements of a $`\mathbb{Q}`-algebra $`K`. *Hazewinkel's logarithm coefficients* $`m_n = m_n(v)`
({forward}`TauCeti.hazewinkelLogCoeff`) are defined by $`m_0 = 1` and, for $`p \ne 0` and
$`n \ge 1`, the recursion

  $`p m_n = \sum_{0 \le i < n} m_i v_{n - i}^{p^i}`.

When $`p > 1`, the power series $`f(X) = \sum_n m_n X^{p^n}` ({forward}`TauCeti.hazewinkelLog`) is a
strict formal coordinate, and $`F_v(X, Y) = f^{-1}(f(X) + f(Y))`
({forward}`TauCeti.hazewinkelFormalGroup`) is a commutative formal group law with logarithm $`f`.
For $`K = \mathbb{Q}[v_1, v_2, \ldots]` and $`p` prime this is the formal group law of
Brown–Peterson theory written in Hazewinkel's generators, rationally:
$`BP_* \otimes \mathbb{Q} = \mathbb{Q}[v_1, v_2, \ldots]` with logarithm $`\sum m_n X^{p^n}`. By
Hazewinkel's functional equation lemma, applied through the second recursion below, the coefficients
of $`F_v` then lie in $`\mathbb{Z}_p[v_1, v_2, \ldots]`.

Unwinding the recursion, $`m_n` is the sum over all chains $`0 = s_0 < s_1 < \cdots < s_k = n` of
$`\prod_j v_{s_j - s_{j-1}}^{p^{s_{j-1}}} / p^k`. The defining recursion splits off the last step of
the chain; splitting off the first step instead gives, for $`p \ne 0` and $`n \ge 1`,

  $`p m_n(v) = \sum_{1 \le i \le n} v_i m_{n - i}(v^{p^i})`,

where $`v^{p^i}` is the family $`(v_1^{p^i}, v_2^{p^i}, \ldots)`
({forward}`TauCeti.natCast_mul_hazewinkelLogCoeff_succ'`). This is the form in which $`f` satisfies
Hazewinkel's functional equation $`f(X) = X + \sum_{i \ge 1} (v_i / p) (\sigma^i f)(X^{p^i})` for
the ring endomorphism $`\sigma` of $`\mathbb{Q}[v_1, v_2, \ldots]` with $`\sigma(v_i) = v_i^p`,
since $`\sigma^i(m_n(v)) = m_n(v^{p^i})` ({forward}`TauCeti.map_hazewinkelLogCoeff`).

Conversely, the recursion can be solved for $`v_n`, so the family $`v` is determined by the
coefficients $`m_n`, and every family $`(\mathcal{l}_n)` with $`\mathcal{l}_0 = 1` is the family of
Hazewinkel coefficients of some $`v`. Hence, when $`p > 1`, the formal group laws over a
$`\mathbb{Q}`-algebra whose logarithm has no terms outside the degrees $`p^n` are exactly the laws
$`F_v`, each for a unique $`v` ({forward}`TauCeti.existsUnique_eq_hazewinkelFormalGroup`). For $`p`
prime these are the $`p`-typical formal group laws over $`K`, and this is the statement that
$`\mathbb{Q}[v_1, v_2, \ldots]` carries the universal $`p`-typical formal group law over
$`\mathbb{Q}`-algebras.

The degrees $`p^n` are distinct only when $`p > 1`. The definition of
{forward}`TauCeti.hazewinkelLog` takes the coefficient of $`X^k` to be $`m_{\log_p k}` when $`k` is
a power of $`p` and $`0` otherwise, so for $`p \le 1` (where the only such $`k` is $`1`) it is the
coordinate $`X`.

## Main definitions

* {forward}`TauCeti.hazewinkelLogCoeff`: Hazewinkel's logarithm coefficients $`m_n(v)`.
* {forward}`TauCeti.hazewinkelLog`: the strict formal coordinate $`\sum_n m_n(v) X^{p^n}` (for
  $`p > 1`).
* {forward}`TauCeti.hazewinkelFormalGroup`: the formal group law with logarithm
  $`\sum_n m_n(v) X^{p^n}` (for $`p > 1`).

## Main results

* {forward}`TauCeti.natCast_mul_hazewinkelLogCoeff_succ`:
  $`p m_{n+1} = \sum_{i \le n} m_i v_{n + 1 - i}^{p^i}` for $`p \ne 0`.
* {forward}`TauCeti.natCast_mul_hazewinkelLogCoeff_succ'`:
  $`p m_{n+1}(v) = \sum_{i \le n} v_{i+1} m_{n - i}(v^{p^{i + 1}})` for $`p \ne 0`.
* {forward}`TauCeti.map_hazewinkelLogCoeff`, {forward}`TauCeti.map_hazewinkelLog`,
  {forward}`TauCeti.map_hazewinkelFormalGroup`: compatibility with ring homomorphisms.
* {forward}`TauCeti.hazewinkelLogCoeff_injective`, {forward}`TauCeti.exists_hazewinkelLogCoeff_eq`:
  the coefficients $`m_n` determine $`v`, and every family $`\mathcal{l}` with $`\mathcal{l}_0 = 1`
  occurs.
* {forward}`TauCeti.log_hazewinkelFormalGroup`: the logarithm of $`F_v` is Hazewinkel's logarithm
  $`f`.
* {forward}`TauCeti.eq_hazewinkelFormalGroup_iff`: a formal group law is $`F_v` exactly when its
  logarithm is $`f`.
* {forward}`TauCeti.existsUnique_eq_hazewinkelFormalGroup`: a formal group law whose logarithm is
  supported in the degrees $`p^n` is $`F_v` for a unique $`v`.

## References

* M. Hazewinkel, _Constructing formal groups. I. The local one dimensional case_, J. Pure Appl.
  Algebra 9 (1977), 131–149.
* {cite "hazewinkel1978"}[M. Hazewinkel, _Formal Groups and Applications_].
* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Section 4.1 and
  Appendix A2.1.
-/

public section

open PowerSeries Finset

namespace TauCeti

variable {K L : Type*} [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L]

/-! ### The logarithm coefficients -/

variable (p : ℕ) in
/-- *Hazewinkel's logarithm coefficients* $`m_n(v)` of a family $`v = (v_1, v_2, \ldots)`:
$`m_0 = 1` and $`m_{n+1} = p^{-1} \sum_{i \le n} m_i v_{n + 1 - i}^{p^i}`. -/
noncomputable def hazewinkelLogCoeff (v : ℕ+ → K) : ℕ → K
  | 0 => 1
  | n + 1 => (p : ℚ)⁻¹ • ∑ i : Fin (n + 1),
      hazewinkelLogCoeff v i * v (n - i).succPNat ^ p ^ (i : ℕ)

variable {p : ℕ} (v : ℕ+ → K)

@[simp]
theorem hazewinkelLogCoeff_zero : hazewinkelLogCoeff p v 0 = 1 := by
  rw [hazewinkelLogCoeff]

/-- The defining recursion $`m_{n+1} = p^{-1} \sum_{i \le n} m_i v_{n + 1 - i}^{p^i}`, as a sum over
a range. -/
theorem hazewinkelLogCoeff_succ (n : ℕ) :
    hazewinkelLogCoeff p v (n + 1) = (p : ℚ)⁻¹ • ∑ i ∈ range (n + 1),
      hazewinkelLogCoeff p v i * v (n - i).succPNat ^ p ^ i := by
  rw [hazewinkelLogCoeff, Fin.sum_univ_eq_sum_range
    (fun i ↦ hazewinkelLogCoeff p v i * v (n - i).succPNat ^ p ^ i)]

@[simp]
theorem hazewinkelLogCoeff_one : hazewinkelLogCoeff p v 1 = (p : ℚ)⁻¹ • v 1 := by
  simp [hazewinkelLogCoeff_succ, show Nat.succPNat 0 = 1 from PNat.eq (Nat.succPNat_coe 0)]

/-- *The recursion for Hazewinkel's logarithm coefficients*:
$`p m_{n+1} = \sum_{i \le n} m_i v_{n + 1 - i}^{p^i}`. -/
theorem natCast_mul_hazewinkelLogCoeff_succ (hp : p ≠ 0) (n : ℕ) :
    (p : K) * hazewinkelLogCoeff p v (n + 1) = ∑ i ∈ range (n + 1),
      hazewinkelLogCoeff p v i * v (n - i).succPNat ^ p ^ i := by
  rw [hazewinkelLogCoeff_succ, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ,
    ← eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hp)]

/-- In $`p m_{n+1} = \sum_i m_i v_{n + 1 - i}^{p^i}` the term $`i = 0` is $`v_{n+1}`, and the other
terms only involve $`v_1, \ldots, v_n`. -/
private theorem natCast_mul_hazewinkelLogCoeff_succ_eq_add (hp : p ≠ 0) (n : ℕ) :
    (p : K) * hazewinkelLogCoeff p v (n + 1) = v n.succPNat + ∑ i ∈ range n,
      hazewinkelLogCoeff p v (i + 1) * v (n - (i + 1)).succPNat ^ p ^ (i + 1) := by
  rw [natCast_mul_hazewinkelLogCoeff_succ v hp, sum_range_succ', add_comm]
  simp

/-- Hazewinkel's logarithm coefficients commute with ring homomorphisms of $`\mathbb{Q}`-algebras.
-/
@[simp]
theorem map_hazewinkelLogCoeff (φ : K →+* L) (n : ℕ) :
    φ (hazewinkelLogCoeff p v n) = hazewinkelLogCoeff p (φ ∘ v) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp
    · rw [hazewinkelLogCoeff_succ, hazewinkelLogCoeff_succ, map_rat_smul, map_sum]
      refine congrArg _ (sum_congr rfl fun i hi ↦ ?_)
      rw [map_mul, map_pow, ih i (by grind), Function.comp_apply]

/-- Applying the {lean}`i`-th iterate of a coefficient Frobenius lift to a logarithm
coefficient replaces each generator by its $`p^i`-th power. -/
theorem pow_apply_hazewinkelLogCoeff (σ : K →+* K) (hσ : ∀ j, σ (v j) = v j ^ p)
    (i n : ℕ) :
    (σ ^ i) (hazewinkelLogCoeff p v n) =
      hazewinkelLogCoeff p (fun j ↦ v j ^ p ^ i) n := by
  rw [map_hazewinkelLogCoeff]
  congr 1
  funext j
  simp only [Function.comp_apply]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, map_pow, hσ,
      ← pow_mul, ← pow_succ']

/-- *Hazewinkel's recursion*: $`p m_{n+1}(v) = \sum_{i \le n} v_{i+1} m_{n - i}(v^{p^{i + 1}})`,
where $`v^{p^j}` is the family $`(v_1^{p^j}, v_2^{p^j}, \ldots)`. This splits off the first step of
the chains $`0 = s_0 < \cdots < s_k = n + 1` indexing the terms of $`m_{n+1}`, while
{name}`TauCeti.natCast_mul_hazewinkelLogCoeff_succ` splits off the last one. -/
theorem natCast_mul_hazewinkelLogCoeff_succ' (hp : p ≠ 0) (n : ℕ) :
    (p : K) * hazewinkelLogCoeff p v (n + 1) = ∑ i ∈ range (n + 1),
      v i.succPNat * hazewinkelLogCoeff p (fun j ↦ v j ^ p ^ (i + 1)) (n - i) := by
  induction n using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rw [natCast_mul_hazewinkelLogCoeff_succ v hp, sum_range_succ', sum_range_succ]
    simp only [hazewinkelLogCoeff_zero, Nat.sub_zero, pow_zero, pow_one, one_mul, Nat.sub_self,
      mul_one]
    congr 1
    -- both sides are the sum of `f j l` over the pairs `j + l < n`
    set f : ℕ → ℕ → K := fun j l ↦ (p : ℚ)⁻¹ • (v j.succPNat *
      hazewinkelLogCoeff p (fun i ↦ v i ^ p ^ (j + 1)) l *
      v (n - 1 - (j + l)).succPNat ^ p ^ (j + 1 + l))
    have hl : ∀ k ∈ range n, hazewinkelLogCoeff p v (k + 1) * v (n - (k + 1)).succPNat ^ p ^ (k + 1)
        = ∑ j ∈ range (k + 1), f j (k - j) := by
      intro k hk
      -- `mₖ₊₁ = p⁻¹ (p mₖ₊₁)`, and the induction hypothesis expands `p mₖ₊₁`
      rw [← inv_natCast_smul_natCast_mul hp (hazewinkelLogCoeff p v (k + 1)),
        ih k (mem_range.1 hk) v]
      simp only [smul_mul_assoc, sum_mul, smul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjk : j + (k - j) = k := by grind
      simp only [f, hjk, show j + 1 + (k - j) = k + 1 by omega,
        show n - 1 - k = n - (k + 1) by omega]
    have hr : ∀ j ∈ range n, v j.succPNat * hazewinkelLogCoeff p (fun i ↦ v i ^ p ^ (j + 1)) (n - j)
        = ∑ l ∈ range (n - j), f j l := by
      intro j hj
      -- expand `m_(n - j)` by its defining recursion
      obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by grind⟩
      rw [hm, hazewinkelLogCoeff_succ]
      simp only [mul_smul_comm, mul_sum, smul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      simp only [f, ← pow_mul, ← pow_add, mul_assoc,
        show m - l = n - 1 - (j + l) by omega]
    rw [sum_congr rfl hl, sum_congr rfl hr, sum_range_diag_flip]

/-- *The logarithm coefficients determine the family*: if $`p \ne 0`, then $`v` is determined by
Hazewinkel's logarithm coefficients $`m_n(v)`. -/
theorem hazewinkelLogCoeff_injective (hp : p ≠ 0) :
    Function.Injective (hazewinkelLogCoeff p : (ℕ+ → K) → ℕ → K) := by
  intro v w h
  -- `vₙ₊₁ = p mₙ₊₁ - ∑ᵢ mᵢ₊₁ v_(n - i)^(p^(i + 1))` is determined by the `mᵢ` and `v₁, …, vₙ`
  have key : ∀ n : ℕ, v n.succPNat = w n.succPNat := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hv := natCast_mul_hazewinkelLogCoeff_succ_eq_add v hp n
      rw [h, sum_congr rfl fun i hi ↦ by rw [ih _ (by grind)]] at hv
      exact add_right_cancel (hv.symm.trans (natCast_mul_hazewinkelLogCoeff_succ_eq_add w hp n))
  funext j
  simpa using key j.natPred

variable (p) in
/-- The family $`v` with prescribed Hazewinkel logarithm coefficients {lean}`ℓ`, indexed from $`0`:
by {name}`natCast_mul_hazewinkelLogCoeff_succ_eq_add`, $`v_{n+1}` is
$`p \mathcal{l}_{n+1} - \sum_{i < n} \mathcal{l}_{i+1} v_{n - i}^{p^{i + 1}}`. -/
private noncomputable def coeffsOfHazewinkelLogCoeff (ℓ : ℕ → K) : ℕ → K
  | n => p * ℓ (n + 1) - ∑ i : Fin n,
      ℓ (i + 1) * coeffsOfHazewinkelLogCoeff ℓ (n - (i + 1)) ^ p ^ ((i : ℕ) + 1)
decreasing_by have := i.isLt; omega

/-- *Every normalised family is a family of logarithm coefficients*: if $`p \ne 0` and
$`\mathcal{l}_0 = 1`, then {lean}`ℓ` is the family of Hazewinkel logarithm coefficients of some
$`v`. -/
theorem exists_hazewinkelLogCoeff_eq (hp : p ≠ 0) {ℓ : ℕ → K} (h₀ : ℓ 0 = 1) :
    ∃ v : ℕ+ → K, hazewinkelLogCoeff p v = ℓ := by
  set v : ℕ+ → K := fun j ↦ coeffsOfHazewinkelLogCoeff p ℓ j.natPred
  have hv (n : ℕ) : v n.succPNat = p * ℓ (n + 1) -
      ∑ i ∈ range n, ℓ (i + 1) * v (n - (i + 1)).succPNat ^ p ^ (i + 1) := by
    simp only [v, Nat.natPred_succPNat]
    rw [coeffsOfHazewinkelLogCoeff]
    dsimp only
    rw [Fin.sum_univ_eq_sum_range
      (fun i ↦ ℓ (i + 1) * coeffsOfHazewinkelLogCoeff p ℓ (n - (i + 1)) ^ p ^ (i + 1))]
  refine ⟨v, funext fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [hazewinkelLogCoeff_zero, h₀]
    · have h := natCast_mul_hazewinkelLogCoeff_succ_eq_add v hp n
      rw [sum_congr rfl fun i hi ↦ by rw [ih (i + 1) (by grind)], hv, sub_add_cancel] at h
      simp only [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ] at h
      exact smul_right_injective K (Nat.cast_ne_zero.2 hp : (p : ℚ) ≠ 0) h

/-! ### The logarithm and the formal group law -/

variable (p) in
/-- *Hazewinkel's logarithm*, a strict formal coordinate: for $`p > 1` it is
$`\sum_n m_n(v) X^{p^n}`. In general its coefficient of $`X^k` is $`m_{\log_p k}(v)` if $`k` is a
power of {lean}`p` and $`0` otherwise, so for $`p \le 1` it is {name}`X`. -/
noncomputable def hazewinkelLog : FormalCoordinate K where
  toPowerSeries := PowerSeries.mk fun k ↦
    if p ^ Nat.log p k = k then hazewinkelLogCoeff p v (Nat.log p k) else 0
  constantCoeff_toPowerSeries := by
    simp [← coeff_zero_eq_constantCoeff_apply]
  isUnit_coeff_one := by simp

/-- The coefficient of $`X^{p^n}` in Hazewinkel's logarithm is $`m_n(v)`. -/
@[simp]
theorem coeff_hazewinkelLog_pow (hp : 1 < p) (n : ℕ) :
    coeff (p ^ n) (hazewinkelLog p v).toPowerSeries = hazewinkelLogCoeff p v n := by
  simp [hazewinkelLog, Nat.log_pow hp]

/-- Hazewinkel's logarithm has no terms outside the degrees $`p^n`. -/
@[simp]
theorem coeff_hazewinkelLog_eq_zero {k : ℕ} (hk : ∀ n, p ^ n ≠ k) :
    coeff k (hazewinkelLog p v).toPowerSeries = 0 := by
  simp [hazewinkelLog, hk]

@[simp]
theorem coeff_one_hazewinkelLog : coeff 1 (hazewinkelLog p v).toPowerSeries = 1 := by
  simp [hazewinkelLog]

@[simp]
theorem linearCoeff_hazewinkelLog : FormalCoordinate.linearCoeff (hazewinkelLog p v) = 1 :=
  Units.ext (by simp)

/-- Hazewinkel's logarithm commutes with ring homomorphisms of $`\mathbb{Q}`-algebras. -/
@[simp]
theorem map_hazewinkelLog (φ : K →+* L) :
    FormalCoordinate.map φ (hazewinkelLog p v) = hazewinkelLog p (φ ∘ v) := by
  ext k
  simp only [FormalCoordinate.toPowerSeries_map, coeff_map, hazewinkelLog, coeff_mk]
  split_ifs <;> simp [map_hazewinkelLogCoeff]

variable (p) in
/-- *Hazewinkel's formal group law* $`F_v(X, Y) = f^{-1}(f(X) + f(Y))`, where $`f` is Hazewinkel's
logarithm {name}`TauCeti.hazewinkelLog` ($`\sum_n m_n(v) X^{p^n}` for $`p > 1`). -/
noncomputable def hazewinkelFormalGroup : FormalGroup K :=
  (hazewinkelLog p v)⁻¹ • FormalGroup.𝔾ₐ

/-- Hazewinkel's formal group is the additive law transported by the inverse logarithm. -/
theorem hazewinkelFormalGroup_def :
    hazewinkelFormalGroup p v = (hazewinkelLog p v)⁻¹ • FormalGroup.𝔾ₐ := (rfl)

instance : (hazewinkelFormalGroup p v).IsComm :=
  FormalGroup.instIsCommSMul _ _

/-- The logarithm of Hazewinkel's formal group law is Hazewinkel's logarithm. -/
@[simp]
theorem log_hazewinkelFormalGroup :
    (hazewinkelFormalGroup p v).log = (hazewinkelLog p v).toPowerSeries := by
  rw [hazewinkelFormalGroup, FormalGroup.log_smul, FormalGroup.log_𝔾ₐ, inv_inv,
    subst_X (hazewinkelLog p v).hasSubst]
  simp

/-- A formal group law over a $`\mathbb{Q}`-algebra is Hazewinkel's formal group law of {lean}`v`
exactly when its logarithm is Hazewinkel's logarithm of {lean}`v`. -/
theorem eq_hazewinkelFormalGroup_iff {F : FormalGroup K} :
    F = hazewinkelFormalGroup p v ↔ F.log = (hazewinkelLog p v).toPowerSeries := by
  refine ⟨fun h ↦ h ▸ log_hazewinkelFormalGroup v, fun h ↦ ?_⟩
  rw [hazewinkelFormalGroup, ← F.logHom.smul_eq (by rw [FormalGroup.logHom_toPowerSeries, h]),
    inv_smul_smul]

/-- Hazewinkel's formal group law commutes with ring homomorphisms of $`\mathbb{Q}`-algebras. -/
@[simp]
theorem map_hazewinkelFormalGroup (φ : K →+* L) :
    (hazewinkelFormalGroup p v).map φ = hazewinkelFormalGroup p (φ ∘ v) := by
  rw [hazewinkelFormalGroup, FormalGroup.map_smul, map_inv, map_hazewinkelLog,
    FormalGroup.map_𝔾ₐ, hazewinkelFormalGroup]

/-- Hazewinkel's formal group law determines the family $`v`. -/
theorem hazewinkelFormalGroup_injective (hp : 1 < p) :
    Function.Injective (hazewinkelFormalGroup p : (ℕ+ → K) → FormalGroup K) := by
  intro v w h
  have h' : (hazewinkelLog p v).toPowerSeries = (hazewinkelLog p w).toPowerSeries := by
    rw [← log_hazewinkelFormalGroup, ← log_hazewinkelFormalGroup, h]
  exact hazewinkelLogCoeff_injective (p := p) (by omega) <| funext fun n ↦ by
    rw [← coeff_hazewinkelLog_pow v hp, h', coeff_hazewinkelLog_pow w hp]

/-- *Universality of Hazewinkel's formal group law over $`\mathbb{Q}`-algebras*: a formal group law
over a $`\mathbb{Q}`-algebra whose logarithm has no terms outside the degrees $`p^n` is Hazewinkel's
formal group law of a unique family $`v`. -/
theorem existsUnique_eq_hazewinkelFormalGroup (hp : 1 < p) {F : FormalGroup K}
    (hF : ∀ k, (∀ n, p ^ n ≠ k) → coeff k F.log = 0) :
    ∃! v : ℕ+ → K, F = hazewinkelFormalGroup p v := by
  obtain ⟨v, hv⟩ := exists_hazewinkelLogCoeff_eq (p := p) (ℓ := fun n ↦ coeff (p ^ n) F.log)
    (by omega) (by simp [FormalGroup.coeff_one_log])
  have hFv : F = hazewinkelFormalGroup p v := by
    refine (eq_hazewinkelFormalGroup_iff v).2 (PowerSeries.ext fun k ↦ ?_)
    by_cases hk : ∃ n, p ^ n = k
    · obtain ⟨n, rfl⟩ := hk
      rw [coeff_hazewinkelLog_pow v hp, hv]
    · push Not at hk
      rw [hF k hk, coeff_hazewinkelLog_eq_zero v hk]
  exact ⟨v, hFv, fun w hw ↦ hazewinkelFormalGroup_injective hp (hw.symm.trans hFv)⟩

end TauCeti
