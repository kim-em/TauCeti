/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Fourier.LargeSieve.Farey
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The large sieve for primitive Dirichlet characters

Let $`\chi` be a primitive Dirichlet character modulo $`q`. Its values are recovered from the
additive characters of {forward_lean}`ZMod q` through the Gauss sum of $`\chi^{-1}`:
$`\tau(\chi^{-1}) \chi(n) = \sum_{u \in (\operatorname{ZMod} q)^\times} \chi^{-1}(u) e(u n / q)`
({name}`DirichletCharacter.IsPrimitive.gaussSum_inv_mul_apply_eq_sum_units`). Hence a weighted
character sum $`\sum_i a_i \chi(n_i)` over finitely many integer frequencies $`n_i`, multiplied by
$`\tau(\chi^{-1})`, is the $`\chi^{-1}`-transform of the values $`S(u / q)` of the exponential sum
$`S(t) = \sum_i a_i e(n_i t)` at the reduced fractions with denominator $`q`. Orthogonality of the
characters modulo $`q` and $`|\tau(\chi^{-1})|^2 = q` then give
$`(q / \varphi(q)) \sum_{\chi \text{ primitive mod } q} |\sum_i a_i \chi(n_i)|^2 \le \sum_{u \in (\operatorname{ZMod} q)^\times} |S(u / q)|^2`,
the single-modulus step of the Bombieri–Davenport reduction of the large sieve for primitive
characters to the additive large sieve. The frequencies are arbitrary integers: the statements cover
intervals $`M + 1, \ldots, M + H` in any indexing.

Summing over the moduli $`q \le Q` and applying the additive large sieve at the reduced fractions
({name}`TauCeti.sum_range_sum_units_norm_sum_Ico_fourierChar_sq_le`) gives the large sieve for
primitive characters,
$`\sum_{q \le Q} (q / \varphi(q)) \sum_{\chi \text{ primitive mod } q} |\sum_{M \le n < M + H} a_n \chi(n)|^2 \le`
$`(H + 2 Q^2) \sum_n |a_n|^2`.

## Main results

* {forward}`DirichletCharacter.IsPrimitive.gaussSum_inv_mul_sum_eq`: the Gauss expansion of a
  weighted character sum, with the standard additive character.
* {forward}`DirichletCharacter.sum_norm_sum_units_inv_mul_sq`: Parseval's identity
  $`\sum_{\chi} |\sum_u \chi^{-1}(u) F(u)|^2 = \varphi(q) \sum_u |F(u)|^2` over all characters
  modulo $`q`.
* {forward}`DirichletCharacter.div_totient_mul_sum_isPrimitive_norm_sum_sq_le`: the single-modulus
  inequality displayed above.
* {forward}`DirichletCharacter.sum_range_div_totient_mul_sum_isPrimitive_norm_sum_sq_le`: the large
  sieve for primitive characters.

## References

* K. S. Kedlaya, _Notes on analytic number theory_, Chapter 16, §16.2, Theorem 16.2 and its proof
  (with the weaker constant $`H + 2 Q^2` in place of $`H - 1 + Q^2`).
-/

public section

open Finset

namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

/-- *Gauss expansion of a finite character sum.* For a primitive Dirichlet character {lean}`χ`
modulo {lean}`q`, a finite set {lean}`s` of indices, coefficients $`a(i)` and integer frequencies
$`n(i)`,
$`\tau(\chi^{-1}) \sum_{i \in s} a_i \chi(n_i) = \sum_u \chi^{-1}(u) S(\operatorname{val}(u) / q)`,
where $`\tau` is the Gauss sum for the standard additive character and
$`S(t) = \sum_{i \in s} a_i e(n_i t)`. -/
theorem IsPrimitive.gaussSum_inv_mul_sum_eq {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {ι : Type*} (s : Finset ι) (a : ι → ℂ) (n : ι → ℤ) :
    gaussSum χ⁻¹ ZMod.stdAddChar * ∑ i ∈ s, a i * χ (n i : ZMod q) =
      ∑ u : (ZMod q)ˣ, χ⁻¹ u * ∑ i ∈ s, a i *
        (Real.fourierChar ((n i : ℝ) * (((u : ZMod q).val : ℝ) / q)) : ℂ) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, hχ.gaussSum_inv_mul_apply_eq_sum_units, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [ZMod.stdAddChar_mul_intCast, mul_left_comm]

/-- *Parseval's identity over the Dirichlet characters modulo {lean}`q`.* For every function
{lean}`F` on the units of {lean}`ZMod q`,
$`\sum_{\chi} |\sum_u \chi^{-1}(u) F(u)|^2 = \varphi(q) \sum_u |F(u)|^2`, the outer sum being over
all Dirichlet characters modulo {lean}`q`. -/
theorem sum_norm_sum_units_inv_mul_sq (F : (ZMod q)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * F u‖ ^ 2 =
      q.totient * ∑ u : (ZMod q)ˣ, ‖F u‖ ^ 2 := by
  have key : ∑ χ : DirichletCharacter ℂ q,
      (∑ u : (ZMod q)ˣ, χ⁻¹ u * F u) * (starRingEnd ℂ) (∑ v : (ZMod q)ˣ, χ⁻¹ v * F v) =
        q.totient * ∑ u : (ZMod q)ˣ, F u * (starRingEnd ℂ) (F u) := by
    have hterm (χ : DirichletCharacter ℂ q) :
        (∑ u : (ZMod q)ˣ, χ⁻¹ u * F u) * (starRingEnd ℂ) (∑ v : (ZMod q)ˣ, χ⁻¹ v * F v) =
          ∑ u : (ZMod q)ˣ, ∑ v : (ZMod q)ˣ,
            F u * (starRingEnd ℂ) (F v) * (χ ((u : ZMod q))⁻¹ * χ v) := by
      rw [map_sum, sum_mul_sum]
      refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
      have hconj : (starRingEnd ℂ) (χ⁻¹ (v : ZMod q)) = χ v := by
        rw [starRingEnd_apply, MulChar.star_apply', inv_inv]
      have hinv : χ⁻¹ (u : ZMod q) = χ (u : ZMod q)⁻¹ := by
        rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
      rw [map_mul, hconj, hinv]
      ring
    simp_rw [hterm]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset (DirichletCharacter ℂ q))), ← mul_sum,
      sum_char_inv_mul_char_eq ℂ (Units.isUnit _), Units.val_inj, mul_ite, mul_zero,
      sum_ite_eq, mem_univ, ite_true, mul_sum]
    exact sum_congr rfl fun u _ ↦ mul_comm _ _
  have hcast : ((∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * F u‖ ^ 2 : ℝ) : ℂ) =
      ((q.totient * ∑ u : (ZMod q)ˣ, ‖F u‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.mul_conj']
    exact key
  exact_mod_cast hcast

/-- *Primitive character energy at one modulus.* For every finite set {lean}`s` of indices,
coefficients $`a(i)` and integer frequencies $`n(i)`,
$`(q / \varphi(q)) \sum_\chi |\sum_{i \in s} a_i \chi(n_i)|^2 \le \sum_u |S(\operatorname{val}(u) / q)|^2`,
where $`\chi` runs over the primitive Dirichlet characters modulo {lean}`q`, $`u` over the units of
{lean}`ZMod q`, and $`S(t) = \sum_{i \in s} a_i e(n_i t)`. -/
theorem div_totient_mul_sum_isPrimitive_norm_sum_sq_le
    [DecidablePred fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive] {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) (n : ι → ℤ) :
    (q : ℝ) / q.totient * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ‖∑ i ∈ s, a i * χ (n i : ZMod q)‖ ^ 2 ≤
      ∑ u : (ZMod q)ˣ, ‖∑ i ∈ s, a i *
        (Real.fourierChar ((n i : ℝ) * (((u : ZMod q).val : ℝ) / q)) : ℂ)‖ ^ 2 := by
  set S : (ZMod q)ˣ → ℂ := fun u ↦ ∑ i ∈ s, a i *
    (Real.fourierChar ((n i : ℝ) * (((u : ZMod q).val : ℝ) / q)) : ℂ)
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.2 (Nat.totient_pos.2 (NeZero.pos q))
  have hprim (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
      (q : ℝ) * ‖∑ i ∈ s, a i * χ (n i : ZMod q)‖ ^ 2 =
        ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * S u‖ ^ 2 := by
    rw [← hχ.gaussSum_inv_mul_sum_eq, norm_mul, mul_pow,
      hχ.inv.norm_gaussSum (ZMod.isPrimitive_stdAddChar q), Real.sq_sqrt (Nat.cast_nonneg q)]
  calc (q : ℝ) / q.totient * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
        (·.IsPrimitive), ‖∑ i ∈ s, a i * χ (n i : ZMod q)‖ ^ 2
      = (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
          ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * S u‖ ^ 2) / q.totient := by
        rw [div_mul_eq_mul_div, mul_sum]
        exact congrArg (· / (q.totient : ℝ))
          (sum_congr rfl fun χ hχ ↦ hprim χ (mem_filter.1 hχ).2)
    _ ≤ (∑ χ : DirichletCharacter ℂ q, ‖∑ u : (ZMod q)ˣ, χ⁻¹ u * S u‖ ^ 2) / q.totient :=
        div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _) hφ.le
    _ = ∑ u : (ZMod q)ˣ, ‖S u‖ ^ 2 := by
        rw [sum_norm_sum_units_inv_mul_sq, mul_div_cancel_left₀ _ hφ.ne']

open Classical in
/-- The energy inequality for the consecutive frequencies `M + 1, …, M + H`, the form of the
large sieve for intervals: the index set is `Finset.range H` and `n j = M + j + 1`. -/
example (M : ℤ) (H : ℕ) (a : ℕ → ℂ) :
    (q : ℝ) / q.totient * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive),
        ‖∑ j ∈ range H, a j * χ ((M + j + 1 : ℤ) : ZMod q)‖ ^ 2 ≤
      ∑ u : (ZMod q)ˣ, ‖∑ j ∈ range H, a j *
        (Real.fourierChar (((M + j + 1 : ℤ) : ℝ) * (((u : ZMod q).val : ℝ) / q)) : ℂ)‖ ^ 2 :=
  div_totient_mul_sum_isPrimitive_norm_sum_sq_le (range H) a fun j ↦ M + j + 1

/-- *The large sieve for primitive Dirichlet characters.* For every integer {lean}`M`, natural
numbers {lean}`H` and {lean}`Q`, and coefficients {lean}`a`,
$`\sum_{1 \le q \le Q} (q / \varphi(q)) \sum_{\chi \text{ primitive mod } q} |\sum_{M \le n < M + H} a_n \chi(n)|^2 \le`
$`(H + 2 Q^2) \sum_{M \le n < M + H} |a_n|^2`, where the modulus $`q + 1` is indexed by
{forward_lean}`q ∈ range Q`. All moduli are included, among them $`1`, whose only character is
primitive. -/
theorem sum_range_div_totient_mul_sum_isPrimitive_norm_sum_sq_le
    [∀ q, DecidablePred fun χ : DirichletCharacter ℂ q ↦ χ.IsPrimitive] (Q : ℕ) (M : ℤ) (H : ℕ)
    (a : ℤ → ℂ) :
    ∑ q ∈ range Q, ((q + 1 : ℕ) : ℝ) / (q + 1).totient *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
          ‖∑ n ∈ Ico M (M + H), a n * χ (n : ZMod (q + 1))‖ ^ 2 ≤
      ((H : ℝ) + 2 * Q ^ 2) * ∑ n ∈ Ico M (M + H), ‖a n‖ ^ 2 :=
  (sum_le_sum fun q _ ↦ div_totient_mul_sum_isPrimitive_norm_sum_sq_le (q := q + 1)
    (Ico M (M + H)) a fun n ↦ n).trans
      (TauCeti.sum_range_sum_units_norm_sum_Ico_fourierChar_sq_le Q M H a)

open Classical in
/-- The large sieve for primitive characters with the moduli `1, …, Q` indexed by `Fin Q` and the
consecutive frequencies `M + 1, …, M + H`. -/
example (Q H : ℕ) (M : ℤ) (a : ℕ → ℂ) :
    ∑ q : Fin Q, ((q + 1 : ℕ) : ℝ) / (q + 1 : ℕ).totient *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
          ‖∑ j ∈ range H, a j * χ ((M + j + 1 : ℤ) : ZMod (q + 1))‖ ^ 2 ≤
      ((H : ℝ) + 2 * Q ^ 2) * ∑ j ∈ range H, ‖a j‖ ^ 2 := by
  have h := sum_range_div_totient_mul_sum_isPrimitive_norm_sum_sq_le Q (M + 1) H
    fun n ↦ a (n - (M + 1)).toNat
  simp only [sum_Ico_int_add_eq_sum_range] at h
  have hj (j : ℕ) : (M + j + 1 - (M + 1)).toNat = j := by omega
  simp only [add_right_comm M 1, hj] at h
  rwa [Fin.sum_univ_eq_sum_range (fun q ↦ ((q + 1 : ℕ) : ℝ) / (q + 1 : ℕ).totient *
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q + 1))).filter (·.IsPrimitive),
      ‖∑ j ∈ range H, a j * χ ((M + j + 1 : ℤ) : ZMod (q + 1))‖ ^ 2)]

end DirichletCharacter
