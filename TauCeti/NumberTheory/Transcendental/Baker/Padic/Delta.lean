/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Transcendental.Baker.Delta
import TauCeti.NumberTheory.LcmUpto
import TauCeti.NumberTheory.Padics.PadicNorm
import TauCeti.NumberTheory.Padics.Polynomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Baker's binomial polynomials at $`p`-adic integers

Baker's binomial polynomial $`\Delta(X; k) = (X + 1) \cdots (X + k) / k!` and its divided
derivatives

$`\Delta(x; k, l, m) = \frac{1}{m!} \left(\frac{d}{dx}\right)^m \left(\Delta(x; k)^l\right)`

are written
{forward_lean}`(Polynomial.hasseDeriv m (Ring.multichoose (Polynomial.X + 1 : Polynomial ℚ) k ^ l)).eval x`,
as in {module}`TauCeti.NumberTheory.Transcendental.Baker.Delta`. If each of $`1, \ldots, k` divides
an integer $`L`, then $`L^m \Delta(x; k, l, m)` is an integer for every integer $`x`
({name}`TauCeti.pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast`). The natural
numbers are dense in $`\mathbb{Z}_p`, so the same polynomial takes values of norm at most one at
every $`p`-adic integer. With $`L = \operatorname{lcm}(1, \ldots, k)`, whose $`p`-part
$`p^{\lfloor \log_p k \rfloor}` is at most $`k` ({name}`Padic.inv_natCast_le_norm_lcmUpto`), this
gives $`\|\Delta(x; k, l, m)\| \le k^m` on $`\mathbb{Z}_p`: in additive form,
$`v_p(\Delta(x; k, l, m)) \ge -m \log k / \log p`.

These are the estimates for the polynomial factors of the auxiliary functions in Yu's $`p`-adic
method: their first factor is $`\Delta(q^{-J} y + \lambda_{-1}; L_{-1} + 1, \lambda_0 + 1, \tau_0)`
at a $`p`-adic integer, since the auxiliary prime $`q` is different from $`p`.

## Main results

* {forward}`PadicInt.norm_pow_mul_aeval_hasseDeriv_multichoose_X_add_one_pow_le_one`:
  $`\|L^m \Delta(x; k, l, m)\| \le 1` for $`x \in \mathbb{Z}_p`.
* {forward}`PadicInt.norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le`:
  $`\|\Delta(x; k, l, m)\| \le k^m` for $`x \in \mathbb{Z}_p`.

## References

* K. Yu, _Linear forms in p-adic logarithms. II_, Compositio Math. 74 (1990), 15–113, (1.9),
  (1.10), (2.50) and the proof of Lemma 2.2.
-/

public section

open Polynomial

variable {p : ℕ} [Fact p.Prime]

namespace PadicInt

/-- *Baker's denominator bound at {lean}`p`-adic integers.* If each of $`1, \ldots, k` divides the
integer {lean}`L`, then $`L^m \Delta(x; k, l, m)` has norm at most one for every
$`x \in \mathbb{Z}_p`.
-/
theorem norm_pow_mul_aeval_hasseDeriv_multichoose_X_add_one_pow_le_one (x : ℤ_[p]) {k : ℕ}
    {L : ℤ} (hL : ∀ j ∈ Finset.Icc 1 k, (j : ℤ) ∣ L) (l m : ℕ) :
    ‖(L : ℚ_[p]) ^ m *
      aeval (x : ℚ_[p]) (hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l))‖ ≤ 1 := by
  have h := norm_aeval_coe_le_one_of_forall_eval_natCast_mem_range
    (P := C ((L : ℚ) ^ m) * hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l)) (fun n ↦ by
      rw [eval_mul, eval_C]
      exact_mod_cast
        TauCeti.pow_mul_eval_hasseDeriv_multichoose_X_add_one_pow_mem_range_intCast hL l m n)
    x
  rwa [map_mul, aeval_C, map_pow, map_intCast] at h

/-- *Yu's {lean}`p`-adic size bound for Baker's divided derivatives.* For every
$`x \in \mathbb{Z}_p`, $`\|\Delta(x; k, l, m)\| \le k^m`: in additive form,
$`v_p(\Delta(x; k, l, m)) \ge -m \log k / \log p`. -/
theorem norm_aeval_hasseDeriv_multichoose_X_add_one_pow_le (x : ℤ_[p]) (k l m : ℕ) :
    ‖aeval (x : ℚ_[p]) (hasseDeriv m (Ring.multichoose (X + 1 : ℚ[X]) k ^ l))‖ ≤
      (k : ℝ) ^ m := by
  rcases eq_or_ne k 0 with rfl | hk
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp [hasseDeriv_apply_one m (Nat.pos_of_ne_zero hm), hm]
  have hL : ∀ j ∈ Finset.Icc 1 k, ((j : ℕ) : ℤ) ∣ ((Nat.lcmUpto k : ℕ) : ℤ) := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    exact_mod_cast Nat.dvd_lcmUpto (by omega) h2
  have h := x.norm_pow_mul_aeval_hasseDeriv_multichoose_X_add_one_pow_le_one hL l m
  rw [norm_mul, norm_pow, Int.cast_natCast] at h
  have hpos : 0 < ‖(Nat.lcmUpto k : ℚ_[p])‖ ^ m :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.lcmUpto_ne_zero k))) m
  calc _ ≤ (‖(Nat.lcmUpto k : ℚ_[p])‖ ^ m)⁻¹ := by
        rw [← one_div, le_div_iff₀ hpos, mul_comm]
        exact h
    _ ≤ ((k : ℝ)⁻¹ ^ m)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
          (Padic.inv_natCast_le_norm_lcmUpto k) m)
    _ = (k : ℝ) ^ m := by rw [inv_pow, inv_inv]

end PadicInt
