/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Polynomial.RationalRoot
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums of algebraic integers over orbits of order four

Let $`X` be a finite abelian group without $`2`-torsion and $`f : X \to X` a map with
$`f(f(x)) = -x`. Then $`f(0) = 0`, and off $`0` the orbits $`\{x, f(x), -x, -f(x)\}` of $`f` have
four points. If $`F : X \to \mathbb{C}` is invariant under $`f` and takes algebraic integer values,
then $`F` is constant on these orbits, so $`\sum_{x \ne 0} F x` is $`4` times a sum of algebraic
integers: $`(\sum_{x \ne 0} F x) / 4` is an algebraic integer.

If moreover $`F(0) = 1`, the full sum $`\sum F` is $`1 + 4 z` with $`z` an algebraic integer. When
that sum is real, this fixes a sign: an identity $`c \cdot r^a = (\sum F) \cdot r^b` with
$`\|c\| = 1` and $`r \equiv 1 (\operatorname{mod}(4))` forces $`c = 1`. Indeed $`c` is then real, so
$`c = \pm1`, and $`c = -1` would give $`r^a + r^b = -4 r^b z`, which makes $`r^b z` a rational
algebraic integer, hence an integer, while $`r^a + r^b \equiv 2 (\operatorname{mod}(4))`.

This is the sign argument behind the triviality of the finite cocycle of the Weil representation of
a unitary group at a place $`w` fixed by conjugation, where $`X` is a finite module over the
completed integers, $`f` is multiplication by a square root of $`-1`, and
$`r \equiv 3 (\operatorname{mod}(4))` enters through $`-r`.

## Main results

* {forward}`TauCeti.isIntegral_sum_erase_div_four`: $`(\sum_{x \ne 0} F x) / 4` is an algebraic
  integer.
* {forward}`TauCeti.eq_one_of_apply_apply_eq_neg`: if $`\sum F` is real, $`F(0) = 1`,
  $`r \equiv 1 (\operatorname{mod}(4))`, $`\|c\| = 1` and $`c \cdot r^a = (\sum F) \cdot r^b`, then
  $`c = 1`.

## Attribution

Ported from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0) at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], file
[src/Lib/Weil/Construction/FiniteMultiplier.lean][FiniteMultiplier] (declarations the original of
{forward}`TauCeti.isIntegral_sum_erase_div_four` and the original of
{forward}`TauCeti.eq_one_of_apply_apply_eq_neg`); that repository descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[FiniteMultiplier]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/FiniteMultiplier.lean
-/

public section

open Finset

namespace TauCeti

variable {X : Type*} [AddCommGroup X] [Fintype X]

/-- Let {lean}`X` be a finite abelian group without $`2`-torsion and $`f : X \to X` with
$`f(f(x)) = -x`. If $`F : X \to \mathbb{C}` is invariant under {lean}`f` and takes algebraic integer
values, then $`(\sum_{x \ne 0} F x) / 4` is an algebraic integer. -/
theorem isIntegral_sum_erase_div_four [DecidableEq X] (h_tors : ∀ x : X, -x = x → x = 0)
    {f : X → X} (h_sq : ∀ x : X, f (f x) = -x) {F : X → ℂ} (h_inv : ∀ x : X, F (f x) = F x)
    (h_int : ∀ x : X, IsIntegral ℤ (F x)) :
    IsIntegral ℤ ((∑ x ∈ univ.erase (0 : X), F x) / 4) := by
  -- Group the sum along the orbits `{x, f x, -x, -f x}`; each contributes `4 F x`.
  let orbit (x : X) : Finset X := {x, f x, -x, -f x}
  rw [sum_div, ← sum_fiberwise_of_maps_to fun _ ↦ mem_image_of_mem orbit]
  refine .sum _ (forall_mem_image.2 fun y hy ↦ ?_)
  have hy_ne : y ≠ 0 := ne_of_mem_erase hy
  -- `f` is odd, and `orbit x` is the orbit `x`, `f x`, `f² x`, `f³ x` of `x` under `f`.
  have h_odd (x : X) : f (-x) = -f x := by rw [← h_sq x, h_sq (f x)]
  have orbit_map (x : X) : orbit (f x) = orbit x := by grind
  have orbit_neg (x : X) : orbit (-x) = orbit x := by rw [← h_sq, orbit_map, orbit_map]
  have f_zero : f 0 = 0 := h_tors _ (by rw [← h_odd, neg_zero])
  have hfy_ne : f y ≠ 0 := fun h ↦ hy_ne (by simpa [h, f_zero] using h_sq y)
  have fibre : {x ∈ univ.erase (0 : X) | orbit x = orbit y} = orbit y := by
    refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
    · simp [← (mem_filter.1 hx).2, orbit]
    · simp only [orbit, mem_insert, mem_singleton] at hx
      obtain rfl | rfl | rfl | rfl := hx <;> simp [hy_ne, hfy_ne, orbit_map, orbit_neg]
  -- A coincidence among the four points would give `-y = y` or `-f y = f y`.
  have h_card : (orbit y).card = 4 := by
    have neg_ne : -y ≠ y := mt (h_tors y) hy_ne
    have neg_map_ne : -f y ≠ f y := mt (h_tors (f y)) hfy_ne
    exact card_eq_four.2 ⟨y, f y, -y, -f y, by grind⟩
  have h_neg (x : X) : F (-x) = F x := by rw [← h_sq, h_inv, h_inv]
  have h_const : ∀ x ∈ orbit y, F x = F y := by simp [orbit, h_inv, h_neg]
  have fibre_sum : ∑ x ∈ orbit y, F x / 4 = F y := by
    simp [← sum_div, sum_congr rfl h_const, h_card]
  simpa only [fibre, fibre_sum] using h_int y

/-- Let {lean}`X` be a finite abelian group without $`2`-torsion and $`f : X \to X` with
$`f(f(x)) = -x`. Let $`F : X \to \mathbb{C}` be invariant under {lean}`f`, with algebraic integer
values, {lean}`F 0 = 1` and real sum $`\sum F`, and let $`r \equiv 1 (\operatorname{mod}(4))`. If
$`\|c\| = 1` and $`c \cdot r^a = (\sum F) \cdot r^b`, then $`c = 1`. -/
theorem eq_one_of_apply_apply_eq_neg (h_tors : ∀ x : X, -x = x → x = 0) {f : X → X}
    (h_sq : ∀ x : X, f (f x) = -x) {F : X → ℂ} (h_inv : ∀ x : X, F (f x) = F x)
    (h_int : ∀ x : X, IsIntegral ℤ (F x)) (h_zero : F 0 = 1)
    (h_real : IsSelfAdjoint (∑ x : X, F x)) {r : ℤ} (hr : r ≡ 1 [ZMOD 4]) {a b : ℕ} {c : ℂ}
    (hc : ‖c‖ = 1) (h_eq : c * r ^ a = (∑ x : X, F x) * r ^ b) :
    c = 1 := by
  classical
  -- As `∑ F` is real, `c` is real, so `c = ±1`.
  by_contra hne
  have pow_mod (n : ℕ) : r ^ n % 4 = 1 := by simpa using (hr.pow n).eq
  -- Conjugating `h_eq` replaces `c` by `conj c` and fixes the rest, so `conj c = c`.
  have conj_eq : star c * (r : ℂ) ^ a = (∑ x : X, F x) * (r : ℂ) ^ b := by
    simpa [star_mul', h_real.star_eq, mul_comm] using congrArg star h_eq
  have r_ne : (r : ℂ) ≠ 0 := Int.cast_ne_zero.2 fun h ↦ by simp [h, Int.ModEq] at hr
  have star_eq : star c = c := mul_right_cancel₀ (pow_ne_zero a r_ne) (conj_eq.trans h_eq.symm)
  have c_sq : c * c = 1 := by
    have h := Complex.conj_mul' c
    rw [← Complex.star_def, star_eq, hc] at h
    simpa using h
  have c_neg : c = -1 := (mul_self_eq_one_iff.1 c_sq).resolve_left hne
  -- With `z = (∑_{x ≠ 0} F x) / 4`, `c = -1` gives `r ^ b z = -(r ^ a + r ^ b) / 4`.
  set z : ℂ := (∑ x ∈ univ.erase (0 : X), F x) / 4 with hz
  have sum_eq : ∑ x : X, F x = 1 + 4 * z := by
    rw [hz, ← add_sum_erase univ F (mem_univ 0), h_zero]
    ring
  have rational : r ^ b • z = ((r ^ a + r ^ b) / -4 : ℚ) := by
    rw [sum_eq, c_neg] at h_eq
    push_cast [zsmul_eq_mul]
    linear_combination (-1 / 4 : ℂ) * h_eq
  -- `z` is an algebraic integer, so the rational number `r ^ b z` is an integer.
  have integral : IsIntegral ℤ z := isIntegral_sum_erase_div_four h_tors h_sq h_inv h_int
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = r ^ b • z :=
    (integral.zsmul _).mem_range_ratCast_iff.1 ⟨_, rational.symm⟩
  have four_dvd : r ^ a + r ^ b = -4 * k := by
    apply Int.cast_injective (α := ℂ)
    push_cast [← hk] at rational ⊢
    linear_combination 4 * rational
  -- But `r ≡ 1` gives `r ^ a + r ^ b ≡ 2 (mod 4)`.
  have two_mod : (r ^ a + r ^ b) % 4 = 2 := by simp [Int.add_emod, pow_mod]
  omega

end TauCeti
