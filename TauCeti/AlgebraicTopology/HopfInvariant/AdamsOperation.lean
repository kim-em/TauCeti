/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.AlgebraicTopology.HopfInvariant.PowerDivisibility
import scripts.DocRoles

set_option doc.verso true

/-!
# The Adams-operation divisibility test for Hopf invariant one

Let $`f : S^{4r-1} \to S^{2r}` with $`r \ge 1` and let $`C_f` be its mapping cone. Adams and Atiyah
show that the reduced complex K-group of $`C_f` is free abelian on classes $`x` and $`y`, where $`y`
comes from the top cell and $`x` restricts to a generator of the reduced K-group of $`S^{2r}`, that
$`x^2 = H(f) y` for the Hopf invariant $`H(f)`, and that the Adams operations act by
$`\psi^k x = k^r x + b_k y` and $`\psi^k y = k^{2r} y` for some integers $`b_k`, with
$`\psi^2(x) \equiv x^2(\operatorname{mod}(2))`.

This file contains the algebra and arithmetic that turn these facts into the conclusion
$`r \in \{1, 2, 4\}` when $`H(f)` is odd, stated for an arbitrary abelian group with a basis $`x, y`
and additive maps $`\psi^2`, $`\psi^3` of this shape:

* comparing $`\psi^s \psi^t x` with $`\psi^t \psi^s x` on the $`y`-coordinate gives
  $`s^r (s^r - 1) b_t = t^r (t^r - 1) b_s`;
* the congruence $`\psi^2(x) \equiv x^2(\operatorname{mod}(2))` makes $`b_2 \equiv H(f) \pmod{2}`,
  so $`b_2` is odd when $`H(f)` is;
* taking $`s = 2` and $`t = 3`, the power $`2^r` then divides $`3^r - 1`, which happens only for
  $`r \in \{1, 2, 4\}` ({name}`TauCeti.eq_one_or_eq_two_or_eq_four_of_odd_mul_eq`).

## Main results

* {forward}`TauCeti.pow_mul_pow_sub_one_mul_eq_pow_mul_pow_sub_one_mul`: the relation
  $`s^r (s^r - 1) b_t = t^r (t^r - 1) b_s` between the off-diagonal coefficients of two commuting
  additive maps of Adams-operation shape.
* {forward}`TauCeti.eq_one_or_eq_two_or_eq_four_of_adamsOperation`: if $`x, y` is a basis with
  $`x \cdot x = h \cdot y` for odd $`h`, and commuting $`\psi^2`, $`\psi^3` have Adams-operation
  shape with $`\psi^2(x) \equiv x \cdot x(\operatorname{mod}(2))`, then $`r \in \{1, 2, 4\}`.

## References

* J. F. Adams and M. F. Atiyah, _K-theory and the Hopf invariant_, Quart. J. Math. Oxford (2)
  17 (1966), 31–38.
* A. Hatcher, _Vector Bundles and K-Theory_, version 2.2 (2017), §2.3.
-/

public section

namespace TauCeti

variable {A : Type*} [AddCommGroup A]

/-- Let $`\psi^s` and $`\psi^t` be additive maps acting on {lean}`x` and on an element {lean}`y` of
infinite order as Adams operations do on the reduced K-theory of a two-cell complex:
$`\psi^s x = s^r x + b_s y`, $`\psi^s y = s^{2r} y`, and likewise for {lean}`t`. If
$`\psi^s \psi^t x = \psi^t \psi^s x`, then $`s^r (s^r - 1) b_t = t^r (t^r - 1) b_s`. -/
theorem pow_mul_pow_sub_one_mul_eq_pow_mul_pow_sub_one_mul {x y : A}
    (hy : ¬IsOfFinAddOrder y) {r : ℕ} {s t bs bt : ℤ} {ψs ψt : A →+ A}
    (hsx : ψs x = s ^ r • x + bs • y) (hsy : ψs y = s ^ (2 * r) • y)
    (htx : ψt x = t ^ r • x + bt • y) (hty : ψt y = t ^ (2 * r) • y)
    (hcomm : ψs (ψt x) = ψt (ψs x)) :
    s ^ r * (s ^ r - 1) * bt = t ^ r * (t ^ r - 1) * bs := by
  simp only [htx, hsx, map_add, map_zsmul, hsy, hty] at hcomm
  have h0 : (s ^ r * (s ^ r - 1) * bt - t ^ r * (t ^ r - 1) * bs) • y = 0 := by
    linear_combination (norm := module) hcomm
  by_contra hne
  exact hy (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨_, sub_ne_zero.mpr hne, h0⟩)

/-- *The Adams–Atiyah divisibility test.* Let $`x` = {lean}`b 0`, $`y` = {lean}`b 1` be a basis of
an abelian group {lean}`A` with a multiplication, with $`x \cdot x = h \cdot y` for an odd integer
{lean}`h`. Let $`\psi^2` and $`\psi^3` be additive maps with $`\psi^k x = k^r x + b_k y` and
$`\psi^k y = k^{2r} y` for $`k = 2, 3`, such that $`\psi^2 \psi^3 x = \psi^3 \psi^2 x` and
$`\psi^2(x) \equiv x \cdot x` modulo $`2 A`. Then $`r \in \{1, 2, 4\}`.

Applied to the reduced K-theory of the mapping cone of $`f : S^{4r-1} \to S^{2r}`, with {lean}`h`
the Hopf invariant of $`f`, this shows that odd Hopf invariant occurs only in dimensions
$`2r \in \{2, 4, 8\}`. -/
theorem eq_one_or_eq_two_or_eq_four_of_adamsOperation [Mul A] (b : Module.Basis (Fin 2) ℤ A)
    {r : ℕ} {h : ℤ} (hh : Odd h) (hsq : b 0 * b 0 = h • b 1) {b₂ b₃ : ℤ} {ψ₂ ψ₃ : A →+ A}
    (h₂x : ψ₂ (b 0) = (2 : ℤ) ^ r • b 0 + b₂ • b 1) (h₂y : ψ₂ (b 1) = (2 : ℤ) ^ (2 * r) • b 1)
    (h₃x : ψ₃ (b 0) = (3 : ℤ) ^ r • b 0 + b₃ • b 1) (h₃y : ψ₃ (b 1) = (3 : ℤ) ^ (2 * r) • b 1)
    (hcomm : ψ₂ (ψ₃ (b 0)) = ψ₃ (ψ₂ (b 0)))
    (hcong : ∃ a, ψ₂ (b 0) - b 0 * b 0 = (2 : ℤ) • a) :
    r = 1 ∨ r = 2 ∨ r = 4 := by
  -- Read the congruence `ψ² x ≡ x * x (mod 2)` in both coordinates: the `x`-coordinate gives
  -- `2 ^ r ≡ 0`, so `r ≠ 0`, and the `y`-coordinate gives `b₂ ≡ h`, so `b₂` is odd.
  obtain ⟨a, ha⟩ := hcong
  have hc (i : Fin 2) : b.repr (ψ₂ (b 0) - b 0 * b 0) i = 2 * b.repr a i := by simp [ha]
  have hc₀ : (2 : ℤ) ^ r = 2 * b.repr a 0 := by simpa [h₂x, hsq] using hc 0
  have hc₁ : b₂ - h = 2 * b.repr a 1 := by simpa [h₂x, hsq] using hc 1
  have hr : r ≠ 0 := by
    rintro rfl
    omega
  have hb₂ : Odd b₂ := by
    obtain ⟨k, hk⟩ := hh
    exact ⟨b.repr a 1 + k, by linarith⟩
  have hy : ¬IsOfFinAddOrder (b 1) := by
    rw [isOfFinAddOrder_iff_zsmul_eq_zero]
    rintro ⟨n, hn, h0⟩
    exact hn (by simpa using congrArg (fun z ↦ b.repr z 1) h0)
  have key := pow_mul_pow_sub_one_mul_eq_pow_mul_pow_sub_one_mul hy h₂x h₂y h₃x h₃y hcomm
  exact eq_one_or_eq_two_or_eq_four_of_odd_mul_eq (Nat.pos_of_ne_zero hr) hb₂ key.symm

end TauCeti
