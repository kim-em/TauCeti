/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.DenominatorColouring

set_option doc.verso true

/-!
# Checks for the dense colouring of the rationals

Colour a rational $`r` by $`\nu(r)`, where $`\nu` is {lean}`fun r : ℚ => multiplicity 2 r.den`, the
exponent of $`2` in its reduced denominator. These checks cover:

* the values $`\nu (3/4) = 2`, $`\nu 5 = 0`, $`\nu (-1/6) = 1`, and $`1/8008`, with
  $`8008 = 8 \cdot 1001`, a rational of colour $`3` in $`(0, 1/1000)`;
* the coloured Cantor theorem for the identity permutation, where $`\pi = id` works, and for the
  transposition of $`0` and $`1`, where $`\pi` must send $`1/2`, of colour $`1`, to a rational of
  colour $`0`;
* density of the colour classes is needed: for the two-colouring "negative or not", no order
  automorphism of $`\mathbb{Q}` swaps the two colours, since the negatives form an initial segment.
-/

public section

namespace TauCeti.Examples.DenominatorColouring

/-- The colour of a rational: the exponent of $`2` in its reduced denominator. -/
noncomputable abbrev ν (r : ℚ) : ℕ := multiplicity 2 r.den

/-- A rational whose reduced denominator is $`2^k` times an odd number has colour {lean}`k`. -/
private lemma ν_eq_of_den_eq {r : ℚ} {k m : ℕ} (h : r.den = 2 ^ k * m) (hm : ¬ 2 ∣ m) :
    ν r = k := by
  rw [ν, h, multiplicity_base_pow_mul one_lt_two (by rintro rfl; exact hm (dvd_zero 2)),
    multiplicity_eq_zero_of_not_dvd hm, zero_add]

example : ν (3 / 4) = 2 :=
  ν_eq_of_den_eq (m := 1) (by decide +kernel) (by decide)

example : ν 5 = 0 := by
  simp [ν]

example : ν (-1 / 6) = 1 :=
  ν_eq_of_den_eq (m := 3) (by decide +kernel) (by decide)

example : ν (1 / 8008) = 3 ∧ 0 < (1 / 8008 : ℚ) ∧ (1 / 8008 : ℚ) < 1 / 1000 :=
  ⟨ν_eq_of_den_eq (m := 1001) (by decide +kernel) (by decide), by norm_num, by norm_num⟩

/-! ## The coloured Cantor theorem -/

-- For the identity permutation, the identity order automorphism realizes it.
example : ∀ r, ν ((OrderIso.refl ℚ) r) = (Equiv.refl ℕ) (ν r) := fun _ => rfl

-- For the transposition of the colours `0` and `1`, every realizing automorphism sends `1/2`, of
-- colour `1`, to a rational of colour `0`.
example (π : ℚ ≃o ℚ) (hπ : ∀ r, ν (π r) = Equiv.swap 0 1 (ν r)) : ν (π (1 / 2)) = 0 := by
  rw [hπ, ν_eq_of_den_eq (k := 1) (m := 1) (by decide +kernel) (by decide), Equiv.swap_apply_right]

-- The coloured Cantor theorem applies to the transposition.
example : ∃ π : ℚ ≃o ℚ, ∀ r, ν (π r) = Equiv.swap 0 1 (ν r) :=
  Rat.exists_orderIso_multiplicity_den_eq _

/-! ### Density of the colour classes is needed -/

-- For the colouring by "negative or not", no order automorphism swaps the two colours: the
-- negatives form an initial segment, and so does their image.
example : ¬ ∃ π : ℚ ≃o ℚ, ∀ r, (if π r < 0 then 0 else 1) = Equiv.swap 0 1
    (if r < 0 then 0 else 1 : ℕ) := by
  rintro ⟨π, hπ⟩
  have h₁ : ¬ π (-1) < 0 := by simpa using hπ (-1)
  have h₀ : π 0 < 0 := by simpa using hπ 0
  exact h₁ (lt_trans (π.lt_iff_lt.2 (by norm_num)) h₀)

end TauCeti.Examples.DenominatorColouring
