/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.SignedQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Prime-field orders and non-isomorphism of $`\operatorname{PSL}_2(\mathbb{F}_p)`

This file establishes the exact orders of $`\operatorname{PSL}_2(\mathbb{F}_p)` for primes $`p` and
deduces that distinct primes give non-isomorphic groups $`\operatorname{PSL}_2(\mathbb{F}_p)`:

* {forward}`Matrix.ProjectiveSpecialLinearGroup.card_fin_two_zmod_two`:
  $`|\operatorname{PSL}_2(\mathbb{F}_2)| = 6`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.two_mul_card_fin_two_zmod_prime`: for an odd prime
  $`p`, $`2 \cdot |\operatorname{PSL}_2(\mathbb{F}_p)| = p(p^2 - 1)`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.eq_of_fin_two_zmod_mulEquiv`:
  $`\operatorname{PSL}_2(\mathbb{F}_p) \simeq_{*} \operatorname{PSL}_2(\mathbb{F}_q)` implies
  $`p = q` for primes $`p, q`.

## References

* G. Shimura, _Introduction to the Arithmetic Theory of Automorphic Functions_, Princeton University
  Press, 1971, §1.6.
-/

public section

open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- Over $`\mathbb{F}_2`, the center of $`\operatorname{SL}_2(\mathbb{F}_2)` is trivial, so
$`|\operatorname{PSL}_2(\mathbb{F}_2)| = |\operatorname{SL}_2(\mathbb{F}_2)| = 6`. -/
theorem card_fin_two_zmod_two : Nat.card PSL(2, ZMod 2) = 6 := by
  rw [← Nat.card_congr (TauCeti.Matrix.SignedQuotient.equivPSL (ZMod 2)).toEquiv,
    TauCeti.Matrix.SignedQuotient.card_fin_two_zmod_two]

/-- For an odd prime {lean}`p`, $`2 \cdot |\operatorname{PSL}_2(\mathbb{F}_p)| = p(p^2 - 1)`. -/
theorem two_mul_card_fin_two_zmod_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * Nat.card PSL(2, ZMod p) = p * (p ^ 2 - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Nat.card_congr (TauCeti.Matrix.SignedQuotient.equivPSL (ZMod p)).toEquiv,
    TauCeti.Matrix.SignedQuotient.two_mul_card_fin_two_zmod (by have := hp.two_le; omega),
    TauCeti.natCard_SL_fin_two_zmod]

/-- *Distinct primes have non-isomorphic projective special linear groups
$`\operatorname{PSL}_2(\mathbb{F}_p)`:* if
$`\operatorname{PSL}_2(\mathbb{F}_p) \simeq_{*} \operatorname{PSL}_2(\mathbb{F}_q)` with $`p, q`
prime, then $`p = q`. -/
theorem eq_of_fin_two_zmod_mulEquiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (e : PSL(2, ZMod p) ≃* PSL(2, ZMod q)) : p = q := by
  wlog hpq : p ≤ q generalizing p q
  · exact (this hq hp e.symm (by omega)).symm
  rcases hpq.eq_or_lt with rfl | hlt
  · rfl
  · exfalso
    have hcard : Nat.card PSL(2, ZMod p) = Nat.card PSL(2, ZMod q) := Nat.card_congr e.toEquiv
    have hq2 : q ≠ 2 := by have := hp.two_le; omega
    have hq_eq := two_mul_card_fin_two_zmod_prime hq hq2
    by_cases hp2 : p = 2
    · subst hp2
      rw [← hcard, card_fin_two_zmod_two] at hq_eq
      have : 3 * (3 ^ 2 - 1) ≤ q * (q ^ 2 - 1) :=
        Nat.mul_le_mul (by omega) (Nat.sub_le_sub_right (Nat.pow_le_pow_left (by omega) 2) 1)
      omega
    · have hp_eq := two_mul_card_fin_two_zmod_prime hp hp2
      have h1 : 1 < p ^ 2 := by nlinarith [hp.two_le]
      have h2 : p ^ 2 < q ^ 2 := by nlinarith [hp.two_le]
      have : p * (p ^ 2 - 1) < q * (q ^ 2 - 1) :=
        (Nat.mul_lt_mul_of_pos_right hlt (by omega)).trans
          (Nat.mul_lt_mul_of_pos_left (by omega) hq.pos)
      omega

end Matrix.ProjectiveSpecialLinearGroup
