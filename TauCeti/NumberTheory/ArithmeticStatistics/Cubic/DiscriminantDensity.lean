/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
import TauCeti.Algebra.Polynomial.Cubic.DiscriminantLocus
import TauCeti.NumberTheory.GeometricSieve.SquareDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Local density of binary cubic forms with discriminant divisible by $`p^2`

For every prime $`p`, the binary cubic forms over $`\mathbb{Z} / p^2` whose discriminant vanishes
make up a proportion $`O(p^{-2})` of all forms, uniformly in $`p`. This is the case $`n = 4` of the
local density of values divisible by $`p^2`
({name}`TauCeti.GeometricSieve.exists_sq_mul_ncard_zmod_sq_points_le`), applied to the discriminant
polynomial {name}`TauCeti.Cubic.discrPoly`, which is coprime over $`\mathbb{Q}` to its derivative in
the last coefficient ({name}`TauCeti.Cubic.isRelPrime_discrPoly_pderiv`).

## Main results

* {forward}`TauCeti.Cubic.exists_sq_mul_ncard_discr_eq_zero_le`: the bound
  $`p^2 \cdot \#\{(a, b, c, d) : \operatorname{discr} = 0\} \le C \cdot p^8` over
  $`\mathbb{Z} / p^2`, for every prime $`p`.

## References

* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, arXiv:1402.0031, Lemma 3.6.
-/

public section

open MvPolynomial

namespace TauCeti.Cubic

/-- *Binary cubic forms with discriminant divisible by $`p^2`.* There is a constant {name}`C` such
that for every prime $`p`, the binary cubic forms $`a x^3 + b x^2 y + c x y^2 + d y^3` over
$`\mathbb{Z} / p^2` with vanishing discriminant satisfy
$`p^2 \cdot \#\{(a, b, c, d)\} \le C \cdot p^8`: they make up a proportion at most $`C / p^2` of all
forms. -/
theorem exists_sq_mul_ncard_discr_eq_zero_le :
    ∃ C : ℕ, ∀ p : ℕ, p.Prime →
      p ^ 2 * {v : Fin 4 → ZMod (p ^ 2) | Cubic.discr ⟨v 0, v 1, v 2, v 3⟩ = 0}.ncard ≤
        C * p ^ 8 := by
  obtain ⟨C, hC⟩ := GeometricSieve.exists_sq_mul_ncard_zmod_sq_points_le (discrPoly ℤ)
    (Fin.last 3) (by
      rw [map_discrPoly]
      exact isRelPrime_discrPoly_pderiv (by norm_num) (by norm_num))
  refine ⟨C, fun p hp ↦ ?_⟩
  have h := hC p hp
  simp only [aeval_def, ← eval_map, map_discrPoly, eval_discrPoly, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h
  exact h

end TauCeti.Cubic
