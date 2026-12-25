/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import TauCeti.NumberTheory.BinaryQuartic.Basic
import TauCeti.NumberTheory.BinaryQuartic.DiscriminantLocus
import TauCeti.NumberTheory.GeometricSieve.SquareDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Local density of binary quartic forms with discriminant divisible by $`p^2`

For every prime $`p`, the binary quartic forms over $`\mathbb{Z} / p^2` whose discriminant vanishes
make up a proportion $`O(p^{-2})` of all forms, uniformly in $`p`. This is the case $`n = 5` of the
local density of values divisible by $`p^2`
({name}`TauCeti.GeometricSieve.exists_sq_mul_ncard_zmod_sq_points_le`), applied to the discriminant
polynomial {name}`TauCeti.BinaryQuartic.discPoly`, which is coprime over $`\mathbb{Q}` to its
derivative in the last coefficient ({name}`TauCeti.BinaryQuartic.isRelPrime_discPoly_pderiv`).

## Main results

* {forward}`TauCeti.BinaryQuartic.exists_sq_mul_ncard_disc_eq_zero_le`: the bound
  $`p^2 \cdot \#\{f : \operatorname{disc}(f) = 0\} \le C \cdot p^{10}` over $`\mathbb{Z} / p^2`, for
  every prime $`p`.

## References

* M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), 191–242, proof of
  Theorem 2.21, display (43).
-/

public section

open MvPolynomial

namespace TauCeti.BinaryQuartic

/-- *Binary quartic forms with discriminant divisible by $`p^2`.* There is a constant {name}`C` such
that for every prime $`p`, the binary quartic forms over $`\mathbb{Z} / p^2` with vanishing
discriminant satisfy $`p^2 \cdot \#\{f\} \le C \cdot p^{10}`: they make up a proportion at most
$`C / p^2` of all forms. -/
theorem exists_sq_mul_ncard_disc_eq_zero_le :
    ∃ C : ℕ, ∀ p : ℕ, p.Prime →
      p ^ 2 * {f : BinaryQuartic (ZMod (p ^ 2)) | disc f = 0}.ncard ≤ C * p ^ 10 := by
  obtain ⟨C, hC⟩ := GeometricSieve.exists_sq_mul_ncard_zmod_sq_points_le (discPoly ℤ)
    (Fin.last 4) (by
      rw [map_discPoly]
      exact isRelPrime_discPoly_pderiv (by norm_num) (by norm_num))
  refine ⟨C, fun p hp ↦ ?_⟩
  have h := hC p hp
  simp only [aeval_def, ← eval_map, map_discPoly, eval_discPoly, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h
  exact h

end TauCeti.BinaryQuartic
