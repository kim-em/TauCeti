/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Expand
import scripts.DocRoles

set_option doc.verso true

/-!
# Division polynomials in characteristic $`p` are $`p`-th power substitutions

In characteristic $`p` the low division polynomials of a Weierstrass curve lie in the image of
{name}`Polynomial.expand` applied to $`R` and $`p`, that is, they are polynomials in $`X^p`. This is
the base case of the factorisation of the $`p`-power isogeny through Frobenius (Silverman III.6.2):
the terms that obstruct it all carry a factor of $`p`.

Concretely, in characteristic $`2` the $`2 \cdot b_6 \cdot X` term of $`\Phi_2` and the $`4X^3`,
$`2b_4X` terms of $`\Psi\mathrm{Sq}_2` vanish; in characteristic $`3` the $`3X^4`, $`3b_4X^2`,
$`3b_6X` terms of $`\Psi_3` vanish. Everything is stated over an arbitrary commutative ring carrying
{name}`CharP`, so it specialises unchanged to a field or to a universal polynomial ring.

## Main results

* {forward}`WeierstrassCurve.Φ_two_mem_range_expand`,
  {forward (full := WeierstrassCurve.ΨSq_two_mem_range_expand)}`ΨSq_two_mem_range_expand`:
  characteristic two.
* {forward}`WeierstrassCurve.Ψ₃_mem_range_expand`,
  {forward (full := WeierstrassCurve.ΨSq_three_mem_range_expand)}`ΨSq_three_mem_range_expand`,
  {forward (full := WeierstrassCurve.Φ_three_mem_range_expand)}`Φ_three_mem_range_expand`:
  characteristic three.

## Provenance

Ported from the AINTLIB HasseWeil project (Apache-2.0), revision 513e83879e2f, file
HasseWeil/Verschiebung/DivPolyExpand.lean, declarations Φ\_two\_mem\_expand\_two\_charP,
ΨSq\_two\_mem\_expand\_two\_charP, Ψ₃\_mem\_expand\_three\_charP,
ΨSq\_three\_mem\_expand\_three\_charP and Φ\_three\_mem\_expand\_three\_charP. The witness cubic for
$`\Phi_3` and the {tactic}`linear_combination` certificate that verifies it are the source's. The
characteristic-three relation $`b_8 = b_2b_6 - b_4^2` the source also proves is Mathlib's
{name}`WeierstrassCurve.b_relation_of_char_three`.
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- In characteristic two, $`\Phi_2` is a polynomial in $`X^2`.

$`\Phi_2 = X^4 - b_4X^2 - 2b_6X - b_8`, and the $`2b_6X` term vanishes. -/
theorem Φ_two_mem_range_expand [CharP R 2] : W.Φ 2 ∈ Set.range (expand R 2) := by
  refine ⟨X ^ 2 - C W.b₄ * X - C W.b₈, ?_⟩
  simp only [Φ_two, map_sub, map_mul, map_pow, expand_C, expand_X, C_ofNat]
  linear_combination (X * C W.b₆) * CharP.ofNat_eq_zero R[X] 2

/-- In characteristic two, $`\Psi\mathrm{Sq}_2` is a polynomial in $`X^2`.

$`\Psi\mathrm{Sq}_2 = \Psi_2\mathrm{Sq} = 4X^3 + b_2X^2 + 2b_4X + b_6`, and the $`4X^3` and $`2b_4X`
terms vanish. -/
theorem ΨSq_two_mem_range_expand [CharP R 2] : W.ΨSq 2 ∈ Set.range (expand R 2) := by
  refine ⟨C W.b₂ * X + C W.b₆, ?_⟩
  simp only [ΨSq_two, Ψ₂Sq, map_add, map_mul, expand_C, expand_X, C_ofNat]
  linear_combination (-2 * X ^ 3 - X * C W.b₄) * CharP.ofNat_eq_zero R[X] 2

/-- In characteristic three, {name}`Ψ₃` is a polynomial in $`X^3`.

$`\Psi_3 = 3X^4 + b_2X^3 + 3b_4X^2 + 3b_6X + b_8`, and every term with a factor of $`3` vanishes. -/
theorem Ψ₃_mem_range_expand [CharP R 3] : W.Ψ₃ ∈ Set.range (expand R 3) := by
  refine ⟨C W.b₂ * X + C W.b₈, ?_⟩
  simp only [Ψ₃, map_add, map_mul, expand_C, expand_X]
  linear_combination -(X ^ 4 + C W.b₄ * X ^ 2 + C W.b₆ * X) * CharP.ofNat_eq_zero R[X] 3

/-- In characteristic three, $`\Psi\mathrm{Sq}_3 = \Psi_3^2` is a polynomial in $`X^3`. -/
theorem ΨSq_three_mem_range_expand [CharP R 3] : W.ΨSq 3 ∈ Set.range (expand R 3) := by
  obtain ⟨g, hg⟩ := W.Ψ₃_mem_range_expand
  exact ⟨g ^ 2, by rw [W.ΨSq_three, ← hg, map_pow]⟩

/-- In characteristic three, $`\Phi_3` is a polynomial in $`X^3`: explicitly,
$`\Phi_3 = \operatorname{expand}(3, g)` for the cubic
$`g = X^3 - b_2b_4X^2 + (b_2^2b_4^2 - b_2^3b_6 + b_2b_4b_6)X + (b_4^3b_6 - b_2b_4b_6^2 + b_6^3)`. -/
theorem Φ_three_mem_range_expand [CharP R 3] : W.Φ 3 ∈ Set.range (expand R 3) := by
  have hbC : C W.b₈ = C W.b₂ * C W.b₆ - C W.b₄ ^ 2 := by
    rw [W.b_relation_of_char_three, map_sub, map_mul, map_pow]
  refine ⟨X ^ 3 - C W.b₂ * C W.b₄ * X ^ 2 +
    (C W.b₂ ^ 2 * C W.b₄ ^ 2 - C W.b₂ ^ 3 * C W.b₆ + C W.b₂ * C W.b₄ * C W.b₆) * X +
    (C W.b₄ ^ 3 * C W.b₆ - C W.b₂ * C W.b₄ * C W.b₆ ^ 2 + C W.b₆ ^ 3), ?_⟩
  simp only [Φ_three, Ψ₃, preΨ₄, Ψ₂Sq, map_add, map_sub, map_mul, map_pow, map_ofNat,
    expand_C, expand_X]
  -- The difference of the two sides is `3 * M + N * (b₂b₆ − b₄² − b₈)` for the explicit
  -- polynomials `M`, `N` below (computed symbolically over `ℤ`). The `b`-relation enters as an
  -- identity between constants `C _` rather than being rewritten into the goal, which keeps
  -- elaboration within the default heartbeat budget.
  linear_combination (2 * C W.b₄ * X ^ 7 + 8 * C W.b₆ * X ^ 6 +
      (13 * C W.b₂ * C W.b₆ - 11 * C W.b₄ ^ 2) * X ^ 5 +
      (4 * C W.b₂ ^ 2 * C W.b₆ - 4 * C W.b₂ * C W.b₄ ^ 2 + C W.b₄ * C W.b₆) * X ^ 4 +
      (6 * C W.b₂ * C W.b₄ * C W.b₆ - 6 * C W.b₄ ^ 3 - C W.b₆ ^ 2) * X ^ 3 +
      (C W.b₂ ^ 2 * C W.b₄ * C W.b₆ - C W.b₂ * C W.b₄ ^ 3 + C W.b₂ * C W.b₆ ^ 2 -
        2 * C W.b₄ ^ 2 * C W.b₆) * X ^ 2 +
      (C W.b₂ * C W.b₄ ^ 2 * C W.b₆ - C W.b₄ ^ 4 - C W.b₄ * C W.b₆ ^ 2) * X) *
      CharP.ofNat_eq_zero R[X] 3 +
    (34 * X ^ 5 + 12 * C W.b₂ * X ^ 4 + (C W.b₂ ^ 2 + 18 * C W.b₄) * X ^ 3 +
      (3 * C W.b₂ * C W.b₄ + 4 * C W.b₆) * X ^ 2 + (3 * C W.b₄ ^ 2 - C W.b₈) * X +
      C W.b₄ * C W.b₆) * hbC

end WeierstrassCurve
