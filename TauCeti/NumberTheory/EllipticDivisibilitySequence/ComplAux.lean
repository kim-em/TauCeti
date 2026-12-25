/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.EllipticDivisibilitySequence
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# The auxiliary term of the second complement of a normalised EDS

Mathlib defines the second complement of a normalised EDS as a difference,

{lean}`∀ {R : Type} [CommRing R] (b c d : R) (k : ℤ), complEDS₂ b c d k = (preNormEDS (b ^ 4) c d (k - 1) ^ 2 * preNormEDS (b ^ 4) c d (k + 2) - preNormEDS (b ^ 4) c d (k - 2) * preNormEDS (b ^ 4) c d (k + 1) ^ 2) * (if Even k then 1 else b)`,

with the two summands written out inline. This file names the subtracted one,

$`\operatorname{complEDS_2Aux}(b, c, d, m) = \operatorname{preNormEDS}(b^4, c, d, m - 2) \cdot \operatorname{preNormEDS}(b^4, c, d, m + 1)^2 \cdot (\text{if } m \text{ even then } 1 \text{ else } b)`,

so that the decomposition {name}`complEDS₂` $`=` (first term) $`-` {forward}`complEDS₂Aux` can be
used as an identity rather than re-expanded at each use. That decomposition is what expresses the
second complement through the invariant of an elliptic net, and the auxiliary term is an ingredient
of the division polynomial $`\omega` of a Weierstrass curve.

## Main definitions

* {forward}`complEDS₂Aux`: the subtracted summand of Mathlib's {name}`complEDS₂`.

## Main results

* {forward}`complEDS₂_eq_sub_complEDS₂Aux`: {name}`complEDS₂` is its first summand minus
  {forward}`complEDS₂Aux`.
* {forward}`complEDS₂Aux_mul_b`: one factor of $`b` turns the auxiliary term into
  $`\operatorname{normEDS}(b, c, d, m - 2) \cdot \operatorname{normEDS}(b, c, d, m + 1)^2`. This is
  the companion of Mathlib's {name}`complEDS₂_mul_b`.
* {forward}`complEDS₂Aux_zero`, {forward}`complEDS₂Aux_one`, {forward}`complEDS₂Aux_two`: the values
  $`-1`, $`-b` and $`0` at the base indices.
* {forward}`map_complEDS₂Aux`: the auxiliary term is natural in the coefficient ring.

## Implementation notes

The definition is stated with {name}`preNormEDS` and the parity factor
$`\text{if } m \text{ even then } 1 \text{ else } b`, exactly as in Mathlib's {name}`complEDS₂`,
rather than through {name}`normEDS`. This keeps it literally a summand of Mathlib's definition.
Since $`\operatorname{normEDS}(b, c, d, n)` is
$`\operatorname{preNormEDS}(b^4, c, d, n) \cdot (\text{if } n \text{ even then } b \text{ else } 1)`,
passing to {name}`normEDS` in {forward}`complEDS₂Aux_mul_b` only moves parity factors; the $`b^4`
rescaling is the same on both sides.

## Provenance

Ported from D. K. Angdinata's
[LutzNagell/EllipticDivisibilitySequence.lean][EllipticDivisibilitySequence] in AINTLIB
([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, main at
[1c1c74664e40071c2c2165bc55ca2616a67ccd6b][AINTLIB-1c1c746]), declarations compl₂EDSAux,
compl₂EDSAux_two, compl₂EDSAux_mul_b and map_compl₂EDSAux, which also appear in Mathlib PR
#13057 by the same author. They are renamed here after Mathlib's later rename from compl₂EDS to
{name}`complEDS₂`, and kept in the root namespace beside {name}`complEDS₂`, {name}`normEDS` and
{name}`preNormEDS`.

[EllipticDivisibilitySequence]: https://github.com/CBirkbeck/AINTLIB/blob/1c1c74664e40071c2c2165bc55ca2616a67ccd6b/projects/NagellLutz/LutzNagell/EllipticDivisibilitySequence.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-1c1c746]: https://github.com/CBirkbeck/AINTLIB/tree/1c1c74664e40071c2c2165bc55ca2616a67ccd6b
-/

public section

variable {R S : Type*} [CommRing R] [CommRing S] (b c d : R) (m : ℤ)

/-- The subtracted summand of Mathlib's {name}`complEDS₂`, named so that the decomposition of the
second complement into its two terms is available as an identity. -/
def complEDS₂Aux : R :=
  preNormEDS (b ^ 4) c d (m - 2) * preNormEDS (b ^ 4) c d (m + 1) ^ 2 * if Even m then 1 else b

/-- The defining formula for {name}`complEDS₂Aux`. It is deliberately not {attr}`@[simp]`, so that
{tactic}`simp` does not undo the naming of the term; rewrite with
{forward}`complEDS₂_eq_sub_complEDS₂Aux` when the decomposition of {name}`complEDS₂` is what is
wanted. -/
theorem complEDS₂Aux_def : complEDS₂Aux b c d m =
    preNormEDS (b ^ 4) c d (m - 2) * preNormEDS (b ^ 4) c d (m + 1) ^ 2 *
      if Even m then 1 else b := (rfl)

/-- The auxiliary term at $`0` is $`-1`. -/
@[simp]
theorem complEDS₂Aux_zero : complEDS₂Aux b c d 0 = -1 := by simp [complEDS₂Aux_def]

/-- The auxiliary term at $`1` is $`-b`. -/
@[simp]
theorem complEDS₂Aux_one : complEDS₂Aux b c d 1 = -b := by simp [complEDS₂Aux_def]

/-- The auxiliary term vanishes at $`2`, since its first factor is {lean}`(preNormEDS _ _ _ 0 : R)`.
-/
@[simp]
theorem complEDS₂Aux_two : complEDS₂Aux b c d 2 = 0 := by simp [complEDS₂Aux_def]

/-- The second complement is its first summand minus {name}`complEDS₂Aux`. -/
theorem complEDS₂_eq_sub_complEDS₂Aux :
    complEDS₂ b c d m =
      preNormEDS (b ^ 4) c d (m - 1) ^ 2 * preNormEDS (b ^ 4) c d (m + 2) *
        (if Even m then 1 else b) - complEDS₂Aux b c d m := by
  rw [complEDS₂, complEDS₂Aux_def, sub_mul]

/-- *Multiplying the auxiliary term by {lean}`b` returns it to the normalised sequence.* The single
{lean}`b` converts the auxiliary term's own parity factor into the two that {name}`normEDS` carries
at $`m - 2` and $`m + 1`: each side contributes {lean}`b` for even {lean}`m` and $`b^2` for odd
{lean}`m`. Companion of Mathlib's {name}`complEDS₂_mul_b`. -/
theorem complEDS₂Aux_mul_b :
    complEDS₂Aux b c d m * b = normEDS b c d (m - 2) * normEDS b c d (m + 1) ^ 2 := by
  simp_rw [complEDS₂Aux_def, normEDS, Int.even_add, Int.even_sub, Int.not_even_one, even_two,
    iff_false, iff_true]
  split_ifs <;> ring1

variable {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)

/-- The auxiliary term is natural in the coefficient ring. -/
@[simp]
theorem map_complEDS₂Aux :
    f (complEDS₂Aux b c d m) = complEDS₂Aux (f b) (f c) (f d) m := by
  simp [complEDS₂Aux_def, apply_ite f]
