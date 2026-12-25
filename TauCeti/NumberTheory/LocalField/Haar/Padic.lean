/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Haar.Basic
public import TauCeti.NumberTheory.LocalField.Padic
import scripts.DocRoles

set_option doc.verso true

/-!
# Normalized additive Haar measure and character on $`\mathbb{Q}_p`

This module specializes the local Haar measure and character formulas of
{module}`TauCeti.NumberTheory.LocalField.Haar.Basic` to the $`p`-adic numbers $`\mathbb{Q}_p`,
normalizing $`\operatorname{localAddHaar}(\mathbb{Q}_p)` on the $`p`-adic integers $`\mathbb{Z}_p`
and identifying $`\operatorname{distribHaarChar}(\mathbb{Q}_p, a)` with the $`p`-adic norm
$`\|a\|_+`.

## Main results

* {forward}`Padic.localAddHaar_padicIntSubring`, {forward}`Padic.localAddHaar_setOf_norm_le_one`,
  {forward}`Padic.localAddHaar_range_padicIntCoe`: $`\operatorname{localAddHaar}(\mathbb{Q}_p)`
  assigns mass one to {name}`PadicInt.subring` for $`p`, $`\{x \in \mathbb{Q}_p \mid \|x\| \le 1\}`,
  and the image of $`\mathbb{Z}_p`.
* {forward}`Padic.distribHaarChar_eq_nnnorm`:
  $`\operatorname{distribHaarChar}(\mathbb{Q}_p, a) = \|a\|_+`.
-/

public section

open MeasureTheory

namespace Padic

/-- The normalized additive Haar measure on $`\mathbb{Q}_p` gives {lean}`PadicInt.subring p` mass
one. -/
@[simp, grind =]
theorem localAddHaar_padicIntSubring (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] :
    TauCeti.localAddHaar ℚ_[p] (PadicInt.subring p : Set ℚ_[p]) = 1 := by
  rw [← integerRing_eq_subring p, TauCeti.localAddHaar_integer]

/-- The normalized additive Haar measure on $`\mathbb{Q}_p` gives the unit ball
{lean}`{x : ℚ_[p] | ‖x‖ ≤ 1}` mass one. -/
@[simp, grind =]
theorem localAddHaar_setOf_norm_le_one (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] :
    TauCeti.localAddHaar ℚ_[p] {x : ℚ_[p] | ‖x‖ ≤ 1} = 1 := by
  have h : {x : ℚ_[p] | ‖x‖ ≤ 1} = (PadicInt.subring p : Set ℚ_[p]) := by
    ext x
    simp [PadicInt.mem_subring_iff]
  rw [h, localAddHaar_padicIntSubring]

/-- The normalized additive Haar measure on $`\mathbb{Q}_p` gives the image of $`\mathbb{Z}_p` mass
one. -/
@[grind =]
theorem localAddHaar_range_padicIntCoe (p : ℕ) [Fact p.Prime] [MeasurableSpace ℚ_[p]]
    [BorelSpace ℚ_[p]] :
    TauCeti.localAddHaar ℚ_[p] (Set.range ((↑) : ℤ_[p] → ℚ_[p])) = 1 := by
  simp

/-- On $`\mathbb{Q}_p`, the distributive Haar character of a unit $`a \in \mathbb{Q}_p^x` coincides
with its {lean}`p`-adic norm $`\|a\|_+`. -/
@[simp, grind =]
theorem distribHaarChar_eq_nnnorm {p : ℕ} [Fact p.Prime] (a : ℚ_[p]ˣ) :
    distribHaarChar ℚ_[p] a = ‖(a : ℚ_[p])‖₊ := by
  rw [distribHaarChar_eq_normalizedAbsoluteValue a, normalizedAbsoluteValue_eq_nnnorm]

end Padic
