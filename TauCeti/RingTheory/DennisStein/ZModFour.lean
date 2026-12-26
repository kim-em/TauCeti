/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.RingTheory.DennisStein.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A detector on the Dennis–Stein group of $`\mathbb{Z}/4`

Over $`\mathbb{Z}/4` a pair $`(r, s)` is admissible exactly when $`r \cdot s` is even. The function
$`\lambda` on pairs with values in $`\mathbb{Z}/2` given by
$`\lambda(2, 2) = \lambda(2, 3) = \lambda(3, 2) = 1` and $`\lambda = 0` on all other pairs satisfies
the Dennis–Stein relations D1–D3 on admissible pairs, a finite check. It therefore induces an
additive map $`D(\mathbb{Z}/4) \to \mathbb{Z}/2` (additive), which detects the symbol
$`\langle3, 2\rangle`.

Consequently $`D(\mathbb{Z}/4)` is not zero, and the reduction map
$`D(\mathbb{Z}/4) \to D(\mathbb{Z}/2)` is not injective: it sends $`\langle3, 2\rangle` to
$`\langle1, 0\rangle = 0`. In the lift-change sequence for $`\mathbb{Z}/4 \to \mathbb{Z}/2`, whose
kernel $`(2)` is the maximal ideal of the local ring $`\mathbb{Z}/4`, the image of the relative
group is therefore nonzero. Through the local Dennis–Stein presentation, $`\langle3, 2\rangle` is
the symbol $`\{-1, -1\}` generating $`K_2(\mathbb{Z}/4) \cong \mathbb{Z}/2`.

## Main definitions and results

* {forward}`TauCeti.DennisSteinGroup.zmodFourDetector`: the map $`D(\mathbb{Z}/4) \to \mathbb{Z}/2`
  (additive) induced by $`\lambda`.
* {forward}`TauCeti.DennisSteinGroup.symbol_three_two_ne_zero`: $`\langle3, 2\rangle \ne 0` in
  $`D(\mathbb{Z}/4)`.
* {forward}`TauCeti.DennisSteinGroup.ker_map_zmodFour_zmodTwo_ne_bot`: the reduction map
  $`D(\mathbb{Z}/4) \to D(\mathbb{Z}/2)` has nonzero kernel.

## References

* C. A. Weibel, _The K-book_, Graduate Studies in Mathematics 145, AMS (2013), Exercise III.5.13.
-/

public section

namespace TauCeti

namespace DennisSteinGroup

/-- In $`\mathbb{Z}/4` the units are exactly the elements squaring to $`1`, which makes
admissibility a decidable condition. -/
private theorem isUnit_iff_mul_self_eq_one (x : ZMod 4) : IsUnit x ↔ x * x = 1 := by
  refine ⟨?_, fun h => IsUnit.of_mul_eq_one x h⟩
  rintro ⟨u, rfl⟩
  revert u
  decide

/-- The detector table on $`\mathbb{Z}/4`: $`1` at $`(2, 2)`, $`(2, 3)` and $`(3, 2)`, and $`0`
elsewhere. -/
private def zmodFourTable (r s : ZMod 4) : ZMod 2 :=
  if (r = 2 ∧ s = 2) ∨ (r = 2 ∧ s = 3) ∨ (r = 3 ∧ s = 2) then 1 else 0

/-- The map $`D(\mathbb{Z}/4) \to \mathbb{Z}/2` (additive) sending $`\langle2, 2\rangle`,
$`\langle2, 3\rangle` and $`\langle3, 2\rangle` to $`1` and every other admissible symbol to $`0`.
-/
noncomputable def zmodFourDetector : DennisSteinGroup (ZMod 4) →+ ZMod 2 :=
  lift zmodFourTable
    (by simp_rw [isUnit_iff_mul_self_eq_one]; decide)
    (by simp_rw [isUnit_iff_mul_self_eq_one]; decide)
    (by simp_rw [isUnit_iff_mul_self_eq_one]; decide)

/-- The detector takes the value $`1` on $`\langle2, 2\rangle`. -/
@[simp]
theorem zmodFourDetector_symbol_two_two : zmodFourDetector (symbol (2 : ZMod 4) 2) = 1 := by
  rw [zmodFourDetector, lift_symbol _ _ _ _ (by rw [isUnit_iff_mul_self_eq_one]; decide)]
  decide

/-- The detector takes the value $`1` on $`\langle2, 3\rangle`. -/
@[simp]
theorem zmodFourDetector_symbol_two_three : zmodFourDetector (symbol (2 : ZMod 4) 3) = 1 := by
  rw [zmodFourDetector, lift_symbol _ _ _ _ (by rw [isUnit_iff_mul_self_eq_one]; decide)]
  decide

/-- The detector takes the value $`1` on $`\langle3, 2\rangle`. -/
@[simp]
theorem zmodFourDetector_symbol_three_two : zmodFourDetector (symbol (3 : ZMod 4) 2) = 1 := by
  rw [zmodFourDetector, lift_symbol _ _ _ _ (by rw [isUnit_iff_mul_self_eq_one]; decide)]
  decide

/-- The symbol $`\langle3, 2\rangle` is nonzero in $`D(\mathbb{Z}/4)`; in particular
$`D(\mathbb{Z}/4)` is not trivial. -/
theorem symbol_three_two_ne_zero : symbol (3 : ZMod 4) 2 ≠ 0 := fun h => by
  simpa [h] using zmodFourDetector_symbol_three_two

/-- The reduction $`\mathbb{Z}/4 \to \mathbb{Z}/2` induces a map
$`D(\mathbb{Z}/4) \to D(\mathbb{Z}/2)` with nonzero kernel: it kills $`\langle3, 2\rangle`, whose
image is $`\langle1, 0\rangle`. -/
theorem ker_map_zmodFour_zmodTwo_ne_bot :
    (map (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))).ker ≠ ⊥ := by
  intro h
  refine symbol_three_two_ne_zero ((AddMonoidHom.ker_eq_bot_iff _).1 h ?_)
  rw [map_symbol _ (by rw [isUnit_iff_mul_self_eq_one]; decide), map_zero]
  have h₂ : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 := by decide
  rw [h₂, symbol_zero_right]

end DennisSteinGroup

end TauCeti
