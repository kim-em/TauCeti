/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Weights.StructureConstant.Symmetry
import scripts.DocRoles

set_option doc.verso true

/-!
# The square of a Chevalley structure constant

Let $`x` be an {name}`TauCeti.IsSl2System`, so its opposite root vectors are normalized by

$$`[x(\alpha), x(-\alpha)] = \alpha^\vee.`

Suppose also that a Lie endomorphism sends the root vectors at $`\alpha`, $`\beta`, and
$`\gamma = \alpha + \beta` to the negatives of their opposite root vectors. This is the local part
of the Chevalley-involution compatibility required of a Chevalley system. Writing

$$`[x(\alpha), x(\beta)] = N\,x(\gamma), \qquad [x(-\alpha), x(\gamma)] = M\,x(\beta),`

the Chevalley-involution and cyclic Killing-form symmetries give

$$`M\,B(x(\beta), x(-\beta)) = N\,B(x(\gamma), x(-\gamma)).`

The root-string calculation gives $`N M = q(p + 1)`, where
$`\beta - p\alpha, \ldots, \beta, \ldots, \beta + q\alpha` is the $`\alpha`-string through $`\beta`.
Combining them determines the square of $`N`:

$$`N^2\,B(x(\gamma), x(-\gamma)) = q(p + 1)\,B(x(\beta), x(-\beta)).`

This weighted square identity is the local normalization calculation in the Chevalley basis
theorem. The usual root-length identity

$$`q\,B(x(\beta), x(-\beta)) = (p + 1)\,B(x(\gamma), x(-\gamma))`

then gives $`N = \pm(p + 1)`. The last two theorems expose precisely that cancellation step, so the
remaining global construction only has to supply a compatible Chevalley system and the standard
root-length identity; it does not have to repeat the structure-constant algebra.

## Main results

* {forward}`TauCeti.IsSl2System.structureConstant_neg_add_mul_killingForm_eq`: the two consecutive
  structure constants in the root string are related by the Killing pairings.
* {forward}`TauCeti.IsSl2System.structureConstant_sq_mul_killingForm_eq`: the weighted square
  identity.
* {forward}`TauCeti.IsSl2System.structureConstant_sq_eq_natCast_sq_of_killingForm_ratio`: the square
  is $`(p + 1)^2` once the root-length ratio is supplied.
* {forward}`TauCeti.IsSl2System.structureConstant_eq_natCast_or_eq_neg_natCast_of_killingForm_ratio`:
  the resulting Chevalley normalization $`N = \pm(p + 1)`.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, §25.2.
* R. W. Carter, _Simple Groups of Lie Type_, §4.1.
-/

public section

namespace TauCeti

open LieAlgebra LieModule LieAlgebra.IsKilling

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

namespace IsSl2System

variable {x : Weight K H L → L} (hx : IsSl2System x)
  (α β γ : Weight K H L) (hβ : β.IsNonZero) (hγ : γ.IsNonZero)
  (hαβ : (γ : H → K) = (α : H → K) + β)
  (e : L →ₗ⁅K⁆ L)
  (heα : e (x α) = -x (-α)) (heβ : e (x β) = -x (-β))
  (heγ : e (x γ) = -x (-γ))

include hx hβ hγ hαβ heα heβ heγ

/-- The structure constant for {lean}`⁅x (-α), x γ⁆` times the Killing pairing at {lean}`β` equals
the structure constant for {lean}`⁅x α, x β⁆` times the Killing pairing at {lean}`γ`, provided the
three root vectors are compatible with a Chevalley involution.

This is the relation that lets the root-string product formula determine a square rather than only
a product of two a priori unrelated constants. -/
theorem structureConstant_neg_add_mul_killingForm_eq :
    hx.structureConstant (-α) γ β hβ (by
        rw [Weight.coe_neg, hαβ]
        abel) * killingForm K L (x β) (x (-β)) =
      hx.structureConstant α β γ hγ hαβ * killingForm K L (x γ) (x (-γ)) := by
  have h := hx.structureConstant_neg_neg_mul_killingForm_eq α β γ hγ hαβ hβ
  rw [hx.structureConstant_neg_neg_of_hom α β γ hγ hαβ e heα heβ heγ] at h
  simpa only [neg_mul, neg_inj] using h.symm

/-- *Weighted square formula for a Chevalley structure constant.* If $`\gamma = \alpha + \beta` and
the root vectors at {lean}`α`, {lean}`β`, and {lean}`γ` are compatible with a Chevalley involution,
then

```
N(α, β)² B(x γ, x (-γ)) = q (p + 1) B(x β, x (-β)),
```

where $`p = \operatorname{chainBotCoeff}(\alpha, \beta)` and
$`q = \operatorname{chainTopCoeff}(\alpha, \beta)`.

Unlike the product formula in {name}`TauCeti.IsSl2System.structureConstant_mul_structureConstant`,
this determines the square of the single constant attached to {lean}`⁅x α, x β⁆`. -/
theorem structureConstant_sq_mul_killingForm_eq :
    hx.structureConstant α β γ hγ hαβ ^ 2 * killingForm K L (x γ) (x (-γ)) =
      (chainTopCoeff α β * (chainBotCoeff α β + 1) : ℕ) *
        killingForm K L (x β) (x (-β)) := by
  have hratio := hx.structureConstant_neg_add_mul_killingForm_eq α β γ hβ hγ hαβ
    e heα heβ heγ
  have hproduct := hx.structureConstant_mul_structureConstant α β γ hγ hαβ hβ
  calc
    hx.structureConstant α β γ hγ hαβ ^ 2 * killingForm K L (x γ) (x (-γ)) =
        hx.structureConstant α β γ hγ hαβ *
          (hx.structureConstant α β γ hγ hαβ *
            killingForm K L (x γ) (x (-γ))) := by ring
    _ = hx.structureConstant α β γ hγ hαβ *
          (hx.structureConstant (-α) γ β hβ (by
              rw [Weight.coe_neg, hαβ]
              abel) * killingForm K L (x β) (x (-β))) := by rw [hratio]
    _ = (hx.structureConstant α β γ hγ hαβ *
          hx.structureConstant (-α) γ β hβ (by
            rw [Weight.coe_neg, hαβ]
            abel)) * killingForm K L (x β) (x (-β)) := by ring
    _ = (chainTopCoeff α β * (chainBotCoeff α β + 1) : ℕ) *
          killingForm K L (x β) (x (-β)) := by rw [hproduct]

/-- If the Killing pairings along a root string satisfy the standard root-length ratio, then the
square of the corresponding Chevalley-compatible structure constant is $`(p + 1)^2`.

The hypothesis is separated from the structure-constant calculation because it is a statement
about the invariant form of the root system, independent of the choice of root vectors. -/
theorem structureConstant_sq_eq_natCast_sq_of_killingForm_ratio
    (hlength : (chainTopCoeff α β : K) * killingForm K L (x β) (x (-β)) =
      (chainBotCoeff α β + 1 : ℕ) * killingForm K L (x γ) (x (-γ))) :
    hx.structureConstant α β γ hγ hαβ ^ 2 =
      ((chainBotCoeff α β + 1 : ℕ) : K) ^ 2 := by
  have hsquare := hx.structureConstant_sq_mul_killingForm_eq α β γ hβ hγ hαβ
    e heα heβ heγ
  have hkill : killingForm K L (x γ) (x (-γ)) ≠ 0 :=
    killingForm_ne_zero_of_mem_rootSpace hγ (hx.mem_rootSpace γ) (hx.ne_zero γ hγ)
      (hx.mem_rootSpace (-γ)) (hx.ne_zero (-γ) hγ.neg)
  apply mul_right_cancel₀ hkill
  rw [hsquare]
  calc
    (chainTopCoeff α β * (chainBotCoeff α β + 1) : ℕ) *
        killingForm K L (x β) (x (-β)) =
      ((chainBotCoeff α β + 1 : ℕ) : K) *
        ((chainTopCoeff α β : K) * killingForm K L (x β) (x (-β))) := by
          push_cast
          ring
    _ = ((chainBotCoeff α β + 1 : ℕ) : K) *
        (((chainBotCoeff α β + 1 : ℕ) : K) *
          killingForm K L (x γ) (x (-γ))) := by rw [hlength]
    _ = ((chainBotCoeff α β + 1 : ℕ) : K) ^ 2 *
        killingForm K L (x γ) (x (-γ)) := by ring

/-- Under the standard root-length ratio, a Chevalley-compatible structure constant is
$`p + 1` or its negative. This is the integral normalization used by the Kostant form. -/
theorem structureConstant_eq_natCast_or_eq_neg_natCast_of_killingForm_ratio
    (hlength : (chainTopCoeff α β : K) * killingForm K L (x β) (x (-β)) =
      (chainBotCoeff α β + 1 : ℕ) * killingForm K L (x γ) (x (-γ))) :
    hx.structureConstant α β γ hγ hαβ = ((chainBotCoeff α β + 1 : ℕ) : K) ∨
      hx.structureConstant α β γ hγ hαβ = -((chainBotCoeff α β + 1 : ℕ) : K) :=
  sq_eq_sq_iff_eq_or_eq_neg.mp <|
    hx.structureConstant_sq_eq_natCast_sq_of_killingForm_ratio α β γ hβ hγ hαβ
      e heα heβ heγ hlength

end IsSl2System

end TauCeti
