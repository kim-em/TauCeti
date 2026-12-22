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
# Opposite structure constants multiply to $`-(p + 1)^2`

Let $`x` be an {name (full := TauCeti.IsSl2System)}`IsSl2System` in a finite-dimensional Lie algebra
with non-degenerate Killing form over a field of characteristic zero, so that
$`[x(\alpha), x(-\alpha)] = \alpha^\vee`, and let $`\gamma = \alpha + \beta` be a root. Writing

```
⁅x α, x β⁆ = N(α, β) x γ,
```

this file proves the identity

```
N(α, β) * N(-α, -β) = -(p + 1)²,      p = chainBotCoeff α β.
```

Nothing beyond the normalisation $`[x(\alpha), x(-\alpha)] = \alpha^\vee` is assumed: no Chevalley
involution, and no integrality of the constants. The proof combines the root-string product formula,
the cyclic Killing-form symmetry applied to the triple $`(\gamma, -\alpha, \beta)`, and the
invariant root-length ratio.

The identity is exactly the rescaling invariant of a normalised system. Replacing $`x` by
$`c \alpha \cdot x \alpha` with $`c(\alpha) \cdot c(-\alpha) = 1` multiplies $`N(\alpha, \beta)` by
$`c(\alpha) \cdot c(\beta) / c(\gamma)` and $`N(-\alpha, -\beta)` by its inverse, so the product is
the same for every normalised system, and the two constants determine each other. The consequence
recorded here is that the Chevalley-involution symmetry $`N(-\alpha, -\beta) = -N(\alpha, \beta)`
holds precisely when $`N(\alpha, \beta)` is one of the Chevalley integers $`\pm(p + 1)`. That
equivalence turns the compatibility with a Chevalley involution, which is data, into a property of
the structure constants alone.

## Main results

* {forward}`TauCeti.IsSl2System.structureConstant_mul_structureConstant_neg_neg`: the product
  identity.
* {forward}`TauCeti.IsSl2System.structureConstant_neg_neg_eq_neg_iff`: the Chevalley-involution
  symmetry holds exactly when the constant is $`\pm(p + 1)`.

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
  (α β γ : Weight K H L) (hα : α.IsNonZero) (hβ : β.IsNonZero) (hγ : γ.IsNonZero)
  (hαβ : (γ : H → K) = (α : H → K) + β)

include hx hα hβ hγ hαβ

/-- *Opposite structure constants multiply to $`-(p + 1)^2`.* For a normalised root-vector system
and a root $`\gamma = \alpha + \beta`,

```
N(α, β) * N(-α, -β) = -(p + 1)²,
```

where $`p = \operatorname{chainBotCoeff}(\alpha, \beta)`. No compatibility with a Chevalley
involution is assumed: the identity holds for every normalised system, and is invariant under the
rescalings that relate two of them.

The proof multiplies the root-string product formula
$`N(\alpha, \beta) N(-\alpha, \gamma) = q (p + 1)` by the cyclic Killing-form symmetry of the triple
$`(\gamma, -\alpha, \beta)`, which rewrites $`N(-\alpha, \gamma)` in terms of $`N(-\alpha, -\beta)`,
and then cancels $`q` against the invariant root-length ratio
$`q B(x \beta, x (-\beta)) = (p + 1) B(x \gamma, x (-\gamma))`. -/
theorem structureConstant_mul_structureConstant_neg_neg :
    hx.structureConstant α β γ hγ hαβ *
        hx.structureConstant (-α) (-β) (-γ) hγ.neg (by
          rw [Weight.coe_neg, Weight.coe_neg, Weight.coe_neg, hαβ]
          abel) =
      -(((chainBotCoeff α β + 1 : ℕ) : K) ^ 2) := by
  have hprod := hx.structureConstant_mul_structureConstant α β γ hγ hαβ hβ
  have hsymm := hx.structureConstant_neg_neg_mul_killingForm_eq α β γ hγ hαβ hβ
  have hlen := hx.chainTopCoeff_mul_killingForm_root_neg_eq α β γ hα hβ hγ hαβ
  -- The Killing pairing of opposite root vectors at `γ` is non-zero, so it can be cancelled.
  have hkill : killingForm K L (x γ) (x (-γ)) ≠ 0 :=
    killingForm_ne_zero_of_mem_rootSpace hγ (hx.mem_rootSpace γ) (hx.ne_zero γ hγ)
      (hx.mem_rootSpace (-γ)) (hx.ne_zero (-γ) hγ.neg)
  apply mul_right_cancel₀ hkill
  rw [mul_assoc]
  calc
    hx.structureConstant α β γ hγ hαβ *
          (hx.structureConstant (-α) (-β) (-γ) hγ.neg _ *
            killingForm K L (x γ) (x (-γ))) =
        hx.structureConstant α β γ hγ hαβ *
          -(hx.structureConstant (-α) γ β hβ _ * killingForm K L (x β) (x (-β))) := by
        rw [hsymm]
    _ = -(hx.structureConstant α β γ hγ hαβ * hx.structureConstant (-α) γ β hβ _) *
          killingForm K L (x β) (x (-β)) := by ring
    _ = -((chainTopCoeff α β * (chainBotCoeff α β + 1) : ℕ) : K) *
          killingForm K L (x β) (x (-β)) := by rw [hprod]
    _ = -((chainBotCoeff α β + 1 : ℕ) : K) *
          ((chainTopCoeff α β : K) * killingForm K L (x β) (x (-β))) := by
        push_cast
        ring
    _ = -((chainBotCoeff α β + 1 : ℕ) : K) *
          (((chainBotCoeff α β + 1 : ℕ) : K) * killingForm K L (x γ) (x (-γ))) := by
        rw [hlen]
    _ = -(((chainBotCoeff α β + 1 : ℕ) : K) ^ 2) * killingForm K L (x γ) (x (-γ)) := by ring

/-- *The Chevalley-involution symmetry is integrality.* For a normalised root-vector system and a
root $`\gamma = \alpha + \beta`, the structure constants at $`(\alpha, \beta)` and
$`(-\alpha, -\beta)` are negatives of each other exactly when the constant at $`(\alpha, \beta)` is
one of the Chevalley integers $`\pm(p + 1)`.

The forward direction is the reason a Chevalley system has integral structure constants; the
reverse direction is what lets a Chevalley involution be built from an integrally normalised
system rather than assumed alongside it. -/
theorem structureConstant_neg_neg_eq_neg_iff :
    hx.structureConstant (-α) (-β) (-γ) hγ.neg (by
        rw [Weight.coe_neg, Weight.coe_neg, Weight.coe_neg, hαβ]
        abel) =
      -hx.structureConstant α β γ hγ hαβ ↔
    hx.structureConstant α β γ hγ hαβ = ((chainBotCoeff α β + 1 : ℕ) : K) ∨
      hx.structureConstant α β γ hγ hαβ = -((chainBotCoeff α β + 1 : ℕ) : K) := by
  have hmul := hx.structureConstant_mul_structureConstant_neg_neg α β γ hα hβ hγ hαβ
  have hne : hx.structureConstant α β γ hγ hαβ ≠ 0 :=
    hx.structureConstant_ne_zero α β γ hγ hαβ hα hβ
  rw [← sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · intro h
    rw [h] at hmul
    linear_combination -hmul
  · intro h
    apply mul_left_cancel₀ hne
    rw [hmul, ← h]
    ring

end IsSl2System

end TauCeti
