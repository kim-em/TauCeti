/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.AdicCompletion.FactorialPower.RootSelector
import Mathlib.Tactic.NormNum.Prime

set_option doc.verso true

/-!
# Checks for root selectors

Over $`\mathbb{F}_{11}`, diagonal operators on $`\mathbb{F}_{11} \times \mathbb{F}_{11}` are
elements of the algebra $`\mathbb{F}_{11} \times \mathbb{F}_{11}`, with the trivial ideal
{lean}`(⊥ : Ideal (ZMod 11))`. A root selector of an element of $`\mathbb{F}_{11}` is $`1` at its
own value and $`0` elsewhere, and the selectors of a diagonal operator are computed
coordinatewise.

* For $`T = \operatorname{diag}(5, 6)` and $`Q = \operatorname{diag}(7, 6)`, the joint selector at
  $`(5, 6)` is zero: the first line has $`Q - 6` invertible and the second $`T - 5` invertible,
  although neither $`T - 5` nor $`Q - 6` is invertible on the whole plane. The complement of the
  factorial idempotent of the product $`(T - 5) \cdot (Q - 6) = 0` is the identity instead.
* For $`T = \operatorname{diag}(5, 6)` and $`Q = \operatorname{diag}(6, 6)`, the joint selector at
  $`(5, 6)` is $`\operatorname{diag}(1, 0)`.
* For the ordinary roots $`\alpha = 2`, $`\beta = 3`, with $`T = \operatorname{diag}(5, 0)` and
  $`Q = \operatorname{diag}(6, 0)`, the joint selector at
  $`(\alpha + \beta, \alpha \cdot \beta) = (5, 6)` is $`\operatorname{diag}(1, 0)`.
-/

public section

namespace TauCeti.RootSelectorChecks

/-- Over a field, with the trivial ideal, the root selector of {lean}`x` at {lean}`c` is $`1` if
$`x = c` and $`0` otherwise. -/
theorem rootSelector_eq (x c : ZMod 11) :
    (⊥ : Ideal (ZMod 11)).rootSelector x c = if x = c then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Ideal.rootSelector_algebraMap_self (S := ZMod 11) x
  · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    refine Ideal.rootSelector_eq_zero_of_isUnit ?_
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    exact (sub_ne_zero.mpr h).isUnit

/-- The first coordinate of a root selector on $`\mathbb{F}_{11} \times \mathbb{F}_{11}` is the root
selector of the first coordinate. -/
theorem fst_rootSelector (t : ZMod 11 × ZMod 11) (c : ZMod 11) :
    ((⊥ : Ideal (ZMod 11)).rootSelector t c).1 = (⊥ : Ideal (ZMod 11)).rootSelector t.1 c :=
  (AlgHom.fst (ZMod 11) (ZMod 11) (ZMod 11)).map_rootSelector t c

/-- The second coordinate of a root selector on $`\mathbb{F}_{11} \times \mathbb{F}_{11}` is the
root selector of the second coordinate. -/
theorem snd_rootSelector (t : ZMod 11 × ZMod 11) (c : ZMod 11) :
    ((⊥ : Ideal (ZMod 11)).rootSelector t c).2 = (⊥ : Ideal (ZMod 11)).rootSelector t.2 c :=
  (AlgHom.snd (ZMod 11) (ZMod 11) (ZMod 11)).map_rootSelector t c

/-- For `T = diag(5, 6)` and `Q = diag(7, 6)`, the joint selector at `(5, 6)` is zero. -/
example : (⊥ : Ideal (ZMod 11)).jointRootSelector ((5, 6) : ZMod 11 × ZMod 11) 5 (7, 6) 6 = 0 := by
  ext <;> simp +decide [Ideal.jointRootSelector_def, fst_rootSelector, snd_rootSelector,
    rootSelector_eq]

/-- The complement of the factorial idempotent of the product `(T - 5) * (Q - 6)` selects the union
instead, which here is the identity. -/
example : 1 - (⊥ : Ideal (ZMod 11)).factorialIdempotent
    ((((5, 6) : ZMod 11 × ZMod 11) - algebraMap (ZMod 11) _ 5) *
      (((7, 6) : ZMod 11 × ZMod 11) - algebraMap (ZMod 11) _ 6)) = 1 := by
  rw [show (((5, 6) : ZMod 11 × ZMod 11) - algebraMap (ZMod 11) _ 5) *
      (((7, 6) : ZMod 11 × ZMod 11) - algebraMap (ZMod 11) _ 6) = 0 by decide,
    Ideal.factorialIdempotent_zero, sub_zero]

/-- For `T = diag(5, 6)` and `Q = diag(6, 6)`, the joint selector at `(5, 6)` is `diag(1, 0)`. -/
example : (⊥ : Ideal (ZMod 11)).jointRootSelector ((5, 6) : ZMod 11 × ZMod 11) 5 (6, 6) 6 =
    (1, 0) := by
  ext <;> simp +decide [Ideal.jointRootSelector_def, fst_rootSelector, snd_rootSelector,
    rootSelector_eq]

/-- For `T = diag(5, 0)` and `Q = diag(6, 0)`, the joint selector at `(2 + 3, 2 * 3)` is
`diag(1, 0)`. -/
example : (⊥ : Ideal (ZMod 11)).jointRootSelector ((5, 0) : ZMod 11 × ZMod 11) (2 + 3) (6, 0)
    (2 * 3) = (1, 0) := by
  ext <;> simp +decide [Ideal.jointRootSelector_def, fst_rootSelector, snd_rootSelector,
    rootSelector_eq]

end TauCeti.RootSelectorChecks
