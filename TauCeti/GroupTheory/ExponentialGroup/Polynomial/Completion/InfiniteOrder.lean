/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.ExponentialGroup.Completion
import Mathlib.Algebra.Polynomial.Roots
import scripts.DocRoles

set_option doc.verso true

/-!
# Elements of infinite order in completions with exponents in $`\mathbb{Z}[t]`

Let $`\mu`, a monoid homomorphism from $`G` to $`K`, be a $`\mathbb{Z}[t]`-completion of a group
$`G`, where $`G` lies in the universe of the universal property, so that it can serve as the target
of the retraction {name}`TauCeti.IsExponentialGroup.IsCompletion.retraction`; and let $`g` be an
element of $`G` of infinite order. A nonzero polynomial $`p` does not vanish at some integer $`m`,
and evaluating $`t` at $`m` retracts $`K` onto $`G`, taking $`\mu g^p` to $`g^p(m) \ne 1`. So the
powers $`\mu g^p`, $`p \ne 0`, are nontrivial. For the tensor completion, apply this to
{name (scope := "TauCeti.GroupTheory.ExponentialGroup.FreeCompletion")}`TauCeti.ExponentialGroup.Completion.isCompletion_of`.

## Main results

* {forward}`TauCeti.IsExponentialGroup.IsCompletion.pow_ne_one_of_ne_zero`: in a
  $`\mathbb{Z}[t]`-completion $`\mu`, a monoid homomorphism from $`G` to $`K`, of a group $`G` in
  the universe of its universal property, the powers $`\mu g^p`, $`p \ne 0`, of an element $`g` of
  $`G` of infinite order are nontrivial.

## References

* A. G. Myasnikov, V. N. Remeslennikov, *Exponential groups. II. Extensions of centralizers and
  tensor completion of CSA-groups*, Internat. J. Algebra Comput. 6 (1996), §2 and Proposition 16.
* A. G. Myasnikov, V. N. Remeslennikov, D. E. Serbin, *Regular free length functions on Lyndon's
  free $`\mathbb{Z}[t]`-group $`F^{\mathbb{Z}[t]}`*, §2.1.
-/

public section

open Polynomial

universe w

namespace TauCeti.IsExponentialGroup.IsCompletion

variable {G : Type w} [Group G] {K : Type*} [Group K] [Pow K ℤ[X]] [IsExponentialGroup ℤ[X] K]
  {μ : G →* K}

/-- In a $`\mathbb{Z}[t]`-completion {lean}`μ : G →* K` of a group {lean}`G` in the universe $`w` of
its universal property, the powers {lean}`μ g ^ p`, $`p \ne 0`, of an element {lean}`g` of {lean}`G`
of infinite order are nontrivial. -/
theorem pow_ne_one_of_ne_zero (hμ : IsCompletion.{w} ℤ[X] μ) {g : G} (hg : ¬IsOfFinOrder g)
    {p : ℤ[X]} (hp : p ≠ 0) : μ g ^ p ≠ 1 := by
  obtain ⟨m, hm⟩ := (eventually_eval_ne_zero_cofinite hp).exists
  exact hμ.pow_ne_one_of_zpow_ne_one (evalRingHom m) fun h =>
    hg (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, hm, h⟩)

end TauCeti.IsExponentialGroup.IsCompletion
