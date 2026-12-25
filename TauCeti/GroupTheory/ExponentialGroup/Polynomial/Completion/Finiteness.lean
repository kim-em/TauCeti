/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.ExponentialGroup.Polynomial.Finiteness
public import TauCeti.GroupTheory.ExponentialGroup.Polynomial.Completion.InfiniteOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite generation in completions with exponents in $`\mathbb{Z}[t]`

Let $`\mu`, a monoid homomorphism from $`G` to $`K`, be a $`\mathbb{Z}[t]`-completion of a group
$`G` in the universe of its universal property, and $`g` an element of $`G` of infinite order. The
powers $`\mu g^p`, $`p \ne 0`, are nontrivial
({name}`TauCeti.IsExponentialGroup.IsCompletion.pow_ne_one_of_ne_zero`), so the powers $`\mu g^p`
are pairwise distinct, and the powers $`\mu g^{t^k}` generate a subgroup of $`K` that is not
finitely generated ({name}`TauCeti.IsExponentialGroup.not_fg_closure_range_pow_X_pow`). For the
tensor completion, apply this to
{name (scope := "TauCeti.GroupTheory.ExponentialGroup.FreeCompletion")}`TauCeti.ExponentialGroup.Completion.isCompletion_of`.

## Main results

* {forward}`TauCeti.IsExponentialGroup.IsCompletion.not_fg_closure_range_pow_X_pow`: in a
  $`\mathbb{Z}[t]`-completion $`\mu`, a monoid homomorphism from $`G` to $`K`, of a group $`G` in
  the universe of its universal property, the powers $`\mu g^{t^k}` of an element $`g` of $`G` of
  infinite order generate a subgroup that is not finitely generated.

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

open scoped MultiplicativePow in
/-- In a $`\mathbb{Z}[t]`-completion {lean}`μ : G →* K` of a group {lean}`G` in the universe $`w` of
its universal property, the powers $`\mu g^{t^k}` of an element {lean}`g` of {lean}`G` of infinite
order generate a subgroup that is not finitely generated. -/
theorem not_fg_closure_range_pow_X_pow (hμ : IsCompletion.{w} ℤ[X] μ) {g : G}
    (hg : ¬IsOfFinOrder g) :
    ¬(Subgroup.closure (Set.range fun k : ℕ => μ g ^ (X ^ k : ℤ[X]))).FG :=
  IsExponentialGroup.not_fg_closure_range_pow_X_pow <| (injective_iff_map_eq_one _).2 fun p hp =>
    by_contra fun hp' => hμ.pow_ne_one_of_ne_zero hg (p := p.toAdd) (by simpa using hp')
      (by simpa using hp)

end TauCeti.IsExponentialGroup.IsCompletion
