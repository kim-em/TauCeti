/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.FieldTheory.FunctionField.Place.ArtinSchreier
public import TauCeti.FieldTheory.FunctionField.Place.Completion.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# Artin–Schreier reduction fails over $`\mathbb{F}_p(a)`

Let $`k = \mathbb{F}_p(a)` and let $`P` be the place $`t = 0` of $`k(t)`. Its residue field is $`k`,
which is not perfect, since $`a` is not a $`p`-th power. The function $`a t^{-p}` has no reduced
Artin–Schreier representative at $`P`. For every $`w`, the function $`a t^{-p} - (w^p - w)` has a
pole at $`P` whose order is divisible by $`p`. The same holds in the completion $`k((t))` of $`k(t)`
at $`P`, so even Laurent series cannot cancel the term $`a t^{-p}`.

So {name}`TauCeti.Place.exists_reduced_artinSchreier_representative` needs its perfect residue
field. This is also why the Artin–Schreier genus formula takes reduced representatives as input when
residue fields may be imperfect. Both statements are instances of
{name}`TauCeti.Place.not_exists_reduced_artinSchreier_representative_of_degree_eq_one`.

## Main results

* {forward}`TauCeti.Place.not_exists_reduced_artinSchreier_representative_ratFunc_ratFunc`: the
  obstruction at the place $`t = 0` of $`\mathbb{F}_p(a)(t)`.
* {forward}`TauCeti.Place.not_exists_reduced_artinSchreier_representative_completion_ratFunc_ratFunc`:
  the obstruction in the completion $`\mathbb{F}_p(a)((t))`.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.7.8.
-/

public section

open Polynomial

namespace TauCeti.Place

variable (p : ℕ) [Fact p.Prime]

/-- *No reduced Artin–Schreier representative over $`\mathbb{F}_p(a)`.* At the place $`t = 0` of
$`\mathbb{F}_p(a)(t)`, written {lean}`RatFunc (RatFunc (ZMod p))` with $`a` the inner and $`t` the
outer variable, no function $`a t^{-p} - (w^p - w)` is integral or has a pole of order prime to
{lean}`p`. -/
theorem not_exists_reduced_artinSchreier_representative_ratFunc_ratFunc :
    ¬∃ w : RatFunc (RatFunc (ZMod p)),
      algebraMap (RatFunc (ZMod p)) (RatFunc (RatFunc (ZMod p))) RatFunc.X / RatFunc.X ^ p -
          (w ^ p - w) ∈ (adicOfIrreducible (irreducible_X (R := RatFunc (ZMod p)))).integers ∨
        ((adicOfIrreducible (irreducible_X (R := RatFunc (ZMod p)))).ord
            (algebraMap (RatFunc (ZMod p)) (RatFunc (RatFunc (ZMod p))) RatFunc.X /
              RatFunc.X ^ p - (w ^ p - w)) < 0 ∧
          ¬(p : ℤ) ∣ (adicOfIrreducible (irreducible_X (R := RatFunc (ZMod p)))).ord
            (algebraMap (RatFunc (ZMod p)) (RatFunc (RatFunc (ZMod p))) RatFunc.X /
              RatFunc.X ^ p - (w ^ p - w))) :=
  not_exists_reduced_artinSchreier_representative_of_degree_eq_one _
    (by simp) (Fact.out : p.Prime).one_lt (RatFunc.pow_ne_X (Fact.out : p.Prime).one_lt)
    (by simp)

/-- *No reduced Artin–Schreier representative in $`\mathbb{F}_p(a)((t))`.* In the completion of
$`\mathbb{F}_p(a)(t)` at $`t = 0`, no element $`a t^{-p} - (w^p - w)` is integral or has a pole of
order prime to {lean}`p`. Laurent series do not cancel the leading term $`a t^{-p}` either. -/
theorem not_exists_reduced_artinSchreier_representative_completion_ratFunc_ratFunc :
    ¬∃ w : (adicOfIrreducible (irreducible_X (R := RatFunc (ZMod p)))).Completion,
      algebraMap (RatFunc (ZMod p)) _ RatFunc.X /
            (adicOfIrreducible irreducible_X).completionEmbedding RatFunc.X ^ p - (w ^ p - w) ∈
          (adicOfIrreducible irreducible_X).completionPlace.integers ∨
        ((adicOfIrreducible irreducible_X).completionPlace.ord
            (algebraMap (RatFunc (ZMod p)) _ RatFunc.X /
              (adicOfIrreducible irreducible_X).completionEmbedding RatFunc.X ^ p -
                (w ^ p - w)) < 0 ∧
          ¬(p : ℤ) ∣ (adicOfIrreducible irreducible_X).completionPlace.ord
            (algebraMap (RatFunc (ZMod p)) _ RatFunc.X /
              (adicOfIrreducible irreducible_X).completionEmbedding RatFunc.X ^ p -
                (w ^ p - w))) :=
  not_exists_reduced_artinSchreier_representative_of_degree_eq_one _
    (by simp [degree_completionPlace]) (Fact.out : p.Prime).one_lt
    (RatFunc.pow_ne_X (Fact.out : p.Prime).one_lt) (by simp)

end TauCeti.Place
