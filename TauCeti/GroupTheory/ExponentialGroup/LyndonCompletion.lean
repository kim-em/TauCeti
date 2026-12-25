/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.GroupTheory.ExponentialGroup.FreeCompletion
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.GroupTheory.FreeGroup.Reduce

set_option doc.verso true

/-!
# Lyndon's completion

_Lyndon's completion_ $`G^{\mathbb{Z}[t]}` of a group $`G` is its tensor completion over the ring
$`\mathbb{Z}[t]` of integer polynomials: a group with exponents in $`\mathbb{Z}[t]`, with a
homomorphism from $`G` through which every homomorphism from $`G` to such a group factors uniquely
by a homomorphism commuting with exponentiation. For a free group $`F` it is Lyndon's free
$`\mathbb{Z}[t]`-group $`F^{\mathbb{Z}[t]}`.

## Main definitions

* {forward}`TauCeti.ExponentialGroup.LyndonCompletion` applied to $`G`: the tensor completion of
  $`G` over $`\mathbb{Z}[t]`, with its exponentiation by $`\mathbb{Z}[t]` as a global instance.

## Implementation notes

{forward}`TauCeti.ExponentialGroup.LyndonCompletion` applied to $`G` is an abbreviation of
{lean}`TauCeti.ExponentialGroup.Completion (Polynomial ℤ)` applied to $`G`, so the API of the
tensor completion applies to it at $`A = \mathbb{Z}[t]`:
* the coefficient homomorphism from $`G` to $`G^{\mathbb{Z}[t]}` is
  {name}`TauCeti.ExponentialGroup.Completion.of` at $`A = \mathbb{Z}[t]`;
* the universal property is {name}`TauCeti.ExponentialGroup.Completion.isCompletion_of`;
* every group embeds in its Lyndon completion:
  {name}`TauCeti.ExponentialGroup.Completion.of_injective` applied to {name}`Polynomial.evalRingHom`
  at $`1`; the evaluation {name}`Polynomial.evalRingHom` needs an import of
  {module}`Mathlib.Algebra.Polynomial.Eval.Defs`, which this file does not re-export;
* generation by the image of $`G` under exponentiation is
  {name}`TauCeti.ExponentialGroup.Completion.eq_top_of_range_le`;
* Lyndon's completion of the infinite cyclic group is the additive group of $`\mathbb{Z}[t]`, by the
  comparison isomorphism {name}`TauCeti.IsExponentialGroup.IsCompletion.mulEquiv` of
  {name}`TauCeti.ExponentialGroup.Completion.isCompletion_of` and
  {name}`TauCeti.IsExponentialGroup.isCompletion_intCast` at $`\mathbb{Z}[X]`, from
  $`G = \operatorname{Multiplicative}(\mathbb{Z})`
  onto $`\operatorname{Multiplicative}(\mathbb{Z}[X])`. Its statement uses the exponentiation of
  {lean}`Multiplicative (Polynomial ℤ)` by $`\mathbb{Z}[X]`, a scoped instance activated by
  {lit}`open scoped TauCeti.IsExponentialGroup.MultiplicativePow`.

The exponentiation of the tensor completion is a scoped instance, since for the exponents
$`\mathbb{N}` and $`\mathbb{Z}` it would compete with the usual powers of a group; the exponents
$`\mathbb{Z}[t]` compete with nothing, so here it is a global instance.

## References

* A. G. Myasnikov, V. N. Remeslennikov, D. E. Serbin, *Regular free length functions on Lyndon's
  free $`\mathbb{Z}[t]`-group $`F^{\mathbb{Z}[t]}`*, §2.1.
* O. Kharlampovich, A. Myasnikov, _Irreducible affine varieties over a free group. I_, J. Algebra
  200 (1998), §1, Definitions 6–7.
* R. C. Lyndon, _Groups with parametric exponents_, Trans. Amer. Math. Soc. 96 (1960).
-/

public section

open Polynomial

universe u

namespace TauCeti.ExponentialGroup

/-- Lyndon's completion $`G^{\mathbb{Z}[t]}` of a group {lean}`G`: its tensor completion over the
ring $`\mathbb{Z}[t]` of integer polynomials. For a free group it is Lyndon's free
$`\mathbb{Z}[t]`-group. -/
abbrev LyndonCompletion (G : Type u) [Group G] : Type u :=
  Completion ℤ[X] G

namespace LyndonCompletion

variable {G : Type u} [Group G]

/-- The exponentiation of Lyndon's completion by integer polynomials. -/
noncomputable instance : Pow (LyndonCompletion G) ℤ[X] :=
  Completion.instPow

/-- Lyndon's completion is a $`\mathbb{Z}[t]`-group. -/
instance : IsExponentialGroup ℤ[X] (LyndonCompletion G) :=
  Completion.instIsExponentialGroup

/-! # Examples: the universal property, the laws of a $`\mathbb{Z}[t]`-group, the infinite cyclic
group -/

open Completion

-- A homomorphism from `G` to a `ℤ[t]`-group extends uniquely to a homomorphism from the
-- completion commuting with exponentiation.
example {H : Type*} [Group H] [Pow H ℤ[X]] [IsExponentialGroup ℤ[X] H] (φ : G →* H) :
    ∃! ψ : ExponentialHom ℤ[X] (LyndonCompletion G) H, ψ.toMonoidHom.comp (of (A := ℤ[X])) = φ :=
  isCompletion_of.existsUnique H φ

-- The coefficient homomorphism keeps a generator `a` of the free group of rank two nontrivial.
example : (of (A := ℤ[X]) (FreeGroup.of 0) : LyndonCompletion (FreeGroup (Fin 2))) ≠ 1 :=
  (map_ne_one_iff _ (of_injective (evalRingHom 1))).2 (FreeGroup.of_ne_one 0)

-- `a ^ (t + 1) = a ^ t * a`
example (a : LyndonCompletion G) : a ^ (X + 1 : ℤ[X]) = a ^ (X : ℤ[X]) * a :=
  IsExponentialGroup.pow_add_one a X

-- `(a ^ t) ^ t = a ^ t²`
example (a : LyndonCompletion G) : (a ^ (X : ℤ[X])) ^ (X : ℤ[X]) = a ^ (X ^ 2 : ℤ[X]) :=
  (IsExponentialGroup.pow_sq a X).symm

open scoped IsExponentialGroup.MultiplicativePow

-- Lyndon's completion of the infinite cyclic group is the additive group of `ℤ[t]`: their
-- comparison isomorphism takes the coefficient `n` to the constant polynomial `n`.
example (n : ℤ) :
    isCompletion_of.mulEquiv (IsExponentialGroup.isCompletion_intCast ℤ[X])
      (of (A := ℤ[X]) (Multiplicative.ofAdd n)) = Multiplicative.ofAdd (n : ℤ[X]) := by
  simp

-- It takes `x ^ p` to `p` times the image of `x`, so it is an isomorphism of `ℤ[t]`-groups.
example (x : LyndonCompletion (Multiplicative ℤ)) (p : ℤ[X]) :
    (isCompletion_of.mulEquiv (IsExponentialGroup.isCompletion_intCast ℤ[X]) (x ^ p)).toAdd =
      p * (isCompletion_of.mulEquiv (IsExponentialGroup.isCompletion_intCast ℤ[X]) x).toAdd := by
  simp

end LyndonCompletion

end TauCeti.ExponentialGroup
