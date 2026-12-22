/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Lie.AdjointAction.Basic
public import Mathlib.Algebra.Lie.AdjointAction.Derivation
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.Algebra.Lie.Derivation.TaylorExp
import Mathlib.Algebra.Ring.Action.ConjAct
import TauCeti.RingTheory.Nilpotent.Exp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The inner automorphisms $`\exp(\operatorname{ad}(x))`

If $`x` is an element of a Lie algebra $`L` whose adjoint action $`\operatorname{ad}(x)` is locally
nilpotent, so that every element of $`L` is killed by some power of $`\operatorname{ad}(x)`, then
over a base in which the factorials are invertible the series
$`\exp(\operatorname{ad}(x))(y) = \sum_i (i!)^{-1} \cdot \operatorname{ad}(x)^i(y)`, a finite sum at
every $`y`, is an automorphism of $`L`. Those with $`\operatorname{ad}(x)` nilpotent, not merely
locally nilpotent, generate the group $`\operatorname{Int} L` of inner automorphisms
({name (scope := "TauCeti.Algebra.Lie.AdjointAction.InnerAutomorphismGroup")}`TauCeti.intLieAlgebra`),
and they are the Lie-algebra shadow of the root subgroups of a Chevalley group: for a root vector
$`e` of a split semisimple Lie algebra, $`\exp(\operatorname{ad}(e))` is the adjoint action of
$`x_{\alpha}(1)`.

For an element $`x` of an associative $`\mathbb{Q}`-algebra, this shadow is identified with the
actual conjugation action of the nilpotent exponential:

```
exp (ad x) y = exp(x) y exp(-x).
```

As an application, if $`[x, y] = z` and $`z` commutes with both $`x` and $`y`, then

```
exp(x) exp(y) = exp(y) exp(z) exp(x).
```

This is the central-commutator case of the Chevalley commutator formula. It is the relation for an
$`A_2` pair of root vectors and is also a building block for the longer rank-two formulas.

Mathlib exponentiates a nilpotent _derivation_ ({name}`LieDerivation.exp`) and knows that a root
vector is {name (full := LieAlgebra.ad)}`ad`-nilpotent
({name (scope := "Mathlib.Algebra.Lie.Weights.Chain")}`LieAlgebra.isNilpotent_ad_of_mem_rootSpace`);
a nilpotent $`\operatorname{ad}(x)` is in particular locally nilpotent
({name}`IsNilpotent.exists_pow_apply_eq_zero`). This file specialises the exponential of a locally
nilpotent derivation, {name}`LieDerivation.taylorExp`, to the inner derivations
{name}`LieAlgebra.ad` of $`x` over $`K` on $`L`. Local nilpotence is what is available for the
Chevalley generators of a Lie algebra presented by Serre's relations, which is not known in advance
to be finite-dimensional. The file records the truncations of the exponential series that a hand
computation needs: {forward}`TauCeti.expAd_apply_of_lie_eq_zero`,
{forward}`TauCeti.expAd_apply_of_lie_lie_eq_zero` and
{forward}`TauCeti.expAd_apply_of_lie_lie_lie_eq_zero` evaluate $`\exp(\operatorname{ad}(x))` on a
vector killed by one, two or three brackets with $`x`, which is every case that occurs inside an
$`sl_2` triple.

## The $`\mathbb{Q}`-structure hypothesis

The exponential needs to divide by factorials, so $`L` must be a $`\mathbb{Q}`-module. Following
{name}`LieDerivation.exp`, this is carried by an unbundled {name}`LieAlgebra` instance
hypothesis over $`\mathbb{Q}` on $`L`, alongside the base ring $`K`. No compatibility between the
two actions is assumed, and none is needed: an additive group carries at most one
$`\mathbb{Q}`-module structure, so the hypothesis names a structure rather than choosing one
({lean}`∀ (L : Type) [LieRing L], Subsingleton (LieAlgebra ℚ L)`, in
{module}`Mathlib.Algebra.Lie.Basic`). Where a computation does mix the two scalar actions it goes
through the $`\mathbb{N}`-action that both refine, using {name}`Nat.cast_smul_eq_nsmul`. Whenever
$`K` is itself a $`\mathbb{Q}`-algebra — in particular whenever it is a field of characteristic zero
— such a structure exists: {forward}`TauCeti.ratLieAlgebra` builds it by restricting scalars along
the {name}`algebraMap` from $`\mathbb{Q}` to $`K`.

## Main definitions

* {forward}`TauCeti.ratLieAlgebra`: the $`\mathbb{Q}`-Lie-algebra structure on a Lie algebra over a
  $`\mathbb{Q}`-algebra.
* {forward}`TauCeti.expAd`: the inner automorphism $`\exp(\operatorname{ad}(x))` of an element $`x`
  with locally nilpotent adjoint action.

## Main results

* {forward}`TauCeti.expAd_apply_eq_sum`: $`\exp(\operatorname{ad}(x))` is the truncated exponential
  series, truncated at any length that already annihilates the vector it is applied to.
* {forward}`TauCeti.expAd_apply_of_lie_eq_zero`, {forward}`TauCeti.expAd_apply_of_lie_lie_eq_zero`,
  {forward}`TauCeti.expAd_apply_of_lie_lie_lie_eq_zero`: the resulting one-, two- and three-term
  formulas.
* {forward}`TauCeti.expAd_apply_self`: $`\exp(\operatorname{ad}(x))` fixes $`x`.
* {forward}`TauCeti.expAd_symm`: the inverse of $`\exp(\operatorname{ad}(x))` is
  $`\exp(\operatorname{ad}(-x))`.
* {forward}`LieHom.map_expAd`: a Lie homomorphism $`f` carries $`\exp(\operatorname{ad}(x))` to
  $`\exp(\operatorname{ad}(f(x)))`.
* {forward}`TauCeti.expAd_apply_eq_exp_mul_exp_neg`: on an associative algebra,
  $`\exp(\operatorname{ad}(x))` is conjugation by $`\exp x`.
* {forward}`TauCeti.exp_mul_exp_mul_exp_neg_eq_exp_expAd`: conjugation carries $`\exp y` to the
  exponential of $`\exp(\operatorname{ad}(x))(y)`.
* {forward}`TauCeti.exp_mul_exp_eq_exp_mul_exp_mul_of_lie_eq_of_commute`: the exponential relation
  for a central commutator.

## References

* {cite "humphreys1972"}[J. Humphreys, _Introduction to Lie Algebras and Representation Theory_],
  §2.3, where $`\operatorname{Int} L` is introduced.
* {cite "carter1972"}[R. W. Carter, _Simple Groups of Lie Type_], §4.1.
-/

public section

namespace TauCeti

open Finset LieAlgebra

/-- The $`\mathbb{Q}`-Lie-algebra structure on a Lie algebra {lean}`L` over a $`\mathbb{Q}`-algebra
{lean}`K`, obtained by restricting scalars along {lean}`algebraMap ℚ K`. A field of characteristic
zero is such a {lean}`K`.

This is deliberately a definition and not an {attr}`instance`: {lean}`K` cannot be recovered from
the goal {lean}`LieAlgebra ℚ L`, so instance search could never use it. It is what a consumer
supplies with {tactic}`letI := TauCeti.ratLieAlgebra K L` in order to apply
{forward}`TauCeti.expAd` and everything built on it, and because {lean}`LieAlgebra ℚ L` is a
subsingleton the choice is harmless.
-/
@[instance_reducible]
noncomputable def ratLieAlgebra (K L : Type*) [CommRing K] [Algebra ℚ K] [LieRing L]
    [LieAlgebra K L] : LieAlgebra ℚ L :=
  letI : Module ℚ L := Module.compHom L (algebraMap ℚ K)
  -- by construction `q • y` *is* `algebraMap ℚ K q • y`, so `lie_smul` over `K` is the axiom asked
  { lie_smul := fun q x y ↦ lie_smul (algebraMap ℚ K q) x y }

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [LieAlgebra ℚ L]

/-- The inner automorphism $`\exp(\operatorname{ad}(x))` attached to an element {lean}`x` with
locally nilpotent adjoint action. It is {name}`LieDerivation.taylorExp` applied to the inner
derivation {forward_lean}`ad x`. -/
noncomputable def expAd (x : L) (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0) : L ≃ₗ⁅K⁆ L :=
  (LieDerivation.ad K L x).taylorExp <| by
    have hc : ⇑(LieDerivation.ad K L x) = ⇑(ad K L x) := funext fun y ↦ by simp
    simpa only [hc, ← pow_apply_eq_iterate] using hx

/-- The exponential series for $`\exp(\operatorname{ad}(x))`, truncated at any length {lean}`k` for
which $`(ad x)^k` already annihilates the vector {lean}`y`. -/
lemma expAd_apply_eq_sum {x : L} (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0) {k : ℕ} {y : L}
    (hy : ((ad K L x) ^ k) y = 0) :
    expAd x hx y = ∑ i ∈ range k, ((i.factorial : ℚ)⁻¹) • ((ad K L x) ^ i) y := by
  have hc : ⇑(LieDerivation.ad K L x) = ⇑(ad K L x) := funext fun z ↦ by simp
  rw [expAd, LieDerivation.taylorExp_apply_eq_sum _ _ (n := k)
    (by rwa [hc, ← pow_apply_eq_iterate])]
  simp only [hc, pow_apply_eq_iterate]

/-- For an element with nilpotent adjoint action, {name}`TauCeti.expAd` is the exponential of
{forward_lean}`LieAlgebra.ad x`. -/
lemma expAd_apply (x : L) (hn : IsNilpotent (ad K L x)) (y : L) :
    expAd x hn.exists_pow_apply_eq_zero y = IsNilpotent.exp (ad K L x) y := by
  obtain ⟨k, hk⟩ := hn.exists_pow_apply_eq_zero y
  rw [expAd_apply_eq_sum _ hk]
  exact (IsNilpotent.exp_smul_eq_sum (M := L) hk hn).symm

/-- An element centralised by {lean}`x` is fixed by $`\exp(\operatorname{ad}(x))`. -/
lemma expAd_apply_of_lie_eq_zero {x y : L} (hx : ∀ z, ∃ k, ((ad K L x) ^ k) z = 0)
    (hy : ⁅x, y⁆ = 0) :
    expAd x hx y = y := by
  rw [expAd_apply_eq_sum (k := 1) hx (by simpa using hy)]
  simp

/-- $`\exp(\operatorname{ad}(x))` fixes {lean}`x`. -/
@[simp]
lemma expAd_apply_self (x : L) (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0) : expAd x hx x = x :=
  expAd_apply_of_lie_eq_zero hx (lie_self x)

/-- *The inverse of $`\exp(\operatorname{ad}(x))` is $`\exp(\operatorname{ad}(-x))`.* -/
@[simp]
theorem expAd_symm (x : L) (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0) :
    (expAd x hx).symm =
      expAd (-x) fun y ↦ (hx y).imp fun _ ↦ ad_neg_pow_apply_eq_zero_iff.mpr := by
  ext y
  simp only [expAd, LieDerivation.taylorExp_symm, map_neg]

/-- *$`\exp(\operatorname{ad}(x))` is natural in Lie homomorphisms*: a Lie homomorphism {lean}`f`
carries $`\exp(\operatorname{ad}(x), y)` to $`\exp(\operatorname{ad}(f(x)), f(y))`. The local
nilpotence of $`\operatorname{ad}(f(x))` is a hypothesis, since {lean}`f` need not be surjective;
for a surjective {lean}`f` and a nilpotent {forward_lean}`ad x` it follows from
{name}`LieHom.isNilpotent_ad_of_surjective`. -/
theorem _root_.LieHom.map_expAd {L' : Type*} [LieRing L'] [LieAlgebra K L'] [LieAlgebra ℚ L']
    (f : L →ₗ⁅K⁆ L') {x : L} (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0)
    (hfx : ∀ y, ∃ k, ((ad K L' (f x)) ^ k) y = 0) (y : L) :
    f (expAd x hx y) = expAd (f x) hfx (f y) := by
  simp only [expAd, LieDerivation.taylorExp_apply_eq_locallyNilpotentExp]
  exact Module.End.map_locallyNilpotentExp _ _ _ f (fun z ↦ by
    simp only [LieDerivation.coe_ad_apply_eq_ad_apply, LieAlgebra.ad_apply, LieHom.map_lie]) y

/-- The two-term truncation of $`\exp(\operatorname{ad}(x))`, valid on a vector killed by two
brackets with {lean}`x`. -/
lemma expAd_apply_of_lie_lie_eq_zero {x y : L} (hx : ∀ z, ∃ k, ((ad K L x) ^ k) z = 0)
    (hy : ⁅x, ⁅x, y⁆⁆ = 0) :
    expAd x hx y = y + ⁅x, y⁆ := by
  rw [expAd_apply_eq_sum (k := 2) hx (by simpa [pow_succ] using hy)]
  simp [Finset.sum_range_succ]

/-- The three-term truncation of $`\exp(\operatorname{ad}(x))`, valid on a vector killed by three
brackets with {lean}`x`. -/
lemma expAd_apply_of_lie_lie_lie_eq_zero {x y : L} (hx : ∀ z, ∃ k, ((ad K L x) ^ k) z = 0)
    (hy : ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0) :
    expAd x hx y = y + ⁅x, y⁆ + (2⁻¹ : ℚ) • ⁅x, ⁅x, y⁆⁆ := by
  rw [expAd_apply_eq_sum (k := 3) hx (by simpa [pow_succ] using hy)]
  simp [Finset.sum_range_succ, pow_succ]

/-- The four-term truncation of $`\exp(\operatorname{ad}(x))`, valid on a vector killed by four
brackets with {lean}`x`. -/
lemma expAd_apply_of_lie_lie_lie_lie_eq_zero {x y : L} (hx : ∀ z, ∃ k, ((ad K L x) ^ k) z = 0)
    (hy : ⁅x, ⁅x, ⁅x, ⁅x, y⁆⁆⁆⁆ = 0) :
    expAd x hx y = y + ⁅x, y⁆ + (2⁻¹ : ℚ) • ⁅x, ⁅x, y⁆⁆ +
      (6⁻¹ : ℚ) • ⁅x, ⁅x, ⁅x, y⁆⁆⁆ := by
  rw [expAd_apply_eq_sum (k := 4) hx (by simpa [pow_succ] using hy)]
  norm_num [Finset.sum_range_succ, pow_succ, Nat.factorial]

/-! ## Conjugation by nilpotent exponentials -/

section Associative

attribute [local instance 100] LieRing.ofAssociativeRing

section Conjugation

variable {A : Type*} [Ring A] [Algebra ℚ A] [Algebra K A]

/-- In an associative $`\mathbb{Q}`-algebra, the inner automorphism $`\exp(\operatorname{ad}(x))`
over any base ring {lean}`K` acting on the algebra is conjugation by the nilpotent exponential
$`\exp x`.

The inverse of $`\exp x` is written explicitly as $`\exp (-x)`. This form is the bridge between the
Lie-algebra automorphisms above and root subgroup elements in a Chevalley group. -/
@[simp]
theorem expAd_apply_eq_exp_mul_exp_neg {x y : A} (hx : IsNilpotent x) :
    expAd (K := K) x (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hx).exists_pow_apply_eq_zero y =
      IsNilpotent.exp x * y * IsNilpotent.exp (-x) := by
  rw [expAd_apply _ (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hx),
    LieAlgebra.ad_eq_lmul_left_sub_lmul_right (R := K)]
  have hleft : IsNilpotent (LinearMap.mulLeft K x) := by
    rwa [LinearMap.isNilpotent_mulLeft_iff]
  have hright : IsNilpotent (LinearMap.mulRight K x) := by
    rwa [LinearMap.isNilpotent_mulRight_iff]
  rw [Pi.sub_apply, sub_eq_add_neg, IsNilpotent.exp_add_of_commute
    ((LinearMap.commute_mulLeft_right x x).neg_right) hleft hright.neg]
  have hnegRight : -(LinearMap.mulRight K x) = LinearMap.mulRight K (-x) := by
    ext a
    simp
  rw [mul_apply_eq_comp, hnegRight, hx.neg.exp_mulRight_apply, hx.exp_mulLeft_apply]
  exact (mul_assoc _ _ _).symm

/-- Conjugating $`\exp y` by the exponential of a nilpotent element {lean}`x` gives the exponential
of $`\exp(\operatorname{ad}(x), y)`. When {lean}`y` is not nilpotent, both sides use the zero value
of the finite exponential. -/
theorem exp_mul_exp_mul_exp_neg_eq_exp_expAd {x y : A} (hx : IsNilpotent x) :
    IsNilpotent.exp x * IsNilpotent.exp y * IsNilpotent.exp (-x) =
      IsNilpotent.exp
        (expAd (K := K) x
          (LieAlgebra.ad_nilpotent_of_nilpotent (R := K) hx).exists_pow_apply_eq_zero y) := by
  let u := ConjAct.toConjAct (nilpotentExpUnit hx)
  have he : u • IsNilpotent.exp y = IsNilpotent.exp (u • y) := by
    by_cases hy : IsNilpotent y
    · exact (IsNilpotent.exp_smul u hy).symm
    · have huy : ¬ IsNilpotent (u • y) := fun h => hy (by
        simpa only [MulSemiringAction.toRingHom_apply, inv_smul_smul] using
          h.map (MulSemiringAction.toRingHom _ A u⁻¹))
      rw [IsNilpotent.exp_eq_zero_of_not_isNilpotent hy, smul_zero,
        IsNilpotent.exp_eq_zero_of_not_isNilpotent huy]
  rw [expAd_apply_eq_exp_mul_exp_neg (K := K) hx]
  simpa only [u, ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, coe_nilpotentExpUnit,
    coe_inv_nilpotentExpUnit] using he

end Conjugation

variable {A : Type*} [Ring A] [Module ℚ A]

/-- *The central-commutator exponential relation.* If $`[x, y] = z`, the element {lean}`z` commutes
with {lean}`x` and {lean}`y`, then $`\exp(x)\exp(y) = \exp(y)\exp(z)\exp(x)`. If either {lean}`x` or
{lean}`y` is not nilpotent, both sides are zero by the convention for the finite exponential.

For root vectors whose roots form an $`A_2` pair, this is the Chevalley commutator relation. The
additive group of the ring need only be a $`\mathbb{Q}`-module. -/
theorem exp_mul_exp_eq_exp_mul_exp_mul_of_lie_eq_of_commute {x y z : A}
    (hxy : ⁅x, y⁆ = z) (hxz : Commute x z) (hyz : Commute y z) :
    IsNilpotent.exp x * IsNilpotent.exp y =
      IsNilpotent.exp y * IsNilpotent.exp z * IsNilpotent.exp x := by
  by_cases hx : IsNilpotent x
  case neg => simp only [IsNilpotent.exp_eq_zero_of_not_isNilpotent hx, zero_mul, mul_zero]
  by_cases hy : IsNilpotent y
  case neg => simp only [IsNilpotent.exp_eq_zero_of_not_isNilpotent hy, zero_mul, mul_zero]
  let : Algebra ℚ A := .ofModule smul_mul_assoc mul_smul_comm
  let : HasUniqueDiv A := .of_module_rat A
  have hz := Associative.isNilpotent_of_commutator_eq (lie_eq_iff_mul_eq_mul_add.mp hxy) hyz hx
  have hconj : IsNilpotent.exp x * IsNilpotent.exp y * IsNilpotent.exp (-x) =
      IsNilpotent.exp y * IsNilpotent.exp z := by
    rw [exp_mul_exp_mul_exp_neg_eq_exp_expAd (K := ℚ) hx,
      expAd_apply_of_lie_lie_eq_zero
        (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hx).exists_pow_apply_eq_zero
        (by rw [hxy]; exact hxz.lie_eq),
      hxy, IsNilpotent.exp_add_of_commute hyz hy hz]
  calc
    IsNilpotent.exp x * IsNilpotent.exp y =
        (IsNilpotent.exp x * IsNilpotent.exp y * IsNilpotent.exp (-x)) *
          IsNilpotent.exp x := by
            rw [mul_assoc, IsNilpotent.exp_neg_mul_exp_self hx, mul_one]
    _ = IsNilpotent.exp y * IsNilpotent.exp z * IsNilpotent.exp x := by rw [hconj]

end Associative

end TauCeti
