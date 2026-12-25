/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Inversions.Basic
public import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
import TauCeti.LinearAlgebra.RootSystem.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl vector of a base

The *Weyl vector* $`\rho` of a base of a root pairing is the half-sum of the positive roots. It is
the shift that turns the Weyl group action on weights into the dot action, and it appears in the
Weyl character, dimension and Kostant formulas as the correction $`\lambda \mapsto \lambda + \rho`.

Which roots are positive is defined only over a coefficient ring of characteristic zero, and halving
asks for $`2` to be invertible on top of that. So the sum of the positive roots is introduced first,
as {forward}`TauCeti.twoWeylVector`, over a characteristic-zero coefficient ring, and the Weyl
vector itself only once $`2` is invertible as well. The simple-coroot pairing and the simple
reflection identity are proved for the sum first and then divided by two; the statements that speak
of $`\rho` alone — the dot action and the dominance results — are proved only in the halved form. So
nothing below assumes more of the coefficient ring than its own statement needs.

The one theorem the notion exists for is that $`\rho` pairs to $`1` with every simple coroot,
equivalently that the simple reflection $`s_i` sends $`\rho` to $`\rho - \alpha_i`. Its proof is the
classical one: $`s_i` negates $`\alpha_i` and permutes the remaining positive roots, so the pairings
of those remaining roots with $`\alpha_i^\vee` cancel in pairs and only
$`\langle \alpha_i, \alpha_i^\vee \rangle = 2` survives.

Those values on the simple coroots determine the values on all of them, and the answer is the
*height* of the coroot: expanding $`\alpha^\vee` in the simple coroots and pairing termwise gives
$`\langle \rho, \alpha^\vee \rangle = \operatorname{ht}(\alpha^\vee)`, the sum of the coefficients.
Two consequences of that identity are recorded below. First, $`\langle \rho, \alpha^\vee \rangle` is
never zero, because no root has height zero — so $`\rho` is a *regular* weight, with no order on the
coefficient ring needed. Over a linearly ordered ring that already follows from strict dominance,
but a root system attached to a Lie algebra over an algebraically closed field carries no order, and
it is there that the Weyl dimension formula needs its denominators
$`\langle \rho, \alpha^\vee \rangle` to be invertible. Second, where there _is_ an order, the
pairing with a positive coroot is not merely positive but at least $`1`, being a positive integer.

## Main definitions

* {forward}`TauCeti.twoWeylVector`: the sum of the positive roots, that is $`2\rho`.
* {forward}`TauCeti.weylVector`: the Weyl vector $`\rho`, the half-sum of the positive roots,
  defined when $`2` is invertible in the coefficient ring.

## Main results

* {forward}`TauCeti.coroot'_twoWeylVector` and {forward}`TauCeti.coroot'_weylVector`:
  $`\langle 2\rho, \alpha_i^\vee \rangle = 2` and $`\langle \rho, \alpha_i^\vee \rangle = 1` for
  every simple root $`\alpha_i`.
* {forward}`TauCeti.reflection_twoWeylVector` and {forward}`TauCeti.reflection_weylVector`:
  $`s_i(2\rho) = 2\rho - 2\alpha_i` and $`s_i(\rho) = \rho - \alpha_i`.
* {forward}`TauCeti.sum_root_negRootsFinset`: the sum of the negative roots is $`-2\rho`.
* {forward}`TauCeti.twoWeylVector_flip`: for the dual pairing, $`2\rho` is the sum of the positive
  coroots $`2\rho^\vee = \sum_{\alpha > 0} \alpha^\vee`.
* {forward}`TauCeti.smul_twoWeylVector_sub_twoWeylVector` and
  {forward}`TauCeti.smul_weylVector_sub_weylVector`: a Weyl-group element $`w` moves $`2\rho` and
  $`\rho` by a sum of roots, $`w (2\rho) - 2\rho = -2 \sum_{\alpha > 0, w^{-1} \alpha < 0} \alpha`
  and $`w \rho - \rho = -\sum_{\alpha > 0, w^{-1} \alpha < 0} \alpha`.
* {forward}`TauCeti.sum_root_filter_of_neg_iff` and {forward}`TauCeti.smul_sum_root_filter`: a set
  $`T` of roots containing exactly one of $`\pm\beta` for every root $`\beta` sums to
  $`2\rho - 2 \sum_{\beta > 0, \beta \notin T} \beta`, and a Weyl-group element $`w` carries the
  roots satisfying any predicate $`p` onto the roots $`j` with $`p(w^{-1} j)`, so the sum of $`w T`
  is $`w` applied to the sum of $`T`.
* {forward}`TauCeti.smul_two_smul_sub_twoWeylVector_of_forall_coroot'_eq_one` and
  {forward}`TauCeti.smul_sub_eq_neg_sum_inversionsFinset_of_forall_coroot'_eq_one`: a weight $`d`
  pairing to $`1` with every simple coroot differs from $`\rho` by a Weyl-invariant weight,
  $`2d - 2\rho`, and so moves as $`\rho` does,
  $`w d - d = -\sum_{\alpha > 0, w^{-1} \alpha < 0} \alpha`, as soon as $`2` is a non-zero-divisor
  on the weight space. No halving is needed, so this applies to integral weight lattices in which
  $`\rho` does not exist.
* {forward}`TauCeti.coroot'_twoWeylVector_eq_two_mul_height_flip` and
  {forward}`TauCeti.coroot'_weylVector_eq_height_flip`:
  $`\langle 2\rho, \alpha^\vee \rangle = 2 \operatorname{ht}(\alpha^\vee)` and
  $`\langle \rho, \alpha^\vee \rangle = \operatorname{ht}(\alpha^\vee)` for an arbitrary root
  $`\alpha`, the general form of the two preceding identities.
* {forward}`TauCeti.isRegularWeight_twoWeylVector` and
  {forward}`TauCeti.isRegularWeight_weylVector`: $`2\rho` and $`\rho` are regular weights, needing
  no order on the coefficient ring, with {forward}`TauCeti.coroot'_twoWeylVector_ne_zero` and
  {forward}`TauCeti.coroot'_weylVector_ne_zero` the pairings that witness it and
  {forward}`TauCeti.twoWeylVector_ne_zero`, {forward}`TauCeti.weylVector_ne_zero` the resulting
  nonvanishing.
* {forward}`TauCeti.reflection_add_weylVector_sub_weylVector`: the dot action of a simple
  reflection,
  $`s_i \cdot \lambda = \lambda - (\langle \lambda, \alpha_i^\vee \rangle + 1) \alpha_i`.
* {forward}`TauCeti.twoWeylVector_mem_openDominantChamber`: over a linearly ordered coefficient ring
  $`2\rho` is strictly dominant, with no inverse of $`2` needed; hence
  {forward}`TauCeti.openDominantChamber_nonempty`: the open dominant chamber has a point, the
  witness being $`2\rho`.
* {forward}`TauCeti.eq_zero_of_mem_dominantChamber_of_neg_mem_posRootCone`: a dominant weight $`y`
  with $`-y` in the positive root cone is $`0`, for a reduced root pairing that need not be a root
  system.
* {forward}`TauCeti.add_weylVector_mem_openDominantChamber` and
  {forward}`TauCeti.weylVector_mem_openDominantChamber`: over a linearly ordered coefficient ring
  the $`\rho`-shift of a dominant weight is strictly dominant, and $`\rho` itself is a regular
  weight.
* {forward}`TauCeti.one_le_coroot'_weylVector_of_mem_posRoots` and
  {forward}`TauCeti.coroot'_weylVector_le_neg_one_of_mem_negRoots`: over a linearly ordered
  coefficient ring $`\langle \rho, \alpha^\vee \rangle \ge 1` for a positive root and $`\le -1` for
  a negative one.

## References

This file supplies the root-pairing-level prerequisite of the Weyl vector of the highest-weight
theory: the nonvanishing and integrality of $`\langle \rho, \alpha^\vee \rangle` proved below are
what makes the denominator of the Weyl dimension formula
$`\dim L(\lambda) = \prod_{\alpha>0} \langle \lambda+\rho, \alpha^\vee \rangle / \langle \rho, \alpha^\vee \rangle`
meaningful. Nothing here is a Lie-algebra-level declaration: $`\rho` is built for an abstract root
pairing, where the positive-root combinatorics it needs already lives, so that the Lie-algebra
version is a specialization rather than a rebuild.

The argument is the one in J. E. Humphreys, *Introduction to Lie Algebras and Representation
Theory*, GTM 9, Ch. III, §10.2, §10.3 and §13.3. The inversion-sum identity also appears in
N. Bourbaki, _Lie Groups and Lie Algebras_, Chapters 4–6, Ch. VI, §1, no. 10.
-/

public section

namespace TauCeti

open RootPairing

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

variable [CharZero R] (b : P.Base) [Finite ι]

/-- *Twice the Weyl vector*: the sum of the positive roots of a base.

The Weyl vector itself is {forward}`TauCeti.weylVector`, this element halved; it needs $`2` to be
invertible in the coefficient ring, whereas the sum needs only the characteristic-zero hypothesis
under which the positive roots are defined at all, and carries all the content. -/
noncomputable def twoWeylVector : M := ∑ i ∈ posRootsFinset P b, P.root i

/-- $`2\rho` is the sum of the positive roots, by definition. -/
lemma twoWeylVector_def : twoWeylVector P b = ∑ i ∈ posRootsFinset P b, P.root i := by
  rw [twoWeylVector]

section Reduced

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- *The pairings of the positive roots other than $`\alpha_i` with $`\alpha_i^\vee` cancel.* The
simple reflection $`s_i` permutes those roots and negates each of their pairings with
$`\alpha_i^\vee`, so the sum is its own negative. -/
private theorem sum_pairing_posRootsFinset_erase_eq_zero [DecidableEq ι] {i : ι}
    (hi : i ∈ b.support) :
    ∑ j ∈ (posRootsFinset P b).erase i, P.pairing j i = 0 := by
  set E := (posRootsFinset P b).erase i
  have key : ∑ j ∈ E, P.pairing (P.reflectionPerm i j) i = ∑ j ∈ E, P.pairing j i :=
    sum_posRootsFinset_erase_comp_reflectionPerm P b hi fun j ↦ P.pairing j i
  have hneg : ∑ j ∈ E, P.pairing (P.reflectionPerm i j) i = -∑ j ∈ E, P.pairing j i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← P.pairing_reflectionPerm i j i, P.pairing_reflectionPerm_self_right]
  have hself : ∑ j ∈ E, P.pairing j i = -∑ j ∈ E, P.pairing j i := key.symm.trans hneg
  exact CharZero.eq_neg_self_iff.mp hself

/-- *The sum of the positive roots pairs to $`2` with every simple coroot.* All the positive roots
other than $`\alpha_i` cancel, leaving $`\langle \alpha_i, \alpha_i^\vee \rangle = 2`.

Not {attr}`@[simp]`: {name}`RootPairing.coroot'` is an
{name (full := Lean.Parser.Command.abbrev)}`abbrev`, so {tactic}`simp` unfolds this left-hand side
through {name}`LinearMap.flip_apply` and the {name (full := Batteries.Linter.simpNF)}`simpNF` linter
rejects the tag. The {tactic}`simp`-usable form of this identity is
{forward}`TauCeti.reflection_twoWeylVector` below. -/
theorem coroot'_twoWeylVector {i : ι} (hi : i ∈ b.support) :
    P.coroot' i (twoWeylVector P b) = 2 := by
  classical
  have hmem : i ∈ posRootsFinset P b :=
    (mem_posRootsFinset P b i).mpr (support_subset_posRoots P b (Finset.mem_coe.mpr hi))
  rw [twoWeylVector_def, map_sum]
  simp only [RootPairing.root_coroot'_eq_pairing]
  rw [← Finset.add_sum_erase _ _ hmem, sum_pairing_posRootsFinset_erase_eq_zero P b hi, add_zero,
    RootPairing.pairing_same]

/-- *A simple reflection subtracts $`2\alpha_i` from the sum of the positive roots.* -/
@[simp]
theorem reflection_twoWeylVector {i : ι} (hi : i ∈ b.support) :
    P.reflection i (twoWeylVector P b) = twoWeylVector P b - (2 : R) • P.root i := by
  rw [RootPairing.reflection_apply, coroot'_twoWeylVector P b hi]

/-- *The sum of the positive roots pairs with an arbitrary coroot to twice the height of that
coroot*, $`\langle 2\rho, \alpha^\vee \rangle = 2 \operatorname{ht}(\alpha^\vee)`, the height being
taken relative to the flipped base. In particular the pairing is an even integer; a simple coroot
has height $`1`, so there it is the value $`2` of {name}`TauCeti.coroot'_twoWeylVector`. -/
theorem coroot'_twoWeylVector_eq_two_mul_height_flip (i : ι) :
    P.coroot' i (twoWeylVector P b) = 2 * (b.flip.height i : R) := by
  -- Pairing with `2ρ` is a linear functional on the coweight space, which is the weight space of
  -- `P.flip`; the roots of `P.flip` are the coroots of `P`, and on the simple ones among them the
  -- functional is constantly `2`.
  have hpair : ∀ j : ι, P.coroot' j (twoWeylVector P b)
      = P.toLinearMap (twoWeylVector P b) (P.flip.root j) := fun j ↦ by
    rw [RootPairing.flip_root, LinearMap.flip_apply]
  have hg : ∀ j ∈ b.flip.support, P.toLinearMap (twoWeylVector P b) (P.flip.root j) = 2 := by
    intro j hj
    rw [RootPairing.Base.flip_support] at hj
    rw [← hpair]
    exact coroot'_twoWeylVector P b hj
  rw [hpair i]
  have hval := b.flip.apply_root_eq_height_zsmul (P.toLinearMap (twoWeylVector P b)) hg i
  rwa [zsmul_eq_mul, mul_comm] at hval

/-- *The sum of the positive roots pairs to a nonzero scalar with every coroot.* No order on the
coefficient ring is involved: the pairing is twice the height of the coroot, and no root has height
zero. -/
theorem coroot'_twoWeylVector_ne_zero (i : ι) : P.coroot' i (twoWeylVector P b) ≠ 0 := by
  rw [coroot'_twoWeylVector_eq_two_mul_height_flip]
  have h : (2 : R) * (b.flip.height i : R) = ((2 * b.flip.height i : ℤ) : R) := by push_cast; ring
  rw [h, Int.cast_ne_zero]
  exact mul_ne_zero two_ne_zero (b.flip.height_ne_zero i)

/-- *The sum of the positive roots is a regular weight*, lying on no wall. -/
theorem isRegularWeight_twoWeylVector : IsRegularWeight P (twoWeylVector P b) :=
  (isRegularWeight_iff P _).mpr (coroot'_twoWeylVector_ne_zero P b)

/-- The sum of the positive roots is nonzero as soon as there is a root at all. -/
theorem twoWeylVector_ne_zero [Nonempty ι] : twoWeylVector P b ≠ 0 :=
  (isRegularWeight_twoWeylVector P b).ne_zero

end Reduced

section Coroots

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- *The sum of the positive roots of the dual pairing is the sum of the positive coroots*,
$`2\rho^\vee = \sum_{\alpha > 0} \alpha^\vee`. The roots of {lean}`P.flip` are the coroots of
{lean}`P`, and {lean}`b.flip` has the same positive roots as {lean}`b`. -/
theorem twoWeylVector_flip :
    twoWeylVector P.flip b.flip = ∑ i ∈ posRootsFinset P b, P.coroot i := by
  have := P.flip_isReduced
  have h : posRootsFinset P.flip b.flip = posRootsFinset P b := by
    ext i
    rw [mem_posRootsFinset, mem_posRootsFinset, posRoots_flip]
  rw [twoWeylVector_def, h]
  simp only [RootPairing.flip_root]

end Coroots

/-- *The sum of the negative roots is $`-2\rho`.* Root negation is a bijection from the negative
roots onto the positive ones. -/
theorem sum_root_negRootsFinset :
    ∑ i ∈ negRootsFinset P b, P.root i = -twoWeylVector P b := by
  have hinv := reflectionPerm_self_involutive P
  rw [twoWeylVector_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_equiv hinv.toPerm (fun j ↦ ?_) fun j _ ↦ ?_
  · rw [mem_negRootsFinset, mem_posRootsFinset, Function.Involutive.coe_toPerm]
    exact (reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b j).symm
  · simp

/-- *A Weyl-group element moves the sum of the positive roots by minus twice the sum of the
inversions of its inverse*: $`w (2\rho) - 2\rho = -2 \sum_{\alpha > 0, w^{-1} \alpha < 0} \alpha`.
-/
theorem smul_twoWeylVector_sub_twoWeylVector (w : P.weylGroup) :
    w • twoWeylVector P b - twoWeylVector P b =
      -(2 : R) • ∑ i ∈ inversionsFinset P b w⁻¹, P.root i := by
  classical
  let := P.indexNeg
  -- `w` keeps the part of `2ρ` over the roots it keeps positive, and negates the rest.
  have hw : w • twoWeylVector P b =
      ∑ i ∈ posRootsFinset P b \ inversionsFinset P b w⁻¹, P.root i -
        ∑ i ∈ inversionsFinset P b w⁻¹, P.root i := by
    rw [twoWeylVector_def, Finset.smul_sum,
      ← Finset.sum_sdiff (inversionsFinset_subset_posRootsFinset P b w)]
    simp_rw [weylGroup_apply_root]
    rw [sum_posRootsFinset_sdiff_inversionsFinset_comp_weylGroupToPerm, sub_eq_add_neg,
      ← sum_inversionsFinset_comp_neg_weylGroupToPerm P b w P.root, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [root_neg_index, neg_neg]
  rw [hw, twoWeylVector_def,
    ← Finset.sum_sdiff (inversionsFinset_subset_posRootsFinset P b w⁻¹)]
  module

/-- If {lean}`p` holds for exactly one of $`\beta`, $`-\beta` for every root $`\beta`, the roots
satisfying {lean}`p` add up to $`2\rho - 2 \sum_{\beta > 0, \neg p \beta} \beta`. -/
theorem sum_root_filter_of_neg_iff [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (hp : ∀ j, p (P.reflectionPerm j j) ↔ ¬ p j) :
    ∑ j ∈ Finset.univ.filter p, P.root j =
      twoWeylVector P b - (2 : R) • ∑ j ∈ (posRootsFinset P b).filter (fun j ↦ ¬ p j),
        P.root j := by
  classical
  let := P.indexNeg
  have hinv := reflectionPerm_self_involutive P
  -- The negative roots satisfying `p` are the negatives of the positive roots failing it.
  have hneg : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ b.IsPos j), (if p j then P.root j else 0) =
      ∑ j ∈ posRootsFinset P b, (if p (-j) then P.root (-j) else 0) := by
    refine Finset.sum_equiv hinv.toPerm (fun j ↦ ?_) fun j _ ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_posRootsFinset, mem_posRoots,
        Function.Involutive.coe_toPerm, ← indexNeg_neg, RootPairing.Base.IsPos.neg_iff_not]
    · simp only [Function.Involutive.coe_toPerm, ← indexNeg_neg, neg_neg]
  have hpos : Finset.univ.filter (fun j ↦ b.IsPos j) = posRootsFinset P b := by
    ext j
    simp [mem_posRoots]
  calc ∑ j ∈ Finset.univ.filter p, P.root j
      = ∑ j ∈ Finset.univ.filter (fun j ↦ b.IsPos j), (if p j then P.root j else 0) +
          ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ b.IsPos j), (if p j then P.root j else 0) := by
        rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter]
    _ = ∑ j ∈ posRootsFinset P b,
          (P.root j - (2 : R) • if ¬ p j then P.root j else 0) := by
        rw [hpos, hneg, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpj := hp j
        rw [← indexNeg_neg] at hpj
        by_cases h : p j
        · have h' : ¬ p (-j) := fun h'' ↦ hpj.mp h'' h
          simp only [h, h', ↓reduceIte, not_true_eq_false, smul_zero, sub_zero, add_zero]
        · have h' : p (-j) := hpj.mpr h
          simp only [h, h', ↓reduceIte, not_false_eq_true, zero_add, root_neg_index]
          module
    _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_filter, twoWeylVector_def]

omit [Finite ι] [CharZero R] in
/-- A Weyl-group element carries the roots satisfying {lean}`p` onto those whose image under its
inverse satisfies {lean}`p`. -/
theorem smul_sum_root_filter [Fintype ι] (w : P.weylGroup) (p : ι → Prop)
    [DecidablePred p] :
    w • ∑ j ∈ Finset.univ.filter p, P.root j =
      ∑ j ∈ Finset.univ.filter (fun j ↦ p (P.weylGroupToPerm w⁻¹ j)), P.root j := by
  rw [Finset.smul_sum]
  simp_rw [weylGroup_apply_root]
  refine Finset.sum_equiv (P.weylGroupToPerm w) (fun j ↦ ?_) fun j _ ↦ rfl
  simp [map_inv, Equiv.Perm.inv_def]

section Substitute

/-! ### Integral substitutes for the Weyl vector

Over an integral weight lattice $`\rho` itself need not exist, since the sum of the positive roots
need not be divisible by $`2`. A weight $`d` pairing to $`1` with every simple coroot can play its
role: $`2d - 2\rho` is killed by every simple coroot, hence fixed by the Weyl group, so $`d` moves
under the Weyl group exactly as $`\rho` would. -/

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- If $`\langle d, \alpha_i^\vee \rangle = 1` for a simple root $`\alpha_i`, then $`\alpha_i^\vee`
kills $`2d - 2\rho`. -/
theorem coroot'_two_smul_sub_twoWeylVector_eq_zero {d : M} {i : ι} (hi : i ∈ b.support)
    (hd : P.coroot' i d = 1) :
    P.coroot' i ((2 : R) • d - twoWeylVector P b) = 0 := by
  rw [map_sub, map_smul, hd, coroot'_twoWeylVector P b hi, smul_eq_mul, mul_one, sub_self]

/-- *A weight pairing to $`1` with every simple coroot differs from $`\rho` by a Weyl-invariant
weight*: if $`\langle d, \alpha_i^\vee \rangle = 1` for every simple root, then $`2d - 2\rho` is
fixed by the Weyl group. -/
theorem smul_two_smul_sub_twoWeylVector_of_forall_coroot'_eq_one {d : M}
    (hd : ∀ i ∈ b.support, P.coroot' i d = 1) (w : P.weylGroup) :
    w • ((2 : R) • d - twoWeylVector P b) = (2 : R) • d - twoWeylVector P b :=
  smul_eq_self_of_forall_coroot'_eq_zero b
    (fun i hi ↦ coroot'_two_smul_sub_twoWeylVector_eq_zero P b hi (hd i hi)) w

/-- *A weight pairing to $`1` with every simple coroot moves as the Weyl vector does*: if
$`\langle d, \alpha_i^\vee \rangle = 1` for every simple root and $`2` is a non-zero-divisor on
{lean}`M`, then $`w d - d = -\sum_{\alpha > 0, w^{-1} \alpha < 0} \alpha`, the shift
{forward}`TauCeti.smul_weylVector_sub_weylVector` of $`\rho`. -/
theorem smul_sub_eq_neg_sum_inversionsFinset_of_forall_coroot'_eq_one {d : M}
    (hd : ∀ i ∈ b.support, P.coroot' i d = 1) (h2 : IsSMulRegular M (2 : R))
    (w : P.weylGroup) :
    w • d - d = -∑ i ∈ inversionsFinset P b w⁻¹, P.root i := by
  refine h2 ?_
  have h := smul_two_smul_sub_twoWeylVector_of_forall_coroot'_eq_one P b hd w
  have h' := smul_twoWeylVector_sub_twoWeylVector P b w
  rw [smul_sub, smul_comm w (2 : R) d] at h
  dsimp only
  -- `linear_combination` would read the Weyl-group scalars as coefficients, so the two translates
  -- are made atoms first.
  generalize w • d = a at h ⊢
  generalize w • twoWeylVector P b = t at h h'
  linear_combination (norm := module) h + h'

end Substitute

section Weyl

variable [Invertible (2 : R)]

/-- *The Weyl vector $`\rho`*: the half-sum of the positive roots of a base. -/
noncomputable def weylVector : M := ⅟(2 : R) • twoWeylVector P b

/-- $`\rho` is half the sum of the positive roots, by definition. -/
lemma weylVector_def : weylVector P b = ⅟(2 : R) • twoWeylVector P b := by
  rw [weylVector]

/-- Doubling the Weyl vector recovers the sum of the positive roots. -/
@[simp]
lemma two_smul_weylVector : (2 : R) • weylVector P b = twoWeylVector P b := by
  rw [weylVector, smul_smul, mul_invOf_self, one_smul]

/-- {lean}`n` times the sum of the positive roots is the multiple {lean}`2 * n` of the Weyl vector.
-/
theorem nsmul_twoWeylVector (n : ℕ) : n • twoWeylVector P b = (2 * n) • weylVector P b := by
  rw [← two_smul_weylVector, two_smul, ← two_nsmul, smul_smul, mul_comm]

/-- *A Weyl-group element moves the Weyl vector by minus the inversions of its inverse*:
$`w \rho - \rho = -\sum_{\alpha > 0, w^{-1} \alpha < 0} \alpha`. In particular $`w \rho - \rho` is a
sum of roots, whether or not $`\rho` is. -/
theorem smul_weylVector_sub_weylVector (w : P.weylGroup) :
    w • weylVector P b - weylVector P b = -∑ i ∈ inversionsFinset P b w⁻¹, P.root i := by
  rw [weylVector_def, smul_comm, ← smul_sub, smul_twoWeylVector_sub_twoWeylVector, smul_smul,
    mul_neg, invOf_mul_self, neg_one_smul]

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- *The Weyl vector pairs to $`1` with every simple coroot*,
$`\langle \rho, \alpha_i^\vee \rangle = 1`. This is the characteristic pairing identity that $`\rho`
is introduced for; it records the values of $`\rho` on the simple coroots, and over an abstract root
pairing those values need not pin $`\rho` down, since nothing here says the simple coroots separate
the points of {lean}`M`.

Not {attr}`@[simp]`, for the same reason as {name}`TauCeti.coroot'_twoWeylVector`. -/
theorem coroot'_weylVector {i : ι} (hi : i ∈ b.support) : P.coroot' i (weylVector P b) = 1 := by
  rw [weylVector, map_smul, coroot'_twoWeylVector P b hi, smul_eq_mul, invOf_mul_self]

/-- *A simple reflection subtracts its simple root from the Weyl vector*,
$`s_i(\rho) = \rho - \alpha_i`. -/
@[simp]
theorem reflection_weylVector {i : ι} (hi : i ∈ b.support) :
    P.reflection i (weylVector P b) = weylVector P b - P.root i := by
  rw [RootPairing.reflection_apply, coroot'_weylVector P b hi, one_smul]

/-- *The $`\rho`-shift raises every simple coroot pairing by one.* This is the whole role of $`\rho`
in the highest-weight theory: it converts the dominance condition
$`0 \le \langle \lambda, \alpha_i^\vee \rangle` into the strict one
$`0 < \langle \lambda + \rho, \alpha_i^\vee \rangle`. -/
theorem coroot'_add_weylVector {i : ι} (hi : i ∈ b.support) (x : M) :
    P.coroot' i (x + weylVector P b) = P.coroot' i x + 1 := by
  rw [map_add, coroot'_weylVector P b hi]

/-- *The dot action of a simple reflection.* Conjugating the reflection $`s_i` by the translation by
$`\rho` gives
$`s_i \cdot \lambda = \lambda - (\langle \lambda, \alpha_i^\vee \rangle + 1) \alpha_i`. Only this
formula on weights is proved here; it is the shifted Weyl group action that the highest-weight
theory uses in place of the linear one, but the statement that it permutes the highest weights of a
given central character belongs to that setting and needs its hypotheses. -/
theorem reflection_add_weylVector_sub_weylVector {i : ι} (hi : i ∈ b.support) (x : M) :
    P.reflection i (x + weylVector P b) - weylVector P b
      = x - (P.coroot' i x + 1) • P.root i := by
  rw [RootPairing.reflection_apply, coroot'_add_weylVector P b hi]
  abel

/-- *The Weyl vector pairs with an arbitrary coroot to give the height of that coroot*,
$`\langle \rho, \alpha^\vee \rangle = \operatorname{ht}(\alpha^\vee)`. In particular the pairing is
an integer, which for a simple coroot is the value $`1` of {name}`TauCeti.coroot'_weylVector`.

Not {attr}`@[simp]`, for the same reason as {name}`TauCeti.coroot'_twoWeylVector`. -/
theorem coroot'_weylVector_eq_height_flip (i : ι) :
    P.coroot' i (weylVector P b) = (b.flip.height i : R) := by
  rw [weylVector_def, map_smul, coroot'_twoWeylVector_eq_two_mul_height_flip, smul_eq_mul,
    ← mul_assoc, invOf_mul_self, one_mul]

/-- *The Weyl vector pairs to a nonzero scalar with every coroot.* This is the nonvanishing of the
denominators $`\langle \rho, \alpha^\vee \rangle` of the Weyl dimension formula, and it needs no
order on the coefficient ring: the pairing is the height of the coroot, and no root has height zero.
-/
theorem coroot'_weylVector_ne_zero (i : ι) : P.coroot' i (weylVector P b) ≠ 0 := by
  rw [coroot'_weylVector_eq_height_flip]
  exact_mod_cast b.flip.height_ne_zero i

/-- *The Weyl vector is a regular weight*, lying on no wall. Over a linearly ordered coefficient
ring this also follows from {forward}`TauCeti.weylVector_mem_openDominantChamber`; the point of the
present form is that it holds with no order at all, which is the situation of a root system attached
to a Lie algebra over an algebraically closed field. -/
theorem isRegularWeight_weylVector : IsRegularWeight P (weylVector P b) :=
  (isRegularWeight_iff P _).mpr (coroot'_weylVector_ne_zero P b)

/-- The Weyl vector is nonzero as soon as there is a root at all. -/
theorem weylVector_ne_zero [Nonempty ι] : weylVector P b ≠ 0 :=
  (isRegularWeight_weylVector P b).ne_zero

end Weyl

section OrderedTwoWeylVector

variable [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced]

/-- *Twice the Weyl vector is strictly dominant*: it pairs to $`2` with every simple coroot.
Unlike {forward}`TauCeti.weylVector_mem_openDominantChamber`, this needs no inverse of $`2`. -/
theorem twoWeylVector_mem_openDominantChamber :
    twoWeylVector P b ∈ openDominantChamber P b :=
  (mem_openDominantChamber P b _).mpr fun i hi ↦ by
    rw [coroot'_twoWeylVector P b hi]
    exact two_pos

omit [CharZero R] in
/-- *The open dominant chamber is nonempty*: twice the Weyl vector pairs to $`2` with every simple
coroot, so it is strictly dominant. -/
theorem openDominantChamber_nonempty : (openDominantChamber P b).Nonempty :=
  ⟨twoWeylVector P b, twoWeylVector_mem_openDominantChamber P b⟩

omit [CharZero R] in
/-- *A dominant weight in the negative of the positive root cone is zero*: if {lean}`y` is dominant
and $`-y` is a nonnegative integer combination of the simple roots, then $`y = 0`. The sum
$`2\rho^\vee` of the positive coroots pairs to $`2` with every simple root and nonnegatively with
every dominant weight, so it pairs to $`0` with $`-y` only when every coefficient of $`-y` vanishes.

This is the counterpart of
{name (scope := "TauCeti.LinearAlgebra.RootSystem.DominantCone")}`TauCeti.eq_zero_of_mem_posRootCone_of_forall_coroot'_nonpos`
for a reduced root pairing that need not be a root system, such as a root datum whose roots do not
span. The hypotheses are incomparable: that lemma needs {lean}`[P.IsRootSystem]` but not
reducedness, while the pairing with $`2\rho^\vee` needs {lean}`P` and {lean}`P.flip` reduced but not
{lean}`[P.IsRootSystem]`. -/
theorem eq_zero_of_mem_dominantChamber_of_neg_mem_posRootCone [P.flip.IsReduced] {y : M}
    (hy : y ∈ dominantChamber P b) (hcone : -y ∈ posRootCone P b) : y = 0 := by
  obtain ⟨c, hc⟩ := (mem_posRootCone P b).mp hcone
  have hsimple (j : ι) (hj : j ∈ b.support) :
      P.toLinearMap (P.root j) (twoWeylVector P.flip b.flip) = 2 :=
    coroot'_twoWeylVector P.flip b.flip hj
  have hnonneg : 0 ≤ P.toLinearMap y (twoWeylVector P.flip b.flip) := by
    rw [twoWeylVector_def, map_sum]
    refine Finset.sum_nonneg fun β hβ ↦ coroot'_nonneg_of_mem_posRoots P b hy ?_
    rw [mem_posRootsFinset, mem_posRoots, Base.isPos_flip_iff] at hβ
    exact (mem_posRoots P b β).mpr hβ
  have hval : P.toLinearMap (-y) (twoWeylVector P.flip b.flip) =
      2 * ∑ j ∈ b.support, (c j : R) := by
    rw [hc, map_sum, LinearMap.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_nsmul, LinearMap.smul_apply, hsimple j hj, nsmul_eq_mul, mul_comm]
  have hsum : ∑ j ∈ b.support, (c j : R) = 0 := by
    rw [map_neg, LinearMap.neg_apply] at hval
    have : 0 ≤ ∑ j ∈ b.support, (c j : R) := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.cast_nonneg _).mp hsum
  rw [← neg_neg y, hc, Finset.sum_eq_zero fun j hj ↦ by simp [Nat.cast_eq_zero.mp (hc0 j hj)],
    neg_zero]

end OrderedTwoWeylVector

section Ordered

variable [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)]
  [P.IsCrystallographic] [P.IsReduced]

/-- *Shifting a dominant weight by $`\rho` makes it strictly dominant.* -/
theorem add_weylVector_mem_openDominantChamber {x : M} (hx : x ∈ dominantChamber P b) :
    x + weylVector P b ∈ openDominantChamber P b := by
  rw [mem_openDominantChamber]
  intro i hi
  rw [coroot'_add_weylVector P b hi]
  exact lt_of_le_of_lt ((mem_dominantChamber P b x).mp hx i hi) (lt_add_one _)

/-- *The Weyl vector is strictly dominant*, hence a regular weight: it lies on no wall of the
dominant chamber. -/
theorem weylVector_mem_openDominantChamber :
    weylVector P b ∈ openDominantChamber P b := by
  simpa using add_weylVector_mem_openDominantChamber P b (zero_mem_dominantChamber P b)

/-- *The Weyl vector pairs to at least $`1` with the coroot of every positive root.* This sharpens
{name}`RootPairing.coroot'_pos_of_mem_posRoots` at $`\rho` from a strict inequality to an integral
one: the pairing is the height of the coroot, a positive integer. It is the positivity of the
denominators of the Weyl dimension formula. -/
theorem one_le_coroot'_weylVector_of_mem_posRoots [P.flip.IsReduced] {i : ι}
    (hi : i ∈ posRoots P b) : 1 ≤ P.coroot' i (weylVector P b) := by
  rw [coroot'_weylVector_eq_height_flip]
  exact_mod_cast one_le_height_of_mem_posRoots P.flip b.flip (by rwa [posRoots_flip])

/-- *The Weyl vector pairs to at most $`-1` with the coroot of every negative root.* -/
theorem coroot'_weylVector_le_neg_one_of_mem_negRoots [P.flip.IsReduced] {i : ι}
    (hi : i ∈ negRoots P b) : P.coroot' i (weylVector P b) ≤ -1 := by
  rw [coroot'_weylVector_eq_height_flip]
  have h : b.flip.height i ≤ -1 := by
    have := height_neg_of_mem_negRoots P.flip b.flip (by rwa [negRoots_flip])
    omega
  exact_mod_cast h

end Ordered

end TauCeti
