/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Numerator
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl orbit and the Weyl numerator of a dominant integral weight

A weight $`\lambda` of a root pairing is _dominant integral_ for a base $`b` when every simple
coroot takes a natural value on it. This file proves, *without any order on the coefficient ring*,
the two facts about such a weight that the Weyl character formula needs about the Weyl numerator
$`N(\lambda) = \sum_{w \in W} \operatorname{sgn}(w) e^{w \cdot \lambda}`: its dot orbit lies below
$`\lambda` in the positive root cone, and it is free, so that $`N(\lambda)` has coefficient $`1` at
$`\lambda` and coefficient $`0` at every other dominant integral weight.

Both facts are already available over a linearly ordered ring, where the dominant weights form a
chamber: {name}`TauCeti.eq_one_of_smul_eq_self_of_mem_openDominantChamber` is the freeness and
{name}`TauCeti.dotAction_eq_dotAction_iff_of_mem_dominantChamber` its dot form. The Weyl character
formula, however, is an identity about a Lie module over an algebraically closed field, which
carries no linear order making it a strictly ordered ring, so the chamber statements do not apply to
it. As in {module -checked}`TauCeti.LinearAlgebra.RootSystem.Weyl.IntegralDetermination`, the
fundamental domain is therefore described arithmetically: $`\lambda` is dominant integral when
$`\langle \lambda, \alpha_i^\vee \rangle \in \mathbb{N}` for every simple root $`\alpha_i`.

## The arguments

Both go through the inversion set {name}`TauCeti.inversions` of a Weyl-group element, whose
cardinality is its Coxeter length, rather than through chambers.

* _Freeness._ A weight $`x` with $`\langle x, \alpha_i^\vee \rangle \in 1 + \mathbb{N}` at every
  simple root takes a value in $`1 + \mathbb{N}` at every positive coroot, because a positive coroot
  is a nonnegative integer combination of the simple ones with at least one nonzero coefficient. If
  $`w \cdot x = x` and $`w \ne 1`, then $`w` inverts some simple root $`\alpha_i`
  ({name}`TauCeti.exists_mem_support_mem_inversions_of_ne_one`), and
  $`\langle x, (w \alpha_i)^\vee \rangle = \langle w x, (w \alpha_i)^\vee \rangle = \langle x, \alpha_i^\vee \rangle`
  exhibits the same element of $`R` as a member of $`1 + \mathbb{N}` and as the negative of one,
  which characteristic zero forbids.
* _The orbit lies below._ Induction on the number of inversions of $`w`. If $`w \ne 1`, pick a
  simple inversion $`\alpha_i` and set $`v = w s_i`, which has fewer inversions, so that $`x - v x`
  lies in the cone by induction. Then
  $`x - w x = (x - v x) + \langle x, \alpha_i^\vee \rangle \cdot v \alpha_i`, and $`v \alpha_i` is a
  positive root because $`s_i` lengthens $`v`.

The dot-action versions follow by applying these to the $`\rho`-shift $`x = \lambda + \rho`, which
satisfies $`\langle x, \alpha_i^\vee \rangle = \langle \lambda, \alpha_i^\vee \rangle + 1` by
{name}`TauCeti.coroot'_weylVector`.

## Main results

* {forward}`TauCeti.eq_one_of_smul_eq_self_of_forall_coroot'_eq_natCast_add_one` and
  {forward}`TauCeti.eq_one_of_forall_coroot'_smul_eq_natCast_of_forall_coroot'_eq_natCast_add_one`:
  *the Weyl group acts freely on the strictly dominant integral weights*, and no nontrivial
  Weyl-group element carries a strictly dominant integral weight even to a weakly dominant integral
  weight; {forward}`TauCeti.dotAction_injective_of_dominantIntegral` is the dot-action form at a
  dominant integral weight.
* {forward}`TauCeti.sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral` and
  {forward}`TauCeti.weylGroup_smul_eq_self_of_dominantIntegral`: *the Weyl orbit of a dominant
  integral weight lies below it in the positive root cone*, so a dominant integral weight is the
  unique dominant integral weight in its Weyl orbit;
  {forward}`TauCeti.sub_dotAction_mem_posRootCone_of_dominantIntegral` and
  {forward}`TauCeti.dotAction_eq_self_of_dominantIntegral` are the dot-action forms.
* {forward}`TauCeti.exists_coroot'_dotAction_add_weylVector_eq_of_dominantIntegral`: if $`\beta` is
  a positive root that $`v^{-1}` makes negative, the coroot of $`\beta` takes a natural value on
  $`(s_\beta v) \cdot \lambda + \rho`, the natural number behind the Verma embeddings along the
  Bruhat order.
* {forward}`TauCeti.coeff_weylNumerator_self_of_dominantIntegral`: *$`N(\lambda)` has coefficient
  $`1` at $`\lambda`*, and {forward}`TauCeti.coeff_weylNumerator_eq_zero_of_dominantIntegral_of_ne`:
  *coefficient $`0` at every other dominant integral weight*, with
  {forward}`TauCeti.sub_mem_posRootCone_of_coeff_weylNumerator_ne_zero` placing the whole support
  below $`\lambda`.

## References

These facts about the Weyl numerator match the corresponding facts about $`ch M \cdot \Delta` and
together yield the Weyl character formula.

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §10.3 and
  §13.2 for the two arguments, and Ch. VI, §24 for their use.
-/

public section

namespace TauCeti

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : _root_.RootPairing ι R M N} [Finite ι] [CharZero R] [IsDomain R]
  [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {lam x : M}

/-! ### Freeness on the strictly dominant integral weights -/

section Free

variable [P.flip.IsReduced]

/-- *Strict dominance extends from the simple coroots to all the positive ones.* A weight taking a
value in $`1 + \mathbb{N}` on every simple coroot takes a value in $`1 + \mathbb{N}` on the coroot
of every positive root, because such a coroot is a nonnegative integer combination of the simple
coroots ({name}`TauCeti.exists_coroot'_eq_sum_nat_of_mem_posRoots`) in which some coefficient is
nonzero. -/
theorem exists_coroot'_eq_natCast_add_one_of_mem_posRoots
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R) + 1)
    {j : ι} (hj : j ∈ posRoots P b) : ∃ n : ℕ, P.coroot' j x = (n : R) + 1 := by
  classical
  obtain ⟨f, ⟨k, hk, hfk⟩, hsum⟩ := exists_coroot'_eq_sum_nat_of_mem_posRoots P b hj
  choose! g hg using hx
  set S : ℕ := ∑ i ∈ b.support, f i * (g i + 1) with hS
  have hcast : P.coroot' j x = (S : R) := by
    rw [hsum, LinearMap.sum_apply, hS]
    simp only [LinearMap.smul_apply, smul_eq_mul]
    push_cast
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hg i hi]
  have hone : 1 ≤ S := by
    have hle : f k * (g k + 1) ≤ S :=
      Finset.single_le_sum (f := fun i ↦ f i * (g i + 1)) (fun _ _ ↦ Nat.zero_le _) hk
    exact le_trans (Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero hfk (Nat.succ_ne_zero (g k)))) hle
  refine ⟨S - 1, ?_⟩
  rw [hcast, Nat.cast_sub hone]
  push_cast
  ring

/-- *The Weyl group acts freely on the strictly dominant integral weights.* If every simple
coroot takes a value in $`1 + \mathbb{N}` on {lean}`x`, then only the identity fixes {lean}`x`.

An element other than the identity inverts some simple root $`\alpha_i`
({name}`TauCeti.exists_mem_support_mem_inversions_of_ne_one`), and a weight fixed by it would take
the same value on $`\alpha_i^\vee` and on the coroot of the negative root $`w \alpha_i`; the first
value lies in $`1 + \mathbb{N}` and the second is the negative of such a value, which is impossible
in characteristic zero. -/
theorem eq_one_of_smul_eq_self_of_forall_coroot'_eq_natCast_add_one {w : P.weylGroup}
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R) + 1) (hw : w • x = x) : w = 1 := by
  by_contra hne
  obtain ⟨i, hi, hmem⟩ := exists_mem_support_mem_inversions_of_ne_one P b hne
  obtain ⟨-, hneg⟩ := (mem_inversions P b w i).mp hmem
  obtain ⟨n, hn⟩ := hx i hi
  -- the value of `x` on the image coroot is its value on `αᵢ^∨`
  have hjx : P.coroot' (P.weylGroupToPerm w i) x = (n : R) + 1 := by
    have h := _root_.RootPairing.coroot'_weylGroupToPerm_smul P w i x
    rw [hw, hn] at h
    exact h
  -- but the image is a negative root, so that value is the negative of one in `1 + ℕ`
  obtain ⟨m, hm⟩ := exists_coroot'_eq_natCast_add_one_of_mem_posRoots hx
    ((reflectionPerm_self_mem_posRoots_iff_mem_negRoots P b _).mpr
      ((mem_negRoots P b _).mpr hneg))
  rw [_root_.RootPairing.coroot'_reflectionPerm_self, LinearMap.neg_apply, hjx] at hm
  have : ((n + m + 2 : ℕ) : R) = 0 := by push_cast; linear_combination -hm
  simp only [Nat.cast_eq_zero] at this
  omega

end Free

/-! ### The Weyl orbit of a dominant integral weight -/

/-- *The Weyl orbit of a dominant integral weight lies below it in the positive root cone.*

The induction is along ascents ({name}`RootPairing.weylGroup_induction_on_mul_ofIdx`): if the simple
reflection $`s_i` lengthens $`v`, so that $`v \alpha_i` is a positive root, the reflection formula
gives $`x - v s_i x = (x - v x) + \langle x, \alpha_i^\vee \rangle \cdot v \alpha_i`. -/
theorem sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R)) (w : P.weylGroup) :
    x - w • x ∈ posRootCone P b := by
  induction w using P.weylGroup_induction_on_mul_ofIdx b with
  | one => simp
  | mul_ofIdx v i hi hvpos ih =>
    obtain ⟨m, hm⟩ := hx i hi
    -- the reflection formula, with the coefficient read as a natural multiple
    rw [_root_.RootPairing.sub_mul_ofIdx_smul, hm, Nat.cast_smul_eq_nsmul]
    exact add_mem ih
      (nsmul_mem (root_mem_posRootCone_of_mem_posRoots P b ((mem_posRoots P b _).mpr hvpos)) m)

/-- *A dominant integral weight is the only dominant integral weight in its Weyl orbit*: if both
{lean}`x` and $`w \cdot x` take natural values on every simple coroot, then $`w \cdot x = x`,
because each lies below the other in the pointed positive root cone. -/
theorem weylGroup_smul_eq_self_of_dominantIntegral {w : P.weylGroup}
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R))
    (hwx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i (w • x) = (n : R)) :
    w • x = x := by
  have hdown : x - w • x ∈ posRootCone P b :=
    sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hx w
  have hup : w • x - x ∈ posRootCone P b := by
    simpa only [inv_smul_smul] using
      sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hwx w⁻¹
  exact sub_eq_zero.mp (eq_zero_of_add_eq_zero_of_mem_posRootCone P b hup hdown (by abel))

/-- *No nontrivial Weyl-group element carries a strictly dominant integral weight to a dominant
integral weight*: if every simple coroot takes a value in $`1 + \mathbb{N}` on {lean}`x` and a value
in $`\mathbb{N}` on $`w \cdot x`, then $`w = 1`.

Even a weak dominance condition on the image $`w \cdot x` suffices: {lean}`x` itself is dominant
integral, so {name}`TauCeti.weylGroup_smul_eq_self_of_dominantIntegral` forces $`w \cdot x = x`, and
freeness on strictly dominant integral weights
({name}`TauCeti.eq_one_of_smul_eq_self_of_forall_coroot'_eq_natCast_add_one`) then forces $`w = 1`.
-/
theorem eq_one_of_forall_coroot'_smul_eq_natCast_of_forall_coroot'_eq_natCast_add_one
    {w : P.weylGroup}
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R) + 1)
    (hwx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i (w • x) = (n : R)) :
    w = 1 := by
  have := P.flip_isReduced
  have hx' : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R) := fun i hi ↦ by
    obtain ⟨n, hn⟩ := hx i hi
    exact ⟨n + 1, by rw [hn]; push_cast; ring⟩
  exact eq_one_of_smul_eq_self_of_forall_coroot'_eq_natCast_add_one hx
    (weylGroup_smul_eq_self_of_dominantIntegral hx' hwx)

/-! ### The dot action -/

section DotAction

variable [Invertible (2 : R)]

/-- The $`\rho`-shift of a dominant integral weight is strictly dominant integral, since $`\rho`
pairs to $`1` with every simple coroot ({name}`TauCeti.coroot'_weylVector`). -/
private theorem forall_coroot'_add_weylVector_eq_natCast_add_one
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R)) (i : ι) (hi : i ∈ b.support) :
    ∃ n : ℕ, P.coroot' i (lam + weylVector P b) = (n : R) + 1 := by
  obtain ⟨n, hn⟩ := hlam i hi
  exact ⟨n, by rw [coroot'_add_weylVector P b hi, hn]⟩

/-- *The dot orbit of a dominant integral weight lies below it in the positive root cone*: the dot
orbit of $`\lambda` is the $`\rho`-shift of the linear orbit of $`\lambda + \rho`, which is dominant
integral. -/
theorem sub_dotAction_mem_posRootCone_of_dominantIntegral
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R)) (w : P.weylGroup) :
    lam - dotAction P b w lam ∈ posRootCone P b := by
  have hshift : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i (lam + weylVector P b) = (n : R) := by
    intro i hi
    obtain ⟨n, hn⟩ := forall_coroot'_add_weylVector_eq_natCast_add_one hlam i hi
    exact ⟨n + 1, by rw [hn]; push_cast; ring⟩
  have h := sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral hshift w
  rwa [← dotAction_add_weylVector P b w lam, add_sub_add_right_eq_sub] at h

/-- *A dominant integral weight is the only dominant integral weight in its dot orbit*: if both
$`\lambda` and $`w \cdot \lambda` take natural values on every simple coroot, then
$`w \cdot \lambda = \lambda`, because each lies below the other in the pointed positive root cone.
-/
theorem dotAction_eq_self_of_dominantIntegral {w : P.weylGroup}
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R))
    (hwlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i (dotAction P b w lam) = (n : R)) :
    dotAction P b w lam = lam := by
  have hdown := sub_dotAction_mem_posRootCone_of_dominantIntegral hlam w
  have hup : dotAction P b w lam - lam ∈ posRootCone P b := by
    simpa only [dotAction_inv_dotAction] using
      sub_dotAction_mem_posRootCone_of_dominantIntegral hwlam w⁻¹
  exact sub_eq_zero.mp (eq_zero_of_add_eq_zero_of_mem_posRootCone P b hup hdown (by abel))

variable [P.flip.IsReduced]

/-- *The dot action is free at a dominant integral weight*: no two Weyl-group elements carry
$`\lambda` to the same place, because the $`\rho`-shift $`\lambda + \rho` is strictly dominant
integral. -/
theorem dotAction_injective_of_dominantIntegral
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R)) :
    Function.Injective fun w : P.weylGroup ↦ dotAction P b w lam := by
  intro v w hvw
  -- Expose the applications hidden by the lambda in `Function.Injective` before rewriting.
  have hdot : dotAction P b v lam = dotAction P b w lam := hvw
  have hshift : v • (lam + weylVector P b) = w • (lam + weylVector P b) := by
    rw [← dotAction_add_weylVector P b v lam, ← dotAction_add_weylVector P b w lam,
      hdot]
  have hfix : (w⁻¹ * v) • (lam + weylVector P b) = lam + weylVector P b := by
    rw [mul_smul, hshift, inv_smul_smul]
  have hone := eq_one_of_smul_eq_self_of_forall_coroot'_eq_natCast_add_one
    (forall_coroot'_add_weylVector_eq_natCast_add_one hlam) hfix
  rw [inv_mul_eq_one] at hone
  exact hone.symm

/-- *The coroot of an inversion on a dot translate.* Let $`\lambda` be dominant integral, and let
{lean}`β` be a positive root that $`v^{-1}` makes negative. Then the coroot of {lean}`β` takes a
natural value on $`(s_\beta v) \cdot \lambda + \rho = s_\beta v (\lambda + \rho)`: that value is
$`-\langle \lambda + \rho, (v^{-1} \beta)^\vee \rangle`, and the coroot of the positive root
$`-v^{-1} \beta` takes a value in $`1 + \mathbb{N}` on the strictly dominant weight
$`\lambda + \rho`. -/
theorem exists_coroot'_dotAction_add_weylVector_eq_of_dominantIntegral
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R)) {β : ι} {v : P.weylGroup}
    (hv : β ∈ inversions P b v⁻¹) :
    ∃ n : ℕ, P.coroot' β (dotAction P b (_root_.RootPairing.weylGroup.ofIdx P β * v) lam +
      weylVector P b) = (n : R) := by
  let := P.indexNeg
  -- `v⁻¹ β` is a negative root, so `-v⁻¹ β` is positive.
  have hneg : -P.weylGroupToPerm v⁻¹ β ∈ posRoots P b := by
    rw [mem_posRoots, _root_.RootPairing.Base.IsPos.neg_iff_not]
    exact ((mem_inversions P b _ β).mp hv).2
  obtain ⟨n, hn⟩ := exists_coroot'_eq_natCast_add_one_of_mem_posRoots
    (forall_coroot'_add_weylVector_eq_natCast_add_one hlam) hneg
  refine ⟨n + 1, ?_⟩
  have hv' : P.coroot' β (v • (lam + weylVector P b)) =
      P.coroot' (P.weylGroupToPerm v⁻¹ β) (lam + weylVector P b) := by
    simpa using _root_.RootPairing.coroot'_weylGroupToPerm_smul P v (P.weylGroupToPerm v⁻¹ β)
      (lam + weylVector P b)
  -- The reflection `s_β` negates the pairing with the coroot of `β`.
  have hs : P.coroot' β ((_root_.RootPairing.weylGroup.ofIdx P β * v) • (lam + weylVector P b)) =
      -P.coroot' β (v • (lam + weylVector P b)) := by
    rw [mul_smul, _root_.RootPairing.weylGroup.ofIdx_smul,
      _root_.RootPairing.Equiv.reflection_smul, _root_.RootPairing.coroot'_reflection_self]
  rw [_root_.RootPairing.indexNeg_neg, _root_.RootPairing.coroot'_reflectionPerm_self,
    LinearMap.neg_apply] at hn
  rw [dotAction_add_weylVector, hs, hv', hn, Nat.cast_succ]

end DotAction

/-! ### The Weyl numerator -/

section Numerator

variable [Invertible (2 : R)] [Fintype P.weylGroup]

/-- *The Weyl numerator of a dominant integral weight is supported in $`\lambda - Q^+`*: it is
supported on the dot orbit of $`\lambda`, which lies below $`\lambda`. -/
theorem sub_mem_posRootCone_of_coeff_weylNumerator_ne_zero
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R))
    (hx : (weylNumerator P b lam).coeff x ≠ 0) : lam - x ∈ posRootCone P b := by
  by_contra hcone
  refine hx (coeff_weylNumerator_eq_zero P b fun w h ↦ hcone ?_)
  rw [← h]
  exact sub_dotAction_mem_posRootCone_of_dominantIntegral hlam w

/-- *The Weyl numerator of a dominant integral weight vanishes at every other dominant integral
weight.* A weight of the dot orbit of $`\lambda` lies below $`\lambda`, and if it is itself dominant
integral then $`\lambda` lies below it too, so the two agree because the positive root cone is
pointed. -/
theorem coeff_weylNumerator_eq_zero_of_dominantIntegral_of_ne
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R))
    (hx : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = (n : R)) (hne : x ≠ lam) :
    (weylNumerator P b lam).coeff x = 0 := by
  refine coeff_weylNumerator_eq_zero P b fun w h ↦ hne ?_
  subst h
  exact dotAction_eq_self_of_dominantIntegral hlam hx

variable [P.flip.IsReduced]

/-- *The Weyl numerator of a dominant integral weight has coefficient $`1` there*: the dot orbit
is free, so the term of the identity sits alone at $`\lambda`. -/
theorem coeff_weylNumerator_self_of_dominantIntegral
    (hlam : ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i lam = (n : R)) :
    (weylNumerator P b lam).coeff lam = 1 := by
  have h := coeff_weylNumerator_dotAction_of_injective P b
    (dotAction_injective_of_dominantIntegral hlam) 1
  rwa [dotAction_one, map_one, Units.val_one] at h

end Numerator

end TauCeti
