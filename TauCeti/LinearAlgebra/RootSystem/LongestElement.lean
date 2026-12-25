/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import scripts.DocRoles

set_option doc.verso true

/-!
# The longest element of a finite Weyl group

A finite Weyl group contains exactly one element sending every positive root to a negative root:
the longest element $`w_0`. This file constructs it, proves it unique, and records its three
defining properties, namely that its inversion set is all of the positive roots, that it maximizes
the number of inversions, and that it is an involution.

The construction is the maximization argument. The Weyl group is finite, so some $`w` has as many
inversions as possible. If a simple root $`\alpha_i` were not an inversion of $`w`, then $`w s_i`
would have one inversion more, so every simple root is an inversion of $`w`; and a Weyl-group
element sending every simple root to a negative root sends every positive root to a negative root,
because a positive root is a sum of simple roots and heights add. Uniqueness is the observation that
if $`v` and $`w` both reverse all the signs then $`v^{-1} w` preserves them, so it has no inversions
and is the identity.

Since the number of inversions of a Weyl-group element is its Coxeter length, the statements below
are the usual ones about $`w_0`: it is the unique element of maximal length, that length is the
number of positive roots, and $`w_0^2 = 1`. To work directly with root combinatorics, length is
spelled throughout as the {name}`Set.ncard` of {forward}`TauCeti.inversions` $`P`, $`b`, $`w`.

## Main definitions

* {forward}`TauCeti.longestElement` is the longest element $`w_0` of the Weyl group of a finite
  crystallographic reduced root pairing with a base. The roots need not span the weight space.

## Main results

* {forward}`TauCeti.exists_inversions_eq_posRoots_of_finite_weylGroup` and
  {forward}`TauCeti.eq_of_inversions_eq_posRoots`: exactly one Weyl-group element inverts every
  positive root.
* {forward}`TauCeti.inversions_longestElement` and
  {forward}`TauCeti.image_weylGroupToPerm_longestElement_posRoots`: $`w_0` exchanges the positive
  and the negative roots.
* {forward}`TauCeti.ncard_inversions_le_ncard_inversions_longestElement` and
  {forward}`TauCeti.eq_longestElement_iff_ncard_inversions`: $`w_0` is the unique element of maximal
  length, and that length is the number of positive roots.
* {forward}`TauCeti.isLeast_ncard_posRoots_longestElement`: $`|\Phi^+|` simple reflections spell
  $`w_0`, and no fewer do.
* {forward}`TauCeti.longestElement_inv`, {forward}`TauCeti.longestElement_sq` and
  {forward}`TauCeti.longestElement_mul_longestElement`: $`w_0` is an involution.
* {forward}`TauCeti.inversions_longestElement_mul`: $`w_0 w` inverts exactly the positive roots that
  $`w` keeps positive; consequently
  $`\mathcal{l}(w_0 w) = \mathcal{l}(w w_0) = \mathcal{l}(w_0) - \mathcal{l}(w)`
  ({forward}`TauCeti.ncard_inversions_longestElement_mul_add_ncard_inversions` and
  {forward}`TauCeti.ncard_inversions_mul_longestElement_add_ncard_inversions`).
* {forward}`TauCeti.posRoots_sdiff_inversions_inv_mul_longestElement`: the positive roots $`\beta`
  with $`w^{-1} \beta` negative are the positive roots $`\beta` with $`(w w_0)^{-1} \beta` positive.
* {forward}`TauCeti.longestElement_smul_dominantChamber` and
  {forward}`TauCeti.longestElement_smul_openDominantChamber`: $`w_0` carries the dominant chamber,
  and its interior, onto its negative, the antidominant chamber.
* {forward}`TauCeti.toLinearMap_smul_longestElement_le_iff`: if $`\mu - \nu` is a combination of the
  simple coroots with strictly positive coefficients and $`\lambda` is dominant, then
  $`\langle w_0 \lambda, \nu \rangle \le \langle w_0 \lambda, \mu \rangle` exactly when every simple
  coroot kills $`\lambda`. This is the root-datum step of the Hodge–Newton positivity argument of
  Gleason, Lim and Xu; there $`\nu` is a Newton point, $`\mu` a Galois average of a Hodge
  cocharacter, and the conclusion is the root-datum input to showing that the derived group acts
  trivially on a vector of highest weight $`\lambda`.

## Implementation notes

{name}`RootPairing.finite_weylGroup_of_base` supplies finiteness of the Weyl group without a
spanning assumption. In particular, the construction and chamber comparisons apply to reductive
root data with a nontrivial central lattice, as well as to empty root systems. The existence
theorem behind the definition takes finiteness of the Weyl group explicitly.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, Ch. III,
  §10.3, for the construction of the longest element.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, end of the proof of Theorem 5.8(2), for
  {forward}`TauCeti.toLinearMap_smul_longestElement_le_iff`.
-/

public section

namespace TauCeti

open RootPairing

open Function Pointwise Set

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

section Combinatorics

variable [CharZero R] (b : P.Base)

variable {P b} in
/-- An element inverting every positive root sends every negative root to a positive root, since
root negation intertwines the two halves. -/
theorem mapsTo_negRoots_posRoots_of_inversions_eq_posRoots {w : P.weylGroup}
    (h : inversions P b w = posRoots P b) :
    MapsTo (P.weylGroupToPerm w) (negRoots P b) (posRoots P b) := by
  let := P.indexNeg
  intro i hi
  have hpos : -i ∈ posRoots P b := by
    rwa [mem_posRoots, RootPairing.Base.IsPos.neg_iff_not, ← mem_negRoots]
  have himage := (inversions_eq_posRoots_iff P b w).mp h hpos
  rw [RootPairing.weylGroupToPerm_neg, mem_negRoots, RootPairing.Base.IsPos.neg_iff_not,
    not_not] at himage
  exact (mem_posRoots P b _).mpr himage

variable {P b} in
/-- The inverse of an element inverting every positive root inverts every positive root. -/
theorem inversions_inv_eq_posRoots {w : P.weylGroup} (h : inversions P b w = posRoots P b) :
    inversions P b w⁻¹ = posRoots P b := by
  rw [inversions_eq_posRoots_iff] at h ⊢
  intro i hi
  rw [← not_mem_posRoots_iff_mem_negRoots]
  intro hpos
  -- Were the image positive, applying `w` to it would put `i` back among the negative roots.
  have hback : P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ i) = i := by
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have himage := h hpos
  rw [hback, ← not_mem_posRoots_iff_mem_negRoots] at himage
  exact himage hi

variable [Finite ι] [IsDomain R] [P.IsCrystallographic]

variable {P b} in
/-- *A Weyl-group element sending every simple root to a negative root sends every positive root
to a negative root.* A positive root is built up from simple roots by addition, and the height of
a sum of two roots is the sum of their heights, so the image again has negative height. -/
theorem mapsTo_posRoots_negRoots_of_forall_mem_support {w : P.weylGroup}
    (h : ∀ i ∈ b.support, P.weylGroupToPerm w i ∈ negRoots P b) :
    MapsTo (P.weylGroupToPerm w) (posRoots P b) (negRoots P b) := by
  -- Negativity of the image is negativity of its height, which is what the induction adds up.
  have hneg : ∀ j : ι, P.weylGroupToPerm w j ∈ negRoots P b ↔
      b.height (P.weylGroupToPerm w j) < 0 := fun j ↦ by
    rw [mem_negRoots, RootPairing.Base.isPos_iff']
    exact not_le
  intro i hi
  refine (hneg i).mpr ?_
  refine RootPairing.Base.IsPos.induction_on_add ((mem_posRoots P b i).mp hi)
    (p := fun j ↦ b.height (P.weylGroupToPerm w j) < 0) (fun j hj ↦ (hneg j).mp (h j hj))
    fun j k l hl hj hk ↦ ?_
  have hk' := (hneg k).mp (h k hk)
  rw [b.height_add (P.root_weylGroupToPerm_eq_add w hl)]
  omega

variable {P b} in
/-- A Weyl-group element every simple root of which is an inversion inverts every positive
root. -/
theorem inversions_eq_posRoots_of_support_subset {w : P.weylGroup}
    (h : ↑b.support ⊆ inversions P b w) : inversions P b w = posRoots P b :=
  (inversions_eq_posRoots_iff P b w).mpr <| mapsTo_posRoots_negRoots_of_forall_mem_support
    fun i hi ↦ (mem_negRoots P b _).mpr ((mem_inversions P b w i).mp (h hi)).2

variable [P.IsReduced]

variable {P b} in
/-- *At most one Weyl-group element inverts every positive root.* If {lean}`v` and {lean}`w` both
do, then $`v^{-1} w` keeps every positive root positive, hence is the identity. -/
theorem eq_of_inversions_eq_posRoots {v w : P.weylGroup} (hv : inversions P b v = posRoots P b)
    (hw : inversions P b w = posRoots P b) : v = w := by
  have hmaps : MapsTo (P.weylGroupToPerm (v⁻¹ * w)) (posRoots P b) (posRoots P b) := by
    intro i hi
    rw [map_mul, Equiv.Perm.mul_apply]
    exact mapsTo_negRoots_posRoots_of_inversions_eq_posRoots (inversions_inv_eq_posRoots hv)
      ((inversions_eq_posRoots_iff P b w).mp hw hi)
  exact inv_mul_eq_one.mp (eq_one_of_mapsTo_posRoots (b := b) hmaps)

section FiniteWeylGroup

variable [Finite P.weylGroup]

/-- *Some Weyl-group element inverts every positive root*, for a crystallographic reduced pairing
with finitely many roots whose Weyl group is finite. An element with as many inversions as possible
has every simple root among its inversions, since otherwise appending that simple reflection would
produce one inversion more. -/
theorem exists_inversions_eq_posRoots_of_finite_weylGroup :
    ∃ w : P.weylGroup, inversions P b w = posRoots P b := by
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : P.weylGroup ↦ (inversions P b w).ncard
  refine ⟨w, inversions_eq_posRoots_of_support_subset fun i hi ↦ ?_⟩
  by_contra hiw
  have hgrow := ncard_inversions_mul_ofIdx_of_notMem P w b hi hiw
  have hle := hw (w * RootPairing.weylGroup.ofIdx P i)
  omega

end FiniteWeylGroup

/-- *The longest element $`w_0` of a finite Weyl group*: the unique element sending every positive
root to a negative root. Its inversion set is all of the positive roots, so among all Weyl-group
elements it has the most inversions, that is, the greatest Coxeter length. -/
noncomputable def longestElement : P.weylGroup :=
  letI := P.finite_weylGroup_of_base b
  (exists_inversions_eq_posRoots_of_finite_weylGroup P b).choose

/-- *The longest element inverts every positive root.* -/
@[simp]
theorem inversions_longestElement : inversions P b (longestElement P b) = posRoots P b :=
  letI := P.finite_weylGroup_of_base b
  (exists_inversions_eq_posRoots_of_finite_weylGroup P b).choose_spec

/-- *The longest element sends every positive root to a negative root.* -/
theorem mapsTo_posRoots_negRoots_longestElement :
    MapsTo (P.weylGroupToPerm (longestElement P b)) (posRoots P b) (negRoots P b) :=
  (inversions_eq_posRoots_iff P b _).mp (inversions_longestElement P b)

/-- The longest element sends every negative root to a positive root. -/
theorem mapsTo_negRoots_posRoots_longestElement :
    MapsTo (P.weylGroupToPerm (longestElement P b)) (negRoots P b) (posRoots P b) :=
  mapsTo_negRoots_posRoots_of_inversions_eq_posRoots (inversions_longestElement P b)

variable {P b} in
/-- *The longest element is the only Weyl-group element inverting every positive root.* -/
theorem eq_longestElement_of_inversions_eq_posRoots {w : P.weylGroup}
    (h : inversions P b w = posRoots P b) : w = longestElement P b :=
  eq_of_inversions_eq_posRoots h (inversions_longestElement P b)

variable {P b} in
/-- A Weyl-group element is the longest element exactly when it inverts every positive root. -/
theorem eq_longestElement_iff {w : P.weylGroup} :
    w = longestElement P b ↔ inversions P b w = posRoots P b :=
  ⟨fun h ↦ h ▸ inversions_longestElement P b, eq_longestElement_of_inversions_eq_posRoots⟩

/-- *The longest element is its own inverse.* The inverse also inverts every positive root, and
only one element does. -/
@[simp]
theorem longestElement_inv : (longestElement P b)⁻¹ = longestElement P b :=
  eq_longestElement_of_inversions_eq_posRoots
    (inversions_inv_eq_posRoots (inversions_longestElement P b))

/-- *The longest element squares to the identity.* -/
@[simp]
theorem longestElement_sq : longestElement P b ^ 2 = 1 := by
  rw [sq]
  nth_rewrite 2 [← longestElement_inv P b]
  exact mul_inv_cancel _

/-- The longest element is an involution of the root pairing, in the ambient automorphism group. -/
theorem longestElement_mul_longestElement :
    (longestElement P b : P.Aut) * longestElement P b = 1 := by
  rw [← Subgroup.coe_mul, ← sq, longestElement_sq, Subgroup.coe_one]

/-- The longest element acts on the weight space as an involution. -/
theorem smul_smul_longestElement (x : M) :
    longestElement P b • longestElement P b • x = x := by
  rw [smul_smul, ← sq, longestElement_sq, one_smul]

/-- The permutation of the root indices induced by the longest element is an involution. -/
theorem weylGroupToPerm_longestElement_involutive :
    Involutive (P.weylGroupToPerm (longestElement P b)) := fun i ↦ by
  rw [← Equiv.Perm.mul_apply, ← map_mul, ← sq, longestElement_sq, map_one]
  rfl

/-- *The longest element exchanges the positive and the negative roots.* -/
theorem image_weylGroupToPerm_longestElement_posRoots :
    P.weylGroupToPerm (longestElement P b) '' posRoots P b = negRoots P b :=
  Subset.antisymm (image_subset_iff.mpr (mapsTo_posRoots_negRoots_longestElement P b))
    fun i hi ↦ ⟨_, mapsTo_negRoots_posRoots_longestElement P b hi,
      weylGroupToPerm_longestElement_involutive P b i⟩

/-- *The longest element exchanges the negative and the positive roots.* -/
theorem image_weylGroupToPerm_longestElement_negRoots :
    P.weylGroupToPerm (longestElement P b) '' negRoots P b = posRoots P b :=
  Subset.antisymm (image_subset_iff.mpr (mapsTo_negRoots_posRoots_longestElement P b))
    fun i hi ↦ ⟨_, mapsTo_posRoots_negRoots_longestElement P b hi,
      weylGroupToPerm_longestElement_involutive P b i⟩

/-- *The length of the longest element is the number of positive roots.* -/
theorem ncard_inversions_longestElement :
    (inversions P b (longestElement P b)).ncard = (posRoots P b).ncard := by
  rw [inversions_longestElement]

/-- *A shortest word spelling the longest element has one letter for each positive root.* This
is the acceptance clause $`\mathcal{l}(w_0) = |\Phi^+|` in its word-length spelling. -/
theorem isLeast_ncard_posRoots_longestElement :
    IsLeast {n | ∃ l : List b.support, wordProd P b l = longestElement P b ∧ l.length = n}
      ((posRoots P b).ncard) := by
  rw [← ncard_inversions_longestElement P b]
  exact isLeast_ncard_inversions P b _

/-- *No Weyl-group element is longer than the longest element.* -/
theorem ncard_inversions_le_ncard_inversions_longestElement (w : P.weylGroup) :
    (inversions P b w).ncard ≤ (inversions P b (longestElement P b)).ncard := by
  rw [ncard_inversions_longestElement]
  exact ncard_inversions_le P b w

variable {P b} in
/-- *The longest element is the unique element of maximal length.* An element with as many
inversions as there are positive roots has all of them as inversions. -/
theorem eq_longestElement_iff_ncard_inversions {w : P.weylGroup} :
    w = longestElement P b ↔ (inversions P b w).ncard = (posRoots P b).ncard := by
  refine ⟨fun h ↦ h ▸ ncard_inversions_longestElement P b, fun h ↦ ?_⟩
  exact eq_longestElement_of_inversions_eq_posRoots
    (Set.eq_of_subset_of_ncard_le (inversions_subset_posRoots P b w) h.ge (posRoots_finite P b))

/-- A root pairing with at least one root has a longest element other than the identity. -/
theorem longestElement_ne_one [Nonempty ι] : longestElement P b ≠ 1 := by
  intro h
  have hpos := posRoots_nonempty P b
  rw [← inversions_longestElement P b, h, inversions_one] at hpos
  exact hpos.ne_empty rfl

/-- *The longest element reverses the sign of every root*: the image of a root under $`w_0` is
positive exactly when the root is negative.

This is not a {tactic}`simp` lemma: {tactic}`simp` unfolds {name}`RootPairing.weylGroupToPerm` on
its left-hand side through {name}`MonoidHom.domRestrict_apply`. -/
theorem isPos_weylGroupToPerm_longestElement_iff (i : ι) :
    b.IsPos (P.weylGroupToPerm (longestElement P b) i) ↔ ¬ b.IsPos i := by
  refine ⟨fun h hi ↦ ?_, fun h ↦ ?_⟩
  · exact (mem_negRoots P b _).mp
      (mapsTo_posRoots_negRoots_longestElement P b ((mem_posRoots P b i).mpr hi)) h
  · exact (mem_posRoots P b _).mp
      (mapsTo_negRoots_posRoots_longestElement P b ((mem_negRoots P b i).mpr h))

/-- *Left multiplication by the longest element complements inversion sets* within the positive
roots: $`w_0 w` inverts exactly the positive roots that {lean}`w` keeps positive. -/
theorem inversions_longestElement_mul (w : P.weylGroup) :
    inversions P b (longestElement P b * w) = posRoots P b \ inversions P b w := by
  ext i
  rw [mem_posRoots_sdiff_inversions, mem_inversions, map_mul, Equiv.Perm.mul_apply,
    isPos_weylGroupToPerm_longestElement_iff, not_not]

/-- *Right multiplication by the longest element exchanges the two root subsets attached to
{lean}`w`*: the positive roots $`\beta` with $`w^{-1} \beta` negative are exactly the positive roots
$`\beta` with $`(w w_0)^{-1} \beta` positive. -/
theorem posRoots_sdiff_inversions_inv_mul_longestElement (w : P.weylGroup) :
    posRoots P b \ inversions P b (w * longestElement P b)⁻¹ = inversions P b w⁻¹ := by
  rw [mul_inv_rev, longestElement_inv, inversions_longestElement_mul,
    Set.sdiff_sdiff_cancel_left (inversions_subset_posRoots P b _)]

/-- The element $`w_0 s_i` inverts every positive root except the simple root $`\alpha_i`. -/
theorem inversions_longestElement_mul_ofIdx {i : ι} (hi : i ∈ b.support) :
    inversions P b (longestElement P b * RootPairing.weylGroup.ofIdx P i) =
      posRoots P b \ {i} := by
  rw [inversions_longestElement_mul, inversions_ofIdx P b hi]

/-- *$`\mathcal{l}(w_0 w) + \mathcal{l}(w) = \mathcal{l}(w_0)`*, with length spelled as the number
of inversions. -/
theorem ncard_inversions_longestElement_mul_add_ncard_inversions (w : P.weylGroup) :
    (inversions P b (longestElement P b * w)).ncard + (inversions P b w).ncard =
      (posRoots P b).ncard := by
  rw [inversions_longestElement_mul]
  exact Set.ncard_sdiff_add_ncard_of_subset (inversions_subset_posRoots P b w)
    (posRoots_finite P b)

/-- *$`\mathcal{l}(w w_0) + \mathcal{l}(w) = \mathcal{l}(w_0)`*, with length spelled as the number
of inversions. -/
theorem ncard_inversions_mul_longestElement_add_ncard_inversions (w : P.weylGroup) :
    (inversions P b (w * longestElement P b)).ncard + (inversions P b w).ncard =
      (posRoots P b).ncard := by
  rw [← ncard_inversions_inv P b (w * longestElement P b), mul_inv_rev, longestElement_inv,
    ← ncard_inversions_inv P b w]
  exact ncard_inversions_longestElement_mul_add_ncard_inversions P b w⁻¹

/-- Evaluating the coroot functional indexed by {lean}`i` on the longest-element translate of a
weight {lean}`x` is the same as evaluating the coroot functional indexed by the longest-element
image of {lean}`i` on {lean}`x` itself; no inverse appears because the longest element is an
involution. -/
theorem coroot'_smul_longestElement (i : ι) (x : M) :
    P.coroot' i (longestElement P b • x) =
      P.coroot' (P.weylGroupToPerm (longestElement P b) i) x := by
  conv_lhs => rw [← weylGroupToPerm_longestElement_involutive P b i]
  exact RootPairing.coroot'_weylGroupToPerm_smul P _ _ x

end Combinatorics

section Chamber

variable [LinearOrder R] [IsStrictOrderedRing R] (b : P.Base)
  [Finite ι] [P.IsCrystallographic] [P.IsReduced] [P.flip.IsReduced]

variable {P b} in
/-- *The longest element carries the dominant chamber into its negative.* A simple coroot functional
evaluated on $`w_0 \cdot x` is the coroot functional of a negative root evaluated on {lean}`x`,
which is nonpositive when {lean}`x` is dominant. -/
theorem neg_smul_mem_dominantChamber_longestElement {x : M} (hx : x ∈ dominantChamber P b) :
    -(longestElement P b • x) ∈ dominantChamber P b := by
  rw [mem_dominantChamber]
  intro i hi
  have hneg := mapsTo_posRoots_negRoots_longestElement P b (support_subset_posRoots P b hi)
  rw [map_neg, coroot'_smul_longestElement P b i x]
  simpa using coroot'_nonpos_of_mem_negRoots P b hx hneg

variable {P b} in
/-- The longest element carries the interior of the dominant chamber into its negative. -/
theorem neg_smul_mem_openDominantChamber_longestElement {x : M}
    (hx : x ∈ openDominantChamber P b) :
    -(longestElement P b • x) ∈ openDominantChamber P b := by
  rw [mem_openDominantChamber]
  intro i hi
  have hneg := mapsTo_posRoots_negRoots_longestElement P b (support_subset_posRoots P b hi)
  rw [map_neg, coroot'_smul_longestElement P b i x]
  simpa using coroot'_neg_of_mem_negRoots P b hx hneg

/-- *The longest element carries the dominant chamber onto its negative*, the antidominant
chamber. This is the weight-space form of the statement that $`w_0` reverses the sign of every
root. -/
theorem longestElement_smul_dominantChamber :
    longestElement P b • dominantChamber P b = -dominantChamber P b := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem, longestElement_inv, Set.mem_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [smul_smul_longestElement] using neg_smul_mem_dominantChamber_longestElement h
  · simpa [smul_neg] using neg_smul_mem_dominantChamber_longestElement h

/-- *The longest element carries the interior of the dominant chamber onto its negative*, the
interior of the antidominant chamber. -/
theorem longestElement_smul_openDominantChamber :
    longestElement P b • openDominantChamber P b = -openDominantChamber P b := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem, longestElement_inv, Set.mem_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [smul_smul_longestElement] using neg_smul_mem_openDominantChamber_longestElement h
  · simpa [smul_neg] using neg_smul_mem_openDominantChamber_longestElement h

variable {P b} in
/-- *Strict Hodge–Newton positivity kills the simple coroot values of a dominant weight.* Let
$`\lambda` be dominant and let $`\mu - \nu` be a combination of the simple coroots with strictly
positive coefficients. Then $`\langle w_0 \lambda, \nu \rangle \le \langle w_0 \lambda, \mu \rangle`
exactly when every simple coroot kills $`\lambda`; such a $`\lambda` is then fixed by the Weyl group
({name}`TauCeti.smul_eq_self_of_forall_coroot'_eq_zero`).

The strict positivity cannot be weakened to $`c_i \ge 0`: for $`\operatorname{GL}_2` with
$`\nu = \mu = (1, 0)` and $`\lambda = (1, 0)` both pairings are $`0` while
$`\langle \lambda, \alpha^\vee \rangle = 1`. -/
theorem toLinearMap_smul_longestElement_le_iff {lam : M} (hlam : lam ∈ dominantChamber P b)
    {μ ν : N} {c : ι → R} (hc : ∀ i ∈ b.support, 0 < c i)
    (hμν : μ - ν = ∑ i ∈ b.support, c i • P.coroot i) :
    P.toLinearMap (longestElement P b • lam) ν ≤ P.toLinearMap (longestElement P b • lam) μ ↔
      ∀ i ∈ b.support, P.coroot' i lam = 0 := by
  rw [← sub_nonneg, ← map_sub, hμν,
    toLinearMap_sum_smul_coroot_nonneg_iff (neg_smul_mem_dominantChamber_longestElement hlam) hc]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · have hfix := smul_eq_self_of_forall_coroot'_eq_zero b h (longestElement P b)
    rw [smul_smul_longestElement] at hfix
    rw [hfix]
    exact h i hi
  · rwa [smul_eq_self_of_forall_coroot'_eq_zero b h]

end Chamber

end TauCeti
