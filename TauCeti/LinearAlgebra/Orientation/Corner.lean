/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.Transverse
import scripts.DocRoles

set_option doc.verso true

/-!
# The two boundary orientations of a codimension-two corner are opposite

Let $`V` be an oriented vector space of dimension $`k + 2` over a linearly ordered field, and let
$`U` be a subspace of dimension $`k`, the tangent space of a codimension-two corner of a manifold
with corners. The corner is the common boundary of two faces, with tangent hyperplanes $`F_1` and
$`F_2` containing $`U`, and a vector $`v \in F_2 \setminus F_1` points out of the manifold across
$`F_1`, while a vector $`w \in F_1 \setminus F_2` points out across $`F_2`. Inside the face $`F_1`,
the vector $`w` points out of that face across the corner.

The corner receives two iterated boundary orientations: orient $`F_1` outward first from $`V` with
$`v`, then $`U` outward first from $`F_1` with $`w`; or orient $`F_2` with $`w`, then $`U` with
$`v`. In terms of bases, a basis $`b` of $`U` is positive for the first exactly when $`v, w, b` is
positive in $`V` ({forward}`Orientation.map_transverse_transverse_eq_orientation_iff`), and for the
second exactly when $`w, v, b` is. These two bases differ by a transposition, so the two
orientations of $`U` are opposite ({forward}`Orientation.map_transverse_transverse_eq_neg`).

This is the linear algebra of $`\partial \circ \partial = 0` for oriented manifolds with corners: a
codimension-two stratum appears twice in the boundary of the boundary, once as a boundary face of
each of the two faces meeting there, with opposite orientations, so the two contributions cancel.
For instance, the compactified unstable flowout of a chain on a critical submanifold of a Morse–Bott
function has faces made of trajectories broken once, meeting along corners made of trajectories
broken twice, and its outward-first face orientations are compared at those corners by this rule.

The orientations of $`U` obtained inside $`F_1` and inside $`F_2` live on the subspaces $`U` pulled
back to $`F_1` along its inclusion (the {name}`Submodule.comap` of $`U` by
{name}`Submodule.subtype`) and $`U` pulled back to $`F_2` along its inclusion (the
{name}`Submodule.comap` of $`U` by {name}`Submodule.subtype`), and are compared on $`U` itself
through {name}`Submodule.comapSubtypeEquivOfLe`.

## Main results

* {forward}`Orientation.map_transverse_transverse_eq_orientation_iff`: the iterated outward-first
  orientation of the corner is positive on a basis $`b` exactly when $`v, w, b` is positive.
* {forward}`Orientation.map_transverse_transverse_eq_neg`: the two iterated outward-first
  orientations of a codimension-two corner are opposite.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer GTM 218 (2013), Chapter 15
  (the outward-first orientation of the boundary of an oriented manifold).
-/

public section

noncomputable section

open Module

namespace Orientation

variable {R V : Type*} [Field R] [AddCommGroup V] [Module R V] {k : ℕ} {U F : Submodule R V}

/-- The basis $`v, w, b 0, \ldots, b (k - 1)` of {lean}`V`, for a basis {lean}`b` of {lean}`U`,
built as {lean}`v` followed by the basis $`w, b` of {lean}`F`. -/
private theorem exists_basis_cons_cons (hV : finrank R V = k + 1 + 1) (hF : finrank R F = k + 1)
    (hUF : U ≤ F) {v w : V} (hv : v ∉ F) (hwF : w ∈ F) (hwU : w ∉ U) (b : Basis (Fin k) R U) :
    ∃ (c₁ : Basis (Fin (k + 1)) R F) (c : Basis (Fin (k + 1 + 1)) R V),
      ⇑c₁ = Fin.cons (⟨w, hwF⟩ : F)
        ((U.comap F.subtype).subtype ∘ b.map (Submodule.comapSubtypeEquivOfLe hUF).symm) ∧
      ⇑c = Fin.cons v (F.subtype ∘ c₁) ∧ ⇑c = Fin.cons v (Fin.cons w (U.subtype ∘ b)) := by
  have hw : (⟨w, hwF⟩ : F) ∉ U.comap F.subtype :=
    (Submodule.mem_comap (x := (⟨w, hwF⟩ : F))).not.2 hwU
  set b₁ := b.map (Submodule.comapSubtypeEquivOfLe hUF).symm
  set c₁ := Basis.mkFinConsOfNotMem (⟨w, hwF⟩ : F) b₁ hw hF
  have hc₁ : ⇑c₁ = Fin.cons (⟨w, hwF⟩ : F) ((U.comap F.subtype).subtype ∘ b₁) :=
    Basis.coe_mkFinConsOfNotMem _ b₁ hw hF
  refine ⟨c₁, Basis.mkFinConsOfNotMem v c₁ hv hV, hc₁, Basis.coe_mkFinConsOfNotMem _ _ _ _, ?_⟩
  rw [Basis.coe_mkFinConsOfNotMem, hc₁]
  ext i
  refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun l ↦ ?_) j) i
  simp [b₁]

variable [LinearOrder R] [IsStrictOrderedRing R] (o : Orientation R V (Fin (k + 1 + 1)))
  (hV : finrank R V = k + 1 + 1) (hU : finrank R U = k) (hF : finrank R F = k + 1) (hUF : U ≤ F)
  {v w : V} (hv : v ∉ F) (hwF : w ∈ F) (hwU : w ∉ U)

/-- *The iterated outward-first orientation of a corner.* Let $`U \le F` be subspaces of dimensions
{lean}`k` and $`k + 1` of an oriented space {lean}`V` of dimension $`k + 2`, let $`v \notin F`, and
let $`w \in F` lie outside {lean}`U`. Orient {lean}`F` by {lean}`o` and {lean}`v`, then {lean}`U`,
inside {lean}`F`, by that orientation and {lean}`w` ({name}`Orientation.transverse`), and carry the
result to {lean}`U`. A basis {lean}`b` of {lean}`U` is positive for this orientation exactly when
the basis $`v, w, b 0, \ldots, b (k - 1)` of {lean}`V` is positive for {lean}`o`. -/
theorem map_transverse_transverse_eq_orientation_iff (b : Basis (Fin k) R U)
    (c : Basis (Fin (k + 1 + 1)) R V) (hc : ⇑c = Fin.cons v (Fin.cons w (U.subtype ∘ b))) :
    ((o.transverse hV hF hv).transverse hF
        ((Submodule.comapSubtypeEquivOfLe hUF).finrank_eq.trans hU)
        ((Submodule.mem_comap (x := (⟨w, hwF⟩ : F))).not.2 hwU)).map (Fin k)
        (Submodule.comapSubtypeEquivOfLe hUF) = b.orientation ↔ c.orientation = o := by
  obtain ⟨c₁, c', hc₁, hc'₁, hc'⟩ := exists_basis_cons_cons hV hF hUF hv hwF hwU b
  obtain rfl : c' = c := Basis.eq_of_apply_eq fun i ↦ by rw [hc', hc]
  have hmap : (b.map (Submodule.comapSubtypeEquivOfLe hUF).symm).map
      (Submodule.comapSubtypeEquivOfLe hUF) = b :=
    Basis.eq_of_apply_eq fun i ↦ by simp only [Basis.map_apply, LinearEquiv.apply_symm_apply]
  rw [← hmap, Basis.orientation_map, (Orientation.map (Fin k) _).injective.eq_iff,
    transverse_eq_orientation_iff _ hF _ _ _ c₁ hc₁, eq_comm,
    transverse_eq_orientation_iff o hV hF hv c₁ c' hc'₁]

variable {F₁ F₂ : Submodule R V} (hF₁ : finrank R F₁ = k + 1) (hF₂ : finrank R F₂ = k + 1)
  (hUF₁ : U ≤ F₁) (hUF₂ : U ≤ F₂) (hv₁ : v ∉ F₁) (hw₂ : w ∉ F₂) (hw₁ : w ∈ F₁) (hv₂ : v ∈ F₂)

/-- *The two boundary orientations of a codimension-two corner are opposite.* Let {lean}`U` be a
subspace of dimension {lean}`k` of an oriented space {lean}`V` of dimension $`k + 2`, contained in
the two hyperplanes {lean}`F₁` and {lean}`F₂`, and let $`v \in F_2 \setminus F_1` and
$`w \in F_1 \setminus F_2`. Orienting {lean}`F₁` outward first by {lean}`v` and then {lean}`U`
outward first inside {lean}`F₁` by {lean}`w` gives the opposite orientation of {lean}`U` to
orienting {lean}`F₂` by {lean}`w` and then {lean}`U` inside {lean}`F₂` by {lean}`v`. This is the
cancellation of the two appearances of a corner in the boundary of the boundary of an oriented
manifold with corners. -/
theorem map_transverse_transverse_eq_neg :
    ((o.transverse hV hF₁ hv₁).transverse hF₁
        ((Submodule.comapSubtypeEquivOfLe hUF₁).finrank_eq.trans hU)
        ((Submodule.mem_comap (x := (⟨w, hw₁⟩ : F₁))).not.2 fun h ↦ hw₂ (hUF₂ h))).map (Fin k)
        (Submodule.comapSubtypeEquivOfLe hUF₁) =
      -((o.transverse hV hF₂ hw₂).transverse hF₂
        ((Submodule.comapSubtypeEquivOfLe hUF₂).finrank_eq.trans hU)
        ((Submodule.mem_comap (x := (⟨v, hv₂⟩ : F₂))).not.2 fun h ↦ hv₁ (hUF₁ h))).map (Fin k)
        (Submodule.comapSubtypeEquivOfLe hUF₂) := by
  have : FiniteDimensional R V := .of_finrank_eq_succ hV
  set b := finBasisOfFinrankEq R U hU
  -- The bases `v, w, b` and `w, v, b` of `V` differ by the transposition of `0` and `1`, so they
  -- have opposite orientations.
  obtain ⟨-, c, -, -, hc⟩ := exists_basis_cons_cons hV hF₁ hUF₁ hv₁ hw₁ (fun h ↦ hw₂ (hUF₂ h)) b
  obtain ⟨-, c', -, -, hc'⟩ := exists_basis_cons_cons hV hF₂ hUF₂ hw₂ hv₂ (fun h ↦ hv₁ (hUF₁ h)) b
  have hswap : c' = c.reindex (Equiv.swap 0 1) := Basis.eq_of_apply_eq fun i ↦ by
    rw [Basis.reindex_apply, Equiv.symm_swap, hc, hc']
    exact (congrFun (Matrix.cons_cons_comp_swap_zero_one v w (U.subtype ∘ b)) i).symm
  have hcc' : c'.orientation = -c.orientation := by
    rw [hswap, Basis.orientation_reindex, Orientation.reindex_perm,
      Equiv.Perm.sign_swap Fin.zero_ne_one]
    simp
  -- So `b` is positive for the second orientation exactly when it is not for the first.
  refine b.eq_neg_of_eq_orientation_iff (map_transverse_transverse_eq_orientation_iff o hV hU hF₁
    hUF₁ hv₁ hw₁ (fun h ↦ hw₂ (hUF₂ h)) b c hc) ?_
  rw [map_transverse_transverse_eq_orientation_iff o hV hU hF₂ hUF₂ hw₂ hv₂ (fun h ↦ hv₁ (hUF₁ h))
    b c' hc', hcc', eq_comm, ← ne_iff_eq_neg_of_card_eq_finrank _ _ (finrank_eq_card_basis c).symm,
    ne_comm]

end Orientation
