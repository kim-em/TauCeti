/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Relation
import Mathlib.Combinatorics.Quiver.Arborescence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Combinatorics.Quiver.Reachable
import TauCeti.Dynamics.ForwardOrbit
import scripts.DocRoles

set_option doc.verso true

/-!
# Spanning arborescences and the arborescence sum

A spanning arborescence of a finite vertex type $`V` converging to a root $`r` is recorded by its
parent function $`p : V \to V`: the root is fixed, and every vertex reaches the root under iteration
of $`p`. Each vertex $`v \ne r` then has exactly one arc $`v \to p v`, and following these arcs from
any vertex leads to $`r`. For a weight function $`w : V \to V \to R` on ordered pairs of vertices,
the weight of an arborescence is the product of the weights $`w(v, p(v))` of its arcs, and the
arborescence sum at $`r` is the sum of these weights over all arborescences converging to $`r`. With
all weights $`1` in $`\mathbb{N}` it is the number of arborescences converging to $`r`; an arc of
weight $`0` makes its arborescence contribute nothing. This sum is the right-hand side of the
directed matrix-tree theorem.

## Main definitions

* {forward_lean}`TauCeti.IsArborescence r p`: the parent function $`p` is a spanning arborescence
  converging to $`r`.
* {forward_lean}`TauCeti.arborescenceSum w r`: the sum over the arborescences $`p` converging to
  $`r` of $`\prod_{v \in V \setminus \{r\}} w(v, p(v))`.

## Main results

* {forward}`TauCeti.IsArborescence.apply_eq_self_iff`: the root is the only fixed point of an
  arborescence, so a loop is never one of its arcs.
* {forward}`TauCeti.exists_isArborescence_of_reflTransGen`: if every vertex reaches the root along a
  relation, a parent function can be chosen along that relation to form an arborescence.
* {forward}`TauCeti.IsArborescence.reflTransGen`: conversely, if every arc of an arborescence lies
  in a relation, every vertex reaches the root along that relation.
* {forward}`TauCeti.arborescenceSum_nonneg`: nonnegative off-diagonal weights have a nonnegative
  arborescence sum.
* {forward}`TauCeti.arborescenceSum_pos_of_reflTransGen`: nonnegative off-diagonal weights have a
  positive arborescence sum whenever every vertex reaches the root along positive arcs.
* {forward}`TauCeti.arborescenceSum_pos_iff`: for such weights this condition is also necessary.
* {forward}`TauCeti.IsArborescence.iterate_card_sub_one`: $`|V| - 1` iterations of $`p`
  take every vertex to the root.
* {forward}`TauCeti.isArborescence_iff_iterate_card_sub_one`: the converse, which makes
  {forward_lean (ns := TauCeti.IsArborescence)}`IsArborescence r` decidable.
* {forward}`TauCeti.map_arborescenceSum`: a ring homomorphism maps the arborescence sum of $`w` to
  the arborescence sum of the image weights.
* {forward}`TauCeti.arborescenceSum_of_forall_eq_const`: if the star at $`r` is the only
  arborescence converging to $`r`, the arborescence sum at $`r` is
  $`\prod_{v \in V \setminus \{r\}} w(v, r)`.
* {forward}`TauCeti.arborescenceSum_of_subsingleton`: on one vertex the arborescence sum is $`1`.
* {forward}`TauCeti.arborescenceSum_of_univ_eq_pair`: on two vertices the arborescence sum at one
  vertex is the weight of the arc from the other vertex to it.
* {forward}`TauCeti.arborescenceSum_fin_two_zero`, {forward}`TauCeti.arborescenceSum_fin_two_one`:
  the two-vertex case on {lean}`Fin 2`.

## References

* R. P. Stanley, _Topics in Algebraic Combinatorics_, author's draft of 1 February 2013,
  Chapter 10, p. 191 (oriented subtrees with root $`r`).
* R. Lyons and Y. Peres, _Probability on Trees and Networks_, Cambridge University Press, 2016,
  §4.1 (positive rooted tree weights).
-/

public section

open Finset Function

namespace TauCeti

section IsArborescence

variable {V : Type*} {r : V} {p : V → V}

/-- The parent function $`p : V \to V` is a spanning arborescence converging to the root {lean}`r`:
the root is fixed, and every vertex reaches the root under iteration of {lean}`p`. -/
def IsArborescence (r : V) (p : V → V) : Prop :=
  p r = r ∧ ∀ v, ∃ k : ℕ, p^[k] v = r

/-- The definition of an arborescence. -/
theorem isArborescence_def :
    IsArborescence r p ↔ p r = r ∧ ∀ v, ∃ k : ℕ, p^[k] v = r :=
  Iff.rfl

/-- An arborescence fixes its root. -/
theorem IsArborescence.apply_root (h : IsArborescence r p) : p r = r :=
  h.1

/-- In an arborescence every vertex reaches the root under iteration of the parent function. -/
theorem IsArborescence.exists_iterate_eq (h : IsArborescence r p) (v : V) :
    ∃ k : ℕ, p^[k] v = r :=
  h.2 v

/-- The constant function with value {lean}`r` is an arborescence converging to {lean}`r`: the star
with centre {lean}`r`. -/
@[simp]
theorem isArborescence_const (r : V) : IsArborescence r fun _ ↦ r :=
  ⟨rfl, fun _ ↦ ⟨1, rfl⟩⟩

/-- The root is the only fixed point of an arborescence: {lean}`p v ≠ v` for every $`v \ne r`, so a
loop is never an arc of an arborescence. -/
theorem IsArborescence.apply_eq_self_iff (h : IsArborescence r p) {v : V} :
    p v = v ↔ v = r := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ h.apply_root⟩
  obtain ⟨k, hk⟩ := h.exists_iterate_eq v
  rwa [iterate_fixed hv] at hk

/-- Every arc $`v \to p v` of an arborescence with $`v \ne r` joins two distinct vertices. -/
theorem IsArborescence.ne_apply (h : IsArborescence r p) {v : V} (hv : v ≠ r) : v ≠ p v :=
  fun hvp ↦ hv (h.apply_eq_self_iff.1 hvp.symm)

/-- No nonroot vertex of an arborescence returns to itself after two parent steps. -/
theorem IsArborescence.apply_apply_ne (hp : IsArborescence r p) {v : V} (hv : v ≠ r) :
    p (p v) ≠ v := by
  intro heq
  obtain ⟨d, hd⟩ := Function.exists_height_of_forall_exists_iterate_eq hp.exists_iterate_eq
  have hpr : p v ≠ r := fun h ↦ hv (by rw [← heq, h, hp.apply_root])
  have hlt := hd v hv
  have hlt' := hd (p v) hpr
  rw [heq] at hlt'
  omega

/-- If every arc $`v \to p v` of an arborescence converging to {lean}`r` lies in a relation
{lean}`s`, then every vertex reaches {lean}`r` along {lean}`s`. -/
theorem IsArborescence.reflTransGen {s : V → V → Prop} (h : IsArborescence r p)
    (hs : ∀ v, v ≠ r → s v (p v)) (v : V) : Relation.ReflTransGen s v r := by
  obtain ⟨k, hk⟩ := h.exists_iterate_eq v
  induction k generalizing v with
  | zero => exact hk ▸ .refl
  | succ k ih =>
    by_cases hv : v = r
    · exact hv ▸ .refl
    · exact .head (hs v hv) (ih (p v) (by rwa [← iterate_succ_apply]))

/-- If every vertex reaches {lean}`r` along a relation, one can choose a parent along that relation
at every other vertex so that the resulting parent function is an arborescence. -/
theorem exists_isArborescence_of_reflTransGen {s : V → V → Prop}
    (h : ∀ v, Relation.ReflTransGen s v r) :
    ∃ p, IsArborescence r p ∧ ∀ v, v ≠ r → s v (p v) := by
  classical
  -- Reverse the arrows so that Mathlib's shortest paths start at the root.
  let : _root_.Quiver V := ⟨fun u v ↦ PLift (s v u)⟩
  let : _root_.Quiver.RootedConnected r := ⟨fun v ↦ by
    apply _root_.Quiver.reachable_iff_reflTransGen.2
    exact Relation.ReflTransGen.mono (fun _ _ huv ↦ ⟨⟨huv⟩⟩) _ _
      (Relation.reflTransGen_swap.2 (h v))⟩
  let d (v : V) := (_root_.Quiver.shortestPath r v).length
  have step (v : V) (hv : v ≠ r) : ∃ u, s v u ∧ d u < d v := by
    cases hp : _root_.Quiver.shortestPath r v with
    | nil => exact (hv rfl).elim
    | @cons u v q e =>
      exact ⟨u, e.down, (_root_.Quiver.shortest_path_spec r q).trans_lt (by simp [d, hp])⟩
  let p (v : V) := if hv : v = r then r else (step v hv).choose
  have hp (v : V) (hv : v ≠ r) : s v (p v) ∧ d (p v) < d v := by
    simpa only [p, dite_eq_right hv] using (step v hv).choose_spec
  refine ⟨p, ⟨by simp [p], ?_⟩, fun v hv ↦ (hp v hv).1⟩
  intro v
  induction hd : d v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hv : v = r
    · exact ⟨0, hv⟩
    · obtain ⟨k, hk⟩ := ih (d (p v)) (hd ▸ (hp v hv).2) (p v) rfl
      exact ⟨k + 1, by rw [iterate_succ_apply, hk]⟩

variable [Fintype V]

/-- In an arborescence on $`n` vertices, $`n - 1` iterations of the parent function take every
vertex to the root. -/
theorem IsArborescence.iterate_card_sub_one (h : IsArborescence r p) (v : V) :
    p^[Fintype.card V - 1] v = r := by
  obtain ⟨k, hk, hkr⟩ :=
    mem_forwardOrbit_iff_exists_lt_card.1 (mem_forwardOrbit.2 (h.exists_iterate_eq v))
  rw [Nat.card_eq_fintype_card] at hk
  rw [← Nat.sub_add_cancel (Nat.le_sub_one_of_lt hk), iterate_add_apply, hkr,
    iterate_fixed h.apply_root]

/-- A parent function is an arborescence converging to {lean}`r` exactly when it fixes {lean}`r` and
{lean}`Fintype.card V - 1` of its iterations take every vertex to {lean}`r`. -/
theorem isArborescence_iff_iterate_card_sub_one :
    IsArborescence r p ↔ p r = r ∧ ∀ v, p^[Fintype.card V - 1] v = r :=
  ⟨fun h ↦ ⟨h.apply_root, h.iterate_card_sub_one⟩, fun h ↦ ⟨h.1, fun v ↦ ⟨_, h.2 v⟩⟩⟩

/-- Being an arborescence converging to {lean}`r` is decidable. -/
instance [DecidableEq V] (r : V) : DecidablePred (IsArborescence r) := fun _ ↦
  decidable_of_iff _ isArborescence_iff_iterate_card_sub_one.symm

end IsArborescence

section arborescenceSum

variable {V : Type*} [Fintype V] [DecidableEq V] {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The weighted arborescence sum at the root {lean}`r`: the sum, over all spanning arborescences
$`p` converging to {lean}`r`, of the product of the weights $`w(v, p(v))` of their arcs. -/
def arborescenceSum (w : V → V → R) (r : V) : R :=
  ∑ p ∈ univ.filter (IsArborescence r), ∏ v ∈ univ.erase r, w v (p v)

/-- The definition of the arborescence sum. -/
theorem arborescenceSum_def (w : V → V → R) (r : V) :
    arborescenceSum w r = ∑ p ∈ univ.filter (IsArborescence r), ∏ v ∈ univ.erase r, w v (p v) :=
  (rfl)

/-- A ring homomorphism {lean}`f` maps the arborescence sum of {lean}`w` at {lean}`r` to the
arborescence sum of the weights {lean}`fun u v ↦ f (w u v)` at {lean}`r`. -/
theorem map_arborescenceSum {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F)
    (w : V → V → R) (r : V) :
    f (arborescenceSum w r) = arborescenceSum (fun u v ↦ f (w u v)) r := by
  simp [arborescenceSum, map_sum, map_prod]

/-- If the constant function with value {lean}`r` is the only arborescence converging to {lean}`r`,
then the arborescence sum at {lean}`r` is the product of the weights $`w(v, r)` over the vertices
$`v \ne r`. -/
theorem arborescenceSum_of_forall_eq_const (w : V → V → R) {r : V}
    (h : ∀ p, IsArborescence r p → p = fun _ ↦ r) :
    arborescenceSum w r = ∏ v ∈ univ.erase r, w v r := by
  have hfilter : univ.filter (IsArborescence r) = {fun _ ↦ r} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨h p, fun hp ↦ hp ▸ isArborescence_const r⟩
  simp [arborescenceSum, hfilter]

/-- On a vertex type with at most one vertex, the arborescence sum is $`1`. -/
@[simp]
theorem arborescenceSum_of_subsingleton [Subsingleton V] (w : V → V → R) (r : V) :
    arborescenceSum w r = 1 := by
  rw [arborescenceSum_of_forall_eq_const w fun _ _ ↦ Subsingleton.elim _ _]
  have herase : univ.erase r = ∅ := by
    ext v
    simp [Subsingleton.elim v r]
  simp [herase]

/-- On two vertices {lean}`r` and {lean}`v`, the arborescence sum at {lean}`r` is the weight of the
arc from {lean}`v` to {lean}`r`. -/
theorem arborescenceSum_of_univ_eq_pair (w : V → V → R) {r v : V} (hvr : v ≠ r)
    (huniv : (univ : Finset V) = {r, v}) :
    arborescenceSum w r = w v r := by
  have hmem (u : V) : u = r ∨ u = v := by
    simpa [huniv] using mem_univ u
  rw [arborescenceSum_of_forall_eq_const w fun p hp ↦ funext fun u ↦ ?_]
  · rw [huniv, erase_insert_eq_erase, erase_eq_of_notMem (by simpa using hvr.symm),
      prod_singleton]
  rcases hmem u with rfl | rfl
  · exact hp.apply_root
  · exact (hmem (p u)).resolve_right (hp.ne_apply hvr).symm

/-- On {lean}`Fin 2` the arborescence sum at $`0` is the weight of the arc from $`1` to $`0`. -/
theorem arborescenceSum_fin_two_zero (w : Fin 2 → Fin 2 → R) :
    arborescenceSum w 0 = w 1 0 :=
  arborescenceSum_of_univ_eq_pair w (by decide) (by decide)

/-- On {lean}`Fin 2` the arborescence sum at $`1` is the weight of the arc from $`0` to $`1`. -/
theorem arborescenceSum_fin_two_one (w : Fin 2 → Fin 2 → R) :
    arborescenceSum w 1 = w 0 1 :=
  arborescenceSum_of_univ_eq_pair w (by decide) (by decide)

section Order

variable [PartialOrder R] {w : V → V → R}

/-- For weights that are nonnegative off the diagonal, the weight of an arborescence is
nonnegative, since none of its arcs is a loop. -/
private theorem prod_nonneg_of_isArborescence [IsOrderedRing R]
    (hw : ∀ u v, u ≠ v → 0 ≤ w u v) {r : V} {p : V → V} (hp : IsArborescence r p) :
    0 ≤ ∏ v ∈ univ.erase r, w v (p v) :=
  prod_nonneg fun v hv ↦ hw v (p v) (hp.ne_apply (ne_of_mem_erase hv))

/-- Nonnegative off-diagonal weights have a nonnegative arborescence sum. Loop weights are
unrestricted, since a loop is never an arc of an arborescence. -/
theorem arborescenceSum_nonneg [IsOrderedRing R] (hw : ∀ u v, u ≠ v → 0 ≤ w u v) (r : V) :
    0 ≤ arborescenceSum w r := by
  rw [arborescenceSum_def]
  exact sum_nonneg fun _ hp ↦ prod_nonneg_of_isArborescence hw (mem_filter.1 hp).2

/-- Nonnegative off-diagonal weights have a positive arborescence sum at {lean}`r` if every vertex
can reach {lean}`r` along arcs of positive weight. Loop weights are unrestricted. -/
theorem arborescenceSum_pos_of_reflTransGen [IsStrictOrderedRing R] {r : V}
    (hw : ∀ u v, u ≠ v → 0 ≤ w u v)
    (hr : ∀ v, Relation.ReflTransGen (fun u v ↦ 0 < w u v) v r) :
    0 < arborescenceSum w r := by
  obtain ⟨p, hp, hpos⟩ := exists_isArborescence_of_reflTransGen hr
  rw [arborescenceSum_def]
  exact sum_pos' (fun _ hq ↦ prod_nonneg_of_isArborescence hw (mem_filter.1 hq).2)
    ⟨p, by simp [hp], prod_pos fun v hv ↦ hpos v (ne_of_mem_erase hv)⟩

/-- For weights that are nonnegative off the diagonal, the arborescence sum at {lean}`r` is positive
exactly when every vertex reaches {lean}`r` along arcs of positive weight. -/
theorem arborescenceSum_pos_iff [IsStrictOrderedRing R] (hw : ∀ u v, u ≠ v → 0 ≤ w u v)
    {r : V} : 0 < arborescenceSum w r ↔ ∀ v, Relation.ReflTransGen (fun a b ↦ 0 < w a b) v r := by
  refine ⟨fun h ↦ ?_, arborescenceSum_pos_of_reflTransGen hw⟩
  rw [arborescenceSum_def] at h
  -- Some arborescence has nonzero weight, so all its arcs have positive weight.
  obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  have hp := (mem_filter.1 hp).2
  exact hp.reflTransGen fun v hv ↦ (hw v (p v) (hp.ne_apply hv)).lt_of_ne fun h0 ↦
    hne (prod_eq_zero (mem_erase.2 ⟨hv, mem_univ v⟩) h0.symm)

end Order

end arborescenceSum

end TauCeti
