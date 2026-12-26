/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Cast
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Quiver.TotalPath
import scripts.DocRoles

set_option doc.verso true

/-!
# The first arrow of a path

A path $`a \to j` in a quiver is either trivial, which forces $`a = j`, or a first arrow
$`a \longrightarrow b` followed by a path $`b \to j`. This file records that dichotomy as an
equivalence and reads off the resulting recursion for the number of paths into a fixed vertex.

It is the mirror image of {module -checked}`TauCeti.RepresentationTheory.Quiver.LastArrow`, which
decomposes a path by its _last_ arrow instead, and the two feed the two sides of the Euler form of a
finite quiver.

## Main definitions

* {forward}`TauCeti.pathFirstArrowEquiv`: the first-arrow decomposition
  $`\operatorname{Path}(a, j) \simeq \operatorname{PLift}(a = j) \oplus \Sigma_b\, (a \longrightarrow b) \times \operatorname{Path}(b, j)`.

## Main results

* {forward}`TauCeti.exists_hom_mem_path_vertices_of_mem_dropLast`: every occurrence in a path's
  vertex list except its final occurrence is the source of an arrow landing on the path.
* {forward}`TauCeti.exists_hom_mem_path_vertices`: every vertex visited by a nontrivial closed path
  is the source of an arrow landing on the path.
* {forward}`TauCeti.card_path_eq_ite_add_sum_firstArrow`: the path count $`\#(a \to j)` equals
  $`\sum_b \#(a \longrightarrow b) \cdot \#(b \to j)`, plus $`1` when $`a = j` for the trivial path.
* {forward}`TauCeti.Quiver.TotalPath.mk_toPath_comp_eq_mk_toPath_comp_iff`: a path out of a vertex
  is determined by its first arrow and the path after it, the mirror image of
  {name}`TauCeti.Quiver.TotalPath.mk_cons_eq_mk_cons_iff`.

## Implementation notes

{name}`Quiver.Path` recurses on its _target_ vertex, so — unlike the last arrow, which is the head
of the {name}`Quiver.Path.cons` constructor — the first arrow of a path is not visible to a match.
The forward map {forward}`TauCeti.pathFirstArrowSplit` is therefore an honest recursion over the
path: on {name}`Quiver.Path.cons` of $`p` and $`e` it splits $`p` and, if $`p` turned out to be
trivial, promotes $`e` to the first arrow, transporting it along the equality of vertices with
{name}`Quiver.Hom.cast`; otherwise it appends $`e` to the tail. The inverse
{forward}`TauCeti.pathOfFirstArrow` is the direct construction {name}`Quiver.Hom.toPath` of $`e`
composed with $`p` by {name}`Quiver.Path.comp`, and the two round trips are inductions over the same
recursion. Both maps are {name (full := Lean.Parser.Command.private)}`private`: the four
characteristic lemmas {forward}`TauCeti.pathFirstArrowEquiv_nil`,
{forward}`TauCeti.pathFirstArrowEquiv_toPath_comp`, {forward}`TauCeti.pathFirstArrowEquiv_symm_inl`
and {forward}`TauCeti.pathFirstArrowEquiv_symm_inr` are the whole public interface, and consumers
never unfold the equivalence.

The proposition $`a = j` is wrapped in {name}`PLift` only to make the summand a type, so that
{name}`Nat.card` applies, exactly as in the last-arrow decomposition.
-/

public section

namespace TauCeti

universe u v

variable {V : Type u} [Quiver.{v} V]

/-- *Every occurrence in a path's vertex list except the final one is the source of an arrow to
another vertex visited by the path.* The final entry of the vertex list is the occurrence removed
by {name}`List.dropLast`; the endpoint vertex may still occur earlier. -/
theorem exists_hom_mem_path_vertices_of_mem_dropLast {a b : V} (p : Quiver.Path a b) :
    ∀ {u : V}, u ∈ p.vertices.dropLast → ∃ w ∈ p.vertices, Nonempty (u ⟶ w) := by
  induction p with
  | nil => intro u hu; simp at hu
  | @cons b' c p e ih =>
    intro u hu
    rw [_root_.Quiver.Path.vertices_cons, List.concat_eq_append, List.dropLast_concat,
      ← _root_.Quiver.Path.dropLast_append_end_eq p, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · obtain ⟨w, hw, hwe⟩ := ih hu
      exact ⟨w, (_root_.Quiver.Path.mem_vertices_cons p e).mpr (Or.inl hw), hwe⟩
    · exact ⟨c, (_root_.Quiver.Path.mem_vertices_cons p e).mpr (Or.inr rfl), ⟨e⟩⟩

/-- *Every vertex of a closed path of positive length is the source of an arrow to another vertex
visited by the path.* {name}`List.dropLast` removes the final endpoint occurrence. On a nontrivial
closed path the same vertex also occurs initially, so it remains in {name}`List.dropLast` and the
preceding result applies. -/
theorem exists_hom_mem_path_vertices {a : V} (p : Quiver.Path a a)
    (hp : p ≠ Quiver.Path.nil) {u : V}
    (hu : u ∈ p.vertices) : ∃ w ∈ p.vertices, Nonempty (u ⟶ w) := by
  have hlen : 0 < p.length := Nat.pos_of_ne_zero fun h ↦
    hp ((_root_.Quiver.Path.length_eq_zero_iff p).mp h)
  have h0 : 0 < p.vertices.dropLast.length := by
    rw [List.length_dropLast, _root_.Quiver.Path.vertices_length]
    omega
  have hstart : a ∈ p.vertices.dropLast := by
    have hmem := List.getElem_mem h0
    rwa [List.getElem_dropLast, _root_.Quiver.Path.getElem_vertices_zero] at hmem
  rw [← _root_.Quiver.Path.dropLast_append_end_eq p, List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · exact exists_hom_mem_path_vertices_of_mem_dropLast p hu
  · exact exists_hom_mem_path_vertices_of_mem_dropLast p hstart

/-- The forward map of the first-arrow decomposition, by recursion on the path: a path
{name}`Quiver.Path.cons` of $`p` and $`e` whose initial segment $`p` is trivial has $`e` for its
first arrow and nothing left over, and otherwise it has the first arrow of $`p`, followed by the
tail of $`p` extended by $`e`. -/
private def pathFirstArrowSplit {a : V} : ∀ {j : V}, Quiver.Path a j →
    (PLift (a = j) ⊕ Σ b : V, (a ⟶ b) × Quiver.Path b j)
  | _, .nil => Sum.inl ⟨rfl⟩
  | j, .cons p e =>
      match pathFirstArrowSplit p with
      | Sum.inl h => Sum.inr ⟨j, e.cast h.down.symm rfl, Quiver.Path.nil⟩
      | Sum.inr ⟨b, f, q⟩ => Sum.inr ⟨b, f, q.cons e⟩

/-- The inverse map of the first-arrow decomposition: the trivial path on the left summand, and the
first arrow prepended to the remaining path on the right. -/
private def pathOfFirstArrow {a j : V} :
    (PLift (a = j) ⊕ Σ b : V, (a ⟶ b) × Quiver.Path b j) → Quiver.Path a j
  | Sum.inl ⟨rfl⟩ => Quiver.Path.nil
  | Sum.inr ⟨_, e, p⟩ => e.toPath.comp p

private theorem pathFirstArrowSplit_cons {a c j : V} (p : Quiver.Path a c) (e : c ⟶ j) :
    pathFirstArrowSplit (p.cons e) =
      (match pathFirstArrowSplit p with
        | Sum.inl h => Sum.inr ⟨j, e.cast h.down.symm rfl, Quiver.Path.nil⟩
        | Sum.inr ⟨b, f, q⟩ => Sum.inr ⟨b, f, q.cons e⟩) :=
  (rfl)

private theorem pathOfFirstArrow_pathFirstArrowSplit {a j : V} (p : Quiver.Path a j) :
    pathOfFirstArrow (pathFirstArrowSplit p) = p := by
  induction p with
  | nil => rfl
  | @cons c j p e ih =>
    rw [pathFirstArrowSplit_cons]
    cases hs : pathFirstArrowSplit p with
    | inl h =>
      obtain ⟨rfl⟩ := h
      rw [hs] at ih
      simp only [pathOfFirstArrow] at ih ⊢
      subst ih
      rfl
    | inr y =>
      obtain ⟨b, f, q⟩ := y
      rw [hs] at ih
      simp only [pathOfFirstArrow] at ih ⊢
      rw [Quiver.Path.comp_cons, ih]

private theorem pathFirstArrowSplit_toPath_comp {a b j : V} (e : a ⟶ b) (q : Quiver.Path b j) :
    pathFirstArrowSplit (e.toPath.comp q) = Sum.inr ⟨b, e, q⟩ := by
  induction q with
  | nil => rfl
  | @cons c j q f ih => rw [Quiver.Path.comp_cons, pathFirstArrowSplit_cons, ih]

/-- *The first-arrow decomposition of a path.* A path $`a \to j` is either trivial, and then
$`a = j`, or a first arrow $`a \longrightarrow b` followed by a path $`b \to j`, uniquely so. -/
def pathFirstArrowEquiv (a j : V) :
    Quiver.Path a j ≃ (PLift (a = j) ⊕ Σ b : V, (a ⟶ b) × Quiver.Path b j) where
  toFun := pathFirstArrowSplit
  invFun := pathOfFirstArrow
  left_inv := pathOfFirstArrow_pathFirstArrowSplit
  right_inv := by
    rintro (⟨⟨rfl⟩⟩ | ⟨b, e, q⟩)
    exacts [rfl, pathFirstArrowSplit_toPath_comp e q]

/-- The trivial path is the left summand of the first-arrow decomposition. -/
@[simp]
theorem pathFirstArrowEquiv_nil (a : V) :
    pathFirstArrowEquiv a a Quiver.Path.nil = Sum.inl ⟨rfl⟩ :=
  (rfl)

/-- A path with a first arrow is the right summand of the first-arrow decomposition. -/
@[simp]
theorem pathFirstArrowEquiv_toPath_comp {a b j : V} (e : a ⟶ b) (q : Quiver.Path b j) :
    pathFirstArrowEquiv a j (e.toPath.comp q) = Sum.inr ⟨b, e, q⟩ :=
  pathFirstArrowSplit_toPath_comp e q

/-- The left summand of the first-arrow decomposition recomposes to the trivial path. -/
@[simp]
theorem pathFirstArrowEquiv_symm_inl (a : V) :
    (pathFirstArrowEquiv a a).symm (Sum.inl ⟨rfl⟩) = Quiver.Path.nil :=
  (rfl)

/-- The right summand of the first-arrow decomposition recomposes by prepending the first arrow. -/
@[simp]
theorem pathFirstArrowEquiv_symm_inr {a j : V} (b : V) (e : a ⟶ b) (q : Quiver.Path b j) :
    (pathFirstArrowEquiv a j).symm (Sum.inr ⟨b, e, q⟩) = e.toPath.comp q :=
  (rfl)

/-- *The first-arrow recursion for path counts.* The paths $`a \to j` are the trivial one, present
exactly when $`a = j`, together with an arrow $`a \longrightarrow b` and a path $`b \to j`. Only the
paths $`a \to j` need to be finite. A single factor $`\#(a \longrightarrow b)` or $`\#(b \to j)` may
then be the junk value $`0` of an infinite type, but each summand
$`\#(a \longrightarrow b) \cdot \#(b \to j)` is still an honest count: if either type is nonempty,
the other one injects into the paths $`a \to j`, so an infinite factor only occurs alongside an
empty one.

This is the mirror image of
{name (scope := "TauCeti.RepresentationTheory.Quiver.LastArrow")}`TauCeti.card_path_eq_ite_add_sum_lastArrow`.
-/
theorem card_path_eq_ite_add_sum_firstArrow [DecidableEq V] [Fintype V] (a j : V)
    [Finite (Quiver.Path a j)] :
    Nat.card (Quiver.Path a j)
      = (if a = j then 1 else 0)
        + ∑ b : V, Nat.card (a ⟶ b) * Nat.card (Quiver.Path b j) := by
  have : Finite (Σ b : V, (a ⟶ b) × Quiver.Path b j) :=
    .of_injective _ ((pathFirstArrowEquiv a j).symm.injective.comp Sum.inr_injective)
  have (b : V) : Finite ((a ⟶ b) × Quiver.Path b j) :=
    .of_injective (Sigma.mk (β := fun b ↦ (a ⟶ b) × Quiver.Path b j) b) sigma_mk_injective
  rw [Nat.card_congr (pathFirstArrowEquiv a j), Nat.card_sum, Nat.card_sigma]
  split_ifs with h <;> simp [h]

/-- *A path out of {lean}`i` is determined by its first arrow and the path after it*: two indexed
paths beginning with arrows out of {lean}`i` agree exactly when their remainders and their first
arrows do. This is the mirror image of {name}`TauCeti.Quiver.TotalPath.mk_cons_eq_mk_cons_iff`. -/
theorem Quiver.TotalPath.mk_toPath_comp_eq_mk_toPath_comp_iff {i j j' t t' : V} {a : i ⟶ j}
    {a' : i ⟶ j'} {p : _root_.Quiver.Path j t} {p' : _root_.Quiver.Path j' t'} :
    (⟨i, t', a'.toPath.comp p'⟩ : Quiver.TotalPath V) = ⟨i, t, a.toPath.comp p⟩ ↔
      (⟨j', t', p'⟩ : Quiver.TotalPath V) = ⟨j, t, p⟩ ∧ (⟨j', a'⟩ : Σ c, i ⟶ c) = ⟨j, a⟩ := by
  constructor
  · intro h
    obtain ⟨-, h⟩ := Sigma.mk.inj h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (eq_of_heq h)
    have h' := (pathFirstArrowEquiv_toPath_comp a' p').symm.trans
      ((congrArg (pathFirstArrowEquiv i t') (eq_of_heq h)).trans
        (pathFirstArrowEquiv_toPath_comp a p))
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj (Sum.inr_injective h')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h')
    exact ⟨rfl, rfl⟩
  · rintro ⟨h, h'⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj h'
    obtain rfl := eq_of_heq h'
    obtain ⟨-, h⟩ := Sigma.mk.inj h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (eq_of_heq h)
    obtain rfl := eq_of_heq h
    rfl

end TauCeti
