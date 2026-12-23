/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.NullEdge
public import TauCeti.CategoryTheory.Functor.ProZero
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Vertex
import scripts.DocRoles

set_option doc.verso true

/-!
# Stably pro-zero diagrams

A diagram $`T : K \longrightarrow X` in a simplicial set is _stably pro-zero_
({forward}`SSet.IsStableProZero`) if every vertex $`k` of $`K` is the target of an edge of $`K`
whose image under $`T` is null ({name}`SSet.Edge.IsNull`), that is, factors through a zero vertex.
For a coherent tower $`T : N(\mathbb{N}^{\mathrm{op}}) \longrightarrow X` in a stable quasicategory
this says that every term $`T n` receives a null-homotopic transition $`T m \longrightarrow T n`
from some later term, $`m \ge n` ({forward}`SSet.isStableProZero_iff_forall_exists_le`, a case of
{forward}`SSet.isStableProZero_nerve_iff` for diagrams indexed by the nerve of a category). It is
the stable counterpart of the pro-zero diagrams {name}`CategoryTheory.Functor.IsProZero` of an
ordinary category, in which some transition is the zero morphism: in the nerve of a category with a
zero object, a diagram is stably pro-zero exactly when it is pro-zero
({forward}`CategoryTheory.nerve.isStableProZero_nerveMap_iff`).

Stable pro-zero is a condition in the quasicategory itself. For coherent towers of complexes it is
stronger than asking every cohomology tower to be pro-zero: a null-homotopy of a single transition
kills all cohomology groups at once. Stably pro-zero fibre towers are what descendability of an
algebra asks for.

Diagrams all of whose values are zero vertices are stably pro-zero
({forward}`SSet.isStableProZero_of_isZeroVertex`), and so are towers whose successive transitions
are null ({forward}`SSet.isStableProZero_of_isNull_succ`). In a quasicategory, a constant diagram on
a nonempty simplicial set, such as the constant tower with identity transitions, is stably pro-zero
exactly when its value is a zero vertex ({forward}`SSet.isStableProZero_const_iff`): the transitions
are identities, and the identity of a vertex is null only for a zero vertex.

## References

* A. Mathew, _The Galois group of a stable homotopy theory_, Adv. Math. 291 (2016), §3
  (pro-zero towers and descendable algebras).
* B. Bhatt, P. Scholze, _Projectivity of the Witt vector affine Grassmannian_, Invent. Math. 209
  (2017), §11.
-/

public section

universe w v u

open CategoryTheory Limits Opposite Simplicial

namespace SSet

variable {K X : SSet.{u}}

/-- A diagram $`T : K \longrightarrow X` is _stably pro-zero_ if every vertex $`k` of {lean}`K` is
the target of an edge $`k' \longrightarrow k` of {lean}`K` whose image under {lean}`T` is null, that
is, factors through a zero vertex of {lean}`X`. For a tower
$`N(\mathbb{N}^{\mathrm{op}}) \longrightarrow X`, every term receives a null transition from some
later term. -/
def IsStableProZero (T : K ⟶ X) : Prop :=
  ∀ k : K _⦋0⦌, ∃ (k' : K _⦋0⦌) (e : K.Edge k' k), (e.map T).IsNull

lemma isStableProZero_iff (T : K ⟶ X) :
    IsStableProZero T ↔ ∀ k : K _⦋0⦌, ∃ (k' : K _⦋0⦌) (e : K.Edge k' k), (e.map T).IsNull :=
  Iff.rfl

/-- A diagram all of whose values are zero vertices, such as the constant diagram at a zero vertex,
is stably pro-zero. -/
lemma isStableProZero_of_isZeroVertex {T : K ⟶ X} (hT : ∀ k, X.IsZeroVertex (T.app _ k)) :
    IsStableProZero T :=
  fun k ↦ ⟨k, .id k, Edge.isNull_of_isZeroVertex_src (hT k) _⟩

/-- The image of a stably pro-zero diagram under a map sending zero vertices to zero vertices is
stably pro-zero. -/
lemma IsStableProZero.comp {Y : SSet.{u}} {T : K ⟶ X} (hT : IsStableProZero T) (φ : X ⟶ Y)
    (hφ : ∀ z : X _⦋0⦌, X.IsZeroVertex z → Y.IsZeroVertex (φ.app _ z)) :
    IsStableProZero (T ≫ φ) := fun k ↦
  let ⟨k', e, he⟩ := hT k
  ⟨k', e, Edge.map_comp e T φ ▸ he.map φ hφ⟩

/-- *In a quasicategory, a constant diagram on a nonempty simplicial set is stably pro-zero exactly
when its value is a zero vertex.* In particular, the constant tower on a vertex which is not a
zero object, with identity transitions, is not stably pro-zero. -/
theorem isStableProZero_const_iff [X.Quasicategory] (hK : K.Nonempty) (x : X _⦋0⦌) :
    IsStableProZero (const x : K ⟶ X) ↔ X.IsZeroVertex x := by
  refine ⟨fun h ↦ ?_, fun hx ↦ isStableProZero_of_isZeroVertex fun _ ↦ by simpa using hx⟩
  obtain ⟨k⟩ := hK
  obtain ⟨_, e, he⟩ := h k
  rw [Edge.isNull_iff_of_edge_eq (f' := Edge.id x) (by rw [Edge.map_edge, const_app_one])] at he
  exact Edge.isNull_id_iff.1 he

/-- A diagram $`T : N(J) \longrightarrow X` indexed by the nerve of a category is stably pro-zero
exactly when every object $`j` is the target of a morphism $`f : i \longrightarrow j` whose image
under {lean}`T` is null. -/
theorem isStableProZero_nerve_iff {J : Type v} [Category.{w} J] {X : SSet.{max v w}}
    (T : nerve J ⟶ X) :
    IsStableProZero T ↔ ∀ j : J, ∃ (i : J) (f : i ⟶ j), ((nerve.edgeMk f).map T).IsNull := by
  refine ⟨fun hT j ↦ ?_, fun hT k ↦ ?_⟩
  · obtain ⟨k', e, he⟩ := hT (nerveEquiv.symm j)
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective k'
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    exact ⟨i, f, he⟩
  · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
    obtain ⟨i, f, hf⟩ := hT j
    exact ⟨_, _, hf⟩

section Tower

variable {ι : Type u} [Preorder ι]

/-- A diagram indexed by the opposite of a preorder, such as a tower
$`N(\mathbb{N}^{\mathrm{op}}) \longrightarrow X`, is stably pro-zero exactly when every term
receives a null transition from some later term. -/
theorem isStableProZero_iff_forall_exists_le (T : nerve ιᵒᵖ ⟶ X) :
    IsStableProZero T ↔
      ∀ i : ι, ∃ (j : ι) (h : i ≤ j), ((nerve.edgeMk (homOfLE h).op).map T).IsNull :=
  (isStableProZero_nerve_iff T).trans
    (MorphismProperty.forall_exists_iff_forall_exists_le fun _ _ f ↦
      ((nerve.edgeMk f).map T).IsNull)

/-- A tower $`N(\mathbb{N}^{\mathrm{op}}) \longrightarrow X` whose successive transitions
$`T (n + 1) \longrightarrow T n` are null is stably pro-zero. -/
theorem isStableProZero_of_isNull_succ (T : nerve (ULift.{u} ℕ)ᵒᵖ ⟶ X)
    (hT : ∀ n : ℕ, ((nerve.edgeMk
      (homOfLE (X := ULift.{u} ℕ) (ULift.up_le.2 n.le_succ)).op).map T).IsNull) :
    IsStableProZero T :=
  (isStableProZero_iff_forall_exists_le T).2 fun i ↦ ⟨_, _, hT i.down⟩

end Tower

end SSet

namespace CategoryTheory.nerve

open SSet

/-- *In the nerve of a category with a zero object, a diagram is stably pro-zero exactly when it is
pro-zero*: every term is killed by some morphism of the diagram. -/
theorem isStableProZero_nerveMap_iff {J C : Type u} [Category.{v} J] [Category.{v} C]
    [HasZeroMorphisms C] [HasZeroObject C] (F : J ⥤ C) :
    IsStableProZero (nerveMap F) ↔ F.IsProZero := by
  have key {i j : J} (f : i ⟶ j) : ((edgeMk f).map (nerveMap F)).IsNull ↔ F.map f = 0 := by
    rw [Edge.isNull_iff_of_edge_eq (f' := edgeMk (F.map f))
      (by rw [edgeMk_map_nerveMap]; exact Edge.ofEq_edge _ _ _), isNull_edgeMk_iff]
  simp only [isStableProZero_nerve_iff, key, Functor.isProZero_iff]

end CategoryTheory.nerve
