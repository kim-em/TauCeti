/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.ActionCategory.Functor
import scripts.DocRoles

set_option doc.verso true

/-!
# The K-theory space $`K(S) = B(S^{-1}S)`

Let $`S` be a monoidal category, in practice a symmetric monoidal groupoid. Its K-theory space is
the classifying space $`K(S) = B(S^{-1}S)` of Quillen's category $`S^{-1}S`
({name}`TauCeti.MonoidalActionCategory.Loc` applied to $`S` and $`S`), based at the vertex of the
unit object $`(𝟙_S, 𝟙_S)`, and its K-groups are the homotopy groups $`K_n(S) = \pi_n(K(S))` at this
base point; for $`n = 0` this is the set of path components of $`K(S)`.

When $`S` is braided, the coordinate swap $`(a, b) \mapsto (b, a)` of $`S^{-1}S`
({name}`TauCeti.MonoidalActionCategory.locSwap`) inverts path components for the tensor product, in
the sense that the vertex of $`x \otimes \operatorname{swap}(x)` is joined to the base point, by the
edge of the morphism {forward}`TauCeti.MonoidalActionCategory.toTensorLocSwap` at $`x`. These edges
are chosen object by object, so this says nothing about the swap as a map of spaces.

The construction is meant for symmetric monoidal groupoids: Quillen's group completion theorem
says that $`K(S)` is a group completion of the classifying space of $`S` when $`S` is a symmetric
monoidal groupoid whose translations are faithful. The classifying space of a category with more
morphisms can lose the information: the category of finitely generated projective modules over a
ring, with all linear maps, has the zero module as an initial object, so its classifying space is
contractible. The input to the construction is the groupoid of its isomorphisms instead.

## Main definitions

* {forward}`TauCeti.MonoidalActionCategory.kTheorySpace`: the K-theory space $`K(S) = B(S^{-1}S)`.
* {forward}`TauCeti.MonoidalActionCategory.unitVertex`: its base point, the vertex of $`(𝟙_S, 𝟙_S)`.
* {forward}`TauCeti.MonoidalActionCategory.KGroup`: the K-groups $`K_n(S) = \pi_n(K(S))`.

## Main results

* {forward}`TauCeti.MonoidalActionCategory.joined_unitVertex_vertex_tensorObj_locSwap`: the vertex
  of $`x \otimes \operatorname{swap}(x)` lies in the path component of the base point.

## References

* D. Grayson, _Higher algebraic K-theory II (after Daniel Quillen)_, in *Algebraic K-theory
  (Evanston 1976)*, Lecture Notes in Math. 551, Springer, 1976, pp. 217–240.
* C. A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Grad. Stud. Math. 145, AMS,
  2013, Chapter IV, Definition 4.3 and Lemma 4.3.1, p. IV.38.
-/

public section

universe v u

open CategoryTheory MonoidalCategory TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace
open scoped Topology

namespace TauCeti.MonoidalActionCategory

variable (S : Type u) [Category.{v} S] [MonoidalCategory S]

/-- *The K-theory space* $`K(S) = B(S^{-1}S)` of a monoidal category {lean}`S`: the classifying
space of Quillen's category $`S^{-1}S`. It is meant for symmetric monoidal groupoids {lean}`S`. -/
noncomputable abbrev kTheorySpace : TopCat.{max u v} :=
  classifyingSpace (Loc S S)

/-- The base point of $`K(S)`: the vertex of the object $`(𝟙_S, 𝟙_S)` of $`S^{-1}S`, which is the
unit of its tensor product when {lean}`S` is braided. -/
noncomputable abbrev unitVertex : kTheorySpace S :=
  vertex (⟨𝟙_ (S × S)⟩ : Loc S S)

/-- *The K-groups* $`K_n(S) = \pi_n(K(S))` of a monoidal category {lean}`S`, based at the vertex of
$`(𝟙_S, 𝟙_S)`. For $`n = 0` this is the set of path components of $`K(S)`, by Mathlib's
{name}`HomotopyGroup.pi0EquivZerothHomotopy`. -/
abbrev KGroup (n : ℕ) : Type (max u v) :=
  π_ n (kTheorySpace S) (unitVertex S)

variable {S}

/-- For every object {lean}`x` of $`S^{-1}S`, the vertex of $`x \otimes \operatorname{swap}(x)` lies
in the path component of the base point of $`K(S)`: it is joined to it by the edge of
{lean}`toTensorLocSwap x`. -/
lemma joined_unitVertex_vertex_tensorObj_locSwap [BraidedCategory S] (x : Loc S S) :
    Joined (unitVertex S) (vertex (x ⊗ (locSwap S).obj x)) :=
  ⟨edge (toTensorLocSwap x)⟩

end TauCeti.MonoidalActionCategory
