/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Topology.Algebra.PointTopology.Group
public import TauCeti.Topology.Algebra.ValuativeRel.Integer
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral points over a nonarchimedean local field are compact and open

Let $`E` be a nonarchimedean local field with valuation ring $`\mathcal{O}[E]`, and let $`A` be an
$`\mathcal{O}[E]`-algebra, the coordinate ring of an affine $`\mathcal{O}[E]`-scheme
$`\mathcal{X} = \operatorname{Spec} A`. Its integral points
$`\mathcal{X}(\mathcal{O}[E]) = \operatorname{Hom}(A, \mathcal{O}[E])` map to the points
$`\operatorname{Hom}(A, E)` of its generic fibre by composing with the inclusion
$`\mathcal{O}[E] \to E`. For the point topologies this map is a closed embedding whose image is the
set of points with integral values, and its source is compact because $`\mathcal{O}[E]` is compact
({name}`TauCeti.PointTopology.instCompactSpace`). When $`A` is of finite type it is also an open
embedding, because $`\mathcal{O}[E]` is open in $`E` and integrality need only be checked on
finitely many generators.

For an affine group $`\mathcal{G} = \operatorname{Spec} H` of finite type over $`\mathcal{O}[E]` the
map is the group homomorphism induced by the structure map from $`\mathcal{O}[E]` to $`E`, so the
integral points $`\mathcal{G}(\mathcal{O}[E])` form a compact open subgroup of the topological group
$`G(E)` of points of the generic fibre. These are the compact open subgroups, such as the congruence
subgroups and the parahoric subgroups of integral models, on which the local representation theory
of $`G(E)` is built.

Only the compactness statements use that $`E` is a local field; the others hold for every ring
whose topology is defined by its valuation.

## Main declarations

* {forward}`TauCeti.PointTopology.range_integralPoints` and
  {forward}`TauCeti.PointTopology.range_integralPoints_of_adjoin_eq_top`: the image of the integral
  points consists of the points whose values are all integral, equivalently integral on a generating
  family.
* {forward}`TauCeti.PointTopology.isClosedEmbedding_integralPoints` and
  {forward}`TauCeti.PointTopology.isOpenEmbedding_integralPoints`: the integral points form a closed
  subspace, and an open one for a coordinate algebra of finite type.
* {forward}`TauCeti.PointTopology.isClosedEmbedding_mapValue_integer`,
  {forward}`TauCeti.PointTopology.isOpenEmbedding_mapValue_integer` and
  {forward}`TauCeti.PointTopology.isCompact_range_mapValue_integer`: the integral points of an
  affine group of finite type over $`\mathcal{O}[E]` form a compact open subgroup of its points over
  $`E`.

## References

* B. Conrad, _Weil and Grothendieck approaches to adelic points_, Enseign. Math. (2) 58 (2012),
  Prop. 2.1, p. 2, and Ex. 2.3, p. 3.
-/

public section

open Topology ValuativeRel

namespace TauCeti.PointTopology

section Valuative

variable {E A : Type*} [CommRing E] [ValuativeRel E] [Semiring A] [Algebra 𝒪[E] A]

/-- A point of {lean}`A` with values in {lean}`E` comes from an integral point exactly when all its
values are integral. -/
theorem range_integralPoints :
    Set.range (fun x : A →ₐ[𝒪[E]] 𝒪[E] ↦ (Algebra.ofId 𝒪[E] E).comp x) =
      {x | ∀ a, x a ∈ 𝒪[E]} := by
  rw [AlgHom.range_comp_left_of_injective _ injective_ofId_integer, range_ofId_integer]
  simp only [SetLike.mem_coe]

/-- A point of {lean}`A` with values in {lean}`E` comes from an integral point exactly when its
values on a generating family of {lean}`A` are integral. -/
theorem range_integralPoints_of_adjoin_eq_top {ι : Type*} {a : ι → A}
    (ha : Algebra.adjoin 𝒪[E] (Set.range a) = ⊤) :
    Set.range (fun x : A →ₐ[𝒪[E]] 𝒪[E] ↦ (Algebra.ofId 𝒪[E] E).comp x) =
      {x | ∀ i, x (a i) ∈ 𝒪[E]} := by
  rw [AlgHom.range_comp_left_eq_of_adjoin_eq_top _ injective_ofId_integer ha, range_ofId_integer]
  simp only [SetLike.mem_coe]

variable [TopologicalSpace E] [IsValuativeTopology E]

/-- The integral points form a closed subspace of the points over {lean}`E`. -/
theorem isClosedEmbedding_integralPoints :
    IsClosedEmbedding fun x : A →ₐ[𝒪[E]] 𝒪[E] ↦ (Algebra.ofId 𝒪[E] E).comp x :=
  isClosedEmbedding_map_codomain _ isClosedEmbedding_ofId_integer

/-- The integral points of a finite type algebra form an open subspace of the points over {lean}`E`.
-/
theorem isOpenEmbedding_integralPoints [Algebra.FiniteType 𝒪[E] A] :
    IsOpenEmbedding fun x : A →ₐ[𝒪[E]] 𝒪[E] ↦ (Algebra.ofId 𝒪[E] E).comp x :=
  isOpenEmbedding_map_codomain _ isOpenEmbedding_ofId_integer

variable {H : Type*} [Semiring H] [Bialgebra 𝒪[E] H]

/-- The integral points of a bialgebra over $`\mathcal{O}[E]` form a closed subspace of its points
over {lean}`E`. -/
theorem isClosedEmbedding_mapValue_integer :
    IsClosedEmbedding (AlgHom.mapValue (H := H) (Algebra.ofId 𝒪[E] E)) :=
  AlgHom.isClosedEmbedding_mapValue isClosedEmbedding_ofId_integer

/-- The integral points of a bialgebra of finite type over $`\mathcal{O}[E]` form an open subspace
of its points over {lean}`E`. -/
theorem isOpenEmbedding_mapValue_integer [Algebra.FiniteType 𝒪[E] H] :
    IsOpenEmbedding (AlgHom.mapValue (H := H) (Algebra.ofId 𝒪[E] E)) :=
  AlgHom.isOpenEmbedding_mapValue isOpenEmbedding_ofId_integer

end Valuative

section LocalField

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- The integral points of a commutative bialgebra over the valuation ring of a nonarchimedean local
field form a compact subset of its points over the field. When the bialgebra is of finite type, this
subset is also open by {name}`isOpenEmbedding_mapValue_integer`; for the coordinate ring of an
affine group it is then a compact open subgroup. -/
theorem isCompact_range_mapValue_integer {H : Type*} [CommRing H] [Bialgebra 𝒪[E] H] :
    IsCompact (Set.range (AlgHom.mapValue (H := H) (Algebra.ofId 𝒪[E] E))) :=
  isCompact_range <| AlgHom.continuous_mapValue isClosedEmbedding_ofId_integer.continuous

end LocalField

end TauCeti.PointTopology
