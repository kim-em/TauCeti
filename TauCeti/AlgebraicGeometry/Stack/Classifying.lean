/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.ContinuousMapGroup
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Classifying stacks of sheaves of continuous maps to topological groups

For a topological group $`G` and a scheme $`S`, the continuous maps $`T \mapsto C(T, G)` form a
sheaf of groups on the big fppf site of $`S`; for a discrete group $`G` it is the constant group
with value $`G`. A continuous homomorphism $`\varphi` from $`H` to $`G` induces a morphism
$`BH \longrightarrow BG` of the classifying stacks, which is locally essentially surjective. If it
is a relative gerbe and $`S` is nonempty, then $`\varphi` is surjective: a constant section of $`G`
lifts to $`H` over some nonempty scheme.

## Main results

* {forward}`AlgebraicGeometry.Scheme.surjective_of_isRelativeGerbe_classifying_map`: if
  $`BH \longrightarrow BG` is a relative gerbe over a nonempty scheme, then the continuous
  homomorphism from $`H` to $`G` is surjective.
* {forward}`AlgebraicGeometry.Scheme.not_isRelativeGerbe_classifying_map_subgroupSubtype`: over a
  nonempty scheme $`S`, $`BH \longrightarrow BG` is not a relative gerbe for a proper subgroup $`H`
  of $`G`.

## References

* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
* [Stacks Project, Section 8.11](https://stacks.math.columbia.edu/tag/06NY)
-/

public section

open CategoryTheory Opposite
open TauCeti.ContinuousMonoidHom (subgroupSubtype)
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u}) {H G : Type u} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- If the morphism $`BH \longrightarrow BG` induced by a continuous homomorphism
{lean}`φ : H →ₜ* G` of topological groups on the big fppf site of a nonempty scheme is a relative
gerbe, then {lean}`φ` is surjective. -/
theorem surjective_of_isRelativeGerbe_classifying_map [Nonempty S] (φ : H →ₜ* G)
    [(TauCeti.Stack.classifying.map _ (Scheme.continuousMapGroupMap S φ)).IsRelativeGerbe
      (Scheme.fppfTopology.over S)] : Function.Surjective φ := by
  intro g
  have hφ := TauCeti.Stack.classifying.isLocallySurjective_of_isRelativeGerbe_map _
    (Scheme.continuousMapGroupMap S φ)
  have hR := hφ.imageSieve_mem (U := Over.mk (𝟙 S)) (ContinuousMap.const S g)
  -- Some nonempty member `f : T ⟶ S` of a covering family lies in the sieve of local lifts.
  rw [GrothendieckTopology.mem_over_iff] at hR
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hR
  obtain ⟨R, ⟨hsurj, -⟩, hRS⟩ := hR
  obtain ⟨_, _, hf, y, -⟩ := hsurj (Classical.arbitrary S)
  cases hf with
  | @of T f hf =>
  obtain ⟨t, ht⟩ := (Sieve.overEquiv_iff _ f).1 (hRS T f hf)
  -- The sections of `continuousMapGroup S H` over `T` are, by the exposed definition, the
  -- continuous maps `C(T, H)`, so `t` is read as a continuous map, and `ht` as an equality in
  -- `C(T, G)`.
  let t' : C(T, H) := t
  have hy := continuousMapGroupMap_hom_app_apply S φ (op (Over.mk f)) t' y
  exact ⟨t' y, hy.symm.trans (congrArg (fun a : C(T, G) ↦ a y) ht)⟩

/-- *$`BH \longrightarrow BG` is not a relative gerbe for a proper subgroup {lean}`H` of {lean}`G`*,
over any nonempty scheme. -/
theorem not_isRelativeGerbe_classifying_map_subgroupSubtype [Nonempty S] {H : Subgroup G}
    (hH : H ≠ ⊤) :
    ¬ (TauCeti.Stack.classifying.map _
      (Scheme.continuousMapGroupMap S (subgroupSubtype H))).IsRelativeGerbe
      (Scheme.fppfTopology.over S) :=
  fun _ ↦ hH <| H.range_subtype.symm.trans <| MonoidHom.range_eq_top.2 <|
    surjective_of_isRelativeGerbe_classifying_map S (subgroupSubtype H)

end AlgebraicGeometry.Scheme
