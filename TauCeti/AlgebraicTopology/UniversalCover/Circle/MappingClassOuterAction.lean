/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Circle.OuterAction
public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Circle.Degree
import scripts.DocRoles

set_option doc.verso true

/-!
# The outer action of the mapping class group of the circle is an isomorphism

The full mapping class group of the circle has two elements, like $`\operatorname{Mod}^{\pm}(S^1)`
({name}`Circle.natCard_mappingClassGroupFull`, {name}`Circle.natCard_ambientMappingClassGroup`). The
outer action {name}`TauCeti.mappingClassOuterAction`
$`x : \operatorname{MappingClassGroupFull}(S^1) \to_{*} \operatorname{Out}(\pi_1(S^1, x))` is
onto the two-element group $`\operatorname{Out}(\pi_1(S^1, x)) = \operatorname{Out}(\mathbb{Z})`
({name}`Circle.mappingClassOuterAction_surjective`), so it is an isomorphism
({forward}`Circle.mappingClassOuterActionMulEquiv`), and so is the outer action
{name}`TauCeti.ambientMappingClassOuterAction`
$`x : \operatorname{Mod}^{\pm}(S^1) \to_{*} \operatorname{Out}(\pi_1(S^1, x))` of ambient
mapping classes
({forward}`Circle.ambientMappingClassOuterActionMulEquiv`). In particular a homeomorphism of the
circle acts trivially on $`\pi_1` up to inner automorphisms exactly when it has degree $`1`
({forward}`Circle.homeomorphOuterAction_eq_one_iff`).

## Main results

* {forward}`Circle.mappingClassOuterActionMulEquiv`:
  $`\operatorname{MappingClassGroupFull}(S^1) \simeq_{*} \operatorname{Out}(\pi_1(S^1, x))`.
* {forward}`Circle.ambientMappingClassOuterActionMulEquiv`:
  $`\operatorname{Mod}^{\pm}(S^1) \simeq_{*} \operatorname{Out}(\pi_1(S^1, x))`, the outer action of
  ambient mapping classes.
* {forward}`Circle.homeomorphOuterAction_eq_one_iff`: the outer action of a homeomorphism is trivial
  exactly when it has degree $`1`.
-/

public section

noncomputable section

open TauCeti FundamentalGroup

namespace Circle

variable (x : Circle)

/-- *The outer action of the full mapping class group of the circle is bijective.* -/
theorem mappingClassOuterAction_bijective :
    Function.Bijective (mappingClassOuterAction x : MappingClassGroupFull Circle →* _) := by
  have : Finite (MappingClassGroupFull Circle) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_mappingClassGroupFull]; decide)
  exact (mappingClassOuterAction_surjective (x := x)).bijective_of_nat_card_le
    (by rw [natCard_mappingClassGroupFull, natCard_outerAut_fundamentalGroup])

/-- *$`\operatorname{MappingClassGroupFull}(S^1) \simeq_{*} \operatorname{Out}(\pi_1(S^1, x))`*, the
outer action. -/
def mappingClassOuterActionMulEquiv :
    MappingClassGroupFull Circle ≃* OuterAut (FundamentalGroup Circle x) :=
  MulEquiv.ofBijective _ (mappingClassOuterAction_bijective x)

@[simp]
theorem mappingClassOuterActionMulEquiv_apply (a : MappingClassGroupFull Circle) :
    mappingClassOuterActionMulEquiv x a = mappingClassOuterAction x a :=
  (rfl)

/-- *The outer action of ambient mapping classes of the circle is bijective.* -/
theorem ambientMappingClassOuterAction_bijective :
    Function.Bijective
      (ambientMappingClassOuterAction x : AmbientMappingClassGroup Circle →* _) := by
  rw [ambientMappingClassOuterAction_eq_comp, MonoidHom.coe_comp]
  exact (mappingClassOuterAction_bijective x).comp
    (AmbientMappingClassGroup.toMappingClassGroupFull_bijective Circle (EuclideanSpace ℝ (Fin 1)))

/-- *$`\Psi_x : \operatorname{Mod}^{\pm}(S^1) \simeq_{*} \operatorname{Out}(\pi_1(S^1, x))`*, the
outer action of ambient mapping classes. -/
def ambientMappingClassOuterActionMulEquiv :
    AmbientMappingClassGroup Circle ≃* OuterAut (FundamentalGroup Circle x) :=
  MulEquiv.ofBijective _ (ambientMappingClassOuterAction_bijective x)

@[simp]
theorem ambientMappingClassOuterActionMulEquiv_apply (a : AmbientMappingClassGroup Circle) :
    ambientMappingClassOuterActionMulEquiv x a = ambientMappingClassOuterAction x a :=
  (rfl)

/-- *A homeomorphism of the circle has trivial outer action exactly when it has degree $`1`*,
that is, exactly when it is ambient isotopic to the identity. -/
theorem homeomorphOuterAction_eq_one_iff (f : Circle ≃ₜ Circle) :
    homeomorphOuterAction x f = 1 ↔ f.toContinuousMap.circleDegree = 1 := by
  rw [← mem_ambientIsotopicToIdSubgroup_iff, ← ambientMappingClassOuterAction_mk,
    map_eq_one_iff _ (ambientMappingClassOuterAction_bijective x).1,
    QuotientGroup.eq_one_iff]

end Circle
