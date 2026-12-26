/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.Coinduced
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Functor
public import TauCeti.Topology.CompactOpen
import scripts.DocRoles

set_option doc.verso true

/-!
# Locally constant and continuous coinduction agree on compact groups

There are two models of the module coinduced from a subgroup $`U` of a topological group $`G`:

* the locally constant model $`\operatorname{DiscreteCoind}(G, U, A)` of a discrete $`U`-module
  $`A`, with the discrete topology imposed, bundled for a compact group $`G` and a smooth discrete
  $`A` as {name}`TauCeti.coindTopRep` of $`R`, $`G`, $`U` and $`A`, whose counit is evaluation at
  $`1` ({name}`TauCeti.coindCounit`);
* Mathlib's continuous coinduction {name}`ContRepresentation.coindV` of φ along a continuous
  homomorphism $`\varphi`, on the space of continuous maps $`f : G \to A` with
  $`f(\varphi(u) \cdot g) = u \cdot f(g)` and the compact-open topology, bundled as
  {name}`TopRep.coind` of φ and $`A`, whose counit is {name}`TopRep.coindEvalOne`.

This file shows that they agree. A map $`G \to A` into a discrete space is continuous exactly when
it is locally constant, so the identity on underlying functions is a linear equivalence
{forward}`TauCeti.discreteCoindEquivCoindV` for every discrete $`A`. For a compact group $`G` the
compact-open topology on $`C(G, A)` is discrete ({name}`ContinuousMap.discreteTopology`), so for a
smooth discrete $`A` the same map is an isomorphism {forward}`TauCeti.coindTopRepIsoCoind` of
topological $`G`-representations, and it carries evaluation at $`1` to evaluation at $`1`
({forward}`TauCeti.coindTopRepIsoCoind_hom_comp_coindEvalOne`). The consequence for the two Shapiro
maps is in
{module -checked}`TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.Comparison`.

The construction follows the formal pattern of {name}`TauCeti.topologicalCoindIsoAlgebraic` and its
counit compatibility {name}`TauCeti.topologicalCoindIsoAlgebraic_hom_comp_counit` in
{module}`TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Functor`, which compare
the locally constant model with Mathlib's algebraic coinduction {name}`Representation.coind`.

## Main definitions

* {forward}`TauCeti.discreteCoindEquivCoindV`: the linear equivalence between the locally constant
  coinduced module and Mathlib's {name}`ContRepresentation.coindV`, the identity on functions.
* {forward}`TauCeti.coindTopRepEquivCoind`: the same map as an equivalence of continuous
  representations.
* {forward}`TauCeti.coindTopRepIsoCoind`: the isomorphism from the object of
  {name}`TauCeti.coindTopRep` of $`R`, $`G`, $`U`, $`A` to {name}`TopRep.coind` of $`\iota` and
  $`A` in {name}`TopRep` of $`R` and $`G`, for the inclusion $`\iota : U \to G`.

## Main results

* {forward}`TauCeti.coindTopRepIsoCoind_hom_comp_coindEvalOne`: the isomorphism intertwines the two
  evaluations at $`1`.

## References

* P. Fust, _Continuous group cohomology and Ext-groups_, Münster J. Math. 15 (2022), 279–304,
  the continuous coinduction convention on p. 281.
-/

public section

open CategoryTheory

namespace TauCeti

universe u v w

attribute [local instance] TopRep.distribMulAction TopRep.smulCommClass

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] (U : Subgroup G)

/-! ### The two coinduced modules -/

section Carrier

variable (A : TopRep.{w} R U) [DiscreteTopology A.V]

/-- For a discrete {lean}`U`-representation {lean}`A`, the locally constant coinduced module is
linearly equivalent to Mathlib's continuous coinduction {name}`ContRepresentation.coindV` along the
inclusion $`U \to G`. Both directions keep the underlying function on {lean}`G`: a locally constant
function is continuous, and a continuous function into the discrete space {lean}`A` is locally
constant. -/
def discreteCoindEquivCoindV :
    DiscreteCoind G U A.V ≃ₗ[R] A.ρ.coindV (ContinuousMonoidHom.subgroupSubtype U) where
  toFun f := ⟨⟨f, f.isLocallyConstant.continuous⟩, fun u g ↦
    (DiscreteCoind.apply_mul f u g).trans (TopRep.distribMulAction_smul A u (f g))⟩
  invFun f := DiscreteCoind.mk G U A.V f.val
    ((IsLocallyConstant.iff_continuous _).2 f.val.continuous) fun u g ↦
      (f.property u g).trans (TopRep.distribMulAction_smul A u (f.val g)).symm
  left_inv _ := DiscreteCoind.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The comparison keeps the value of a coinduced function at every point. -/
@[simp]
theorem discreteCoindEquivCoindV_apply_val_apply (f : DiscreteCoind G U A.V) (g : G) :
    (discreteCoindEquivCoindV U A f).val g = f g := (rfl)

/-- The inverse comparison keeps the value of a coinduced function at every point. -/
@[simp]
theorem discreteCoindEquivCoindV_symm_apply_apply
    (f : A.ρ.coindV (ContinuousMonoidHom.subgroupSubtype U)) (g : G) :
    (discreteCoindEquivCoindV U A).symm f g = f.val g := (rfl)

variable [IsTopologicalGroup G]

/-- The comparison intertwines the right-translation actions of {lean}`G`. -/
@[simp]
theorem discreteCoindEquivCoindV_smul (g : G) (f : DiscreteCoind G U A.V) :
    discreteCoindEquivCoindV U A (g • f) =
      A.ρ.coind (ContinuousMonoidHom.subgroupSubtype U) g (discreteCoindEquivCoindV U A f) :=
  Subtype.ext <| ContinuousMap.ext fun _ ↦ rfl

end Carrier

/-! ### The isomorphism of topological representations -/

variable [IsTopologicalGroup G]

section Iso

variable [CompactSpace G] (A : SmoothDiscreteTopRep.{u, v, w} R U)

/-- The comparison {name}`discreteCoindEquivCoindV` as an equivalence of continuous representations.
Both carriers are discrete: the locally constant model by construction, and continuous coinduction
as a subspace of $`C(G, A)`, which is discrete for compact {lean}`G`
({name}`ContinuousMap.discreteTopology`). -/
noncomputable def coindTopRepEquivCoind :
    (coindTopRep R G U A).obj.ρ.Equiv
      (A.obj.ρ.coind (ContinuousMonoidHom.subgroupSubtype U)) where
  toLinearEquiv := discreteCoindEquivCoindV U A.obj
  cont := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology
  isIntertwining' g := ContinuousLinearMap.ext fun f ↦ discreteCoindEquivCoindV_smul U A.obj g f

/-- The equivalence {name}`coindTopRepEquivCoind` keeps the value of a coinduced function at every
point. -/
@[simp]
theorem coindTopRepEquivCoind_apply_val_apply (f : DiscreteCoind G U A.obj.V) (g : G) :
    (coindTopRepEquivCoind U A f).val g = f g := (rfl)

-- The carrier `(coindTopRep R G U A).obj.V` is `DiscreteCoind` only up to unfolding the
-- `toSmoothDiscrete` dictionary, and no lemma can rewrite a type; the `show` names that carrier
-- so that evaluation at `g` elaborates, as in `topologicalCoindIsoAlgebraic_inv_hom_hom_apply_coe`.
/-- The inverse of {name}`coindTopRepEquivCoind` keeps the value of a coinduced function at every
point. -/
@[simp]
theorem coindTopRepEquivCoind_symm_apply_apply
    (f : A.obj.ρ.coindV (ContinuousMonoidHom.subgroupSubtype U)) (g : G) :
    (show DiscreteCoind G U A.obj.V from (coindTopRepEquivCoind U A).symm f) g = f.val g :=
  (rfl)

/-- *The locally constant and the continuous coinduced representations agree* for a compact group
{lean}`G` and a smooth discrete {lean}`U`-representation {lean}`A`: the identity on underlying
functions is an isomorphism
{lean}`(coindTopRep R G U A).obj ≅ TopRep.coind (ContinuousMonoidHom.subgroupSubtype U) A.obj`
in {lean}`TopRep R G`, for the inclusion $`\iota : U \to G`. -/
noncomputable def coindTopRepIsoCoind :
    (coindTopRep R G U A).obj ≅ TopRep.coind (ContinuousMonoidHom.subgroupSubtype U) A.obj where
  hom := TopRep.ofHom (coindTopRepEquivCoind U A).toContIntertwiningMap
  inv := TopRep.ofHom (coindTopRepEquivCoind U A).symm.toContIntertwiningMap
  hom_inv_id := TopRep.hom_ext <| DFunLike.ext _ _ (coindTopRepEquivCoind U A).symm_apply_apply
  inv_hom_id := TopRep.hom_ext <| DFunLike.ext _ _ (coindTopRepEquivCoind U A).apply_symm_apply

/-- The forward map of {name}`coindTopRepIsoCoind` keeps the value of a coinduced function at every
point. -/
@[simp]
theorem coindTopRepIsoCoind_hom_apply_val_apply (f : DiscreteCoind G U A.obj.V) (g : G) :
    ((coindTopRepIsoCoind U A).hom.hom f).val g = f g := (rfl)

-- The `show` names the `DiscreteCoind` carrier of `(coindTopRep R G U A).obj.V`, for the reason
-- given at `coindTopRepEquivCoind_symm_apply_apply`.
/-- The inverse map of {name}`coindTopRepIsoCoind` keeps the value of a coinduced function at every
point. -/
@[simp]
theorem coindTopRepIsoCoind_inv_apply_apply
    (f : A.obj.ρ.coindV (ContinuousMonoidHom.subgroupSubtype U)) (g : G) :
    (show DiscreteCoind G U A.obj.V from (coindTopRepIsoCoind U A).inv.hom f) g = f.val g :=
  (rfl)

end Iso

/-! ### Compatibility with evaluation at $`1` -/

section Counit

variable [CompactSpace G] (A : SmoothDiscreteTopRep.{u, v, max v w} R U)

/-- The isomorphism {name}`coindTopRepIsoCoind` carries the locally constant counit
{name}`coindCounit` to Mathlib's evaluation at $`1` on continuous coinduction,
{name}`TopRep.coindEvalOne`. -/
@[reassoc]
theorem coindTopRepIsoCoind_hom_comp_coindEvalOne :
    (TopRep.resFunctor ((ContinuousMonoidHom.subgroupSubtype U : U →ₜ* G) : U →* G)).map
        (coindTopRepIsoCoind U A).hom ≫
        TopRep.coindEvalOne (ContinuousMonoidHom.subgroupSubtype U) A.obj =
      TopRep.ofHom (coindCounit R G U A) := by
  ext f
  let f' : DiscreteCoind G U A.obj.V := f
  -- Restriction keeps the underlying map; naming the carrier lets both evaluations at `1` apply.
  change TopRep.coindEvalOne _ A.obj ((coindTopRepIsoCoind U A).hom.hom f') = coindCounit R G U A f'
  rw [TopRep.coindEvalOne_apply, coindTopRepIsoCoind_hom_apply_val_apply, coindCounit_apply]

end Counit

end TauCeti
