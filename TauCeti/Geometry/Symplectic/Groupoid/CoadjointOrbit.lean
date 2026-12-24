/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Map
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit
public import TauCeti.Geometry.Manifold.Groupoid.Functor
public import TauCeti.Geometry.Symplectic.Groupoid.Hamiltonian
import scripts.DocRoles

set_option doc.verso true

/-!
# The restriction of the cotangent groupoid to a coadjoint orbit

Let $`G` be a real Lie group with Lie algebra $`\mathfrak{g}`, and let
$`T^*G \rightrightarrows \mathfrak{g}^*` be its cotangent groupoid, the action groupoid
$`G \ltimes \mathfrak{g}^*` of the coadjoint action
({name}`TauCeti.CotangentGroupoid.arrowDiffeomorph`). Fix $`\nu \in \mathfrak{g}^*` and let
$`O = G / G_{\nu}` be its coadjoint orbit, with its homogeneous smooth structure, on which $`G` acts
by left multiplication. Its points are cosets, not covectors, and the orbit map
$`\iota_O([g]) = \operatorname{Ad}^*_g \nu` need not be an embedding. This file identifies the
action groupoid $`G \ltimes O` with the restriction $`(T\cdot G)|_O` of the cotangent groupoid to
the orbit, in intrinsic coordinates: $`(T\cdot G)|_O = G \times O`, with source $`s(g, o) = o` and
target $`t(g, o) = g \cdot o`.

The orbit map is an injective equivariant map into the coadjoint module
({forward}`TauCeti.CotangentGroupoid.orbitHom`,
{forward}`TauCeti.CotangentGroupoid.orbitHom_injective`), and it is smooth
({forward}`TauCeti.CotangentGroupoid.contMDiff_orbitHom`): composed with the projection $`G \to O`,
it is the smooth map $`g \mapsto \operatorname{Ad}^*_g \nu`, and the projection is a submersion. It
induces the functor $`\iota_O : G \ltimes O \to T^*G`
({forward}`TauCeti.CotangentGroupoid.orbitFunctor`), which keeps the label of every arrow and moves
its source by $`\iota_O`.

* The functor is fully faithful ({forward}`TauCeti.CotangentGroupoid.instFullOrbitFunctor`,
  {forward}`TauCeti.CotangentGroupoid.instFaithfulOrbitFunctor`) and injective on objects
  ({forward}`TauCeti.CotangentGroupoid.orbitFunctor_obj_injective`), so it identifies $`G \ltimes O`
  with the full subgroupoid of $`T\cdot G` on the covectors of the orbit of $`\nu`
  ({forward}`TauCeti.CotangentGroupoid.range_orbitFunctor_obj`). Its arrows are exactly the arrows
  of $`T\cdot G` whose source lies in the orbit
  ({forward}`TauCeti.CotangentGroupoid.range_mapTotal_orbitFunctor`); the target
  $`\operatorname{Ad}^*_g a` of such an arrow is then in the orbit too. This is the invariant
  restriction $`s^{-1}(O) \cap t^{-1}(O)`.
* The functor is smooth, on objects and on arrows, for the product atlases of label and source
  ({forward}`TauCeti.CotangentGroupoid.isContMDiff_orbitFunctor`), and its arrow map is injective
  ({forward}`TauCeti.CotangentGroupoid.mapTotal_orbitFunctor_injective`).
* The isotropy group of $`G \ltimes O` at $`o` is the stabilizer $`G_o` of $`o`
  ({name}`CategoryTheory.ActionCategory.isotropyMulEquivStabilizer`). Since $`\iota_O` is injective
  and equivariant, $`G_o` is the coadjoint stabilizer of the covector $`\iota_O(o)`
  ({name (scope := "TauCeti.GroupTheory.GroupAction.Hom")}`TauCeti.MulAction.stabilizer_eq_of_injective`),
  the isotropy group of $`T\cdot G` there; at the coset of $`g` it is the stabilizer of
  $`\operatorname{Ad}^*_g \nu`, the conjugate $`g G_{\nu} g^{-1}`.
* The orbits of $`T\cdot G` itself are the coadjoint orbits: there is an arrow from $`c` to $`c'`
  exactly when $`c' = \operatorname{Ad}^*_g c` for some $`g`
  ({forward}`TauCeti.CotangentGroupoid.nonempty_hom_objOf_iff`), since $`g` acts on the object $`c`
  as $`\operatorname{Ad}^*_g` ({forward}`TauCeti.CotangentGroupoid.smul_back_objOf`). The stabilizer
  of the object $`c`, the isotropy group of $`T\cdot G` at $`c`, is the coadjoint stabilizer $`G_c`
  ({forward}`TauCeti.CotangentGroupoid.stabilizer_back_objOf`).
* $`G` acts transitively on $`O`, so $`G \ltimes O` is connected (Mathlib's instance
  {name}`CategoryTheory.ActionCategory.instIsConnectedOfIsPretransitiveOfNonempty`): the coadjoint
  orbit is a single orbit of its action groupoid.

No embedding of $`O` in $`\mathfrak{g}^*` and no symplectic structure on the restricted groupoid is
used. The orbit model $`W_O`, its identification with $`G \times_{G_{\nu}} \mu^{-1}(\nu)` and the
comparison of reduced forms belong to the reduction theory that consumes this description.

## Main definitions

* {forward}`TauCeti.CotangentGroupoid.orbitHom`: the orbit map
  $`[g] \mapsto \operatorname{Ad}^*_g \nu` as an equivariant map to the coadjoint module.
* {forward}`TauCeti.CotangentGroupoid.orbitFunctor`: the induced functor $`G \ltimes O \to T^*G`.

## Main results

* {forward}`TauCeti.CotangentGroupoid.instFullOrbitFunctor`,
  {forward}`TauCeti.CotangentGroupoid.instFaithfulOrbitFunctor`,
  {forward}`TauCeti.CotangentGroupoid.orbitFunctor_obj_injective`: the functor is fully faithful and
  injective on objects.
* {forward}`TauCeti.CotangentGroupoid.range_orbitFunctor_obj`,
  {forward}`TauCeti.CotangentGroupoid.range_mapTotal_orbitFunctor`: its objects are the covectors of
  the orbit, and its arrows the arrows with source in the orbit.
* {forward}`TauCeti.CotangentGroupoid.isContMDiff_orbitFunctor`: it is a smooth functor.
* {forward}`TauCeti.CotangentGroupoid.nonempty_hom_objOf_iff`,
  {forward}`TauCeti.CotangentGroupoid.stabilizer_back_objOf`: the orbits of the cotangent groupoid
  are the coadjoint orbits, and its isotropy groups are the coadjoint stabilizers.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, _Lectures on Poisson Geometry_, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Example 14.40 (the cotangent groupoid and
  its restriction to a coadjoint orbit).
* K. Mikami and A. Weinstein, _Moments and reduction for symplectic groupoids_, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
-/

public section

noncomputable section

open CategoryTheory Function MulAction TauCeti.Lie
open scoped Manifold ContDiff TauCeti.ActionGroupoid

namespace TauCeti.CotangentGroupoid

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (ν : Module.Dual ℝ (GroupLieAlgebra I G))

/-! ### The orbit map -/

/-- The orbit map $`[g] \mapsto \operatorname{Ad}^*_g \nu` of the coadjoint orbit $`G / G_{\nu}`,
read in the coadjoint module on which the cotangent groupoid
$`T^*G \rightrightarrows \mathfrak{g}^*` has its objects, as a {lean}`G`-equivariant map.
-/
def orbitHom : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν →[G] CoadjointModule I G :=
  momentHom ((coadjointRepresentation ℝ I G).orbitMap ν)
    ((coadjointRepresentation ℝ I G).orbitMap_smul ν)

/-- The orbit map sends the coset of {lean}`g` to the covector $`\operatorname{Ad}^*_g \nu`. -/
@[simp]
theorem orbitHom_mk (g : G) :
    orbitHom ν (g : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) =
      CoadjointModule.of
        (LinearMap.toContinuousLinearMap (coadjointRepresentation ℝ I G g ν) : E →L[ℝ] ℝ) := by
  rw [orbitHom, momentHom_apply, Representation.orbitMap_mk]

/-- The orbit map sends the base point, the coset of $`1`, to {lean}`ν`. -/
theorem orbitHom_mk_one :
    orbitHom ν ((1 : G) : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) =
      (objOf I G ν).back := by
  rw [orbitHom_mk, map_one, one_apply_eq_self]
  exact ((ActionCategory.objEquiv G _).symm_apply_apply _).symm

/-- The orbit map sends the coset of {lean}`g` to {lean}`g` acting on the image of the base point.
-/
theorem orbitHom_mk_eq_smul (g : G) :
    orbitHom ν (g : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) =
      g • orbitHom ν ((1 : G) : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) := by
  rw [← map_smul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

/-- Distinct covectors are distinct objects of the cotangent groupoid. -/
theorem back_objOf_injective : Injective fun c : Module.Dual ℝ (GroupLieAlgebra I G) ↦
    (objOf I G c).back := fun _ _ h ↦
  (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).injective
    (CoadjointModule.of.injective h)

/-- The orbit map is injective. -/
theorem orbitHom_injective : Function.Injective (orbitHom ν) := by
  intro x y hxy
  rw [orbitHom, momentHom_apply, momentHom_apply] at hxy
  exact (coadjointRepresentation ℝ I G).orbitMap_injective ν (back_objOf_injective hxy)

/-- The image of the orbit map is the orbit of {lean}`ν` in the coadjoint module. -/
theorem range_orbitHom :
    Set.range (orbitHom ν) = orbit G ((objOf I G ν).back) := by
  rw [← orbitHom_mk_one]
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    induction x using QuotientGroup.induction_on with
    | H g => exact ⟨g, (orbitHom_mk_eq_smul ν g).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, map_smul _ g _⟩

/-- *The orbit map is smooth.* Composed with the projection $`G \to G / G_{\nu}`, a submersion, it
is the smooth map $`g \mapsto \operatorname{Ad}^*_g \nu` into the coadjoint module. -/
theorem contMDiff_orbitHom [I.Boundaryless] :
    ContMDiff 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      𝓘(ℝ, CoadjointModule I G) ∞ (orbitHom ν) := by
  refine ((Module.Dual.isSubmersion_quotientMk_stabilizer_coadjointRepresentation
    ν).contMDiff_comp_iff QuotientGroup.mk_surjective le_rfl).1 ?_
  rw [show orbitHom ν ∘ QuotientGroup.mk = _ from funext (orbitHom_mk_eq_smul ν)]
  exact contMDiff_id.smul contMDiff_const

/-! ### Orbits and isotropy of the cotangent groupoid -/

/-- *The coadjoint module carries the coadjoint action*: {lean}`g` sends the object {lean}`c` of the
cotangent groupoid to the object $`\operatorname{Ad}^*_g c`. -/
theorem smul_back_objOf (g : G) (c : Module.Dual ℝ (GroupLieAlgebra I G)) :
    g • (objOf I G c).back = (objOf I G (coadjointRepresentation ℝ I G g c)).back := by
  rw [← orbitHom_mk_one, ← orbitHom_mk_eq_smul, orbitHom_mk]
  exact ((ActionCategory.objEquiv G _).symm_apply_apply _).symm

/-- *The orbits of the cotangent groupoid are the coadjoint orbits*: there is an arrow of
$`T^*G \rightrightarrows \mathfrak{g}^*` from {lean}`c` to {lean}`c'` exactly when
$`c' = \operatorname{Ad}^*_g c` for some $`g \in G`. -/
theorem nonempty_hom_objOf_iff {c c' : Module.Dual ℝ (GroupLieAlgebra I G)} :
    Nonempty (objOf I G c ⟶ objOf I G c') ↔ ∃ g : G, coadjointRepresentation ℝ I G g c = c' :=
  ActionCategory.nonempty_hom_iff.trans <| exists_congr fun g ↦
    ⟨fun h ↦ back_objOf_injective ((smul_back_objOf g c).symm.trans h),
      fun h ↦ (smul_back_objOf g c).trans (congrArg (fun c ↦ (objOf I G c).back) h)⟩

/-- *The isotropy of the cotangent groupoid is the coadjoint stabilizer*: the stabilizer of the
object {lean}`c` in the coadjoint module, which is the isotropy group of
$`T^*G \rightrightarrows \mathfrak{g}^*` at {lean}`c`
({name (scope := "TauCeti.Topology.CategoryTheory.ActionGroupoid.Isotropy")}`TauCeti.ActionGroupoid.isotropyContinuousMulEquivStabilizer`),
is the coadjoint stabilizer $`G_c`. -/
theorem stabilizer_back_objOf (c : Module.Dual ℝ (GroupLieAlgebra I G)) :
    stabilizer G (objOf I G c).back = (coadjointRepresentation ℝ I G).stabilizer c := by
  ext g
  rw [mem_stabilizer_iff, smul_back_objOf, back_objOf_injective.eq_iff,
    Representation.mem_stabilizer]

/-! ### The orbit functor -/

/-- The functor $`G \ltimes O \to T^*G` from the action groupoid of the coadjoint orbit
$`O = G / G_{\nu}` to the cotangent groupoid, induced by the orbit map: it sends the coset of $`g`
to the covector $`\operatorname{Ad}^*_g \nu` and keeps the label of every arrow. -/
def orbitFunctor :
    ActionCategory G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) ⥤
      ActionCategory G (CoadjointModule I G) :=
  ActionCategory.map (MonoidHom.id G) (orbitHom ν)

/-- The orbit functor is the functor between action categories induced by the orbit map. -/
theorem orbitFunctor_eq_map :
    orbitFunctor ν = ActionCategory.map (MonoidHom.id G) (orbitHom ν) :=
  (rfl)

/-- The orbit functor sends a point of the orbit to its covector. -/
@[simp]
theorem back_orbitFunctor_obj
    (a : ActionCategory G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)) :
    ((orbitFunctor ν).obj a).back = orbitHom ν a.back :=
  ActionCategory.back_map_obj _ _ a

/-- The orbit functor keeps the label of every arrow. -/
@[simp]
theorem orbitFunctor_map_hom
    {a b : ActionCategory G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)} (f : a ⟶ b) :
    ((orbitFunctor ν).map f).hom = f.hom :=
  ActionCategory.map_map_hom _ _ f

/-- The orbit functor is faithful: it keeps labels. -/
instance instFaithfulOrbitFunctor : (orbitFunctor ν).Faithful :=
  ActionCategory.faithful_map _ _ injective_id

/-- The orbit functor is full: an arrow of $`T\cdot G` between two covectors of the orbit comes from
an arrow of $`G \ltimes O`, because the orbit map is injective. -/
instance instFullOrbitFunctor : (orbitFunctor ν).Full :=
  ActionCategory.full_map_of_injective _ (orbitHom_injective ν)

/-- The orbit functor is injective on objects. -/
theorem orbitFunctor_obj_injective : Function.Injective (orbitFunctor ν).obj :=
  ActionCategory.map_obj_injective _ _ (orbitHom_injective ν)

/-- *The objects of the restriction.* The objects of $`T\cdot G` in the image of the orbit functor
are the covectors of the orbit of {lean}`ν`. -/
theorem range_orbitFunctor_obj :
    Set.range (orbitFunctor ν).obj = {c | c.back ∈ orbit G ((objOf I G ν).back)} := by
  rw [orbitFunctor_eq_map, ActionCategory.range_map_obj, range_orbitHom]

/-- *The arrows of the restriction.* The arrows of $`T\cdot G` in the image of the orbit functor are
exactly the arrows whose source lies in the orbit of {lean}`ν`; their target
$`\operatorname{Ad}^*_g a` then lies in the orbit as well. In label-source coordinates this is
$`(T\cdot G)|_O = G \times O`. -/
theorem range_mapTotal_orbitFunctor :
    Set.range (orbitFunctor ν).toPrefunctor.mapTotal =
      {f | f.left.back ∈ orbit G ((objOf I G ν).back)} := by
  rw [orbitFunctor_eq_map, ActionCategory.range_mapTotal_map, range_orbitHom, MonoidHom.coe_id,
    Set.range_id]
  simp only [Set.mem_univ, true_and]

/-- The orbit functor is injective on arrows. -/
theorem mapTotal_orbitFunctor_injective :
    Function.Injective (orbitFunctor ν).toPrefunctor.mapTotal :=
  ActionCategory.mapTotal_map_injective _ _ injective_id (orbitHom_injective ν)

/-- *The orbit functor is smooth*, on objects and on arrows with the product atlases of label
and source. -/
theorem isContMDiff_orbitFunctor [I.Boundaryless] :
    (orbitFunctor ν).IsContMDiff
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      𝓘(ℝ, CoadjointModule I G)
      (I.prod 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)))
      (I.prod 𝓘(ℝ, CoadjointModule I G)) ∞ :=
  ⟨ActionGroupoid.contMDiff_map_obj _ _ _ _ (contMDiff_orbitHom ν),
    ActionGroupoid.contMDiff_map_productTotal _ _ _ contMDiff_id (contMDiff_orbitHom ν)⟩

end TauCeti.CotangentGroupoid
