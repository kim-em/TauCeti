/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Action
public import TauCeti.Geometry.Symplectic.Groupoid.CoadjointOrbit
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.OrbitFiberProduct.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of the restricted cotangent groupoid on the preimage of a coadjoint orbit

Let a Lie group $`G` act on a manifold $`M` with a coadjoint-equivariant moment map
$`\mu : M \to \mathfrak{g}^*` ({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), so that the
cotangent groupoid $`T^*G \rightrightarrows \mathfrak{g}^*`, the action groupoid
$`G \ltimes \mathfrak{g}^*` of the coadjoint action, acts on $`M` along $`\mu`: the arrow
$`(g, \mu(x))` sends $`x` to $`g \cdot x` ({name}`TauCeti.GroupoidAction.instActionCategory` applied
to {name}`TauCeti.CotangentGroupoid.momentHom`). Let $`O = G / G_c` be the coadjoint orbit of
$`c \in \mathfrak{g}^*`, with orbit map $`\iota_O[g] = \operatorname{Ad}^*_g c`, and let

$`W_O = \{(x, o) \in M \times O \mid \mu(x) = \iota_O(o)\}`

be the orbit fibre product ({name}`TauCeti.OrbitFiberProduct`), which parametrizes the preimage
$`\mu^{-1}(O)`. The diagonal action of $`G` preserves $`W_O`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductMulAction`), and the
projection $`pr_O : W_O \to O`, $`(x, o) \mapsto o`, is equivariant
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductSnd`). So the action
groupoid $`G \ltimes O`, which is the restriction $`(T\cdot G)|_O` of the cotangent groupoid to the
orbit ({name}`TauCeti.CotangentGroupoid.orbitFunctor`), acts on $`W_O` along $`pr_O`: the arrow
$`(g, o)` sends $`(x, o)` to $`(g \cdot x, g \cdot o)`. This file compares this action with the
action of $`T\cdot G` on $`M`.

* *It is the restriction of the cotangent groupoid action.* The orbit functor
  $`\iota_O : G \ltimes O \to T^*G` sends an arrow with source $`o` to an arrow with source
  $`\iota_O(o) = \mu(x)`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.left_mapTotal_orbitFunctor`), and the
  first component of $`a \cdot (x, o)` is $`\iota_O(a) \cdot x`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.fst_act_orbitFiberProduct`).
* *Its isotropy quotients are those of the cotangent groupoid.* At a point $`o` of the orbit, with
  $`c' = \iota_O(o)`, the fibre of $`pr_O` over $`o` is the level $`\mu^{-1}(c')` and the isotropy
  group of $`G \ltimes O` at $`o` is the coadjoint stabilizer $`G_{c'}`, so the orbit space of the
  isotropy action on the fibre is the reduced space $`Z_{c'} / \Gamma_{c'}` of the cotangent
  groupoid action at $`c'`, by $`[(x, o)] \mapsto [x]`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductIsotropyQuotientEquiv`).
  Injectivity uses that $`\iota_O` is injective: an element of $`G` carrying $`x` to $`x'` in
  $`\mu^{-1}(c')` fixes $`c'`, hence fixes $`o`.
* *The orbit space is every isotropy quotient.* Since $`G` acts transitively on $`O`, the orbit
  space of the isotropy action at any $`o` is the orbit space $`W_O / G`
  ({name}`TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient`), compatibly with the
  bijections between the isotropy quotients at different points induced by the arrows of
  $`G \ltimes O`
  ({name}`TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient_isotropyQuotientEquiv`).
  Composing, $`\mu^{-1}(O) / G` is in bijection with $`\mu^{-1}(c') / G_{c'}` for every point $`c'`
  of the orbit, by $`[(x, o)] \mapsto [x]` for $`x \in \mu^{-1}(c')`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientEquivIsotropyQuotient`).

At the base point $`o = G_c` the last bijection is inverse to the diffeomorphism
$`Z_c / \Gamma_c \simeq W_O / G` of groupoid reduction
({name (scope := "TauCeti.Geometry.Symplectic.Groupoid.Orbit.Reduction")}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coe_isotropyQuotientDiffeomorphOrbitFiberProductQuotient`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), which is therefore the map
of orbit spaces induced by the restriction $`G \ltimes O \to T^*G`. Nothing in this file uses a
smooth structure: the statements hold for any coadjoint-equivariant moment map, without regularity
of $`c` or properness of the action.

## Main definitions

All declarations are in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductSnd)}`orbitFiberProductSnd`:
  the projection $`W_O \to O` as a $`G`-equivariant map, the anchor of the action of $`G \ltimes O`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductIsotropyQuotientEquiv)}`orbitFiberProductIsotropyQuotientEquiv`:
  the isotropy quotient of $`G \ltimes O` acting on $`W_O` at $`o` is the isotropy quotient of
  $`T\cdot G` acting on $`M` at $`\iota_O(o)`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientEquivIsotropyQuotient)}`orbitFiberProductQuotientEquivIsotropyQuotient`:
  $`W_O / G \simeq \mu^{-1}(c') / G_{c'}` for every point $`c'` of the orbit.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.left_mapTotal_orbitFunctor)}`left_mapTotal_orbitFunctor`,
  {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.fst_act_orbitFiberProduct)}`fst_act_orbitFiberProduct`:
  the action of $`G \ltimes O` on $`W_O` is carried by the orbit functor to the action of
  $`T\cdot G` on $`M`.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, _Lectures on Poisson Geometry_, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Example 14.40 (the cotangent groupoid,
  its restriction to a coadjoint orbit and Hamiltonian actions as its actions).
* K. Mikami and A. Weinstein, _Moments and reduction for symplectic groupoids_, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
-/

public section

noncomputable section

open CategoryTheory Module TauCeti.Lie
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)} {κ : Type*}

namespace SmoothTwoForm.IsEquivariantMomentMap

variable (h : σ.IsEquivariantMomentMap μ) (b : Basis κ ℝ (GroupLieAlgebra I G))

/-! ### The action of $`G \ltimes O` on $`W_O` -/

variable (c) in
/-- *The projection of the orbit fibre product to the coadjoint orbit*, $`(x, o) \mapsto o`, as a
{lean}`G`-equivariant map for the diagonal action on $`W_O`. It is the anchor along which the action
groupoid $`G \ltimes O` acts on $`W_O` ({name}`TauCeti.GroupoidAction.instActionCategory`). -/
def orbitFiberProductSnd :
    letI := h.orbitFiberProductMulAction c b
    OrbitFiberProduct μ c b →[G] G ⧸ (coadjointRepresentation ℝ I G).stabilizer c :=
  letI := h.orbitFiberProductMulAction c b
  { toFun := fun p ↦ p.val.2
    map_smul' := fun k p ↦ congrArg Prod.snd (h.coe_smul_orbitFiberProduct b k p) }

@[simp]
theorem orbitFiberProductSnd_apply (p : OrbitFiberProduct μ c b) :
    h.orbitFiberProductSnd c b p = p.val.2 :=
  (rfl)

/-- A point of the fibre of $`pr_O` over {lean}`o` has second component {lean}`o`. -/
private theorem snd_eq_of_objEquiv_eq {o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c}
    (p : OrbitFiberProduct μ c b)
    (hp : ActionCategory.objEquiv G _ (h.orbitFiberProductSnd c b p) =
      ActionCategory.objEquiv G _ o) :
    p.val.2 = o :=
  (h.orbitFiberProductSnd_apply b p).symm.trans ((ActionCategory.objEquiv G _).injective hp)

/-- A point $`(x, o)` of $`W_O` over {lean}`o` lies in the fibre of the anchor of $`T\cdot G` over
any {lean}`c'` with $`\iota_O(o) = c'`, since $`\mu(x) = \iota_O(o)`. -/
theorem anchor_fst_eq_objOf (p : OrbitFiberProduct μ c b)
    {o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c}
    (hp : ActionCategory.objEquiv G _ (h.orbitFiberProductSnd c b p) =
      ActionCategory.objEquiv G _ o)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c') :
    ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul p.val.1) = CotangentGroupoid.objOf I G c' :=
  (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).2
    (((components_eq_orbitMap_iff_apply_eq b).1 p.property).trans
      ((congrArg _ (h.snd_eq_of_objEquiv_eq b p hp)).trans hc))

/-- Conversely, a point {lean}`x` of the level $`\mu^{-1}(c')`, the fibre of the anchor of
$`T\cdot G` over {lean}`c'`, gives the point $`(x, o)` of $`W_O` for every {lean}`o` with
$`\iota_O(o) = c'`. -/
theorem components_eq_orbitMap_of_anchor_eq_objOf
    {o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c}
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c') {x : M}
    (hx : ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c') :
    (fun i ↦ μ x (b i)) = fun i ↦ (coadjointRepresentation ℝ I G).orbitMap c o (b i) :=
  (components_eq_orbitMap_iff_apply_eq b (p := (x, o))).2
    (((CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1 hx).trans hc.symm)

/-- *The orbit functor matches the anchors.* An arrow {lean}`a` of $`G \ltimes O` with source $`o`
is sent by the orbit functor $`\iota_O : G \ltimes O \to T^*G` to an arrow with source
$`\iota_O(o) = \mu(x)`, for every point $`(x, o)` of $`W_O` over $`o`. -/
theorem left_mapTotal_orbitFunctor
    (a : Quiver.Total (ActionCategory G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)))
    (p : OrbitFiberProduct μ c b)
    (hp : a.left = ActionCategory.objEquiv G _ (h.orbitFiberProductSnd c b p)) :
    ((CotangentGroupoid.orbitFunctor c).toPrefunctor.mapTotal a).left =
      ActionCategory.objEquiv G (CoadjointModule I G)
        (CotangentGroupoid.momentHom μ h.apply_smul p.val.1) := by
  -- The orbit map at `o` is `μ(x)`, by the defining equation of `W_O`.
  have hι := (components_eq_orbitMap_iff_apply_eq b).1 p.property
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective p.val.2
  rw [Prefunctor.mapTotal_left, hp]
  simp [CotangentGroupoid.orbitFunctor_eq_map, hι, ← hg]

/-- *The action of $`G \ltimes O` on $`W_O` is the restriction of the action of $`T\cdot G` on
{lean}`M`.* For an arrow {lean}`a` of $`G \ltimes O` with source $`o` and a point $`(x, o)` of
$`W_O`, the first component of $`a \cdot (x, o)` is $`\iota_O(a) \cdot x`, the action on {lean}`M`
along {lean}`μ` of the image of {lean}`a` under the orbit functor $`\iota_O : G \ltimes O \to T^*G`.
-/
theorem fst_act_orbitFiberProduct
    (a : Quiver.Total (ActionCategory G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)))
    (p : OrbitFiberProduct μ c b)
    (hp : a.left = ActionCategory.objEquiv G _ (h.orbitFiberProductSnd c b p)) :
    letI := h.orbitFiberProductMulAction c b
    (GroupoidAction.act
        (p := fun q ↦ ActionCategory.objEquiv G _ (h.orbitFiberProductSnd c b q)) a p hp).val.1 =
      GroupoidAction.act (p := fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
          (CotangentGroupoid.momentHom μ h.apply_smul x))
        ((CotangentGroupoid.orbitFunctor c).toPrefunctor.mapTotal a) p.val.1
        (h.left_mapTotal_orbitFunctor b a p hp) := by
  let _ := h.orbitFiberProductMulAction c b
  simp only [GroupoidAction.act_actionCategory, coe_smul_orbitFiberProduct, Prod.smul_fst,
    Prefunctor.mapTotal_hom, Functor.toPrefunctor_map, CotangentGroupoid.orbitFunctor_map_hom]

/-! ### Isotropy quotients -/

/-- *The isotropy quotients of $`G \ltimes O` acting on $`W_O` are those of $`T\cdot G` acting on
{lean}`M`.* At a point {lean}`o` of the coadjoint orbit, with $`c' = \iota_O(o)`, the orbit space of
the isotropy group of $`G \ltimes O` at {lean}`o` acting on the fibre of $`pr_O : W_O \to O` over
{lean}`o` is the orbit space $`Z_{c'} / \Gamma_{c'}` of the isotropy group of the cotangent groupoid
at {lean}`c'` acting on the level $`\mu^{-1}(c')`, by $`[(x, o)] \mapsto [x]`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductIsotropyQuotientEquiv_mk`).
Both isotropy groups act through the coadjoint stabilizer of {lean}`c'`, which fixes {lean}`o`
because $`\iota_O` is injective. -/
def orbitFiberProductIsotropyQuotientEquiv
    (o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c') :
    letI := h.orbitFiberProductMulAction c b
    GroupoidAction.IsotropyQuotient
        (ActionCategory G (G ⧸ (coadjointRepresentation ℝ I G).stabilizer c))
        (fun p ↦ ActionCategory.objEquiv G _ (h.orbitFiberProductSnd c b p))
        (ActionCategory.objEquiv G _ o) ≃
      GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
        (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
          (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c') :=
  letI := h.orbitFiberProductMulAction c b
  Equiv.ofBijective
    (GroupoidAction.isotropyQuotientLift
      (fun p ↦ Quotient.mk'' ⟨p.val.val.1, h.anchor_fst_eq_objOf b p.val p.property hc⟩)
      fun φ p ↦ by
        refine (GroupoidAction.isotropyQuotient_mk_eq_mk_iff_exists_smul_eq
          (CotangentGroupoid.momentHom μ h.apply_smul) _ _).2 ⟨φ.hom⁻¹, ?_⟩
        dsimp only
        rw [GroupoidAction.coe_fiberMap_actionCategory, coe_smul_orbitFiberProduct, Prod.smul_fst,
          inv_smul_smul])
    ⟨by
      intro q q' hqq'
      obtain ⟨p, rfl⟩ := Quotient.mk''_surjective q
      obtain ⟨p', rfl⟩ := Quotient.mk''_surjective q'
      rw [GroupoidAction.isotropyQuotientLift_mk, GroupoidAction.isotropyQuotientLift_mk] at hqq'
      obtain ⟨g, hg⟩ := (GroupoidAction.isotropyQuotient_mk_eq_mk_iff_exists_smul_eq
        (CotangentGroupoid.momentHom μ h.apply_smul) _ _).1 hqq'
      have hμ : μ p.val.val.1 = c' := (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1
        (h.anchor_fst_eq_objOf b p.val p.property hc)
      have hμ' : μ p'.val.val.1 = c' := (CotangentGroupoid.anchor_eq_objOf_iff h.apply_smul).1
        (h.anchor_fst_eq_objOf b p'.val p'.property hc)
      -- `g` carries `x ∈ μ⁻¹(c')` into `μ⁻¹(c')`, so it fixes `c' = ι_O(o)`, hence fixes `o`.
      have ho : g • o = o := (coadjointRepresentation ℝ I G).orbitMap_injective c (by
        rw [Representation.orbitMap_smul, hc, ← hμ, ← h.apply_smul, hg, hμ', hμ])
      refine (GroupoidAction.isotropyQuotient_mk_eq_mk_iff_exists_smul_eq
        (h.orbitFiberProductSnd c b) _ _).2 ⟨g, Subtype.ext (Prod.ext ?_ ?_)⟩
      · rw [coe_smul_orbitFiberProduct, Prod.smul_fst]
        exact hg
      · rw [coe_smul_orbitFiberProduct, Prod.smul_snd, h.snd_eq_of_objEquiv_eq b _ p.property,
          h.snd_eq_of_objEquiv_eq b _ p'.property, ho],
    by
      intro q
      obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
      refine ⟨Quotient.mk''
        ⟨⟨(x.val, o), h.components_eq_orbitMap_of_anchor_eq_objOf b hc x.property⟩,
          congrArg (ActionCategory.objEquiv G _) (h.orbitFiberProductSnd_apply b _)⟩, ?_⟩
      rw [GroupoidAction.isotropyQuotientLift_mk]⟩

/-- {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductIsotropyQuotientEquiv`
sends the isotropy orbit of $`(x, o)` to the isotropy orbit of $`x`. -/
@[simp]
theorem orbitFiberProductIsotropyQuotientEquiv_mk
    (o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c')
    (p : {p : OrbitFiberProduct μ c b // ActionCategory.objEquiv G _
      (h.orbitFiberProductSnd c b p) = ActionCategory.objEquiv G _ o}) :
    letI := h.orbitFiberProductMulAction c b
    h.orbitFiberProductIsotropyQuotientEquiv b o hc (Quotient.mk'' p) =
      Quotient.mk'' ⟨p.val.val.1, h.anchor_fst_eq_objOf b p.val p.property hc⟩ :=
  letI := h.orbitFiberProductMulAction c b
  GroupoidAction.isotropyQuotientLift_mk _ _ p

/-- The inverse of
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductIsotropyQuotientEquiv` sends
the isotropy orbit of $`x \in \mu^{-1}(c')` to the isotropy orbit of $`(x, o)`. -/
@[simp]
theorem orbitFiberProductIsotropyQuotientEquiv_symm_mk
    (o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c')
    (x : {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
      (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c'}) :
    letI := h.orbitFiberProductMulAction c b
    (h.orbitFiberProductIsotropyQuotientEquiv b o hc).symm (Quotient.mk'' x) =
      Quotient.mk''
        ⟨⟨(x.val, o), h.components_eq_orbitMap_of_anchor_eq_objOf b hc x.property⟩,
          congrArg (ActionCategory.objEquiv G _) (h.orbitFiberProductSnd_apply b _)⟩ := by
  let _ := h.orbitFiberProductMulAction c b
  rw [Equiv.symm_apply_eq, orbitFiberProductIsotropyQuotientEquiv_mk]

/-! ### The orbit space of $`W_O` -/

/-- *The preimage of a coadjoint orbit modulo {lean}`G` is the reduced space at any of its points.*
For every point {lean}`o` of the coadjoint orbit $`O`, with $`c' = \iota_O(o)`, the orbit space
$`W_O / G` of the orbit fibre product, which parametrizes $`\mu^{-1}(O) / G`, is in bijection with
the orbit space $`Z_{c'} / \Gamma_{c'}` of the cotangent groupoid action at {lean}`c'`, that is
$`\mu^{-1}(c') / G_{c'}`: the {lean}`G`-orbit of $`(x, o)`, $`x \in \mu^{-1}(c')`, goes to the
isotropy orbit of $`x`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientEquivIsotropyQuotient_mk`).
It is the composite of the identification of $`W_O / G` with the isotropy quotient of $`G \ltimes O`
at {lean}`o` ({name}`TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient`), as {lean}`G`
acts transitively on $`O`, with
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductIsotropyQuotientEquiv`. -/
def orbitFiberProductQuotientEquivIsotropyQuotient
    (o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c') :
    letI := h.orbitFiberProductMulAction c b
    MulAction.orbitRel.Quotient G (OrbitFiberProduct μ c b) ≃
      GroupoidAction.IsotropyQuotient (ActionCategory G (CoadjointModule I G))
        (fun x ↦ ActionCategory.objEquiv G (CoadjointModule I G)
          (CotangentGroupoid.momentHom μ h.apply_smul x)) (CotangentGroupoid.objOf I G c') :=
  letI := h.orbitFiberProductMulAction c b
  (GroupoidAction.isotropyQuotientEquivOrbitRelQuotient (h.orbitFiberProductSnd c b) o).symm.trans
    (h.orbitFiberProductIsotropyQuotientEquiv b o hc)

/-- {name}`orbitFiberProductQuotientEquivIsotropyQuotient` sends the {lean}`G`-orbit of $`(x, o)`,
for $`x \in \mu^{-1}(c')`, to the isotropy orbit of {lean}`x`. -/
@[simp]
theorem orbitFiberProductQuotientEquivIsotropyQuotient_mk
    (o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c')
    (x : {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
      (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c'}) :
    letI := h.orbitFiberProductMulAction c b
    h.orbitFiberProductQuotientEquivIsotropyQuotient b o hc
        (Quotient.mk''
          ⟨(x.val, o), h.components_eq_orbitMap_of_anchor_eq_objOf b hc x.property⟩) =
      Quotient.mk'' x := by
  let _ := h.orbitFiberProductMulAction c b
  refine (congrArg (h.orbitFiberProductIsotropyQuotientEquiv b o hc)
    (GroupoidAction.isotropyQuotientEquivOrbitRelQuotient_symm_mk (y := o)
      (h.orbitFiberProductSnd c b) _ (h.orbitFiberProductSnd_apply b ⟨(x.val, o), _⟩))).trans ?_
  rw [orbitFiberProductIsotropyQuotientEquiv_mk]

/-- The inverse of
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitFiberProductQuotientEquivIsotropyQuotient`
sends the isotropy orbit of $`x \in \mu^{-1}(c')` to the {lean}`G`-orbit of $`(x, o)`. -/
@[simp]
theorem orbitFiberProductQuotientEquivIsotropyQuotient_symm_mk
    (o : G ⧸ (coadjointRepresentation ℝ I G).stabilizer c)
    {c' : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hc : (coadjointRepresentation ℝ I G).orbitMap c o = c')
    (x : {x : M // ActionCategory.objEquiv G (CoadjointModule I G)
      (CotangentGroupoid.momentHom μ h.apply_smul x) = CotangentGroupoid.objOf I G c'}) :
    letI := h.orbitFiberProductMulAction c b
    (h.orbitFiberProductQuotientEquivIsotropyQuotient b o hc).symm (Quotient.mk'' x) =
      Quotient.mk''
        ⟨(x.val, o), h.components_eq_orbitMap_of_anchor_eq_objOf b hc x.property⟩ := by
  let _ := h.orbitFiberProductMulAction c b
  rw [Equiv.symm_apply_eq, orbitFiberProductQuotientEquivIsotropyQuotient_mk]

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
