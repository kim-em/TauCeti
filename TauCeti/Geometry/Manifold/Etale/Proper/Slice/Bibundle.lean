/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Bibundle
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.PrincipalBundle
public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.Basic
public import TauCeti.Geometry.Manifold.Groupoid.Bibundle
import TauCeti.Geometry.Manifold.Submersion.Split
import scripts.DocRoles

set_option doc.verso true

/-!
# The Morita bibundle of a slice presentation

Let a group $`G` act on $`M` and let $`\sigma : X \to M` be a map. The pullback $`\Gamma_{\sigma}`
of the action groupoid $`G \ltimes M` along $`\sigma`, the induced category
$`\operatorname{InducedCategory}(\operatorname{ActionCategory}(G, M), \sigma)`, has the points of
$`X` as objects and the elements $`h \in G` with $`h \cdot \sigma x = \sigma y` as arrows from $`x`
to $`y`. Its arrows act on the principal bundle $`P = X \times G`, an arrow
$`h : x \longrightarrow y` sending $`(x, t)` to $`(y, h t)`
({name}`TauCeti.GroupoidAction.instInducedActionCategoryProd`), and the map $`\pi : P \to M`,
$`(x, t) \mapsto t^{-1} \cdot \sigma x` ({name}`TauCeti.sliceBundleMap`), is invariant.

This file shows that $`P` is a bibundle between $`\Gamma_{\sigma}` and $`G \ltimes M` which is
principal on both sides, the Morita bibundle comparing the slice presentation of $`M / G` with the
action groupoid.

* *The action groupoid acts on $`P` along $`\pi`.* The arrow of $`G \ltimes M` from $`z` to
  $`g \cdot z` sends a point $`(x, t)` over $`z` to $`(x, t g^{-1})`, which lies over $`g \cdot z`
  ({forward}`TauCeti.GroupoidAction.instActionCategorySliceBundleMap`). This is the right action
  $`(x, t) \cdot k = (x, t k)` of $`G` on $`P`, written as a left action of $`G \ltimes M`.
* *The two actions commute*
  ({forward}`TauCeti.GroupoidAction.isBibundle_sliceBundleProj_sliceBundleMap`): $`\Gamma_{\sigma}`
  multiplies the group coordinate on the left and $`G \ltimes M` on the right, each preserving the
  other's anchor.
* *The action of $`\Gamma_{\sigma}` is principal over $`\pi`*
  ({forward}`TauCeti.GroupoidAction.isPrincipal_inducedActionCategoryProd`): two points of $`P` with
  the same image in $`M` are related by exactly one arrow, the arrow from $`x` to $`y` labelled
  $`s t^{-1}` carrying $`(x, t)` to $`(y, s)`.
* *The action of $`G \ltimes M` is principal over the projection $`P \to X`*
  ({forward}`TauCeti.GroupoidAction.isPrincipal_actionCategory_sliceBundleMap`): two points
  $`(x, t)` and $`(x, s)` over the same object are related by exactly one arrow, the one labelled
  $`s^{-1} t` out of $`\pi (x, t)`.

So $`P` is a biprincipal bibundle, in the sense of {name}`TauCeti.GroupoidAction.IsBibundle` and
{name}`TauCeti.GroupoidAction.IsPrincipal`, between the slice presentation and the action groupoid.
Principality over $`\pi` needs no hypothesis; for $`\pi` to be onto, as a principal bundle requires,
the slices must meet every orbit ({name}`TauCeti.surjective_sliceBundleMap_iff`).

*Smoothness.* Let $`G` be a Lie group acting smoothly on $`M`. With the product atlas of labels and
sources on the arrows of the Lie groupoid $`G \ltimes M`, its action on $`P` is smooth
({forward}`TauCeti.isLieGroupoidAction_actionCategory_sliceBundleMap`) and principal over the
projection $`P \to X`, a surjective submersion: the arrow carrying $`(x, t)` to $`(x, s)` depends
smoothly on the pair
({forward}`TauCeti.isPrincipalLieGroupoidAction_actionCategory_sliceBundleMap`). If the slice map
$`(h, y) \mapsto h \cdot \sigma y` is a smooth local diffeomorphism $`G \times X \to M` and the
slices meet every orbit, the action of $`\Gamma_{\sigma}` on $`P` is principal over $`\pi`, a
surjective submersion, and the arrow carrying one point of a fibre of $`\pi` to another depends
smoothly on the pair ({forward}`TauCeti.isPrincipalLieGroupoidAction_inducedActionCategoryProd`).
When the action of $`G` is moreover continuous and proper, $`\Gamma_{\sigma}` is a proper étale Lie
groupoid acting smoothly on $`P` ({name}`TauCeti.isLieGroupoidAction_inducedActionCategoryProd`). So
$`P` is then a principal bundle over $`M` for $`\Gamma_{\sigma}` and a principal bundle over $`X`
for $`G \ltimes M`, with commuting actions: the Morita equivalence between the slice presentation of
the orbit space $`M / G` and the action groupoid. The slice presentation of a locally free level of
a moment map is an instance.

## Main definitions

* {forward}`TauCeti.GroupoidAction.instActionCategorySliceBundleMap`: the action of $`G \ltimes M`
  on $`P` along $`\pi`.

## Main results

* {forward}`TauCeti.GroupoidAction.isPrincipal_inducedActionCategoryProd`: the arrows of the slice
  presentation act principally over $`\pi`.
* {forward}`TauCeti.GroupoidAction.isPrincipal_actionCategory_sliceBundleMap`: the arrows of
  $`G \ltimes M` act principally over the projection to $`X`.
* {forward}`TauCeti.GroupoidAction.isBibundle_sliceBundleProj_sliceBundleMap`: the two actions
  commute.
* {forward}`TauCeti.isLieGroupoidAction_actionCategory_sliceBundleMap`: the action of $`G \ltimes M`
  on $`P` is smooth.
* {forward}`TauCeti.isPrincipalLieGroupoidAction_inducedActionCategoryProd`,
  {forward}`TauCeti.isPrincipalLieGroupoidAction_actionCategory_sliceBundleMap`: both actions are
  smoothly principal.

## References

* I. Moerdijk and J. Mrčun, _Introduction to Foliations and Lie Groupoids_, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Sections 5.4 and 5.7 (principal
  bundles and Morita equivalence of Lie groupoids).
* I. Moerdijk, _Orbifolds as groupoids: an introduction_, Contemp. Math. 310 (2002), Section 2
  (the étale groupoid of a locally free proper action, built from slices, and its Morita
  equivalence with the action groupoid).
-/

public section

open CategoryTheory Function
open scoped Manifold ContDiff

namespace TauCeti

namespace GroupoidAction

variable {G M X : Type*} [Group G] [MulAction G M] {σ : X → M}

/-! ### The action of the slice presentation -/

/-- *The arrows of a slice presentation act principally over $`\pi`.* Two points $`(x, t)` and
$`(y, s)` of $`X \times G` with $`t^{-1} \cdot \sigma x = s^{-1} \cdot \sigma y` are related by
exactly one arrow, the arrow from $`x` to $`y` labelled $`s t^{-1}`. -/
theorem isPrincipal_inducedActionCategoryProd :
    IsPrincipal (sliceBundleProj G σ) (sliceBundleMap σ) where
  apply_act := sliceBundleMap_act
  existsUnique_act_eq {q q'} hqq' := by
    obtain ⟨a, ha, rfl⟩ := sliceBundleMap_eq_sliceBundleMap_iff.1 hqq'
    refine ⟨a, ⟨ha, rfl⟩, fun b ⟨hb, hbq⟩ ↦ ?_⟩
    -- An arrow out of `x` carrying `(x, t)` to `(y, s)` ends at `y` and is labelled `s t⁻¹`, and
    -- an arrow of the slice presentation is determined by its endpoints and its label.
    simp only [act_inducedActionCategoryProd, Prod.ext_iff] at hbq
    exact ActionCategory.inducedCategory_total_ext (hb.trans ha.symm) hbq.1
      (mul_right_cancel hbq.2)

/-- The arrow of the slice presentation carrying $`(x, t)` to $`(y, s)` is labelled $`s t^{-1}`. -/
@[simp]
theorem isPrincipal_inducedActionCategoryProd_div_hom {q q' : X × G}
    (h : sliceBundleMap σ q = sliceBundleMap σ q') :
    (isPrincipal_inducedActionCategoryProd.div h).hom.hom.hom = q'.2 * q.2⁻¹ := by
  have hq : (isPrincipal_inducedActionCategoryProd.div h).hom.hom.hom * q.2 = q'.2 :=
    congrArg Prod.snd (isPrincipal_inducedActionCategoryProd.act_div h)
  exact eq_mul_inv_of_mul_eq hq

/-! ### The action of the action groupoid -/

variable (σ) in
/-- *The action groupoid acts on the principal bundle of a slice presentation.* The arrow of
$`G \ltimes M` labelled $`g`, from $`z` to $`g \cdot z`, sends a point $`(x, t)` of $`X \times G`
lying over $`z`, $`t^{-1} \cdot \sigma x = z`, to $`(x, t g^{-1})`, which lies over $`g \cdot z`.
This is the right action $`(x, t) \cdot k = (x, t k)` of {lean}`G`, written as a left action of
$`G \ltimes M` along $`\pi`. -/
instance instActionCategorySliceBundleMap :
    GroupoidAction (ActionCategory G M)
      fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q) where
  act a q _ := (q.1, q.2 * (a.hom.hom : G)⁻¹)
  p_act a q h := by
    -- The target of `a` is the translate of its source `π q` by its label.
    obtain ⟨a₁, a₂, g⟩ := a
    have h₁ : a₁.back = sliceBundleMap σ q :=
      (congrArg ActionCategory.back h).trans (ActionCategory.coe_back _)
    have hg : (g.hom : G) • a₁.back = a₂.back := g.map_val
    rw [sliceBundleMap_mk, mul_inv_rev, inv_inv, mul_smul, ← sliceBundleMap_apply (σ := σ) q, ← h₁,
      hg]
    exact ActionCategory.back_coe a₂
  act_unit q := Prod.ext rfl (by simp only [ActionCategory.id_hom, inv_one, mul_one])
  act_comp a b q _ hab := by
    simp only [ActionCategory.comp_hom_hom, mul_inv_rev, mul_assoc]

/-- The arrow of $`G \ltimes M` labelled $`g` sends $`(x, t)` to $`(x, t g^{-1})`. -/
@[simp]
theorem act_actionCategory_sliceBundleMap (a : Quiver.Total (ActionCategory G M)) (q : X × G)
    (h : a.left = ActionCategory.objEquiv G M (sliceBundleMap σ q)) :
    act (p := fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q)) a q h =
      (q.1, q.2 * (a.hom.hom : G)⁻¹) :=
  (rfl)

/-- *The arrows of $`G \ltimes M` act principally over the projection to {lean}`X`.* Two points
$`(x, t)` and $`(x, s)` over the same object are related by exactly one arrow of $`G \ltimes M`, the
arrow labelled $`s^{-1} t` out of $`\pi (x, t) = t^{-1} \cdot \sigma x`. -/
theorem isPrincipal_actionCategory_sliceBundleMap :
    IsPrincipal (fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q))
      (sliceBundleProj G σ) where
  apply_act _ _ _ := rfl
  existsUnique_act_eq {q q'} hqq' := by
    refine ⟨(ActionCategory.totalEquiv G M).symm (q'.2⁻¹ * q.2, sliceBundleMap σ q),
      ⟨ActionCategory.totalEquiv_symm_apply_left _, Prod.ext hqq' ?_⟩, fun b ⟨hb, hbq⟩ ↦ ?_⟩
    · simp
    -- An arrow out of `π q` carrying `q` to `q'` is labelled `q'.2⁻¹ q.2`.
    simp only [act_actionCategory_sliceBundleMap, Prod.ext_iff] at hbq
    refine (ActionCategory.totalEquiv G M).injective ?_
    rw [Equiv.apply_symm_apply, ActionCategory.totalEquiv_apply]
    refine Prod.ext ?_ ((congrArg ActionCategory.back hb).trans (ActionCategory.coe_back _))
    rw [← hbq.2, mul_inv_rev, inv_inv, inv_mul_cancel_right]

/-- The arrow of $`G \ltimes M` carrying $`(x, t)` to $`(x, s)` is the arrow labelled $`s^{-1} t`
out of $`\pi (x, t)`. -/
@[simp]
theorem isPrincipal_actionCategory_sliceBundleMap_div {q q' : X × G}
    (h : sliceBundleProj G σ q = sliceBundleProj G σ q') :
    isPrincipal_actionCategory_sliceBundleMap.div h =
      (ActionCategory.totalEquiv G M).symm (q'.2⁻¹ * q.2, sliceBundleMap σ q) := by
  refine ((isPrincipal_actionCategory_sliceBundleMap.eq_div_iff h).2
    ⟨ActionCategory.totalEquiv_symm_apply_left _, Prod.ext h ?_⟩).symm
  simp

/-- *The principal bundle of a slice presentation is a bibundle.* The arrows of the slice
presentation and of $`G \ltimes M` act on $`X \times G` on the left and on the right of the group
coordinate, each preserving the other's anchor, so the two actions commute. -/
theorem isBibundle_sliceBundleProj_sliceBundleMap :
    IsBibundle (sliceBundleProj G σ)
      fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q) where
  apply_act_left a q h := congrArg (ActionCategory.objEquiv G M) (sliceBundleMap_act a q h)
  apply_act_right _ _ _ := rfl
  act_act a b q ha hb := by
    simp only [act_actionCategory_sliceBundleMap]
    rw [act_inducedActionCategoryProd a q ha,
      act_inducedActionCategoryProd a (q.1, q.2 * (b.hom.hom : G)⁻¹) ha, mul_assoc]

end GroupoidAction

/-! ### Smoothness -/

section Smooth

variable {G M X : Type*} [Group G] [MulAction G M] {σ : X → M}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X]

/-- *The slice presentation acts principally on its principal bundle.* Let {lean}`G` be a Lie group,
let the slice map $`(h, y) \mapsto h \cdot \sigma y` be a smooth local diffeomorphism
$`G \times X \to M`, and let every orbit meet the image of {lean}`σ`. Give the total arrows of the
pullback $`\Gamma_{\sigma}` of $`G \ltimes M` along {lean}`σ` the charts of {lean}`X` pulled back
along the source. Then the action of the arrows of $`\Gamma_{\sigma}` on $`X \times G` is principal
over the surjective submersion $`\pi (x, t) = t^{-1} \cdot \sigma x`: the arrow carrying $`(x, t)`
to a point $`(y, s)` of the same fibre, labelled $`s t^{-1}`, depends smoothly on the pair. When
{lean}`G` acts properly, $`\Gamma_{\sigma}` is a proper étale Lie groupoid
({name}`CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`) and this
action is smooth ({name}`TauCeti.isLieGroupoidAction_inducedActionCategoryProd`). -/
theorem isPrincipalLieGroupoidAction_inducedActionCategoryProd
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hsurj : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) :
    haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    IsPrincipalLieGroupoidAction J (J.prod I) I' (sliceBundleProj G σ) (sliceBundleMap σ) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  set hs := InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul (σ := σ)
    hΦ.isLocalHomeomorph
  let := hs.chartedSpaceComap (H := K)
  have hsub := (isLocalDiffeomorph_sliceBundleMap hΦ).isSubmersion (by simp)
  refine ⟨GroupoidAction.isPrincipal_inducedActionCategoryProd,
    surjective_sliceBundleMap_iff.2 hsurj, hsub, ?_⟩
  let := hsub.fiberPairsChartedSpace (by simp)
  have hemb := (hsub.isSmoothEmbedding_coe_fiberPairs (by simp)).contMDiff
  have hσ := contMDiff_of_contMDiff_smul_slice hΦ.contMDiff
  set e := InducedCategory.totalHomeomorphPullbackSMul (G := G) σ hσ.continuous
  -- A pair `((x, t), (y, s))` in one fibre of `π` gives the point `((t s⁻¹, y), x)` of the fibre
  -- product of the slice map with `σ`, the arrow from `x` to `y` labelled `s t⁻¹`.
  have hpb (z : {z : (X × G) × (X × G) // sliceBundleMap σ z.1 = sliceBundleMap σ z.2}) :
      (z.val.1.2 * z.val.2.2⁻¹) • σ z.val.2.1 = σ z.val.1.1 := by
    have hz := z.property
    rw [sliceBundleMap_apply, sliceBundleMap_apply] at hz
    rw [mul_smul, ← hz, smul_inv_smul]
  have hdiv (z : {z : (X × G) × (X × G) // sliceBundleMap σ z.1 = sliceBundleMap σ z.2}) :
      GroupoidAction.isPrincipal_inducedActionCategoryProd.div z.property =
        e.symm ⟨((z.val.1.2 * z.val.2.2⁻¹, z.val.2.1), z.val.1.1), hpb z⟩ := by
    refine e.eq_symm_apply.2 (Subtype.ext ?_)
    rw [InducedCategory.coe_totalHomeomorphPullbackSMul_apply,
      GroupoidAction.isPrincipal_inducedActionCategoryProd_div_hom,
      GroupoidAction.isPrincipal_inducedActionCategoryProd.div_right, sliceBundleProj_apply,
      GroupoidAction.isPrincipal_inducedActionCategoryProd.div_left, mul_inv_rev, inv_inv]
    rfl
  refine (hs.contMDiff_chartedSpaceComap_iff (I := J)).2 ⟨?_, ?_⟩
  · -- The division map is continuous, read through the fibre product.
    rw [funext hdiv]
    exact e.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  · -- The source of the division map from `(x, t)` is `x`.
    refine (contMDiff_fst.comp hemb.fst).congr fun z ↦ ?_
    exact GroupoidAction.isPrincipal_inducedActionCategoryProd.div_left z.property

open scoped ActionGroupoid in
/-- *The action groupoid acts smoothly on the principal bundle.* For a smooth action of a Lie group
{lean}`G` on {lean}`M` and a smooth {lean}`σ`, the action of the Lie groupoid $`G \ltimes M`, with
the product atlas of labels and sources on its arrows, on $`X \times G` along
$`\pi (x, t) = t^{-1} \cdot \sigma x`, the arrow labelled $`g` sending $`(x, t)` to
$`(x, t g^{-1})`, is smooth. -/
theorem isLieGroupoidAction_actionCategory_sliceBundleMap [ContMDiffSMul I I' ∞ G M] [T2Space M]
    [SecondCountableTopology G] [SecondCountableTopology M] (hσ : ContMDiff J I' ∞ σ) :
    IsLieGroupoidAction I' (I.prod I') (J.prod I)
      fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q) :=
  isLieGroupoidAction_of_eq I' (I.prod I')
    (ActionGroupoid.contMDiff_objEquiv (contMDiff_sliceBundleMap hσ))
    (Φ := fun r : Quiver.Total (ActionCategory G M) × (X × G) ↦
      (r.2.1, r.2.2 * (r.1.hom.hom : G)⁻¹))
    ((contMDiff_fst.comp contMDiff_snd).prodMk ((contMDiff_snd.comp contMDiff_snd).mul
      ((contMDiff_inv I ∞).comp
        ((ActionGroupoid.contMDiff_productLabel I I' ∞ G M).comp contMDiff_fst))))
    fun _ ↦ rfl

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] in
open scoped ActionGroupoid in
/-- *The action groupoid acts principally on the principal bundle.* For a smooth action of a Lie
group {lean}`G` on {lean}`M`, the action of the Lie groupoid $`G \ltimes M` on $`X \times G` along
$`\pi` is principal over the projection $`X \times G \to X`, a surjective submersion: the arrow
carrying $`(x, t)` to $`(x, s)`, labelled $`s^{-1} t` out of $`\pi (x, t)`, depends smoothly on the
pair. -/
theorem isPrincipalLieGroupoidAction_actionCategory_sliceBundleMap [ContMDiffSMul I I' ∞ G M]
    (hσ : ContMDiff J I' ∞ σ) :
    IsPrincipalLieGroupoidAction (I.prod I') (J.prod I) J
      (fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q)) (sliceBundleProj G σ) where
  isPrincipal := GroupoidAction.isPrincipal_actionCategory_sliceBundleMap
  surjective x := ⟨(x, 1), rfl⟩
  isSubmersion := isSubmersion_sliceBundleProj σ
  contMDiff_div := by
    have hfst := isSubmersion_sliceBundleProj (I := I) (J := J) (n := ∞) (G := G) σ
    let := hfst.fiberPairsChartedSpace (by simp)
    have hemb := (hfst.isSmoothEmbedding_coe_fiberPairs (by simp)).contMDiff
    refine ((ActionGroupoid.arrowDiffeomorph I I' ∞ G M).symm.contMDiff.comp
      ((((contMDiff_inv I ∞).comp (contMDiff_snd.comp hemb.snd)).mul
        (contMDiff_snd.comp hemb.fst)).prodMk
          ((contMDiff_sliceBundleMap hσ).comp hemb.fst))).congr
      fun z ↦ ?_
    rw [Function.comp_apply, ActionGroupoid.arrowDiffeomorph_symm_apply]
    exact GroupoidAction.isPrincipal_actionCategory_sliceBundleMap_div z.property

end Smooth

end TauCeti
