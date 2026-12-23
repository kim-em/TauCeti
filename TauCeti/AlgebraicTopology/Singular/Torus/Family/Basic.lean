/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Algebra.Module.ZLattice.Family.AffineAction
public import TauCeti.Algebra.Module.ZLattice.Family.Fiber
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
import Mathlib.Tactic.DSimpPercent
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical marking of the fibres of a family of tori

Let $`P`, sending each $`y \in Y` to a $`\mathbb{Z}`-linear map $`P y` from $`\Lambda` to $`E`, be a
period family: each $`P y` is injective with discrete range, and each period $`y \mapsto P y l` is
continuous. The fibre over $`y` of the standard orbit quotient $`(Y \times E)/\Lambda \to Y` is the
torus $`T_y = E / \operatorname{range}(P y)` ({name}`TauCeti.torusFamilyFiberHomeomorph`). This file
constructs the canonical *marking*

$`H_1(T_y; \mathbb{Z}) \simeq_{\mathbb{Z}} \Lambda`

of each fibre ({forward}`TauCeti.torusFamilyMarking`) and proves that these markings are compatible
with one another as $`y` varies.

The marking is computed by lifting loops: a loop $`\gamma` in the fibre over $`y`, written
$`\gamma t = [y, \Gamma t]` for a continuous $`\Gamma : I \to E`, has period displacement
$`\Gamma 1 - \Gamma 0 \in \operatorname{range}(P y)`, and its class is sent to the unique
$`l : \Lambda` with $`P y l = \Gamma 1 - \Gamma 0`
({forward}`TauCeti.torusFamilyMarking_loopClass`). Under the identification of the fibre with
$`E / \operatorname{range}(P y)` the marking is the identification
$`H_1(E / L; \mathbb{Z}) \simeq L` of {name}`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`
followed by $`P y^{-1}` ({forward}`TauCeti.torusFamilyMarking_singularHomologyMap`). No basis of
$`\Lambda` is chosen.

For a continuous family of full lattices over a locally compact Hausdorff base, the markings at
different points agree on loops which are freely homotopic in the total space
({forward}`TauCeti.torusFamilyMarking_loopClass_eq_of_homotopy`). In particular, carrying a loop
along a path in the base, through loops in the fibres, does not change its marking: the globally
marked family has trivial monodromy. The proof lifts the homotopy through the orbit projection
$`Y \times E \to (Y \times E)/\Lambda`, a covering map because the period action is free and
properly discontinuous, with Mathlib's homotopy lifting {name}`IsCoveringMap.liftHomotopy`, and
compares the two edges of the lift by uniqueness of lifts, {name}`IsCoveringMap.eq_of_comp_eq`.

The markings are natural in maps of fibres induced by affine maps of $`E`: a continuous map from the
fibre over $`y` to the fibre over $`y'` sending $`[y, v]` to $`[y', A v + \beta]`, for a continuous
additive $`A`, acts on periods by $`A`, whatever the translation $`\beta`
({forward}`TauCeti.torusFamilyMarking_singularHomologyMap_of_affine`). For an action of a monoid
$`\Gamma` on $`Y` lifted to the family by affine maps $`[y, v] \mapsto R g y v + b g y`
({name}`TauCeti.torusFamilyAffineMap`) with periods equivariant for a representation $`\rho` of
$`\Gamma` on $`\Lambda` over $`\mathbb{Z}`, the restriction of such a map to a fibre has this form
({forward}`TauCeti.exists_torusFamilyFiber_eq_mk_of_affineMap`), so the markings are equivariant:
$`g` acts on them by $`\rho g`
({forward}`TauCeti.torusFamilyMarking_singularHomologyMap_affineMap`). Combined with trivial
monodromy of the globally marked family, this computes the monodromy of the family over the quotient
base: a loop over $`y_0` carried by a free homotopy in the total space to a loop over $`y_1`, and
identified back with the fibre over $`y_0 = g \cdot y_1` by the action of $`g`, has its marking
transformed by $`\rho g`
({forward}`TauCeti.torusFamilyMarking_singularHomologyMap_loopClass_of_homotopy`). For a group
action and a free homotopy ending at a loop over $`h \cdot y_0`, this transport is $`\rho h^{-1}`.

Other markings of the family are described by automorphisms of $`\Lambda`. Call a family of markings
$`\mu y : H_1(T_y; \mathbb{Z}) \simeq_{\mathbb{Z}} \Lambda` _flat_ if freely homotopic loops in two
fibres have the same marking ({forward}`TauCeti.IsFlatTorusFamilyMarking`). Every $`l : \Lambda` is
the marking of the period loop $`t \mapsto [y, t \cdot P y l]`
({forward}`TauCeti.torusFamilyMarking_periodLoop`), and the period loops over the points of a path
in the base form a free homotopy. Hence over a path-connected base the flat markings are exactly the
canonical marking followed by an automorphism $`e` of $`\Lambda`, which is unique
({forward}`TauCeti.isFlatTorusFamilyMarking_iff`): they form a torsor under
$`\operatorname{Aut}(\Lambda)`. Changing the marking of a fibre by $`e` conjugates the monodromy
$`\rho g` to $`e \circ \rho g \circ e^{-1}`
({forward}`TauCeti.apply_singularHomologyMap_loopClass_of_homotopy_eq_conj`).

Singular chains with integer coefficients are defined on spaces in the lowest universe, so $`Y`
and $`E` are types in {lean}`Type`.

## Main declarations

* {forward}`TauCeti.torusFamilyMarking`: the marking
  $`H_1(T_y; \mathbb{Z}) \simeq_{\mathbb{Z}} \Lambda` of the fibre over $`y`.
* {forward}`TauCeti.torusFamilyMarking_loopClass`: the marking of a loop is its period displacement.
* {forward}`TauCeti.torusFamilyMarking_singularHomologyMap`: compatibility with the identification
  of the fibre with $`E / \operatorname{range}(P y)`.
* {forward}`TauCeti.torusFamilyMarking_loopClass_eq_of_homotopy`: freely homotopic loops in two
  fibres have the same marking.
* {forward}`TauCeti.torusFamilyMarking_singularHomologyMap_of_affine`: naturality of the marking in
  maps of fibres induced by affine maps of $`E`.
* {forward}`TauCeti.torusFamilyMarking_singularHomologyMap_affineMap`: equivariance of the marking
  under an affine action, which acts on it through $`\rho`.
* {forward}`TauCeti.torusFamilyMarking_singularHomologyMap_loopClass_of_homotopy`: the monodromy of
  an affine action on the marking.
* {forward}`TauCeti.torusFamilyPeriodLoop`: the loop $`t \mapsto [y, t \cdot P y l]`, marked by
  $`l`.
* {forward}`TauCeti.IsFlatTorusFamilyMarking`: markings which agree on freely homotopic loops.
* {forward}`TauCeti.isFlatTorusFamilyMarking_iff`: over a path-connected base, the flat markings are
  the canonical marking followed by a unique automorphism of $`\Lambda`.
* {forward}`TauCeti.apply_singularHomologyMap_loopClass_of_homotopy_eq_conj`: changing the marking
  by an automorphism of $`\Lambda` conjugates the monodromy.

## References

* Christina Birkenhake and Herbert Lange, _Complex Abelian Varieties_, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 1, Section 1.1 and
  Chapter 8 (families of complex tori given by period matrices).
* A. Hatcher, _Algebraic Topology_, Proposition 1.30 (homotopy lifting) and Proposition 1.34
  (uniqueness of lifts).
-/

public section

noncomputable section

open Function unitInterval TauCeti.HurewiczOne

namespace TauCeti

section Marking

variable {Y E : Type} [TopologicalSpace Y] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [SimplyConnectedSpace E] {Λ : Type*} [AddCommGroup Λ]
  (P : Y → Λ →ₗ[ℤ] E) [∀ y, DiscreteTopology (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y)) (y : Y)

/-- The *canonical marking* of the fibre over {lean}`y` of a period family: the identification
$`H_1(T_y; \mathbb{Z}) \simeq_{\mathbb{Z}} \Lambda` of the first integral homology of the torus
$`T_y` over {lean}`y` with the lattice {lean}`Λ`. It identifies the fibre with
$`E / \operatorname{range}(P y)`, applies {name}`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`,
and pulls the period back along the injective map {lean}`P y`. The class of a loop goes to its
period displacement ({forward}`TauCeti.torusFamilyMarking_loopClass`). -/
def torusFamilyMarking :
    letI := periodAddAction P
    ((singularChains ℤ).obj (TopCat.of
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1
      ≃ₗ[ℤ] Λ :=
  letI := periodAddAction P
  (LinearMap.range (P y)).toAddSubgroup.firstHomologyEquivOfHomeomorph
      (torusFamilyFiberHomeomorph P y hcont) ≪≫ₗ
    (LinearEquiv.ofInjective (P y) (hinj y)).symm

/-- The canonical marking moves a class to $`E / \operatorname{range}(P y)` along the inverse fibre
homeomorphism, identifies it with a period there, and takes the corresponding element of {lean}`Λ`.
-/
theorem torusFamilyMarking_apply
    (c : letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1) :
    torusFamilyMarking P hcont hinj y c =
      (LinearEquiv.ofInjective (P y) (hinj y)).symm
        ((LinearMap.range (P y)).toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
          (ContinuousMap.singularHomologyMap ℤ 1
            (torusFamilyFiberHomeomorph P y hcont).symm.toContinuousMap c)) := by
  rw [torusFamilyMarking, LinearEquiv.trans_apply]
  exact congrArg _ (AddSubgroup.firstHomologyEquivOfHomeomorph_apply _ _ c)

/-- The inverse of the canonical marking sends {lean}`l` to the class corresponding to the period
{lean}`P y l`, carried into the fibre by the fibre homeomorphism. -/
theorem torusFamilyMarking_symm_apply (l : Λ) :
    (torusFamilyMarking P hcont hinj y).symm l =
      ContinuousMap.singularHomologyMap ℤ 1 (torusFamilyFiberHomeomorph P y hcont).toContinuousMap
        ((LinearMap.range (P y)).toAddSubgroup.orbitRelQuotientFirstHomologyEquiv.symm
          (LinearEquiv.ofInjective (P y) (hinj y) l)) := by
  rw [torusFamilyMarking, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
  exact AddSubgroup.firstHomologyEquivOfHomeomorph_symm_apply _ _ _

/-- The period of the marking of a class is the period that
{name}`AddSubgroup.firstHomologyEquivOfHomeomorph` attaches to it through the fibre homeomorphism.
-/
private theorem period_torusFamilyMarking
    (c : letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1) :
    P y (torusFamilyMarking P hcont hinj y c) =
      (LinearMap.range (P y)).toAddSubgroup.firstHomologyEquivOfHomeomorph
        (torusFamilyFiberHomeomorph P y hcont) c := by
  rw [torusFamilyMarking, LinearEquiv.trans_apply, ← LinearEquiv.ofInjective_apply (h := hinj y),
    LinearEquiv.apply_symm_apply]

/-- *Compatibility with the fibre identification.* Transported to the fibre over {lean}`y` by
{name}`TauCeti.torusFamilyFiberHomeomorph`, a class of
$`H_1(E / \operatorname{range}(P y); \mathbb{Z})` is marked by the element of {lean}`Λ` whose period
is the one given by {name}`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`. -/
@[simp]
theorem torusFamilyMarking_singularHomologyMap
    (c : ((singularChains ℤ).obj (TopCat.of
      (AddAction.orbitRel.Quotient (LinearMap.range (P y)) E))).homology 1) :
    P y (torusFamilyMarking P hcont hinj y (ContinuousMap.singularHomologyMap ℤ 1
      (torusFamilyFiberHomeomorph P y hcont).toContinuousMap c)) =
      ((LinearMap.range (P y)).toAddSubgroup.orbitRelQuotientFirstHomologyEquiv c : E) := by
  let _ := periodAddAction P
  rw [period_torusFamilyMarking, AddSubgroup.firstHomologyEquivOfHomeomorph_singularHomologyMap]

/-- *Period displacement.* Let {lean}`γ` be a loop in the fibre over {lean}`y`, written
$`\gamma t = [y, \Gamma t]` for a continuous $`\Gamma : I \to E`. Its class is marked by the element
of {lean}`Λ` whose period at {lean}`y` is the displacement {lean}`Γ 1 - Γ 0`. -/
theorem torusFamilyMarking_loopClass
    {z : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y}}
    (γ : Path z z) (Γ : C(I, E))
    (hΓ : letI := periodAddAction P
      ∀ t, (γ t : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y, Γ t)) :
    P y (torusFamilyMarking P hcont hinj y (H₁AddEquivHomology ℤ _ (loopClass ℤ γ))) =
      Γ 1 - Γ 0 := by
  let _ := periodAddAction P
  rw [period_torusFamilyMarking]
  refine AddSubgroup.firstHomologyEquivOfHomeomorph_loopClass _ _ γ Γ fun t ↦ Subtype.ext ?_
  rw [hΓ]
  -- The orbit space of `(LinearMap.range (P y)).toAddSubgroup` used by the homology equivalence
  -- is definitionally that of the submodule `LinearMap.range (P y)` used by the fibre map.
  exact congrArg Subtype.val (torusFamilyFiberHomeomorph_mk P y hcont (Γ t))

end Marking

section Naturality

variable {Y E : Type} [TopologicalSpace Y] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [SimplyConnectedSpace E] {Λ : Type*} [AddCommGroup Λ]
  (P : Y → Λ →ₗ[ℤ] E) [∀ y, DiscreteTopology (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y))

include hcont in
/-- Every first homology class of the fibre over {lean}`y` is the class of a loop
$`t \mapsto [y, \Gamma t]` for a continuous $`\Gamma : I \to E`: by the Hurewicz theorem it is the
class of a loop in $`E / \operatorname{range}(P y)`, which lifts to {lean}`E` through the orbit
projection, a covering map. -/
private theorem exists_loopClass_eq (y : Y)
    (c : letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1) :
    letI := periodAddAction P
    ∃ (z : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})
      (γ : Path z z) (Γ : C(I, E)),
      (∀ t, (γ t : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y, Γ t)) ∧
        H₁AddEquivHomology ℤ _ (loopClass ℤ γ) = c := by
  let _ := periodAddAction P
  let L := (LinearMap.range (P y)).toAddSubgroup
  -- The orbit space of `L` is definitionally that of the submodule `LinearMap.range (P y)`.
  let h : AddAction.orbitRel.Quotient L E ≃ₜ
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y} :=
    torusFamilyFiberHomeomorph P y hcont
  let x : AddAction.orbitRel.Quotient L E := Quotient.mk _ 0
  obtain ⟨a, ha⟩ := (hurewiczHomologyAddEquiv (X := TopCat.of (AddAction.orbitRel.Quotient L E))
    x (.refl ℤ)).surjective (ContinuousMap.singularHomologyMap ℤ 1 h.symm.toContinuousMap c)
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective a
  -- `Group.Abelianization G` is the quotient of `G` by its commutator subgroup and
  -- `Group.Abelianization.of`
  -- is `QuotientGroup.mk'`; Mathlib states no surjectivity lemma for `Group.Abelianization.of`
  -- itself.
  obtain ⟨a, rfl⟩ : ∃ a', Group.Abelianization.of a' = a := QuotientGroup.mk'_surjective _ a
  obtain ⟨a, rfl⟩ : ∃ p, FundamentalGroup.fromPath p = a := ⟨a.toPath, rfl⟩
  induction a using Path.Homotopic.Quotient.ind with | mk γ =>
  rw [hurewiczHomologyAddEquiv_ofMul_of_mk] at ha
  have cov := L.isAddQuotientCoveringMap_quotientMk.isCoveringMap
  let Γ := cov.liftPath γ.toContinuousMap 0 γ.source
  refine ⟨h x, γ.map h.continuous, Γ, fun t ↦ ?_, ?_⟩
  · have hΓt : (Quotient.mk _ (Γ t) : AddAction.orbitRel.Quotient L E) = γ t :=
      congr_fun (cov.liftPath_lifts γ.toContinuousMap 0 γ.source) t
    rw [Path.map_coe, Function.comp_apply, ← hΓt]
    exact congrArg Subtype.val (torusFamilyFiberHomeomorph_mk P y hcont (Γ t))
  · have hc : ContinuousMap.singularHomologyMap ℤ 1
        h.toContinuousMap (ContinuousMap.singularHomologyMap ℤ 1 h.symm.toContinuousMap c) = c := by
      rw [← ContinuousMap.singularHomologyMap_comp, Homeomorph.toContinuousMap_comp_symm,
        ContinuousMap.singularHomologyMap_id]
    rw [← hc, ← ha]
    exact (ContinuousMap.singularHomologyMap_loopClass (.ofClass h) γ).symm

/-- *Naturality of the canonical marking under affine maps of fibres.* Let {lean}`φ` be a continuous
map from the fibre over {lean}`y` to the fibre over {lean}`y'` induced by an affine map of
{lean}`E`, so that {lean}`φ` sends $`[y, v]` to $`[y', A v + \beta]` for a continuous additive map
{lean}`A : E →+ E` and a vector $`\beta : E`. Then {lean}`φ` acts on markings through {lean}`A`: the
period at {lean}`y'` of the marking of $`\varphi_* c` is the image under {lean}`A` of the period at
{lean}`y` of the marking of {lean}`c`. The translation part {lean}`β` does not contribute. -/
theorem torusFamilyMarking_singularHomologyMap_of_affine {y y' : Y}
    (φ : letI := periodAddAction P
      C({z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y},
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y'}))
    (A : E →+ E) (hA : Continuous A) (β : E)
    (hφ : letI := periodAddAction P
      ∀ (x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y}) (v : E),
        (x : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y, v) →
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y', A v + β))
    (c : letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1) :
    P y' (torusFamilyMarking P hcont hinj y' (ContinuousMap.singularHomologyMap ℤ 1 φ c)) =
      A (P y (torusFamilyMarking P hcont hinj y c)) := by
  obtain ⟨z, γ, Γ, hΓ, rfl⟩ := exists_loopClass_eq P hcont y c
  let Γ' : C(I, E) := ⟨fun t ↦ A (Γ t) + β, (hA.comp Γ.continuous).add continuous_const⟩
  rw [ContinuousMap.singularHomologyMap_loopClass,
    torusFamilyMarking_loopClass P hcont hinj y γ Γ hΓ,
    torusFamilyMarking_loopClass P hcont hinj y' _ Γ' fun t ↦ hφ _ _ (hΓ t)]
  simp only [Γ', ContinuousMap.coe_mk, map_sub]
  abel

variable {Γ : Type*} [Monoid Γ] [MulAction Γ Y] (R : Γ → Y → E →+ E)
  (ρ : Representation ℤ Γ Λ) (hP : ∀ (g : Γ) (y : Y) (l : Λ), P (g • y) (ρ g l) = R g y (P y l))
  (b : Γ → Y → letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E))
  (hb : ∀ (g : Γ) (y : Y), torusFamilyProjection P (b g y) = g • y)

omit [IsTopologicalAddGroup E] [SimplyConnectedSpace E]
  [∀ y, DiscreteTopology (LinearMap.range (P y))] in
/-- *Fibre restrictions of an affine action.* Let {lean}`φ` be a continuous map from the fibre over
{lean}`y` to the fibre over {lean}`y'` that agrees with the affine map
$`[y, v] \mapsto R g y v + b g y` of {lean}`g` ({name}`TauCeti.torusFamilyAffineMap`). Then
$`y' = g \cdot y`, and for some vector $`\beta : E` representing the translation part, {lean}`φ`
sends $`[y, v]` to $`[y', R g y v + \beta]`. -/
theorem exists_torusFamilyFiber_eq_mk_of_affineMap {g : Γ} {y y' : Y}
    (φ : letI := periodAddAction P
      C({z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y},
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y'}))
    (hφ : letI := periodAddAction P
      ∀ x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y},
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = torusFamilyAffineMap R P ρ hP b hb g x) :
    letI := periodAddAction P
    y' = g • y ∧ ∃ β : E,
      ∀ (x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y}) (v : E),
        (x : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y, v) →
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y', R g y v + β) := by
  let _ := periodAddAction P
  -- The target fibre is the fibre over `g • y`, as `φ` sends `[y, 0]` there.
  have hy' : y' = g • y := by
    have : torusFamilyProjection P
        (φ ⟨Quotient.mk _ (y, 0), torusFamilyProjection_mk P (y, 0)⟩ : _) = y' := (φ _).property
    rwa [hφ, torusFamilyProjection_affineMap, torusFamilyProjection_mk, eq_comm] at this
  subst hy'
  -- A representative of `b g y` lies over `g • y`, by `hb`.
  obtain ⟨⟨y₁, β⟩, hβ⟩ := Quotient.exists_rep (b g y)
  have hy₁ := congrArg (torusFamilyProjection P) hβ
  rw [torusFamilyProjection_mk, hb] at hy₁
  obtain rfl : y₁ = g • y := hy₁
  exact ⟨rfl, β, fun x v hx ↦ by rw [hφ, hx, torusFamilyAffineMap_mk_of_eq R P ρ hP b hb hβ.symm]⟩

/-- *Equivariance of the canonical marking.* Let {lean}`g` act on the family of tori by the affine
map $`[y, v] \mapsto R g y v + b g y` ({name}`TauCeti.torusFamilyAffineMap`), with {lean}`R g y`
continuous, and let {lean}`φ` be its restriction to a continuous map from the fibre over {lean}`y`
to the fibre over {lean}`y'` (so that $`y' = g \cdot y`). Then {lean}`φ` acts on markings by
{lean}`ρ g`: the marking of $`\varphi_* c` at {lean}`y'` is {lean}`ρ g` applied to the marking of
{lean}`c` at {lean}`y`. -/
theorem torusFamilyMarking_singularHomologyMap_affineMap {g : Γ} {y y' : Y}
    (φ : letI := periodAddAction P
      C({z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y},
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y'}))
    (hφ : letI := periodAddAction P
      ∀ x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y},
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = torusFamilyAffineMap R P ρ hP b hb g x)
    (hR : Continuous (R g y))
    (c : letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1) :
    torusFamilyMarking P hcont hinj y' (ContinuousMap.singularHomologyMap ℤ 1 φ c) =
      ρ g (torusFamilyMarking P hcont hinj y c) := by
  obtain ⟨rfl, β, hβ⟩ := exists_torusFamilyFiber_eq_mk_of_affineMap P R ρ hP b hb φ hφ
  refine hinj (g • y) ?_
  rw [torusFamilyMarking_singularHomologyMap_of_affine P hcont hinj φ (R g y) hR β hβ, hP]

end Naturality

section Monodromy

variable {Y E : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Type*} [AddCommGroup Λ]
  (P : Y → Λ →ₗ[ℤ] E) [∀ y, DiscreteTopology (LinearMap.range (P y))]
  [∀ y, IsZLattice ℝ (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y))

/-- *Trivial monodromy of the canonical marking.* Let {lean}`γ₀` and {lean}`γ₁` be loops in the
fibres over {lean}`y₀` and {lean}`y₁`, and let $`H : I \times I \to (Y \times E)/\Lambda` be a free
homotopy between them in the total space: $`H (\cdot, 0) = \gamma_0`, $`H (\cdot, 1) = \gamma_1`,
and each $`H (\cdot, s)` is a loop. Then {lean}`γ₀` and {lean}`γ₁` have the same marking. The
intermediate loops $`H (\cdot, s)` need not lie in single fibres; when they do, this says that
carrying a loop along a path in the base does not change its marking. -/
theorem torusFamilyMarking_loopClass_eq_of_homotopy {y₀ y₁ : Y}
    {z₀ : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀}}
    {z₁ : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁}}
    (γ₀ : Path z₀ z₀) (γ₁ : Path z₁ z₁)
    (H : letI := periodAddAction P; C(I × I, AddAction.orbitRel.Quotient Λ (Y × E)))
    (hH : ∀ s, H (0, s) = H (1, s)) (h₀ : ∀ t, (γ₀ t : _) = H (t, 0))
    (h₁ : ∀ t, (γ₁ t : _) = H (t, 1)) :
    torusFamilyMarking P hcont hinj y₀ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₀)) =
      torusFamilyMarking P hcont hinj y₁ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₁)) := by
  let _ := periodAddAction P
  have _ := continuousConstVAdd_periodAddAction P hcont
  have _ := properlyDiscontinuousVAdd_periodAddAction P hcont hinj
  have _ := isCancelVAdd_periodAddAction P hinj
  have cov : IsCoveringMap (Quotient.mk (AddAction.orbitRel Λ (Y × E))) :=
    isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd.isCoveringMap
  -- Lift the path `s ↦ H (0, s)` of base points of the loops, then the whole family of loops.
  let c : C(I, AddAction.orbitRel.Quotient Λ (Y × E)) :=
    H.comp ((ContinuousMap.const I 0).prodMk (ContinuousMap.id I))
  obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep (c 0)
  let c' := cov.liftPath c p₀ hp₀.symm
  have hc' : ∀ s, H (0, s) = Quotient.mk _ (c' s) := fun s ↦
    (congr_fun (cov.liftPath_lifts c p₀ hp₀.symm) s).symm
  let H' := cov.liftHomotopy H c' hc'
  have hH' : ∀ t s, Quotient.mk _ (H' (t, s)) = H (t, s) := fun t s ↦
    congr_fun (cov.liftHomotopy_lifts H c' hc') (t, s)
  -- The lifts of the loops `γ₀` and `γ₁` lie over `y₀` and `y₁`.
  have hy : ∀ {y : Y} {z} (γ : Path z z) (s : I),
      (∀ t, ((γ t : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y}) :
        AddAction.orbitRel.Quotient Λ (Y × E)) = H (t, s)) → ∀ t, (H' (t, s)).1 = y := by
    intro y z γ s hγ t
    rw [← torusFamilyProjection_mk P, hH', ← hγ]
    exact (γ t).property
  let Γ : I → C(I, E) := fun s ↦
    ContinuousMap.snd.comp (H'.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I s)))
  have hΓ : ∀ {y : Y} {z} (γ : Path z z) (s : I),
      (∀ t, ((γ t : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y}) :
        AddAction.orbitRel.Quotient Λ (Y × E)) = H (t, s)) →
      ∀ t, (γ t : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y, Γ s t) := by
    intro y z γ s hγ t
    -- `Γ s t` is the second coordinate of `H' (t, s)`.
    rw [hγ, ← hH', ← hy γ s hγ t]
    rfl
  have hΓ₀ := torusFamilyMarking_loopClass P hcont hinj y₀ γ₀ (Γ 0) (hΓ γ₀ 0 h₀)
  have hΓ₁ := torusFamilyMarking_loopClass P hcont hinj y₁ γ₁ (Γ 1) (hΓ γ₁ 1 h₁)
  set l := torusFamilyMarking P hcont hinj y₀ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₀))
  -- By uniqueness of lifts of `s ↦ H (0, s) = H (1, s)`, translating the start points of the
  -- lifted loops by `l` gives their end points, since this holds at `s = 0`.
  have key : (fun s ↦ H' (1, s)) = fun s ↦ l +ᵥ H' (0, s) := by
    refine cov.eq_of_comp_eq (H'.continuous.comp (Continuous.prodMk_right 1))
      ((continuous_const_vadd l).comp (H'.continuous.comp (Continuous.prodMk_right 0)))
      (funext fun s ↦ ?_) 0 ?_
    · simp only [Function.comp_apply]
      rw [hH', Quotient.sound (AddAction.mem_orbit (H' (0, s)) l), hH', hH]
    · refine Prod.ext ?_ ?_ <;> simp only [periodAddAction_vadd, hy γ₀ 0 h₀ 1, hy γ₀ 0 h₀ 0, hΓ₀]
      exact (add_sub_cancel _ _).symm
  refine hinj y₁ ?_
  rw [hΓ₁]
  have h := congrArg Prod.snd (congr_fun key 1)
  simp only [periodAddAction_vadd, hy γ₁ 1 h₁ 0] at h
  exact eq_sub_of_add_eq' h.symm

variable {Γ : Type*} [Monoid Γ] [MulAction Γ Y] (R : Γ → Y → E →+ E)
  (ρ : Representation ℤ Γ Λ) (hP : ∀ (g : Γ) (y : Y) (l : Λ), P (g • y) (ρ g l) = R g y (P y l))
  (b : Γ → Y → letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E))
  (hb : ∀ (g : Γ) (y : Y), torusFamilyProjection P (b g y) = g • y)

/-- *Monodromy of an affine action.* Let a loop {lean}`γ₀` in the fibre over {lean}`y₀` be carried
by a free homotopy {lean}`H` in the total space to a loop {lean}`γ₁` in the fibre over {lean}`y₁`,
and identify the fibre over {lean}`y₁` back with the fibre over {lean}`y₀` by the affine map of
{lean}`g` ({name}`TauCeti.torusFamilyAffineMap`), so that $`g \cdot y_1 = y_0`, through its
restriction {lean}`φ`. Then the transported loop $`\varphi \circ \gamma_1` is marked by {lean}`ρ g`
applied to the marking of {lean}`γ₀`.

For a group {lean}`Γ` and a loop over {lean}`y₀` carried by a free homotopy to a loop over
$`h \cdot y_0`, the inverse action $`g = h^{-1}` identifies the end fibre with the starting one, so
the transport on the marking is $`\rho h^{-1}`; equivalently, a loop carried by a free homotopy to a
loop over $`g^{-1} \cdot y_0` and then moved by the action of {lean}`g` has monodromy {lean}`ρ g`.
-/
theorem torusFamilyMarking_singularHomologyMap_loopClass_of_homotopy {g : Γ} {y₀ y₁ : Y}
    {z₀ : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀}}
    {z₁ : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁}}
    (γ₀ : Path z₀ z₀) (γ₁ : Path z₁ z₁)
    (H : letI := periodAddAction P; C(I × I, AddAction.orbitRel.Quotient Λ (Y × E)))
    (hH : ∀ s, H (0, s) = H (1, s)) (h₀ : ∀ t, (γ₀ t : _) = H (t, 0))
    (h₁ : ∀ t, (γ₁ t : _) = H (t, 1))
    (φ : letI := periodAddAction P
      C({z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁},
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀}))
    (hφ : letI := periodAddAction P
      ∀ x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁},
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = torusFamilyAffineMap R P ρ hP b hb g x)
    (hR : Continuous (R g y₁)) :
    torusFamilyMarking P hcont hinj y₀
        (ContinuousMap.singularHomologyMap ℤ 1 φ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₁))) =
      ρ g (torusFamilyMarking P hcont hinj y₀ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₀))) := by
  rw [torusFamilyMarking_singularHomologyMap_affineMap P hcont hinj R ρ hP b hb φ hφ hR,
    torusFamilyMarking_loopClass_eq_of_homotopy P hcont hinj γ₀ γ₁ H hH h₀ h₁]

end Monodromy

section PeriodLoop

variable {Y E : Type} [TopologicalSpace Y] [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
  [ContinuousSMul ℝ E] {Λ : Type*} [AddCommGroup Λ] (P : Y → Λ →ₗ[ℤ] E)

/-- The *period loop* of $`l : \Lambda` in the fibre over {lean}`y`: the loop
$`t \mapsto [y, t \cdot P y l]`, based at $`[y, 0]`, which closes up because {lean}`P y l` is a
period at {lean}`y`. Its marking is {lean}`l` ({forward}`TauCeti.torusFamilyMarking_periodLoop`). -/
def torusFamilyPeriodLoop (y : Y) (l : Λ) :
    letI := periodAddAction P
    Path (⟨Quotient.mk _ (y, 0), torusFamilyProjection_mk P (y, 0)⟩ :
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})
      ⟨Quotient.mk _ (y, 0), torusFamilyProjection_mk P (y, 0)⟩ :=
  letI := periodAddAction P
  { toFun t := ⟨Quotient.mk _ (y, (t : ℝ) • P y l), torusFamilyProjection_mk P _⟩
    continuous_toFun := (continuous_quotient_mk'.comp (continuous_const.prodMk
      (continuous_subtypeVal.smul continuous_const))).subtype_mk _
    source' := by simp
    target' := by
      ext
      rw [Set.Icc.coe_one, one_smul, Quotient.eq, AddAction.orbitRel_apply,
        mem_orbit_periodAddAction_iff]
      exact ⟨rfl, by simp⟩ }

/-- The period loop at time {lean}`t` is the class of $`(y, t \cdot P y l)`. -/
theorem coe_torusFamilyPeriodLoop_apply (y : Y) (l : Λ) (t : I) :
    letI := periodAddAction P
    (torusFamilyPeriodLoop P y l t : AddAction.orbitRel.Quotient Λ (Y × E)) =
      Quotient.mk _ (y, (t : ℝ) • P y l) := (rfl)

variable [IsTopologicalAddGroup E] [SimplyConnectedSpace E]
  [∀ y, DiscreteTopology (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y))

/-- The period loop of {lean}`l` is marked by {lean}`l`: its period displacement is {lean}`P y l`.
-/
@[simp]
theorem torusFamilyMarking_periodLoop (y : Y) (l : Λ) :
    dsimp% (torusFamilyMarking P hcont hinj y
      (H₁AddEquivHomology ℤ _ (loopClass ℤ (torusFamilyPeriodLoop P y l)))) = l := by
  -- Normalize the homology carrier in the statement so this simp rule matches after simplification.
  change torusFamilyMarking P hcont hinj y
    (H₁AddEquivHomology ℤ _ (loopClass ℤ (torusFamilyPeriodLoop P y l))) = l
  refine hinj y ?_
  rw [torusFamilyMarking_loopClass P hcont hinj y _
    ⟨fun t ↦ (t : ℝ) • P y l, continuous_subtypeVal.smul continuous_const⟩
    (coe_torusFamilyPeriodLoop_apply P y l)]
  simp

/-- The inverse of the canonical marking sends {lean}`l` to the class of its period loop. -/
theorem torusFamilyMarking_symm_apply_eq_loopClass (y : Y) (l : Λ) :
    (torusFamilyMarking P hcont hinj y).symm l =
      H₁AddEquivHomology ℤ _ (loopClass ℤ (torusFamilyPeriodLoop P y l)) :=
  (LinearEquiv.symm_apply_eq _).2 (torusFamilyMarking_periodLoop P hcont hinj y l).symm

end PeriodLoop

section FlatMarking

variable {Y E : Type} [TopologicalSpace Y] [AddCommGroup E] [TopologicalSpace E]
  {Λ : Type*} [AddCommGroup Λ] (P : Y → Λ →ₗ[ℤ] E)

/-- A family of markings $`\mu y : H_1(T_y; \mathbb{Z}) \simeq_{\mathbb{Z}} \Lambda` of the fibres
of a period family is *flat* if loops in two fibres which are freely homotopic in the total space
have the same marking: for loops $`\gamma_0` over $`y_0` and $`\gamma_1` over $`y_1` and a map
$`H : I \times I \to (Y \times E)/\Lambda` with $`H (\cdot, 0) = \gamma_0`,
$`H (\cdot, 1) = \gamma_1` and each $`H (\cdot, s)` a loop,
$`\mu y_0 [\gamma_0] = \mu y_1 [\gamma_1]`.

The canonical marking is flat ({forward}`TauCeti.isFlatTorusFamilyMarking_torusFamilyMarking`), and
over a path-connected base the flat markings are exactly its composites with automorphisms of
{lean}`Λ` ({forward}`TauCeti.isFlatTorusFamilyMarking_iff`). -/
def IsFlatTorusFamilyMarking
    (μ : ∀ y : Y, letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1
        ≃ₗ[ℤ] Λ) : Prop :=
  letI := periodAddAction P
  ∀ ⦃y₀ y₁ : Y⦄
    ⦃z₀ : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀}⦄
    ⦃z₁ : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁}⦄
    (γ₀ : Path z₀ z₀) (γ₁ : Path z₁ z₁) (H : C(I × I, AddAction.orbitRel.Quotient Λ (Y × E))),
    (∀ s, H (0, s) = H (1, s)) → (∀ t, (γ₀ t : _) = H (t, 0)) → (∀ t, (γ₁ t : _) = H (t, 1)) →
      μ y₀ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₀)) =
        μ y₁ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₁))

variable {P}

/-- Composing a flat family of markings with an isomorphism {lean}`Λ ≃ₗ[ℤ] Λ` gives a flat family.
-/
theorem IsFlatTorusFamilyMarking.trans
    {μ : ∀ y : Y, letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1
        ≃ₗ[ℤ] Λ}
    (hμ : IsFlatTorusFamilyMarking P μ) (e : Λ ≃ₗ[ℤ] Λ) :
    IsFlatTorusFamilyMarking P fun y ↦ (μ y).trans e :=
  fun _ _ _ _ γ₀ γ₁ H hH h₀ h₁ ↦ by
    simp only [LinearEquiv.trans_apply, hμ γ₀ γ₁ H hH h₀ h₁]

variable [IsTopologicalAddGroup E] [SimplyConnectedSpace E] [Module ℝ E] [ContinuousSMul ℝ E]
  [∀ y, DiscreteTopology (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y))

/-- *A flat marking differs from the canonical one by an automorphism that is constant on each path
component.* For a flat family of markings {lean}`μ` and two points {lean}`y₀` and {lean}`y₁` joined
by a path in the base, the automorphisms $`\mu y \circ (\operatorname{torusFamilyMarking} y)^{-1}`
of {lean}`Λ` at {lean}`y₀` and {lean}`y₁` agree. -/
theorem IsFlatTorusFamilyMarking.torusFamilyMarking_symm_trans_eq
    {μ : ∀ y : Y, letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1
        ≃ₗ[ℤ] Λ}
    (hμ : IsFlatTorusFamilyMarking P μ) {y₀ y₁ : Y} (h : Joined y₀ y₁) :
    (torusFamilyMarking P hcont hinj y₀).symm.trans (μ y₀) =
      (torusFamilyMarking P hcont hinj y₁).symm.trans (μ y₁) := by
  let _ := periodAddAction P
  let p := h.somePath
  ext l
  -- The period loops of `l` over the points `p s` of the path.
  let H : C(I × I, AddAction.orbitRel.Quotient Λ (Y × E)) :=
    ⟨fun x ↦ Quotient.mk _ (p x.2, (x.1 : ℝ) • P (p x.2) l),
      continuous_quotient_mk'.comp ((p.continuous.comp continuous_snd).prodMk
        ((continuous_subtypeVal.comp continuous_fst).smul
          ((hcont l).comp (p.continuous.comp continuous_snd))))⟩
  have hH : ∀ s, H (0, s) = H (1, s) := fun s ↦ by
    simp only [H, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, zero_smul, one_smul]
    rw [Quotient.eq, AddAction.orbitRel_apply, mem_orbit_periodAddAction_iff]
    exact ⟨rfl, by simp⟩
  simp only [LinearEquiv.trans_apply, torusFamilyMarking_symm_apply_eq_loopClass]
  exact hμ _ _ H hH (fun t ↦ by simp [H, p, coe_torusFamilyPeriodLoop_apply])
    (fun t ↦ by simp [H, p, coe_torusFamilyPeriodLoop_apply])

end FlatMarking

section MarkingChange

variable {Y E : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Type*} [AddCommGroup Λ]
  (P : Y → Λ →ₗ[ℤ] E) [∀ y, DiscreteTopology (LinearMap.range (P y))]
  [∀ y, IsZLattice ℝ (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Injective (P y))

/-- The canonical marking is flat: this restates its trivial monodromy
({name}`TauCeti.torusFamilyMarking_loopClass_eq_of_homotopy`). -/
theorem isFlatTorusFamilyMarking_torusFamilyMarking :
    IsFlatTorusFamilyMarking P (torusFamilyMarking P hcont hinj) :=
  fun _ _ _ _ γ₀ γ₁ H hH h₀ h₁ ↦
    torusFamilyMarking_loopClass_eq_of_homotopy P hcont hinj γ₀ γ₁ H hH h₀ h₁

/-- *Change of marking by $`\operatorname{Aut}(\Lambda)`.* Over a path-connected base, a family of
markings $`\mu y : H_1(T_y; \mathbb{Z}) \simeq_{\mathbb{Z}} \Lambda` of the fibres is flat exactly
when it is the canonical marking followed by a single automorphism $`e` of {lean}`Λ`, and then $`e`
is unique. Thus the flat markings form a torsor under $`\operatorname{Aut}(\Lambda)`, with the
canonical marking as base point. -/
theorem isFlatTorusFamilyMarking_iff [PathConnectedSpace Y]
    {μ : ∀ y : Y, letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y})).homology 1
        ≃ₗ[ℤ] Λ} :
    IsFlatTorusFamilyMarking P μ ↔
      ∃! e : Λ ≃ₗ[ℤ] Λ, ∀ y, μ y = (torusFamilyMarking P hcont hinj y).trans e := by
  have hμe : ∀ (y : Y) (e : Λ ≃ₗ[ℤ] Λ), μ y = (torusFamilyMarking P hcont hinj y).trans e ↔
      e = (torusFamilyMarking P hcont hinj y).symm.trans (μ y) := fun y e ↦ by
    constructor
    · rintro h
      ext
      simp [h]
    · rintro rfl
      ext
      simp
  constructor
  · intro hμ
    let y₀ : Y := Classical.arbitrary Y
    refine ⟨(torusFamilyMarking P hcont hinj y₀).symm.trans (μ y₀), fun y ↦ ?_, fun e he ↦ ?_⟩
    · rw [hμe, hμ.torusFamilyMarking_symm_trans_eq hcont hinj (PathConnectedSpace.joined y₀ y)]
    · exact (hμe y₀ e).1 (he y₀)
  · rintro ⟨e, he, -⟩
    have hμ : μ = fun y ↦ (torusFamilyMarking P hcont hinj y).trans e := funext he
    exact hμ ▸ (isFlatTorusFamilyMarking_torusFamilyMarking P hcont hinj).trans e

variable {Γ : Type*} [Monoid Γ] [MulAction Γ Y] (R : Γ → Y → E →+ E)
  (ρ : Representation ℤ Γ Λ) (hP : ∀ (g : Γ) (y : Y) (l : Λ), P (g • y) (ρ g l) = R g y (P y l))
  (b : Γ → Y → letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E))
  (hb : ∀ (g : Γ) (y : Y), torusFamilyProjection P (b g y) = g • y)

/-- *Monodromy in an arbitrary marking.* In the setting of
{name}`TauCeti.torusFamilyMarking_singularHomologyMap_loopClass_of_homotopy`, mark the fibre over
{lean}`y₀` by an arbitrary $`\nu : H_1(T_{y_0}; \mathbb{Z}) \simeq_{\mathbb{Z}} \Lambda` instead of
the canonical marking. Writing {lean}`ν` as the canonical marking followed by the automorphism $`e`
of {lean}`Λ`, the monodromy {lean}`ρ g` is replaced by its conjugate $`e \circ \rho g \circ e^{-1}`.
-/
theorem apply_singularHomologyMap_loopClass_of_homotopy_eq_conj {g : Γ} {y₀ y₁ : Y}
    {z₀ : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀}}
    {z₁ : letI := periodAddAction P
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁}}
    (γ₀ : Path z₀ z₀) (γ₁ : Path z₁ z₁)
    (H : letI := periodAddAction P; C(I × I, AddAction.orbitRel.Quotient Λ (Y × E)))
    (hH : ∀ s, H (0, s) = H (1, s)) (h₀ : ∀ t, (γ₀ t : _) = H (t, 0))
    (h₁ : ∀ t, (γ₁ t : _) = H (t, 1))
    (φ : letI := periodAddAction P
      C({z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁},
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀}))
    (hφ : letI := periodAddAction P
      ∀ x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₁},
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = torusFamilyAffineMap R P ρ hP b hb g x)
    (hR : Continuous (R g y₁))
    (ν : letI := periodAddAction P
      ((singularChains ℤ).obj (TopCat.of
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y₀})).homology 1
        ≃ₗ[ℤ] Λ) :
    ν (ContinuousMap.singularHomologyMap ℤ 1 φ (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₁))) =
      ((torusFamilyMarking P hcont hinj y₀).symm.trans ν).conj (ρ g)
        (ν (H₁AddEquivHomology ℤ _ (loopClass ℤ γ₀))) := by
  have h := torusFamilyMarking_singularHomologyMap_loopClass_of_homotopy P hcont hinj R ρ hP b hb
    γ₀ γ₁ H hH h₀ h₁ φ hφ hR
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply, ← h, LinearEquiv.symm_apply_apply]

end MarkingChange

end TauCeti
