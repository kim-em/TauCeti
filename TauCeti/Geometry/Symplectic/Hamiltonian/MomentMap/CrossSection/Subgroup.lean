/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Stabilizer
public import TauCeti.Geometry.Manifold.GroupAction.Restrict
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Pullback
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Transverse
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Wall
import scripts.DocRoles

set_option doc.verso true

/-!
# Subgroup actions on symplectic cross-sections

Let a Lie group $`G` act smoothly on a manifold $`M` with a nondegenerate two-form $`\sigma` and a
coadjoint-equivariant moment map $`\mu : M \to \mathfrak{g}^*`, and let $`S` be a subspace of
$`\mathfrak{g}`. The symplectic cross-section along $`S` is

$`Y = \{x \in M \mid \mu(x) \in S^\circ, \text{ the Kirillov form of } \mu(x) \text{ is nondegenerate on } S\}`,

an embedded symplectic submanifold of dimension $`\dim M - \dim S`
({name (full := TauCeti.SmoothTwoForm.IsMomentMap.isSymplecticSubmanifoldEmbedding_coe_crossSection_kirillovOpens)}`isSymplecticSubmanifoldEmbedding_coe_crossSection_kirillovOpens`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`). This file studies the action of a
subgroup $`K` of $`G` whose adjoint action preserves $`S` on the cross-section
$`\{x \in U \mid \mu(x) \in S^\circ\}` of a $`K`-invariant set $`U`, such as
$`U = \operatorname{kirillovOpens}(S)`, which gives $`Y`, and the balanced product $`G \times_K Y`.
Unless stated otherwise, the declarations named below are in the namespace
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* *The action.* The coadjoint action of $`K` preserves $`S^\circ` and the nondegeneracy of Kirillov
  forms on $`S` ({name}`TauCeti.Lie.coadjointRepresentation_apply_mem_dualAnnihilator`,
  {name}`TauCeti.Lie.eq_zero_of_forall_coadjointRepresentation_apply_lie_eq_zero`), so $`K`
  preserves $`\operatorname{kirillovOpens}(S)`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.smul_mem_kirillovOpens)}`smul_mem_kirillovOpens`)
  and acts on the cross-section of every $`K`-invariant set
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.crossSectionMulAction)}`crossSectionMulAction`),
  smoothly for a manifold structure on $`K` with smooth inclusion when the set is open and the
  cross-section regular
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.contMDiffSMul_crossSection)}`contMDiffSMul_crossSection`),
  and by homeomorphisms of its subspace topology
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.continuousConstSMul_crossSection)}`continuousConstSMul_crossSection`).
* *The moment map.* The restriction $`y \mapsto \mu(y) \circ d\iota` of $`\mu` along the
  differential $`d\iota` of the inclusion $`\iota : K \to G` is a coadjoint-equivariant moment map
  of the action of $`K` on the cross-section $`Y` with the restricted form $`\sigma|_Y`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isEquivariantMomentMap_crossSection)}`isEquivariantMomentMap_crossSection`).
* *The balanced product.* If $`\dim K + \dim S = \dim G`, the action map $`[g, y] \mapsto g \cdot y`
  from $`G \times_K Y` to $`M` is a local diffeomorphism
  ({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isLocalDiffeomorph_liftRightTranslation_crossSection)}`isLocalDiffeomorph_liftRightTranslation_crossSection`,
  proved for any smooth action of a closed subgroup on a regular cross-section in
  {module}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Transverse`).

*Cross-sections at a point of $`\mathfrak{g}`.* For an {name}`TauCeti.Lie.Ad`-invariant form $`B`
with trivial left radical and $`p \in \mathfrak{g}`, the coadjoint stabilizer $`G_p` of $`B(p)` is
the adjoint stabilizer of $`p`
({name}`TauCeti.Lie.stabilizer_coadjointRepresentation_eq_stabilizer_adjointRepresentation`), so it
preserves the image $`\mathfrak{m}_p = [p, \mathfrak{g}]` of $`\operatorname{ad}(p)`
({name}`TauCeti.Lie.forall_adjointContinuousLinearMap_mem_range_ad`). Its Lie algebra is the
centralizer $`\ker(\operatorname{ad}(p))` of $`p`, so $`\dim G_p + \dim \mathfrak{m}_p = \dim G` for
every embedded Lie subgroup structure on $`G_p` ({name}`TauCeti.Lie.finrank_add_finrank_range_ad`).
Hence $`G_p` acts on the cross-section $`Y_p` along $`\mathfrak{m}_p`, with moment map the
restriction of $`\mu` to the Lie algebra of $`G_p`, and $`G \times_{G_p} Y_p \to M` is a local
diffeomorphism
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad)}`isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad`).

For a maximal torus of a compact connected group, a root-plane decomposition
$`\mathfrak{g} = t + \Sigma P_i` and $`p` in a closed Weyl chamber, the symplectic cross-section at
$`p` of Guillemin–Sternberg is the cross-section along the sum $`\bigsqcup_{i \in s} P_i` of the
root planes of the roots $`\alpha_i` with $`\alpha_i(p) \ne 0`. It contains the fibres of $`\mu`
over the open star of $`p`
({name (full := TauCeti.SmoothTwoForm.IsMomentMap.mem_kirillovOpens_and_apply_mem_dualAnnihilator_of_apply_eq)}`mem_kirillovOpens_and_apply_mem_dualAnnihilator_of_apply_eq`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`), and two points of these fibres in one
$`G`-orbit differ by an element of $`G_p`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection")}`TauCeti.IsRootPlaneDecomposition.inv_mul_mem_stabilizer_of_smul_eq_smul`).
That sum of root planes is $`\mathfrak{m}_p`
({name}`TauCeti.IsRootPlaneDecomposition.range_ad_eq_biSup`), so these fibres lie in $`Y_p`
({name (full := TauCeti.SmoothTwoForm.IsMomentMap.mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq)}`mem_kirillovOpens_range_ad_and_apply_mem_dualAnnihilator_of_apply_eq`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`). The resulting identification of
$`G \times_{G_p} Y_p^+` with the part of $`M` over the open star of $`p`, where $`Y_p^+` is the set
of points of $`Y_p` that some $`k \in G_p` carries over the part of the closed chamber in the open
star of $`p`, is in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Wall`.

## Main definitions

* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.crossSectionMulAction)}`crossSectionMulAction`:
  the action of $`K` on the cross-section of a $`K`-invariant set.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.crossSectionSubtypeVal)}`crossSectionSubtypeVal`:
  the inclusion of the cross-section into $`M`, as a $`K`-equivariant map.

## Main results

* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.smul_mem_kirillovOpens)}`smul_mem_kirillovOpens`:
  $`K` preserves the Kirillov locus along $`S`.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.contMDiffSMul_crossSection)}`contMDiffSMul_crossSection`:
  $`K` acts smoothly on the cross-section.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.continuousConstSMul_crossSection)}`continuousConstSMul_crossSection`:
  $`K` acts on the cross-section by homeomorphisms.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isEquivariantMomentMap_crossSection)}`isEquivariantMomentMap_crossSection`:
  the cross-section is a Hamiltonian $`K`-space.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad)}`isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad`:
  $`G \times_{G_p} Y_p \to M` is a local diffeomorphism.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isOpenMap_liftRightTranslation_crossSection_range_ad)}`isOpenMap_liftRightTranslation_crossSection_range_ad`:
  $`G \times_{G_p} Y_p \to M` is an open map.

## References

* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping, II_, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, _Nonabelian convexity by symplectic cuts_,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015) (cross-sections over the faces of
  the chamber).
-/

public section

noncomputable section

open Module (Dual finrank)
open Function
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {S : Submodule ℝ (GroupLieAlgebra I G)}

namespace SmoothTwoForm.IsEquivariantMomentMap

open Lie BalancedProduct

variable [CompleteSpace E] {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [CompleteSpace E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M}
  {μ : M → Dual ℝ (GroupLieAlgebra I G)} (h : σ.IsEquivariantMomentMap μ) {K : Subgroup G}
  (hK : ∀ g ∈ K, ∀ Z ∈ S, adjointContinuousLinearMap (I := I) g Z ∈ S)

/-! ### The action of $`K` on the cross-section -/

section Action

include h hK

omit [FiniteDimensional ℝ E] in
/-- If the adjoint action of {lean}`K` preserves {lean}`S`, then {lean}`K` preserves the level
$`\mu^{-1}(S^\circ)`. -/
theorem apply_smul_mem_dualAnnihilator {g : G} (hg : g ∈ K) {x : M}
    (hx : μ x ∈ S.dualAnnihilator) : μ (g • x) ∈ S.dualAnnihilator := by
  rw [h.apply_smul]
  exact coadjointRepresentation_apply_mem_dualAnnihilator (hK _ (K.inv_mem hg)) hx

/-- If the adjoint action of {lean}`K` preserves {lean}`S`, then {lean}`K` preserves the Kirillov
locus along {lean}`S`. -/
theorem smul_mem_kirillovOpens : ∀ g ∈ K, ∀ x ∈ h.kirillovOpens S, g • x ∈ h.kirillovOpens S := by
  intro g hg x hx
  rw [IsMomentMap.mem_kirillovOpens] at hx ⊢
  intro Z hZ h0
  rw [h.apply_smul] at h0
  exact eq_zero_of_forall_coadjointRepresentation_apply_lie_eq_zero (hK _ hg)
    (hK _ (K.inv_mem hg)) hx hZ h0

omit [FiniteDimensional ℝ E] in
/-- *The action of {lean}`K` on a cross-section.* If the adjoint action of {lean}`K` preserves
{lean}`S` and the set {lean}`U` is {lean}`K`-invariant, then {lean}`K` acts on the cross-section
$`\{x \in U \mid \mu(x) \in S^\circ\}` by $`g \cdot y = (g : G) \cdot y`. For
$`U = \operatorname{kirillovOpens}(S)` the set {lean}`U` is {lean}`K`-invariant by
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.smul_mem_kirillovOpens`. -/
@[instance_reducible]
def crossSectionMulAction (U : Set M) (hU : ∀ g ∈ K, ∀ x ∈ U, g • x ∈ U) :
    MulAction K {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} where
  smul g y := ⟨(g : G) • (y : M), hU g g.property y y.property.1,
    h.apply_smul_mem_dualAnnihilator hK g.property y.property.2⟩
  one_smul y := Subtype.ext (one_smul G (y : M))
  mul_smul g g' y := Subtype.ext (mul_smul (g : G) (g' : G) (y : M))

variable (U : Set M) (hU : ∀ g ∈ K, ∀ x ∈ U, g • x ∈ U)

omit [FiniteDimensional ℝ E] in
/-- {lean}`K` acts on the cross-section as it acts on {lean}`M`. -/
@[simp]
theorem coe_smul_crossSection (g : K) (y : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}) :
    letI := h.crossSectionMulAction hK U hU
    ((g • y : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator}) : M) = (g : G) • (y : M) :=
  (rfl)

omit [FiniteDimensional ℝ E] in
/-- *The inclusion of a cross-section* $`\{x \in U \mid \mu(x) \in S^\circ\}` into {lean}`M`, as a
map equivariant along the inclusion $`K \to G` for the action
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.crossSectionMulAction`. -/
def crossSectionSubtypeVal :
    letI := h.crossSectionMulAction hK U hU
    {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} →ₑ[((↑) : K → G)] M :=
  letI := h.crossSectionMulAction hK U hU
  { toFun := Subtype.val
    map_smul' := h.coe_smul_crossSection hK U hU }

omit [FiniteDimensional ℝ E] in
/-- The inclusion of a cross-section is {name}`Subtype.val`. -/
@[simp]
theorem coe_crossSectionSubtypeVal : ⇑(h.crossSectionSubtypeVal hK U hU) = Subtype.val :=
  (rfl)

omit [FiniteDimensional ℝ E] in
/-- {lean}`K` acts on the cross-section $`\{x \in U \mid \mu(x) \in S^\circ\}`, with its subspace
topology, by homeomorphisms, since {lean}`G` acts continuously on {lean}`M`. -/
theorem continuousConstSMul_crossSection :
    letI := h.crossSectionMulAction hK U hU
    ContinuousConstSMul K {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} := by
  let _ := h.crossSectionMulAction hK U hU
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
  exact ⟨fun k ↦ continuous_induced_rng.2 (by
    simpa only [Function.comp_def, coe_smul_crossSection]
      using (continuous_const_smul (k : G)).comp continuous_subtypeVal)⟩

end Action

/-! ### The Hamiltonian action of $`K` on the cross-section -/

section Hamiltonian

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] {n : ℕ}

omit [I'.Boundaryless] in
/-- The cross-section $`\{x \in \operatorname{kirillovOpens}(S) \mid \mu(x) \in S^\circ\}` is
regular: $`v \mapsto d\mu_x(v)|_S` is surjective at each of its points, so it carries the
submanifold structure {name}`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`. -/
theorem forall_surjective_dualRestrict_comp_differential_kirillovOpens (hσ : σ.IsNondegenerate) :
    ∀ x ∈ h.kirillovOpens S, μ x ∈ S.dualAnnihilator →
      Surjective (S.dualRestrict ∘ₗ h.differential x) :=
  h.toIsMomentMap.forall_surjective_dualRestrict_comp_differential hσ
    (fun x _ _ ↦ h.momentCocycle_eq_zero x) fun _ hx _ ↦ IsMomentMap.mem_kirillovOpens _ |>.1 hx

variable (U : TopologicalSpace.Opens M) (hU : ∀ g ∈ K, ∀ x ∈ U, g • x ∈ U)
  (hreg : ∀ x ∈ U, μ x ∈ S.dualAnnihilator → Surjective (S.dualRestrict ∘ₗ h.differential x))
  (hn : finrank ℝ E' - finrank ℝ S = n)
  {F HF : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ F HF} [ChartedSpace HF K] (hKs : ContMDiff IF I ∞ (Subtype.val : K → G))

include hKs in
/-- *{lean}`K` acts smoothly on the cross-section.* For a manifold structure on {lean}`K` whose
inclusion into {lean}`G` is smooth, such as an embedded Lie subgroup structure, and the submanifold
structure of the regular cross-section $`\{x \in U \mid \mu(x) \in S^\circ\}` of a
{lean}`K`-invariant open set {lean}`U`, the action of {lean}`K` on the cross-section is smooth. -/
theorem contMDiffSMul_crossSection :
    letI := h.crossSectionChartedSpace hreg hn
    letI := h.crossSectionMulAction hK U hU
    ContMDiffSMul IF 𝓘(ℝ, Fin n → ℝ) ∞ K {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} :=
  letI := h.crossSectionChartedSpace hreg hn
  letI := h.crossSectionMulAction hK U hU
  (h.isSmoothEmbedding_coe_crossSection hreg hn).contMDiffSMul hKs fun _ _ ↦ rfl

include hKs in
/-- *The cross-section is a Hamiltonian {lean}`K`-space.* Give {lean}`K` a Lie group structure whose
inclusion $`\iota : K \to G` is smooth. Then the restriction $`y \mapsto \mu(y) \circ d\iota` of
{lean}`μ` along the differential $`d\iota` of $`\iota` at the identity is a coadjoint-equivariant
moment map for the action of {lean}`K` on the regular cross-section
$`Y = \{x \in U \mid \mu(x) \in S^\circ\}` of a {lean}`K`-invariant open set {lean}`U`, with its
submanifold structure and the restricted form $`\sigma|_Y`. -/
theorem isEquivariantMomentMap_crossSection [CompleteSpace F]
    [LieGroup IF (minSmoothness ℝ 3) K] :
    letI := h.crossSectionChartedSpace hreg hn
    haveI := h.isManifold_crossSection hreg hn
    letI := h.crossSectionMulAction hK U hU
    haveI := h.contMDiffSMul_crossSection hK U hU hreg hn hKs
    SmoothTwoForm.IsEquivariantMomentMap (SmoothForm.mpullback
      (Subtype.val : {x : M // x ∈ U ∧ μ x ∈ S.dualAnnihilator} → M)
      (h.contMDiff_coe_crossSection hreg hn) σ)
      fun y ↦ (μ y).comp (K.subtype.groupLieAlgebraMap IF I).toLinearMap := by
  let := h.crossSectionChartedSpace hreg hn
  have := h.isManifold_crossSection hreg hn
  let := h.crossSectionMulAction hK U hU
  have := h.contMDiffSMul_crossSection hK U hU hreg hn hKs
  -- `K` acts smoothly on `M` through the inclusion into `G`.
  let : ContMDiffSMul IF I' ∞ K M := MulAction.contMDiffSMul_compHom (f := K.subtype) hKs
  exact (h.comp_subtype (hKs.mdifferentiableAt (by simp))).mpullback
    (h.contMDiff_coe_crossSection hreg hn) fun _ _ ↦ rfl

end Hamiltonian

/-! ### The cross-section at a point of $`\mathfrak{g}` -/

section RangeAd

variable [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless] (hσ : σ.IsNondegenerate)
  {n : ℕ} [T2Space M]

include hσ in
/-- *The cross-section at a point of $`\mathfrak{g}`: $`G \times_{G_p} Y_p \to M` is a local
diffeomorphism.* Let {lean}`B` be an {name}`Ad`-invariant form with trivial left radical, let
$`p \in \mathfrak{g}`, and give the coadjoint stabilizer $`G_p` of {lean}`B p` an embedded Lie
subgroup structure {lean}`d`, such as its closed-subgroup structure
{name}`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`. Let
$`Y_p = \{x \in \operatorname{kirillovOpens}(\mathfrak{m}_p) \mid \mu(x) \in \mathfrak{m}_p^\circ\}`
be the symplectic cross-section along the image $`\mathfrak{m}_p = [p, \mathfrak{g}]` of
$`\operatorname{ad}(p)`, on which $`G_p` acts. Then the action map $`[g, y] \mapsto g \cdot y` of
the balanced product $`G \times_{G_p} Y_p` is a local diffeomorphism into {lean}`M`. -/
theorem isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (p : GroupLieAlgebra I G) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (d : EmbeddedLieSubgroupData I ((coadjointRepresentation ℝ I G).stabilizer (B p)) F)
    (hn : finrank ℝ E' - finrank ℝ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) =
      n) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
    haveI := d.contMDiffSMul (I'' := I) (M := G)
    haveI := isClosed_stabilizer_coadjointRepresentation I (B p)
    letI := h.crossSectionChartedSpace
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
    haveI := h.isManifold_crossSection
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
    letI := h.crossSectionMulAction (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)
      (h.kirillovOpens _)
      (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))
    haveI := h.contMDiffSMul_crossSection (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)
      (h.kirillovOpens _)
      (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))
      (h.forall_surjective_dualRestrict_comp_differential_kirillovOpens hσ) hn
      (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, F)) (n := ∞) _)
    letI := rightTranslationChartedSpace ((coadjointRepresentation ℝ I G).stabilizer (B p))
      {x : M // x ∈ h.kirillovOpens (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) ∧
        μ x ∈ (LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)).dualAnnihilator}
      I 𝓘(ℝ, Fin n → ℝ) F
    IsLocalDiffeomorph 𝓘(ℝ, ProperSMul.QuotientModelSpace F (E × (Fin n → ℝ))) I' ∞
      (liftRightTranslation (h.crossSectionSubtypeVal
        (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p) (h.kirillovOpens _)
        (h.smul_mem_kirillovOpens
          (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)))) := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I) (M := G)
  have := isClosed_stabilizer_coadjointRepresentation I (B p)
  have hK := forall_adjointContinuousLinearMap_mem_range_ad hB hsep p
  have hreg := h.forall_surjective_dualRestrict_comp_differential_kirillovOpens
    (S := LinearMap.range (LieAlgebra.ad ℝ (GroupLieAlgebra I G) p)) hσ
  let _ := h.crossSectionMulAction hK (h.kirillovOpens _) (h.smul_mem_kirillovOpens hK)
  -- On the Kirillov locus the Kirillov forms are nondegenerate on `𝔪_p`, and
  -- `dim G_p + dim 𝔪_p = dim G`.
  exact h.isLocalDiffeomorph_liftRightTranslation_crossSection hσ hreg hn
    (h.contMDiffSMul_crossSection hK _ (h.smul_mem_kirillovOpens hK) hreg hn
      (SetLike.contMDiff_subtypeVal_of_contMDiffSMul (I := I) (I' := 𝓘(ℝ, F)) (n := ∞) _))
    _ (h.coe_crossSectionSubtypeVal hK _ (h.smul_mem_kirillovOpens hK))
    (fun z ↦ (IsMomentMap.mem_kirillovOpens _).1 z.property.1)
    (finrank_add_finrank_range_ad hB hsep p d)

include hσ in
/-- *The cross-section at a point of $`\mathfrak{g}`: $`G \times_{G_p} Y_p \to M` is open.* Let
{lean}`B` be an {name}`Ad`-invariant form with trivial left radical and $`p \in \mathfrak{g}`. The
action map $`[g, y] \mapsto g \cdot y` of the balanced product $`G \times_{G_p} Y_p` of the
symplectic cross-section $`Y_p` along the image of $`\operatorname{ad}(p)` is an open map into
{lean}`M`, being a local diffeomorphism
({name}`isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad`). -/
theorem isOpenMap_liftRightTranslation_crossSection_range_ad
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (p : GroupLieAlgebra I G) :
    letI := h.crossSectionMulAction (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)
      (h.kirillovOpens _)
      (h.smul_mem_kirillovOpens (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p))
    IsOpenMap
      (liftRightTranslation (h.crossSectionSubtypeVal
        (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p) (h.kirillovOpens _)
        (h.smul_mem_kirillovOpens
          (forall_adjointContinuousLinearMap_mem_range_ad hB hsep p)))) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- The charts of the balanced product are not an instance: the local diffeomorphism supplies them.
  apply +allowSynthFailures IsLocalDiffeomorph.isOpenMap
  exact h.isLocalDiffeomorph_liftRightTranslation_crossSection_range_ad hσ hB hsep p
    (EmbeddedLieSubgroupData.ofIsClosed (I := I)
      (isClosed_stabilizer_coadjointRepresentation I (B p))) rfl

end RangeAd

end SmoothTwoForm.IsEquivariantMomentMap

end TauCeti
