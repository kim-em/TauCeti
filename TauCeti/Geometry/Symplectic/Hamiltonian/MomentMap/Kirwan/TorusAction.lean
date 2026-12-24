/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.TorusAction
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic cross-section $`\{x \in U \mid \mu(x) \in \mathfrak{m}^\circ\}` over the open Weyl
chamber

Let $`T` be a maximal torus of a compact connected Lie group $`G`, let $`B` be an
{name}`TauCeti.Lie.Ad`-invariant form with trivial left radical on $`\mathfrak{g}`, and let
$`\mathfrak{g} = t + \Sigma F_i` be a root-plane decomposition over the image $`t` of the Lie
algebra of $`T`, with roots $`\alpha_i` and $`\mathfrak{m} = \bigsqcup_i F_i`. Let $`G` act smoothly
on a manifold $`M` with a nondegenerate two-form $`\sigma` and a coadjoint-equivariant moment map
$`\mu : M \to \mathfrak{g}^*` ({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). For a set
$`U \subseteq M`, the torus $`T` acts on the cross-section
$`Y = \{x \in U \mid \mu(x) \in \mathfrak{m}^\circ\}` when $`U` is $`T`-invariant. For open
$`T`-invariant $`U`, if the cross-section is regular, $`T` preserves $`\sigma` and $`T` has a Lie
group structure with smooth inclusion into $`G`, the cross-section carries Hamiltonian torus data
({name}`TauCeti.IsRootPlaneDecomposition.hamiltonianTorusData_crossSection`, in
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.TorusAction`). Fix
$`X \in t` at which no root vanishes, with open Weyl chamber $`C^\circ`, and let $`\mu_+` be the
chamber map ({name}`TauCeti.IsRootPlaneDecomposition.chamberMap`). This file treats the part of $`M`
over $`C^\circ`.

* *Regularity over the open chamber.* When $`\mu_+` sends the open set $`U` into $`C^\circ`, as it
  does for $`U = \mu_+^{-1}(C^\circ)`, every point of $`Y` has $`\mu(y) = B p` for a regular
  $`p \in t`
  ({name}`TauCeti.IsRootPlaneDecomposition.exists_eq_and_forall_apply_ne_zero_of_chamberMap`, in
  {module}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection`), so $`Y` is
  regular
  ({forward (full := TauCeti.IsRootPlaneDecomposition.forall_surjective_dualRestrict_comp_differential_of_chamberMap)}`forall_surjective_dualRestrict_comp_differential_of_chamberMap`,
  in the namespace {name}`TauCeti.IsRootPlaneDecomposition`, a case of the regularity over regular
  covectors in
  {module}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.TorusAction`), so a
  symplectic submanifold and, under the hypotheses above, carries Hamiltonian torus data. Likewise,
  when every point of $`Y` has $`\mu(y) = B p` with $`p \in C^\circ`, as on the principal
  cross-section, $`Y` is regular
  ({forward (full := TauCeti.IsRootPlaneDecomposition.forall_surjective_dualRestrict_comp_differential_of_mem_openChamber)}`forall_surjective_dualRestrict_comp_differential_of_mem_openChamber`,
  in the same namespace).
* *The stabilizer comparison.* At every point $`y` of $`Y` with $`\mu_+(y) \in C^\circ`, the
  stabilizer of $`y` in $`G` lies in $`T`
  ({name}`TauCeti.IsRootPlaneDecomposition.stabilizer_le_of_apply_eq`, in
  {module}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection`). So it is the
  stabilizer of $`y` for the action of $`T` on $`Y`
  ({forward}`TauCeti.IsRootPlaneDecomposition.map_subtype_stabilizer_crossSection`).

Over $`U = \mu_+^{-1}(C^\circ)` the cross-section $`Y` contains the principal cross-section
$`\mu^{-1}(B(C^\circ))` of
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.CrossSection` as the part where
$`\mu(y) = B p` with $`p` in $`C^\circ` itself; the other points of $`Y` have $`p` in other open
Weyl chambers. This is the input for deducing Kirwan's convexity theorem for $`G` from the convexity
theorem for $`T` on such cross-sections.

## Main results

All in the namespace {name}`TauCeti.IsRootPlaneDecomposition`.

* {forward (full := TauCeti.IsRootPlaneDecomposition.forall_surjective_dualRestrict_comp_differential_of_chamberMap)}`forall_surjective_dualRestrict_comp_differential_of_chamberMap`:
  over the open chamber the cross-section is regular, hence a symplectic submanifold carrying
  Hamiltonian torus data.
* {forward (full := TauCeti.IsRootPlaneDecomposition.forall_surjective_dualRestrict_comp_differential_of_mem_openChamber)}`forall_surjective_dualRestrict_comp_differential_of_mem_openChamber`:
  the principal cross-section $`\mu^{-1}(B(C^\circ))` is regular.
* {forward (full := TauCeti.IsRootPlaneDecomposition.map_subtype_stabilizer_crossSection)}`map_subtype_stabilizer_crossSection`:
  the stabilizer comparison.

## References

* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping, II_, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, _Nonabelian convexity by symplectic cuts_,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015).
-/

public section

noncomputable section

open Module (Dual finrank)
open Set
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.IsRootPlaneDecomposition

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}

open Lie

/-! ### The cross-section over the open Weyl chamber -/

section Chamber

variable [CompactSpace G] [ConnectedSpace G] (hD : IsRootPlaneDecomposition B t α F J)
  (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0)

variable {M : Type*} [MulAction G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
  (U : Set M) (hU : ∀ g ∈ T, ∀ x ∈ U, g • x ∈ U)

include hD hT hB hsep hF ht hX in
/-- *The stabilizers of the torus action on the cross-section.* At a point {lean}`y` of the
cross-section $`\{x \in U \mid \mu(x) \in \mathfrak{m}^\circ\}` whose chamber map lies in the open
Weyl chamber, the stabilizer of {lean}`y` for the action of {lean}`T` is, inside {lean}`G`, the
whole stabilizer of {lean}`y` in {lean}`G`. -/
theorem map_subtype_stabilizer_crossSection
    (y : {x : M // x ∈ U ∧ μ x ∈ (⨆ i, F i).dualAnnihilator})
    (hy : ((hD.chamberMap hT hB hsep hF ht hX μ y : closedChamber α X) : t) ∈ openChamber α X) :
    letI := hD.crossSectionMulAction hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) hμ U hU
    (MulAction.stabilizer T y).map T.subtype = MulAction.stabilizer G (y : M) := by
  let := hD.crossSectionMulAction hB hsep ht (ne_zero_of_forall_apply_ne_zero hX) hμ U hU
  obtain ⟨p, hp, hreg⟩ :=
    hD.exists_eq_and_forall_apply_ne_zero_of_chamberMap hT hB hsep hF ht hX hy y.property.2
  have hle := hD.stabilizer_le_of_apply_eq hT.isTorus hB hsep
    (fun i ↦ Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge)) ht hμ hp hreg
  ext g
  refine ⟨?_, fun hg ↦ ⟨⟨g, hle hg⟩, ?_, rfl⟩⟩
  · rintro ⟨k, hk, rfl⟩
    exact (hD.coe_smul_crossSection hB hsep ht _ hμ U hU k y).symm.trans
      (congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hk))
  · exact MulAction.mem_stabilizer_iff.mpr (Subtype.ext
      ((hD.coe_smul_crossSection hB hsep ht _ hμ U hU _ y).trans
        (MulAction.mem_stabilizer_iff.mp hg)))

end Chamber

/-! ### Regularity of the cross-section over the open Weyl chamber -/

section ChamberRegular

variable [CompactSpace G] [ConnectedSpace G] [CompleteSpace E] {E' H' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M] {σ : SmoothTwoForm I' M} {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  (h : σ.IsEquivariantMomentMap μ) (hD : IsRootPlaneDecomposition B t α F J)
  (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0) (hσn : σ.IsNondegenerate) (U : TopologicalSpace.Opens M)
  (hUc : ∀ x ∈ U,
    ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X)

omit [I.Boundaryless] [T2Space G] [CompactSpace G] [ConnectedSpace G] [I'.Boundaryless] in
include hD hB hσn in
/-- *The principal cross-section is regular.* If {lean}`σ` is nondegenerate and every point of the
cross-section $`\{x \in U \mid \mu(x) \in \mathfrak{m}^\circ\}` has $`\mu x = B p` for a point $`p`
of the open Weyl chamber of {lean}`X`, then $`v \mapsto d\mu_x(v)|_{\mathfrak{m}}` is surjective at
every point of the cross-section, so that it carries the submanifold structure
{name}`TauCeti.SmoothTwoForm.IsMomentMap.crossSectionChartedSpace`. This is
{name}`forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero`, in the same
namespace, since no root vanishes on the open Weyl chamber. -/
theorem forall_surjective_dualRestrict_comp_differential_of_mem_openChamber
    (hUY : ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator → ∃ p ∈ openChamber α X, μ x = B p) :
    ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator →
      Function.Surjective ((⨆ i, F i).dualRestrict ∘ₗ h.differential x) :=
  hD.forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero h hB hσn U
    fun x hx hxμ ↦ (hUY x hx hxμ).imp fun _ hp ↦ ⟨hp.2, apply_ne_zero_of_mem_openChamber hp.1⟩

omit [I'.Boundaryless] in
include hD hT hB hsep hF ht hX hσn hUc in
/-- *The cross-section over the open chamber is regular.* If the chamber map sends the open set
{lean}`U` into the open Weyl chamber of {lean}`X`, and {lean}`σ` is nondegenerate, then
$`v \mapsto d\mu_x(v)|_{\mathfrak{m}}` is surjective at every point of the cross-section
$`\{x \in U \mid \mu(x) \in \mathfrak{m}^\circ\}`, so that the cross-section is a symplectic
submanifold
({name (full := TauCeti.SmoothTwoForm.IsMomentMap.isSymplecticSubmanifoldEmbedding_coe_crossSection_of_isRootPlaneDecomposition)}`isSymplecticSubmanifoldEmbedding_coe_crossSection_of_isRootPlaneDecomposition`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`) and, when {lean}`U` is
{lean}`T`-invariant, {lean}`T` preserves {lean}`σ` and {lean}`T` has a Lie group structure with
smooth inclusion into {lean}`G`, carries Hamiltonian torus data
({name}`TauCeti.IsRootPlaneDecomposition.hamiltonianTorusData_crossSection`). This applies to
$`U = \mu_+^{-1}(C^\circ)` itself, which is open
({name}`TauCeti.IsRootPlaneDecomposition.isOpen_setOf_chamberMap_mem_openChamber`) and
{lean}`G`-invariant. -/
theorem forall_surjective_dualRestrict_comp_differential_of_chamberMap :
    ∀ x ∈ U, μ x ∈ (⨆ i, F i).dualAnnihilator →
      Function.Surjective ((⨆ i, F i).dualRestrict ∘ₗ h.differential x) :=
  hD.forall_surjective_dualRestrict_comp_differential_of_forall_apply_ne_zero h hB hσn U
    fun x hx hxμ ↦
      hD.exists_eq_and_forall_apply_ne_zero_of_chamberMap hT hB hsep hF ht hX (hUc x hx) hxμ

end ChamberRegular

end TauCeti.IsRootPlaneDecomposition
