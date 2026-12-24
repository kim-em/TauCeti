/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.Form
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Subgroup
import TauCeti.Geometry.Manifold.GroupAction.Quotient.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbit spaces of a Lie subgroup over the orbit space of the group

Let a finite-dimensional real Lie group $`G` act smoothly on a boundaryless manifold $`M`, and let
$`K` be a subgroup of $`G` with an embedded Lie subgroup structure $`d`
({name}`TauCeti.Lie.EmbeddedLieSubgroupData`), for instance that of the closed-subgroup theorem.
When $`G` and $`K` act freely and properly, both orbit spaces are manifolds by the quotient manifold
theorem ({name}`ProperSMul.orbitRelQuotientChartedSpace`). Every $`K`-orbit lies in a $`G`-orbit, so
there is a projection

$`\sigma : M / K \to M / G`, $`[x]_K \mapsto [x]_G`,

the map {name}`Setoid.map_of_le` of the inequality of orbit relations
{name}`MulAction.orbitRel_subgroup_le`, with $`\sigma \circ \rho_K = \rho_G` for the two orbit
projections. It is a smooth surjective submersion
({forward}`TauCeti.Lie.EmbeddedLieSubgroupData.contMDiff_orbitRel_map_of_le`,
{forward}`TauCeti.Lie.EmbeddedLieSubgroupData.isSubmersion_orbitRel_map_of_le`), because it is the
map of orbit spaces induced by the identity of $`M`, equivariant along the inclusion $`K \to G`
({name}`Setoid.map_of_le_orbitRel_subgroup_le`), and equivariant smooth submersions descend to
smooth submersions of orbit spaces ({name}`ProperSMul.contMDiff_orbitRelQuotientMap`,
{name}`ProperSMul.isSubmersion_orbitRelQuotientMap`).

The second part of the file descends exterior derivatives along $`\rho_K`. Let $`\alpha` be a
one-form on $`M` which is invariant under $`K` and pairs every fundamental vector field of $`G` with
a constant, $`\alpha(\xi_M) = c(\xi)` for a fixed $`c \in \mathfrak{g}^*`; it need not be invariant
under $`G`. Then $`d\alpha` is the pullback $`\rho_K^* \beta` of a unique two-form $`\beta` on
$`M / K`
({forward}`TauCeti.Lie.EmbeddedLieSubgroupData.existsUnique_mpullback_quotientMk_eq_mextDerivₗ`),
which is closed ({name}`ProperSMul.isClosed_of_mpullback_quotientMk_eq_mextDerivₗ`). Indeed the
fundamental vector fields of $`K` are those of $`G` along the differential of the inclusion
({name}`MonoidHom.fundamentalVectorField_groupLieAlgebraMap`), so $`\alpha` pairs them with
constants as well, and the descent theorem for free proper actions
({name}`ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ`) applies to $`K`. If $`\alpha'`
is a second such one-form, with the same $`c`, then $`\alpha' - \alpha` is the pullback of a
one-form $`\gamma` on $`M / K`, and the descended two-forms differ by the exact form $`d\gamma`
({forward}`TauCeti.Lie.EmbeddedLieSubgroupData.exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ`),
which is {name}`ProperSMul.exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ` applied to
$`K`.

The motivating case is cotangent bundle reduction at a value $`c` that is not fixed by the coadjoint
action: $`K` is the coadjoint stabilizer $`G_c`, and $`\alpha = \langle c, A\rangle` for a principal
connection $`A` of $`M \to M / G` with $`A(\xi_M) = -\xi`, which pairs $`\xi_M` with $`-c(\xi)` and
is invariant only under $`G_c`. The reduced space is then the fibre product of $`T\cdot(M / G)` with
$`M / G_c` over $`M / G`, through the cotangent projection and $`\sigma`, and the descended two-form
$`\beta` on $`M / G_c` is the magnetic term of its symplectic form; changing the connection changes
$`\beta` by an exact form.

## Main results

* {forward}`TauCeti.Lie.EmbeddedLieSubgroupData.isSubmersion_orbitRel_map_of_le`: the projection
  $`M / K \to M / G` is a smooth submersion.
* {forward}`TauCeti.Lie.EmbeddedLieSubgroupData.existsUnique_mpullback_quotientMk_eq_mextDerivₗ`:
  the exterior derivative of a $`K`-invariant one-form pairing the fundamental vector fields of $`G`
  with constants descends to a unique two-form on $`M / K`.
* {forward}`TauCeti.Lie.EmbeddedLieSubgroupData.exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ`:
  two such one-forms with the same constants give descended two-forms differing by an exact form.

## References

* Juan-Pablo Ortega and Tudor S. Ratiu, _Cotangent bundle reduction_, in *Encyclopedia of
  Mathematical Physics*, Elsevier, 2006 (the fibration version of cotangent bundle reduction).
* Jerrold E. Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor S. Ratiu,
  _Hamiltonian Reduction by Stages_, Lecture Notes in Mathematics 1913, Springer, 2007, §2.3.
-/

public section

noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace TauCeti.Lie.EmbeddedLieSubgroupData

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {K : Subgroup G} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  (d : EmbeddedLieSubgroupData I K F)

/-! ### Smoothness of the projection -/

section Smooth

variable [LieGroup I ∞ G] [ProperSMul G M] [IsCancelSMul G M]

/-- The projection $`M / K \to M / G` is smooth, for the charts of the quotient manifold theorem on
both orbit spaces, those of $`M / K` built from the embedded Lie subgroup structure {lean}`d` of
{lean}`K`. -/
theorem contMDiff_orbitRel_map_of_le :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
    haveI := d.contMDiffSMul (I'' := I') (M := M)
    haveI : IsClosed (K : Set G) := haveI := topologicalGroup_of_lieGroup I ∞ (G := G); d.isClosed
    letI := ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, F) K I' M
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    ContMDiff 𝓘(ℝ, ProperSMul.QuotientModelSpace F E') 𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞
      (Setoid.map_of_le (MulAction.orbitRel_subgroup_le (α := M) K)) := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I') (M := M)
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := d.isClosed
  rw [Setoid.map_of_le_orbitRel_subgroup_le]
  exact ProperSMul.contMDiff_orbitRelQuotientMap (I := 𝓘(ℝ, F)) (I₂ := I) le_rfl
    (contMDiff_id (I := I'))

/-- *The projection $`M / K \to M / G` is a submersion*, for the charts of the quotient manifold
theorem on both orbit spaces, those of $`M / K` built from the embedded Lie subgroup structure
{lean}`d` of {lean}`K`. -/
theorem isSubmersion_orbitRel_map_of_le :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
    haveI := d.contMDiffSMul (I'' := I') (M := M)
    haveI : IsClosed (K : Set G) := haveI := topologicalGroup_of_lieGroup I ∞ (G := G); d.isClosed
    letI := ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, F) K I' M
    letI := ProperSMul.orbitRelQuotientChartedSpace I G I' M
    IsSubmersion 𝓘(ℝ, ProperSMul.QuotientModelSpace F E')
      𝓘(ℝ, ProperSMul.QuotientModelSpace E E') ∞
      (Setoid.map_of_le (MulAction.orbitRel_subgroup_le (α := M) K)) := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I') (M := M)
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := d.isClosed
  rw [Setoid.map_of_le_orbitRel_subgroup_le]
  exact ProperSMul.isSubmersion_orbitRelQuotientMap (I := 𝓘(ℝ, F)) (I₂ := I) le_rfl (by simp)
    (IsSubmersion.id (I := I'))

end Smooth

/-! ### Descent of exterior derivatives to $`M / K` -/

section Descent

variable [ProperSMul K M] [IsCancelSMul K M] {α α' : SmoothForm I' M ℝ 1}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I'.Boundaryless] [ProperSMul K M]
  [IsCancelSMul K M] in
/-- A one-form pairing every fundamental vector field of {lean}`G` with {lean}`c` pairs the
fundamental vector field of $`\xi \in \operatorname{Lie}(K)` with {lean}`c` of the image of
{lean}`ξ` in $`\mathfrak{g}`. -/
private theorem apply_fundamentalVectorField_subgroup
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ) (x : M) :
    letI := d.chartedSpace
    ∀ ξ : GroupLieAlgebra 𝓘(ℝ, F) K,
      α.val x ![fundamentalVectorField I' ξ x] =
        c.comp (K.subtype.groupLieAlgebraMap 𝓘(ℝ, F) I).toLinearMap ξ := by
  let _ := d.chartedSpace
  intro ξ
  rw [← K.subtype.fundamentalVectorField_groupLieAlgebraMap (I := I)
    (d.contMDiff_subtypeVal.mdifferentiableAt (by simp)) (fun k y ↦ Subgroup.smul_def k y) ξ]
  exact hα x _

/-- *Descent of the exterior derivative to the orbit space of a subgroup.* Let {lean}`G` act
smoothly on {lean}`M`, and let an embedded Lie subgroup {lean}`K` act freely and properly. Let
{lean}`α` be a one-form on {lean}`M`, invariant under every element of {lean}`K`, that pairs every
fundamental vector field of {lean}`G` with a constant: $`\alpha(\xi_M) = c(\xi)` for all
$`\xi \in \mathfrak{g}`. Then $`d\alpha` is the pullback along the orbit projection $`M \to M / K`
of a unique two-form on $`M / K`. -/
theorem existsUnique_mpullback_quotientMk_eq_mextDerivₗ
    (hαinv : ∀ k : K, SmoothForm.mpullback (fun x : M ↦ k • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (k : G)) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
    haveI := d.contMDiffSMul (I'' := I') (M := M)
    letI := ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, F) K I' M
    ∃! β : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F E')
        (MulAction.orbitRel.Quotient K M) ℝ 2,
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
        (ProperSMul.contMDiff_quotientMk (I := 𝓘(ℝ, F)) (G := K) (I' := I') (M := M)) β =
          mextDerivₗ I' 1 α := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I') (M := M)
  exact ProperSMul.existsUnique_mpullback_quotientMk_eq_mextDerivₗ hαinv
    (d.apply_fundamentalVectorField_subgroup hα)

/-- *Changing the one-form changes the descended two-form by an exact form.* Let {lean}`α` and
{lean}`α'` be {lean}`K`-invariant one-forms on {lean}`M` that both pair every fundamental vector
field of {lean}`G` with the same constant {lean}`c`, and let {lean}`β`, {lean}`β'` be the two-forms
on $`M / K` with $`\rho^* \beta = d\alpha` and $`\rho^* \beta' = d\alpha'` for the orbit projection
$`\rho : M \to M / K`. Then $`\alpha' - \alpha = \rho^* \gamma` for a one-form $`\gamma` on
$`M / K`, and $`\beta' = \beta + d\gamma`. -/
theorem exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ
    (hαinv : ∀ k : K, SmoothForm.mpullback (fun x : M ↦ k • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (k : G)) α = α)
    (hα'inv : ∀ k : K, SmoothForm.mpullback (fun x : M ↦ k • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := I') (k : G)) α' = α')
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I' ξ x] = c ξ)
    (hα' : ∀ x ξ, α'.val x ![fundamentalVectorField I' ξ x] = c ξ) :
    letI := d.chartedSpace
    haveI := d.lieGroup
    haveI := d.finiteDimensional
    haveI := d.contMDiffSMul (I'' := I') (M := M)
    letI := ProperSMul.orbitRelQuotientChartedSpace 𝓘(ℝ, F) K I' M
    ∀ {β β' : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F E')
        (MulAction.orbitRel.Quotient K M) ℝ 2},
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
          (ProperSMul.contMDiff_quotientMk (I := 𝓘(ℝ, F)) (G := K) (I' := I') (M := M)) β =
        mextDerivₗ I' 1 α →
      SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
          (ProperSMul.contMDiff_quotientMk (I := 𝓘(ℝ, F)) (G := K) (I' := I') (M := M)) β' =
        mextDerivₗ I' 1 α' →
      ∃ γ : SmoothForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F E')
          (MulAction.orbitRel.Quotient K M) ℝ 1,
        SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel K M))
            (ProperSMul.contMDiff_quotientMk (I := 𝓘(ℝ, F)) (G := K) (I' := I') (M := M)) γ =
          α' - α ∧ β' = β + mextDerivₗ _ 1 γ := by
  let _ := d.chartedSpace
  have := d.lieGroup
  have := d.finiteDimensional
  have := d.contMDiffSMul (I'' := I') (M := M)
  intro β β'
  exact ProperSMul.exists_mpullback_quotientMk_eq_sub_and_eq_add_mextDerivₗ hαinv hα'inv
    (d.apply_fundamentalVectorField_subgroup hα) (d.apply_fundamentalVectorField_subgroup hα')

end Descent

end TauCeti.Lie.EmbeddedLieSubgroupData
