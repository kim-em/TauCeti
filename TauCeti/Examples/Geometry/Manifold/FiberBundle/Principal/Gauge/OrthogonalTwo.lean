/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.Lie.Subgroup.Torus.Stabilizer
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.IneffectiveKernel.LieAlgebra
public import TauCeti.Topology.Algebra.OrthogonalGroup.IdentityComponent
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.FiberBundle.LocallyConnected
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: the ineffective kernel of the gauge action for the structure group $`O(2)`

Let $`P \to B` be a smooth principal bundle with structure group the orthogonal group $`O(2)`, the
unitary subgroup of $`\operatorname{GL}_2(\mathbb{R})` with its structure of a compact Lie group,
over a connected Hausdorff σ-compact base of positive dimension. Its gauge group acts on the
connection forms of $`P`, and the *ineffective kernel* $`I_P` of this action
({name}`TauCeti.PrincipalBundle.gaugeIneffectiveKernel`) is identified, by evaluation at a point
$`x_0` of the total space, with the centralizer $`C(S)` of the component stabilizer $`S` of $`x_0`
({name}`TauCeti.PrincipalBundle.gaugeIneffectiveKernelEquivCentralizer`). Its Lie algebra is the
space $`H^0(\mathfrak{z}_P)` of locally constant sections of the adjoint bundle, identified by
evaluation at $`x_0` with the vectors of $`\mathfrak{o}(2)` fixed by the adjoint action of $`S`
({name}`TauCeti.PrincipalBundle.exists_isAdTensorialForm_isLocallyConstant_apply_eq_iff`). This file
computes both for $`O(2)`, where the answer depends on the topology of $`P` and not only on the
group.

*The group $`O(2)`.* Its identity component $`\operatorname{SO}(2)` consists of the matrices of
determinant $`1` ({name}`Matrix.GeneralLinearGroup.mem_connectedComponent_one_unitarySubgroup_iff`).
The rotations commute with each other, and a reflection does not commute with the quarter turn, so
the centralizer $`C = C(\operatorname{SO}(2))` of the identity component, the kernel of the adjoint
action, is $`\operatorname{SO}(2)` itself
({name}`Matrix.GeneralLinearGroup.mem_centralizer_connectedComponent_one_unitarySubgroup_fin_two_iff`);
it is not all of $`O(2)`, although the Lie algebra $`\mathfrak{o}(2)` is abelian. The centre of
$`O(2)` is $`\{1, -1\}` ({name}`Matrix.GeneralLinearGroup.mem_center_unitarySubgroup_fin_two_iff`,
{name}`Matrix.GeneralLinearGroup.nat_card_center_unitarySubgroup_fin_two`), so it is finite and
hence discrete, and no nonzero vector of $`\mathfrak{o}(2)` is fixed by the whole adjoint action
({name}`TauCeti.Lie.eq_zero_of_forall_adjointContinuousLinearMap_apply_eq_self`). As $`C` has index
two, the reflections act on the one-dimensional $`\mathfrak{o}(2)` by $`-1`, that is,
$`\operatorname{Ad}_g = \det g` for every $`g \in O(2)`
({forward}`TauCeti.Examples.OrthogonalTwo.adjointContinuousLinearMap_eq_det_smul`).

*The centre local system.* Since $`\mathfrak{o}(2)` is abelian, the bundle
$`\mathfrak{z}_P = P \times_{\operatorname{Ad}} \mathfrak{o}(2)` is the whole adjoint bundle, and by
the previous paragraph it is the line bundle $`P \times_{\det} \mathfrak{o}(2)` associated with the
determinant character: its sections are the maps $`\xi : P \to \mathfrak{o}(2)` with
$`\xi(x \cdot g) = \det g \cdot \xi(x)`
({forward}`TauCeti.Examples.OrthogonalTwo.isAdTensorialForm_iff_apply_op_smul_eq_det_smul`).

*The two cases.* The component stabilizer $`S` contains $`\operatorname{SO}(2)`, which has index
two, so it is either $`\operatorname{SO}(2)` or $`O(2)`
({name}`Matrix.GeneralLinearGroup.eq_top_or_forall_mem_iff_det_eq_one`), and it is $`O(2)` exactly
when the total space of $`P` is connected
({name}`TauCeti.PrincipalBundle.componentStabilizer_eq_top_iff`).

*The orientation character.* An orientation of $`P` is a locally constant
$`\varepsilon : P \to \mathbb{R}^x` with $`\varepsilon(y \cdot g) = \varepsilon(y) \det g`; it
trivializes the orientation character of $`P`, the determinant $`O(2) \to \{\pm 1\}` read through
the bundle. An orientation exists exactly when the determinant is $`1` on the component stabilizer
({name}`MonoidHom.exists_isLocallyConstant_op_smul_eq_mul_iff`), that is, when
$`S = \operatorname{SO}(2)`. So $`P` is orientable exactly when its total space is disconnected, and
its orientation character is nontrivial exactly when its total space is connected
({forward (full := TauCeti.Examples.OrthogonalTwo.exists_isLocallyConstant_op_smul_eq_mul_det_iff_not_preconnectedSpace)}`exists_isLocallyConstant_op_smul_eq_mul_det_iff_not_preconnectedSpace`,
in the namespace TauCeti.Examples.OrthogonalTwo).

* *Connected total space*, that is, nontrivial orientation character: $`S = O(2)`, and $`I_P` is the
  centre $`\{\pm 1\}` of $`O(2)`, a group with two elements
  ({forward (full := TauCeti.Examples.OrthogonalTwo.exists_mem_gaugeIneffectiveKernel_apply_eq_iff_of_preconnectedSpace)}`exists_mem_gaugeIneffectiveKernel_apply_eq_iff_of_preconnectedSpace`,
  in the namespace TauCeti.Examples.OrthogonalTwo, and
  {forward}`TauCeti.Examples.OrthogonalTwo.nat_card_gaugeIneffectiveKernel_of_preconnectedSpace`).
  The local system $`\mathfrak{z}_P` has no nonzero parallel section, $`H^0(\mathfrak{z}_P) = 0`
  ({forward}`TauCeti.Examples.OrthogonalTwo.eq_zero_of_isLocallyConstant_of_preconnectedSpace`), so
  $`I_P` contains no nonconstant one-parameter group $`\exp(t \xi)`
  ({forward (full := TauCeti.Examples.OrthogonalTwo.forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_eq_zero_of_preconnectedSpace)}`forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_eq_zero_of_preconnectedSpace`,
  in the namespace TauCeti.Examples.OrthogonalTwo).
* *Disconnected total space*, that is, an orientable bundle such as the trivial bundle
  $`B \times O(2)`: $`S = \operatorname{SO}(2)`, and $`I_P` is $`\operatorname{SO}(2)`
  ({forward}`TauCeti.Examples.OrthogonalTwo.gaugeIneffectiveKernelEquivOfNotPreconnectedSpace`), its
  values at $`x_0` being the rotations
  ({forward (full := TauCeti.Examples.OrthogonalTwo.exists_mem_gaugeIneffectiveKernel_apply_eq_iff_of_not_preconnectedSpace)}`exists_mem_gaugeIneffectiveKernel_apply_eq_iff_of_not_preconnectedSpace`,
  in the namespace TauCeti.Examples.OrthogonalTwo). Every vector of $`\mathfrak{o}(2)` is the value
  at $`x_0` of a locally constant section of the adjoint bundle, so
  $`H^0(\mathfrak{z}_P) = \mathfrak{o}(2)`
  ({forward (full := TauCeti.Examples.OrthogonalTwo.exists_isAdTensorialForm_isLocallyConstant_apply_eq_of_not_preconnectedSpace)}`exists_isAdTensorialForm_isLocallyConstant_apply_eq_of_not_preconnectedSpace`,
  in the namespace TauCeti.Examples.OrthogonalTwo).

## References

* J. Huebschmann, _Symplectic and Poisson structures of certain moduli spaces I_, Duke Math. J.
  80 (1995), 737–756, §1 (the subgroup of the gauge group acting trivially on connections).
* M. F. Atiyah and R. Bott, _The Yang–Mills equations over Riemann surfaces_, Philos. Trans.
  Roy. Soc. London Ser. A 308 (1983), 523–615 (the gauge group and its action on connections).
-/

public section

noncomputable section

open Bundle Matrix MulOpposite
open scoped Manifold ContDiff Matrix.Norms.Operator

namespace TauCeti.Examples.OrthogonalTwo

open TauCeti.Lie TauCeti.PrincipalBundle

-- The Lie group structure of the unitary matrix group is built for the topology of the `L∞`
-- operator norm, which is the entrywise topology by `rfl` (`Matrix.linftyOpTopologicalSpace_eq`).
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The adjoint action of $`O(2)` -/

/-- *$`O(2)` acts on its Lie algebra by the determinant*: $`\operatorname{Ad}_g = \det g` on the
one-dimensional Lie algebra $`\mathfrak{o}(2)`, so the rotations act trivially and the reflections
act by $`-1`. -/
theorem adjointContinuousLinearMap_eq_det_smul (g : unitarySubgroup (GL (Fin 2) ℝ)) :
    adjointContinuousLinearMap (I := 𝓘(ℝ, Model)) g =
      ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det •
        ContinuousLinearMap.id ℝ
          (GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))) := by
  -- The rotations form the kernel `C(SO(2)) = SO(2)` of the adjoint action, which has index two,
  -- and the centre of `O(2)` is finite, so the reflections act by `-1`.
  rcases GeneralLinearGroup.det_eq_one_or_neg_one_of_mem_unitarySubgroup g.property with hg | hg
  · rw [hg, one_smul]
    exact (adjointContinuousLinearMap_eq_id_iff_mem_centralizer_connectedComponent_one g).2
      (GeneralLinearGroup.mem_centralizer_connectedComponent_one_unitarySubgroup_fin_two_iff.2 hg)
  · rw [hg, neg_one_smul]
    -- Stated with the model given explicitly, so that `O(2)` carries the topology of its Lie
    -- group structure (that of the `L∞` operator norm), equal to the entrywise one by `rfl`.
    refine adjointContinuousLinearMap_eq_neg_id_of_index_eq_two (I := 𝓘(ℝ, Model)) ?_ fun h ↦ ?_
    · exact GeneralLinearGroup.index_centralizer_connectedComponent_one_unitarySubgroup_fin_two
    · have h1 :=
        GeneralLinearGroup.mem_centralizer_connectedComponent_one_unitarySubgroup_fin_two_iff.1 h
      rw [hg] at h1
      norm_num at h1

/-! ### The ineffective kernel of an $`O(2)`-bundle -/

section Bundle

variable {B : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle (unitarySubgroup (GL (Fin 2) ℝ)) P]
  [∀ b, MulAction (unitarySubgroup (GL (Fin 2) ℝ))ᵐᵒᵖ (P b)] [IsManifold IB ∞ B]
  [ContMDiffFiberBundle ∞ (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model)]
  [PrincipalBundle (unitarySubgroup (GL (Fin 2) ℝ)) P]
  [PreconnectedSpace B]

/-- *The component stabilizer of an $`O(2)`-bundle with disconnected total space is
$`\operatorname{SO}(2)`*: it contains $`\operatorname{SO}(2)`, so it is $`\operatorname{SO}(2)` or
$`O(2)` ({name}`Matrix.GeneralLinearGroup.eq_top_or_forall_mem_iff_det_eq_one`), and it is all of
$`O(2)` exactly when the total space is connected
({name}`TauCeti.PrincipalBundle.componentStabilizer_eq_top_iff`). -/
theorem coe_componentStabilizer_of_not_preconnectedSpace
    [LocallyConnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P))
    (x₀ : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) :
    (componentStabilizer (unitarySubgroup (GL (Fin 2) ℝ)) x₀ :
      Set (unitarySubgroup (GL (Fin 2) ℝ))) = connectedComponent 1 := by
  -- Elaborated on its own, so that `O(2)` carries the topology of the bundle (that of the `L∞`
  -- operator norm) and not the entrywise one of the next lemma; the two agree by `rfl`.
  have hS :=
    connectedComponent_one_subset_componentStabilizer (G := unitarySubgroup (GL (Fin 2) ℝ)) x₀
  have h := (GeneralLinearGroup.eq_top_or_forall_mem_iff_det_eq_one hS).resolve_left
    fun h ↦ hP ((componentStabilizer_eq_top_iff x₀).1 h)
  exact Set.ext fun g ↦ (h g).trans
    GeneralLinearGroup.mem_connectedComponent_one_unitarySubgroup_iff.symm

/-- *For a disconnected total space, the centralizer of the component stabilizer is
$`\operatorname{SO}(2)`*: the component stabilizer is $`\operatorname{SO}(2)`, which is its own
centralizer in $`O(2)`. -/
theorem centralizer_componentStabilizer_of_not_preconnectedSpace
    [LocallyConnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P))
    (x₀ : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) :
    Subgroup.centralizer (componentStabilizer (unitarySubgroup (GL (Fin 2) ℝ)) x₀ :
      Set (unitarySubgroup (GL (Fin 2) ℝ))) =
        Subgroup.connectedComponentOfOne (unitarySubgroup (GL (Fin 2) ℝ)) := by
  rw [coe_componentStabilizer_of_not_preconnectedSpace hP x₀]
  exact SetLike.ext fun c ↦
    GeneralLinearGroup.mem_centralizer_connectedComponent_one_unitarySubgroup_fin_two_iff.trans
      GeneralLinearGroup.mem_connectedComponent_one_unitarySubgroup_iff.symm

/-- *An $`O(2)`-bundle over a connected base is orientable exactly when its total space is
disconnected.* An orientation is a locally constant $`\varepsilon : P \to \mathbb{R}^x` with
$`\varepsilon(y \cdot g) = \varepsilon(y) \det g`, that is, a trivialization of the orientation
character of {lean}`P`. Such an $`\varepsilon` exists exactly when the determinant is trivial on the
component stabilizer ({name}`MonoidHom.exists_isLocallyConstant_op_smul_eq_mul_iff`). The component
stabilizer is $`O(2)` for a connected total space, which contains a reflection, and
$`\operatorname{SO}(2)` otherwise
({name}`TauCeti.Examples.OrthogonalTwo.coe_componentStabilizer_of_not_preconnectedSpace`). So the
orientation character of {lean}`P` is nontrivial exactly when the total space is connected. -/
theorem exists_isLocallyConstant_op_smul_eq_mul_det_iff_not_preconnectedSpace
    [LocallyConnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    [Nonempty (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)] :
    (∃ ε : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P → ℝˣ, IsLocallyConstant ε ∧
      ∀ y (g : unitarySubgroup (GL (Fin 2) ℝ)),
        ε (op g • y) = ε y * GeneralLinearGroup.det (g : GL (Fin 2) ℝ)) ↔
      ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) := by
  obtain ⟨x₀⟩ := ‹Nonempty (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)›
  refine (MonoidHom.exists_isLocallyConstant_op_smul_eq_mul_iff
    (GeneralLinearGroup.det.comp (unitarySubgroup (GL (Fin 2) ℝ)).subtype) x₀).trans
    ⟨fun hle hP ↦ ?_, fun hP g hg ↦ ?_⟩
  · -- For a connected total space the reflection `diag(1, -1)`, of determinant `-1`, lies in the
    -- component stabilizer.
    have hr := MonoidHom.mem_ker.1 (hle ((componentStabilizer_eq_top_iff x₀).2 hP ▸
      Subgroup.mem_top (unitarySubgroupUnitsEquiv.symm (orthogonalDiagonalReflection ℝ 1))))
    have hdet := congrArg Units.val hr
    norm_num [det_orthogonalDiagonalReflection] at hdet
  · -- Otherwise the component stabilizer is `SO(2)`, on which the determinant is `1`.
    have hg' : g ∈ connectedComponent 1 := by
      rw [← coe_componentStabilizer_of_not_preconnectedSpace hP x₀]
      exact hg
    exact MonoidHom.mem_ker.2 (Units.ext (by
      simpa using GeneralLinearGroup.mem_connectedComponent_one_unitarySubgroup_iff.1 hg'))

/-- *For a connected total space, $`H^0(\mathfrak{z}_P) = 0`*: a locally constant section of the
adjoint bundle vanishes, since its value at a point is fixed by the adjoint action of the component
stabilizer $`O(2)`. -/
theorem eq_zero_of_isLocallyConstant_of_preconnectedSpace
    [PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    {ξ : SmoothForm (IB.prod 𝓘(ℝ, Model))
      (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) Model 0}
    (hξ : IsAdTensorialForm ξ) (hc : IsLocallyConstant fun x ↦ ξ.val x 0) : ξ = 0 := by
  rcases isEmpty_or_nonempty (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) with
    hP | ⟨⟨x₀⟩⟩
  · exact Subsingleton.elim _ _
  refine hξ.eq_of_isLocallyConstant_of_apply_eq IsAdTensorialForm.zero hc
    (IsLocallyConstant.const _) (x₀ := x₀) ?_
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
  exact Lie.eq_zero_of_forall_adjointContinuousLinearMap_apply_eq_self (I := 𝓘(ℝ, Model)) fun g ↦
    hξ.adjointContinuousLinearMap_apply_eq_self_of_isLocallyConstant hc
      (by simp only [componentStabilizer_eq_top, Subgroup.mem_top])

/-- *For a disconnected total space, $`H^0(\mathfrak{z}_P) = \mathfrak{o}(2)`*: every vector of
$`\mathfrak{o}(2)` is the value at {lean}`x₀` of a locally constant section of the adjoint bundle,
since the component stabilizer $`\operatorname{SO}(2)` acts trivially on $`\mathfrak{o}(2)`. -/
theorem exists_isAdTensorialForm_isLocallyConstant_apply_eq_of_not_preconnectedSpace
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P))
    (x₀ : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)
    (X : GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))) :
    ∃ ξ : SmoothForm (IB.prod 𝓘(ℝ, Model))
        (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) Model 0,
      IsAdTensorialForm ξ ∧ (IsLocallyConstant fun x ↦ ξ.val x 0) ∧ ξ.val x₀ 0 = X := by
  have := ManifoldTotalSpace.locallyConnectedSpace (unitarySubgroup (GL (Fin 2) ℝ)) P IB
    𝓘(ℝ, Model)
  refine exists_isAdTensorialForm_isLocallyConstant_apply_eq_iff.2 fun s hs ↦ ?_
  have hs' : s ∈ connectedComponent 1 := by
    rw [← coe_componentStabilizer_of_not_preconnectedSpace hP x₀]
    exact hs
  -- The rotations act trivially on `𝔬(2)`: they centralize the identity component, the kernel of
  -- the adjoint action.
  rw [(adjointContinuousLinearMap_eq_id_iff_mem_centralizer_connectedComponent_one s).2
    (GeneralLinearGroup.mem_centralizer_connectedComponent_one_unitarySubgroup_fin_two_iff.2
      (GeneralLinearGroup.mem_connectedComponent_one_unitarySubgroup_iff.1 hs')),
    ContinuousLinearMap.id_apply]

omit [PrincipalBundle (unitarySubgroup (GL (Fin 2) ℝ)) P] [PreconnectedSpace B] in
/-- *The adjoint bundle of an $`O(2)`-bundle is its determinant line bundle*: a zero-form
$`\xi : P \to \mathfrak{o}(2)` is a section of the adjoint bundle, a tensorial zero-form of type
{name}`Ad`, exactly when $`\xi(x \cdot g) = \det g \cdot \xi(x)` for all $`g \in O(2)`, that is,
when it is a section of the line bundle $`P \times_{\det} \mathfrak{o}(2)` associated with the
determinant character. Here $`\mathfrak{z}_P` is all of the adjoint bundle, since $`\mathfrak{o}(2)`
is abelian. -/
theorem isAdTensorialForm_iff_apply_op_smul_eq_det_smul
    {ξ : SmoothForm (IB.prod 𝓘(ℝ, Model))
      (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) Model 0} :
    IsAdTensorialForm ξ ↔ ∀ (g : unitarySubgroup (GL (Fin 2) ℝ))
      (x : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P),
        ξ.val (op g • x) 0 = ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det • ξ.val x 0 := by
  -- `g` and `g⁻¹` have the same determinant `±1`.
  have hinv (g : unitarySubgroup (GL (Fin 2) ℝ)) :
      (((g⁻¹ : unitarySubgroup (GL (Fin 2) ℝ)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det =
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rcases GeneralLinearGroup.det_eq_one_or_neg_one_of_mem_unitarySubgroup g.property with
        hg | hg <;>
      simp [hg]
  have hAd (g : unitarySubgroup (GL (Fin 2) ℝ))
      (X : GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))) :
      adjointContinuousLinearMap (I := 𝓘(ℝ, Model)) g⁻¹ X =
        ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det • X := by
    rw [adjointContinuousLinearMap_eq_det_smul, hinv, IsSMulApply.smul_apply,
      ContinuousLinearMap.id_apply]
  refine ⟨fun hξ g x ↦ (hξ.apply_op_smul_zero g x).trans (hAd g _), fun h ↦
    ⟨fun _ _ i _ ↦ i.elim0, fun g x v ↦ ?_⟩⟩
  -- A zero-form is evaluated on the empty family of vectors.
  rw [Subsingleton.elim v 0]
  exact (congrArg _ (Subsingleton.elim _ _)).trans ((h g x).trans (hAd g _).symm)

/-! The ineffective kernel itself, over a Hausdorff σ-compact finite-dimensional base of positive
dimension. -/

section PositiveDimension

variable [Nontrivial EB] [FiniteDimensional ℝ EB] [T2Space B] [SigmaCompactSpace B]

/-- *For a connected total space, the ineffective kernel takes the values $`\pm1`*: its values at
{lean}`x₀` are the centre of $`O(2)`. -/
theorem exists_mem_gaugeIneffectiveKernel_apply_eq_iff_of_preconnectedSpace
    [PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    {x₀ : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P}
    {c : unitarySubgroup (GL (Fin 2) ℝ)} :
    (∃ u ∈ gaugeIneffectiveKernel (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model),
        (u : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P →
          unitarySubgroup (GL (Fin 2) ℝ)) x₀ = c) ↔
      ((c : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∨
        ((c : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  rw [exists_mem_gaugeIneffectiveKernel_apply_eq_iff, componentStabilizer_eq_top,
    Subgroup.coe_top, Subgroup.centralizer_univ,
    GeneralLinearGroup.mem_center_unitarySubgroup_fin_two_iff]

/-- *For a connected total space, the ineffective kernel has two elements*: it is isomorphic to
the centre $`\{\pm 1\}` of $`O(2)`. -/
theorem nat_card_gaugeIneffectiveKernel_of_preconnectedSpace
    [PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    [Nonempty (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)] :
    Nat.card (gaugeIneffectiveKernel (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model)) = 2 := by
  obtain ⟨x₀⟩ := ‹Nonempty (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)›
  rw [Nat.card_congr (gaugeIneffectiveKernelEquivCentralizer _ P IB 𝓘(ℝ, Model) x₀).toEquiv,
    componentStabilizer_eq_top, Subgroup.coe_top, Subgroup.centralizer_univ,
    GeneralLinearGroup.nat_card_center_unitarySubgroup_fin_two]

/-- *For a connected total space, the ineffective kernel contains no nonconstant one-parameter
group*: the gauge functions $`\exp(t \xi)` of a section {lean}`ξ` of the adjoint bundle lie in the
ineffective kernel for every $`t` only for $`\xi = 0`. -/
theorem forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_eq_zero_of_preconnectedSpace
    [PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P)]
    {ξ : SmoothForm (IB.prod 𝓘(ℝ, Model))
      (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) Model 0}
    (hξ : IsAdTensorialForm ξ) :
    (∀ t : ℝ, (⟨fun x ↦ mulInvariantExp (I := 𝓘(ℝ, Model)) (G := unitarySubgroup (GL (Fin 2) ℝ))
        (t • ξ.val x 0 : GroupLieAlgebra 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))),
        mulInvariantExp_mem_gaugeGroup (hξ.smul t)⟩ :
          gaugeGroup (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model)) ∈
        gaugeIneffectiveKernel (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model)) ↔ ξ = 0 := by
  rw [forall_mulInvariantExp_smul_mem_gaugeIneffectiveKernel_iff_isLocallyConstant hξ]
  refine ⟨eq_zero_of_isLocallyConstant_of_preconnectedSpace hξ, fun h ↦ ?_⟩
  subst h
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply]
  exact IsLocallyConstant.const _

/-- *For a disconnected total space, the ineffective kernel takes the rotations as values*: its
values at {lean}`x₀` are the elements of $`\operatorname{SO}(2)`. -/
theorem exists_mem_gaugeIneffectiveKernel_apply_eq_iff_of_not_preconnectedSpace
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P))
    {x₀ : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P}
    {c : unitarySubgroup (GL (Fin 2) ℝ)} :
    (∃ u ∈ gaugeIneffectiveKernel (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model),
        (u : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P →
          unitarySubgroup (GL (Fin 2) ℝ)) x₀ = c) ↔
      ((c : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  have := ManifoldTotalSpace.locallyConnectedSpace (unitarySubgroup (GL (Fin 2) ℝ)) P IB
    𝓘(ℝ, Model)
  rw [exists_mem_gaugeIneffectiveKernel_apply_eq_iff,
    coe_componentStabilizer_of_not_preconnectedSpace hP x₀]
  exact GeneralLinearGroup.mem_centralizer_connectedComponent_one_unitarySubgroup_fin_two_iff

/-- *For a disconnected total space, the ineffective kernel is $`\operatorname{SO}(2)`*: evaluation
at a point {lean}`x₀` is an isomorphism onto the identity component of $`O(2)`. -/
def gaugeIneffectiveKernelEquivOfNotPreconnectedSpace
    (hP : ¬PreconnectedSpace (ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P))
    (x₀ : ManifoldTotalSpace (unitarySubgroup (GL (Fin 2) ℝ)) P) :
    gaugeIneffectiveKernel (unitarySubgroup (GL (Fin 2) ℝ)) P IB 𝓘(ℝ, Model) ≃*
      Subgroup.connectedComponentOfOne (unitarySubgroup (GL (Fin 2) ℝ)) :=
  have := ManifoldTotalSpace.locallyConnectedSpace (unitarySubgroup (GL (Fin 2) ℝ)) P IB
    𝓘(ℝ, Model)
  (gaugeIneffectiveKernelEquivCentralizer _ P IB 𝓘(ℝ, Model) x₀).trans
    (MulEquiv.subgroupCongr (centralizer_componentStabilizer_of_not_preconnectedSpace hP x₀))

end PositiveDimension

end Bundle

end TauCeti.Examples.OrthogonalTwo
