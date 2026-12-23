/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.CellResolution.Coefficients
public import TauCeti.AlgebraicTopology.DGLocalSystem.FiberHomology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Sphere.Hopf
public import TauCeti.AlgebraicTopology.DGLocalSystem.SphereResolution
import scripts.DocRoles

set_option doc.verso true

/-!
# The sphere $`S^2` with coefficients in the DG local system of the Hopf fibration

Let $`b` be the pole of $`S^2` and $`\mathcal{H}` the DG local system at $`b` of the Hopf map
$`S^3 \to S^2` ({name}`TauCeti.hopfSphere2`, {name}`TauCeti.fibrationLocalSystem`): the normalized
cubical chains on the fibre $`F'` over $`b` of the Moore-path replacement of the Hopf map, acted on
by the chains of the Moore loops $`\Omega_b S^2`. This file computes the twisted complex of Brown's
cocycle of $`S^2` ({name}`TauCeti.sphereCellCocycle`), one $`0`-cell and one $`2`-cell attached
along the attaching cycle $`x`, with coefficients in $`\mathcal{H}`. Its cohomology is that of
$`S^3`, the total space of the fibration: $`k` in the degrees $`0` and $`-3`, through the grading
$`C^{-q} = C_q`, and zero in every other degree.

The inputs are three facts about $`\mathcal{H}`:

* the Hopf map is a Hurewicz fibration ({name}`TauCeti.isHurewiczFibration_hopfSphere2`) whose
  fibres are circles, so $`\mathcal{H}` has no cohomology in the degrees $`-q`, $`q \ge 2`
  ({name}`TauCeti.fibrationLocalSystem_hopfSphere2_cohomologyGrading_eq_bot`); being made of chains,
  it has none in positive degrees either;
* $`H^0(\mathcal{H})` is free of rank one on the class of a point $`x_0` of $`F'`, and
  $`H^{-1}(\mathcal{H})` on the class of $`x_0 \cdot x`, since $`S^3` is $`2`-connected
  ({name}`TauCeti.bijective_smul_homologyπ_point_hopfSphere2`,
  {name}`TauCeti.bijective_smul_homologyπ_act_sphereAttachingCycle_hopfSphere2`);
* hence right multiplication by the class of $`x` is a bijection
  $`H^0(\mathcal{H}) \to H^{-1}(\mathcal{H})`
  ({forward}`TauCeti.bijOn_op_smul_cohomologyGrading_hopfSphere2`).

The Wang sequence of the cell ({name}`TauCeti.cycleCellCocycleCoefficientShortComplex_shortExact`)
then leaves $`H^0(\mathcal{H}) \cong k` in degree $`0` and $`H^{-1}(\mathcal{H}) \cong k` in degree
$`-3` ({name}`TauCeti.isZero_cycleCellCocycle_coefficientCochainComplex_homology_of_bijOn`,
{name}`TauCeti.isIso_homologyMap_cycleCellCocycleCoefficientInl_zero`,
{name}`TauCeti.isIso_homologyMap_cycleCellCocycleCoefficientSnd_neg_two_mul_add_one`). The action of
the loops matters: with coefficients $`\mathcal{F}` on which the attaching cycle acts by zero, the
cohomology of the twisted complex is $`H^t(\mathcal{F}) \times H^{t+2}(\mathcal{F})`
({name}`TauCeti.cycleCellCocycleHomologyEquivOfOpSmulEqZero`), which for the chains on a circle is
the cohomology of $`S^2 \times S^1`, nonzero in the degrees $`-1` and $`-2` as well.

## Main results

* {forward}`TauCeti.bijOn_op_smul_cohomologyGrading_hopfSphere2`: the attaching class of $`S^2` acts
  as a bijection $`H^0(\mathcal{H}) \to H^{-1}(\mathcal{H})`.
* {forward}`TauCeti.isZero_sphereCellCocycle_hopfSphere2_homology`: the twisted homology of $`S^2`
  with coefficients in $`\mathcal{H}` vanishes outside the degrees $`0` and $`-3`.
* {forward}`TauCeti.nonempty_sphereCellCocycle_hopfSphere2_homology_zero_linearEquiv`,
  {forward}`TauCeti.nonempty_sphereCellCocycle_hopfSphere2_homology_neg_three_linearEquiv`: it is
  $`k` in the degrees $`0` and $`-3`.

## References

* H.-C. Wang, _The homology groups of the fibre bundles over a sphere_, Duke Math. J. 16 (1949),
  33–38.
* E. H. Brown, _Twisted tensor products, I_, Ann. of Math. (2) 69 (1959), 223–246.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1 and Theorem 7.2.1 (the
  fibration theorem).
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Example 4.45 (the Hopf
  fibration).
-/

public section

noncomputable section

open CategoryTheory Limits MulOpposite Metric

namespace TauCeti

variable {h : Fintype.card (Fin 3) = 0 + 3} (k : Type) [CommRing k]

/-- The DG local system of the Hopf fibration at the pole. -/
local notation "𝓗" => fibrationLocalSystem k hopfSphere2 (spherePolePoint h)

/-- The attaching cycle of `S²`, as a cycle of the chains on the loops. -/
local notation "xc" =>
  (Subtype.mk (sphereAttachingChain h k)
    (Iff.mpr (IsDGAlgebra.mem_cycles (loopChain_isDGAlgebra Sphere2 (spherePolePoint h) k))
      (cubicalChainDifferential_sphereAttachingChain h k)) :
    IsDGAlgebra.cycles (loopChain_isDGAlgebra Sphere2 (spherePolePoint h) k))

/-- The DG local system of the Hopf fibration has no cohomology outside the degrees $`0` and $`-1`.
-/
private theorem cohomologyGrading_hopfSphere2_eq_bot {p : ℤ} (h0 : p ≠ 0)
    (h1 : p ≠ -((0 + 1 : ℕ) : ℤ)) : (𝓗).isDGRightModule.cohomologyGrading p = ⊥ := by
  rcases lt_or_gt_of_ne h0 with hp | hp
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = -(q : ℤ) := ⟨p.natAbs, by omega⟩
    exact fibrationLocalSystem_hopfSphere2_cohomologyGrading_eq_bot k _ (by omega)
  · exact cubicalChainModule_cohomologyGrading_eq_bot_of_pos _ _ _ hp

/-- The fibre `F'` over the pole of the Moore-path replacement of the Hopf map. -/
local notation "F'" => MooreReplacement.Fiber hopfSphere2 (spherePolePoint h)

/-- The normalized cubical chain complex of `F'`. -/
local notation "C'" => Functor.obj (normalizedCubicalChainComplex k) (TopCat.of F')

/-- The identification of `H_q(F')` with the cohomology of `𝓗` in degree `-q`. -/
local notation "E'" =>
  cubicalChainModuleCohomologyEquiv F' (MooreLoopSpace Sphere2 (spherePolePoint h)) k

/-- The attaching class sends the class in $`H^0(\mathcal{H})` of a point {lean}`x₀` of $`F'` to the
class in $`H^{-1}(\mathcal{H})` of $`x_0 \cdot x`. -/
private theorem op_smul_cohomologyEquiv_point_hopfSphere2 (x₀ : F') (r : k) :
    op xc • (E' 0 (r • (HomologicalComplex.homologyπ C' 0).hom ((ChainComplex.cycles₀Iso C').inv
        (NormalizedCubicalChain.ofCube _ k (SingularCube.point x₀)))) :
          (𝓗).isDGRightModule.Cohomology) =
      E' 1 (r • (HomologicalComplex.homologyπ C' 1).hom
        ((HomologicalComplex.cyclesMap ((normalizedCubicalChainComplex k).map
          (TopCat.ofHom x₀.orbitMap)) 1).hom (sphereAttachingCycle h k))) := by
  -- For `r = 1`, both classes are represented by `x₀ · x`.
  have key : op xc • (E' 0 ((HomologicalComplex.homologyπ C' 0).hom
      ((ChainComplex.cycles₀Iso C').inv
        (NormalizedCubicalChain.ofCube _ k (SingularCube.point x₀)))) :
          (𝓗).isDGRightModule.Cohomology) =
      E' 1 ((HomologicalComplex.homologyπ C' 1).hom
        ((HomologicalComplex.cyclesMap ((normalizedCubicalChainComplex k).map
          (TopCat.ofHom x₀.orbitMap)) 1).hom (sphereAttachingCycle h k))) := by
    rw [cubicalChainModuleCohomologyEquiv_homologyπ, cubicalChainModuleCohomologyEquiv_homologyπ,
      ← Submodule.Quotient.mk_smul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    rw [Submodule.coe_smul_of_tower, IsDGAlgebra.cycles_op_smul_def]
    dsimp only
    have hp : (ConcreteCategory.hom (HomologicalComplex.iCycles C' 0))
        ((ConcreteCategory.hom (ChainComplex.cycles₀Iso C').inv)
          (NormalizedCubicalChain.ofCube _ k (SingularCube.point x₀))) =
        NormalizedCubicalChain.ofCube _ k (SingularCube.point x₀) :=
      ChainComplex.moduleCat_iCycles_cycles₀Iso_inv_apply C' _
    -- The cycle `x₀ · x` is the action of `x` on the `0`-cube at `x₀`.
    have hw : (ConcreteCategory.hom (HomologicalComplex.iCycles C' 1)) _ = _ :=
      x₀.iCycles_cyclesMap_orbitMap (q := 1) (sphereAttachingCycle h k)
    rw [hw, cubicalChainModuleLof_cast, hp, sphereAttachingChain_def]
    exact op_lof_smul_cubicalChainModuleLof _ _
  -- Both sides are `k`-linear in `r`: two linear maps out of `k` agreeing at `1` agree at `r`.
  let L := ((𝓗).isDGRightModule.cohomologyAction (Ideal.Quotient.mk
    (loopChain_isDGAlgebra Sphere2 (spherePolePoint h) k).boundaries.asIdeal xc)).unop
  have hext : L ∘ₗ ((𝓗).isDGRightModule.cohomologyGrading _).subtype ∘ₗ (E' 0).toLinearMap ∘ₗ
        LinearMap.toSpanSingleton k _ ((HomologicalComplex.homologyπ C' 0).hom
          ((ChainComplex.cycles₀Iso C').inv
            (NormalizedCubicalChain.ofCube _ k (SingularCube.point x₀)))) =
      ((𝓗).isDGRightModule.cohomologyGrading _).subtype ∘ₗ (E' 1).toLinearMap ∘ₗ
        LinearMap.toSpanSingleton k _ ((HomologicalComplex.homologyπ C' 1).hom
          ((HomologicalComplex.cyclesMap ((normalizedCubicalChainComplex k).map
            (TopCat.ofHom x₀.orbitMap)) 1).hom (sphereAttachingCycle h k))) :=
    LinearMap.ext_ring (by
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul]
      exact ((𝓗).isDGRightModule.cohomologyAction_mk xc _).trans key)
  exact ((𝓗).isDGRightModule.cohomologyAction_mk xc _).symm.trans (LinearMap.congr_fun hext r)

/-- A point $`x_0` of $`F'`: the image of a point of $`S^3` over the pole. -/
private def hopfFiberPoint : F' :=
  MooreLiftingFunction.fiberIncl hopfSphere2 (spherePolePoint h)
    ⟨_, (hopfSphere2_surjective (spherePolePoint h)).choose_spec⟩

/-- $`H^0(\mathcal{H})` is free of rank one on the class of the point $`x_0` of $`F'`: the linear
equivalence $`r \mapsto r \cdot [x_0]` from {lean}`k`. -/
private def hopfCohomologyZeroEquiv : k ≃ₗ[k] (𝓗).isDGRightModule.cohomologyGrading 0 :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ _)
    (bijective_smul_homologyπ_point_hopfSphere2 k hopfFiberPoint) ≪≫ₗ E' 0 ≪≫ₗ
    LinearEquiv.ofEq _ _ (by simp)

/-- $`H^{-1}(\mathcal{H})` is free of rank one on the class of $`x_0 \cdot x`: the linear
equivalence $`r \mapsto r \cdot [x_0 \cdot x]` from {lean}`k`. -/
private def hopfCohomologyNegOneEquiv :
    k ≃ₗ[k] (𝓗).isDGRightModule.cohomologyGrading (-((0 + 1 : ℕ) : ℤ)) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ _)
    (bijective_smul_homologyπ_act_sphereAttachingCycle_hopfSphere2 k hopfFiberPoint _
      (hopfFiberPoint.iCycles_cyclesMap_orbitMap (sphereAttachingCycle h k))) ≪≫ₗ E' 1

/-- The attaching class sends the generator $`r \cdot [x_0]` of $`H^0(\mathcal{H})` to the generator
$`r \cdot [x_0 \cdot x]` of $`H^{-1}(\mathcal{H})`. -/
private theorem op_smul_hopfCohomologyZeroEquiv (r : k) :
    op xc • (hopfCohomologyZeroEquiv (h := h) k r : (𝓗).isDGRightModule.Cohomology) =
      (hopfCohomologyNegOneEquiv (h := h) k r : (𝓗).isDGRightModule.Cohomology) := by
  simp only [hopfCohomologyZeroEquiv, hopfCohomologyNegOneEquiv, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply]
  exact op_smul_cohomologyEquiv_point_hopfSphere2 k hopfFiberPoint r

/-- *The attaching class of $`S^2` acts as a bijection $`H^0(\mathcal{H}) \to H^{-1}(\mathcal{H})`
on the cohomology of the DG local system of the Hopf fibration*: right multiplication by the class
of the attaching cycle $`x` of the top cell of $`S^2` sends the class of a point $`x_0` of $`F'`, a
generator of $`H^0(\mathcal{H}) \cong k`, to the class of $`x_0 \cdot x`, a generator of
$`H^{-1}(\mathcal{H}) \cong k`. -/
theorem bijOn_op_smul_cohomologyGrading_hopfSphere2 :
    Set.BijOn (fun c : (𝓗).isDGRightModule.Cohomology ↦ op xc • c)
      ((𝓗).isDGRightModule.cohomologyGrading 0)
      ((𝓗).isDGRightModule.cohomologyGrading (-((0 + 1 : ℕ) : ℤ))) := by
  refine ⟨fun c hc ↦ ?_, fun c hc c' hc' hcc' ↦ ?_, fun d hd ↦ ?_⟩
  · obtain ⟨r, hr⟩ := (hopfCohomologyZeroEquiv (h := h) k).surjective ⟨c, hc⟩
    have := op_smul_hopfCohomologyZeroEquiv (h := h) k r
    rw [hr] at this
    exact (congrArg (· ∈ (𝓗).isDGRightModule.cohomologyGrading _) this).mpr
      (hopfCohomologyNegOneEquiv k r).property
  · obtain ⟨r, hr⟩ := (hopfCohomologyZeroEquiv (h := h) k).surjective ⟨c, hc⟩
    obtain ⟨r', hr'⟩ := (hopfCohomologyZeroEquiv (h := h) k).surjective ⟨c', hc'⟩
    have hrr : r = r' := (hopfCohomologyNegOneEquiv (h := h) k).injective <| Subtype.ext <| by
      rw [← op_smul_hopfCohomologyZeroEquiv, ← op_smul_hopfCohomologyZeroEquiv, hr, hr']
      exact hcc'
    exact congrArg Subtype.val (hr.symm.trans (hrr ▸ hr'))
  · obtain ⟨r, hr⟩ := (hopfCohomologyNegOneEquiv (h := h) k).surjective ⟨d, hd⟩
    exact ⟨_, (hopfCohomologyZeroEquiv (h := h) k r).property,
      (op_smul_hopfCohomologyZeroEquiv k r).trans (congrArg Subtype.val hr)⟩

/-- The twisted complex of Brown's cocycle of `S²` with coefficients in the DG local system of the
Hopf fibration. -/
local notation "𝒦" => RowFiniteTwistingCocycle.coefficientCochainComplex (sphereCellCocycle h k)
  (DGRightModuleCat.isDGRightModule (fibrationLocalSystem k hopfSphere2 (spherePolePoint h)))

/-- *The twisted homology of $`S^2` with coefficients in the Hopf fibration vanishes outside the
degrees $`0` and $`-3`*, as the homology of $`S^3` does: the twisted complex of Brown's cocycle
{name}`TauCeti.sphereCellCocycle` of $`S^2` with coefficients in the DG local system of the Hopf
fibration $`S^3 \to S^2` has zero cohomology in every degree $`t \ne 0, -3`. -/
theorem isZero_sphereCellCocycle_hopfSphere2_homology {t : ℤ} (h0 : t ≠ 0) (h3 : t ≠ -3) :
    IsZero ((𝒦).homology t) :=
  isZero_cycleCellCocycle_coefficientCochainComplex_homology_of_bijOn 𝓗
    (sphereAttachingChain_mem h k) (cubicalChainDifferential_sphereAttachingChain h k)
    (fun _ ↦ cohomologyGrading_hopfSphere2_eq_bot k) (bijOn_op_smul_cohomologyGrading_hopfSphere2 k)
    h0 (by omega)

/-- *The twisted homology of $`S^2` with coefficients in the Hopf fibration is {lean}`k` in degree
$`0`*, as $`H_0(S^3)` is: the inclusion of the bottom cell identifies it with $`H^0(\mathcal{H})`,
free of rank one on the class of a point of the fibre. -/
theorem nonempty_sphereCellCocycle_hopfSphere2_homology_zero_linearEquiv :
    Nonempty ((𝒦).homology 0 ≃ₗ[k] k) := by
  have := isIso_homologyMap_cycleCellCocycleCoefficientInl_zero 𝓗 (sphereAttachingChain_mem h k)
    (cubicalChainDifferential_sphereAttachingChain h k) (by omega)
    (fun _ ↦ cohomologyGrading_hopfSphere2_eq_bot k)
  exact ⟨(asIso (HomologicalComplex.homologyMap (cycleCellCocycleCoefficientInl 𝓗
      (sphereAttachingChain_mem h k) (cubicalChainDifferential_sphereAttachingChain h k))
        0)).toLinearEquiv.symm ≪≫ₗ
    shiftedModuleComplexHomologyEquiv.{0, 0, 0, 0} (𝓗).isDGRightModule 0 0 ≪≫ₗ
    (hopfCohomologyZeroEquiv k).symm⟩

/-- *The twisted homology of $`S^2` with coefficients in the Hopf fibration is {lean}`k` in degree
$`-3`*, as $`H_3(S^3)` is: the coefficient of the top cell identifies it with
$`H^{-1}(\mathcal{H})`, free of rank one on the class of a point of the fibre acted on by the
attaching cycle. -/
theorem nonempty_sphereCellCocycle_hopfSphere2_homology_neg_three_linearEquiv :
    Nonempty ((𝒦).homology (-3) ≃ₗ[k] k) := by
  have := isIso_homologyMap_cycleCellCocycleCoefficientSnd_neg_two_mul_add_one 𝓗
    (sphereAttachingChain_mem h k) (cubicalChainDifferential_sphereAttachingChain h k) (by omega)
    (fun _ ↦ cohomologyGrading_hopfSphere2_eq_bot k)
  rw [show -(2 * ((0 + 1 : ℕ) : ℤ) + 1) = -3 by norm_num] at this
  exact ⟨(asIso (HomologicalComplex.homologyMap (cycleCellCocycleCoefficientSnd 𝓗
      (sphereAttachingChain_mem h k) (cubicalChainDifferential_sphereAttachingChain h k))
        (-3))).toLinearEquiv ≪≫ₗ
    shiftedModuleComplexHomologyEquiv.{0, 0, 0, 0} (𝓗).isDGRightModule
      (((0 + 1 : ℕ) : ℤ) + 1) (-3) ≪≫ₗ
    LinearEquiv.ofEq _ _ (by norm_num) ≪≫ₗ (hopfCohomologyNegOneEquiv k).symm⟩

end TauCeti
