/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.SphereResolution
public import TauCeti.AlgebraicTopology.DGLocalSystem.CellResolution.Coefficients
public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation.Cohomology
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.PathLoop
public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.Sphere.BrownModel
import scripts.DocRoles

set_option doc.verso true

/-!
# The sphere with coefficients in its loop chains

For the sphere $`S^n`, $`n = m + 2`, with one $`0`-cell at the pole and one $`n`-cell attached along
the attaching cycle $`x` of its top cell, the free module $`K` of {name}`TauCeti.sphereCellCocycle`
is Brown's semi-free resolution of the ground ring $`k` over the chains $`C_*(\Omega_b S^n; k)` on
the Moore loops: every cycle of $`K` of augmentation zero is a boundary
({name}`TauCeti.exists_sphereCellCocycle_differential_eq_of_loopCellAugmentation_eq_zero`). The
twisted complex with coefficients in the chains on the loops, acted on by right multiplication, is
$`K` itself ({name}`TauCeti.RowFiniteTwistingCocycle.coefficientDifferential_isDGRightModule`), so
it has the homology of the based path space of $`S^n`, that of a point: $`k` in degree $`0`
({forward}`TauCeti.nonempty_sphereCellCocycle_loopChain_homology_zero_linearEquiv`) and zero in
every other degree ({forward}`TauCeti.isZero_sphereCellCocycle_loopChain_homology`). This is the
fibration theorem for the path-loop fibration $`\Omega_b S^n \to P_b S^n \to S^n`, the case of the
sphere's Brown model {name}`TauCeti.sphereBrownModel` of
{name}`TauCeti.BrownModel.isZero_coefficientCochainComplex_loopChain_homology` and
{name}`TauCeti.BrownModel.coefficientCochainComplexLoopChainHomologyZeroEquiv`.

The action matters. With the trivial action of the loops on their chains, through the augmentation
({name}`TauCeti.DGAlgAugmentation.trivialAction`), the attaching cycle, of positive dimension
$`n - 1`, acts by zero, and the twisted complex splits: its cohomology in degree $`q` is
$`H^q(\Omega_b S^n) \times H^{q + n}(\Omega_b S^n)`
({forward}`TauCeti.sphereCellCocycleTrivialActionHomologyEquiv`), in homological terms
$`H_*(S^n) \otimes H_*(\Omega_b S^n)`. It does not vanish in degree $`-n`, where it contains
$`H_0(\Omega_b S^n)` ({forward}`TauCeti.nontrivial_sphereCellCocycle_trivialAction_homology`), so it
is not the homology of a point, while for the action by multiplication it vanishes there.

## Main definitions

* {forward}`TauCeti.sphereCellCocycleTrivialActionHomologyEquiv`: the twisted homology of the sphere
  with coefficients in its loop chains acted on trivially.

## Main results

* {forward}`TauCeti.isZero_sphereCellCocycle_loopChain_homology`,
  {forward}`TauCeti.nonempty_sphereCellCocycle_loopChain_homology_zero_linearEquiv`: with the action
  by multiplication, the twisted homology of the sphere is that of a point.
* {forward}`TauCeti.coe_sphereCellCocycleTrivialActionHomologyEquiv_apply_fst`,
  {forward}`TauCeti.coe_sphereCellCocycleTrivialActionHomologyEquiv_apply_snd`: the components of a
  class are those given by the cell attached along the attaching cycle.
* {forward}`TauCeti.nontrivial_sphereCellCocycle_trivialAction_homology`: this twisted homology is
  nonzero in degree $`-n`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7 (the fibration
  theorem).
-/

public noncomputable section

open CategoryTheory Limits Metric

namespace TauCeti

variable {ι : Type} [Fintype ι] {m : ℕ} (h : Fintype.card ι = m + 3) (k : Type) [CommRing k]

local notation "Sph" => sphere (0 : EuclideanSpace ℝ ι) 1

/-- *The twisted homology of the sphere with the trivial action.* For the sphere $`S^n`,
$`n = m + 2`, the twisted complex of {name}`TauCeti.sphereCellCocycle` with coefficients in the
chains $`C_*(\Omega_b S^n; k)` on the loops, acted on trivially through the augmentation, has
cohomology $`H^q(\Omega_b S^n) \times H^{q + n}(\Omega_b S^n)` in degree {lean}`q`: the attaching
cycle of the top cell acts by zero. By contrast, the free module of
{name}`TauCeti.sphereCellCocycle` is Brown's resolution of {lean}`k`. -/
def sphereCellCocycleTrivialActionHomologyEquiv (q : ℤ) :
    ((sphereCellCocycle h k).coefficientCochainComplex
        ((loopChain_isDGAlgebra Sph (spherePolePoint h) k).isDGRightModule.restrictScalars
          (loopChainAugmentation Sph (spherePolePoint h) k).trivialAction)).homology q ≃ₗ[k]
      (loopChain_isDGAlgebra Sph (spherePolePoint h) k).isDGRightModule.cohomologyGrading q ×
        (loopChain_isDGAlgebra Sph (spherePolePoint h) k).isDGRightModule.cohomologyGrading
          (q + ((m : ℤ) + 2)) :=
  cycleCellCocycleTrivialActionHomologyEquiv _ _ (loopChainAugmentation_sphereAttachingChain h k)
      q ≪≫ₗ
    (LinearEquiv.refl k _).prodCongr
      (LinearEquiv.ofEq _ _ (by rw [show ((m + 1 : ℕ) : ℤ) + 1 = m + 2 by omega]))

/-- The $`e_0`-component of {name}`TauCeti.sphereCellCocycleTrivialActionHomologyEquiv` of a class
is that of {name}`TauCeti.cycleCellCocycleHomologyEquivOfOpSmulEqZero` for the attaching cycle, read
in $`H(\Omega_b S^n)`. -/
@[simp]
theorem coe_sphereCellCocycleTrivialActionHomologyEquiv_apply_fst (q : ℤ)
    (c : ((sphereCellCocycle h k).coefficientCochainComplex
        ((loopChain_isDGAlgebra Sph (spherePolePoint h) k).isDGRightModule.restrictScalars
          (loopChainAugmentation Sph (spherePolePoint h) k).trivialAction)).homology q) :
    ((sphereCellCocycleTrivialActionHomologyEquiv h k q c).1 :
        (loopChain_isDGAlgebra Sph (spherePolePoint h) k).isDGRightModule.Cohomology) =
      IsDGRightModule.restrictScalarsCohomologyEquiv
        (loopChainAugmentation Sph (spherePolePoint h) k).trivialAction
        (loopChain_isDGAlgebra Sph (spherePolePoint h) k).isDGRightModule
        (cycleCellCocycleHomologyEquivOfOpSmulEqZero (sphereAttachingChain_mem h k)
          (cubicalChainDifferential_sphereAttachingChain h k) _
          ((loopChainAugmentation Sph (spherePolePoint h) k).op_smul_eq_zero_of_eq_zero
            (loopChainAugmentation_sphereAttachingChain h k)) q c).1 := by
  unfold sphereCellCocycleTrivialActionHomologyEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    coe_cycleCellCocycleTrivialActionHomologyEquiv_apply_fst]

/-- The $`e_1`-component of {name}`TauCeti.sphereCellCocycleTrivialActionHomologyEquiv` of a class
is that of {name}`TauCeti.cycleCellCocycleHomologyEquivOfOpSmulEqZero` for the attaching cycle, read
in $`H(\Omega_b S^n)`. -/
@[simp]
theorem coe_sphereCellCocycleTrivialActionHomologyEquiv_apply_snd (q : ℤ)
    (c : ((sphereCellCocycle h k).coefficientCochainComplex
        ((loopChain_isDGAlgebra Sph (spherePolePoint h) k).isDGRightModule.restrictScalars
          (loopChainAugmentation Sph (spherePolePoint h) k).trivialAction)).homology q) :
    ((sphereCellCocycleTrivialActionHomologyEquiv h k q c).2 :
        (loopChain_isDGAlgebra Sph (spherePolePoint h) k).isDGRightModule.Cohomology) =
      IsDGRightModule.restrictScalarsCohomologyEquiv
        (loopChainAugmentation Sph (spherePolePoint h) k).trivialAction
        (loopChain_isDGAlgebra Sph (spherePolePoint h) k).isDGRightModule
        (cycleCellCocycleHomologyEquivOfOpSmulEqZero (sphereAttachingChain_mem h k)
          (cubicalChainDifferential_sphereAttachingChain h k) _
          ((loopChainAugmentation Sph (spherePolePoint h) k).op_smul_eq_zero_of_eq_zero
            (loopChainAugmentation_sphereAttachingChain h k)) q c).2 := by
  unfold sphereCellCocycleTrivialActionHomologyEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.coe_ofEq_apply,
    coe_cycleCellCocycleTrivialActionHomologyEquiv_apply_snd]

/-- *With the trivial action the twisted homology of the sphere is not that of a point.* Over a
nontrivial ring {lean}`k`, the twisted homology of $`S^n`, $`n = m + 2`, with coefficients in the
chains on its loops acted on trivially is nonzero in degree $`-n`, where it contains
$`H_0(\Omega_b S^n)`, the class of the constant loop. By contrast, for the action by multiplication
the twisted homology vanishes in this degree
({forward}`TauCeti.isZero_sphereCellCocycle_loopChain_homology`). -/
theorem nontrivial_sphereCellCocycle_trivialAction_homology [Nontrivial k] :
    Nontrivial (((sphereCellCocycle h k).coefficientCochainComplex
        ((loopChain_isDGAlgebra Sph (spherePolePoint h) k).isDGRightModule.restrictScalars
          (loopChainAugmentation Sph (spherePolePoint h) k).trivialAction)).homology
            (-((m : ℤ) + 2))) := by
  have : Nontrivial ((loopChain_isDGAlgebra Sph (spherePolePoint h) k).isDGRightModule
      |>.cohomologyGrading (-((m : ℤ) + 2) + ((m : ℤ) + 2))) := by
    rw [neg_add_cancel]
    exact (loopChainAugmentation Sph (spherePolePoint h) k).nontrivial_cohomologyGrading_zero
  exact (sphereCellCocycleTrivialActionHomologyEquiv h k _).toEquiv.nontrivial

/-- *The twisted homology of the sphere with coefficients in its loop chains vanishes outside degree
$`0`.* For the sphere $`S^n`, $`n = m + 2`, the twisted complex of {name}`TauCeti.sphereCellCocycle`
with coefficients in the chains $`C_*(\Omega_b S^n; k)` on the loops, acted on by right
multiplication, has zero homology in every degree $`q \ne 0`, as the based path space $`P_b S^n`
does. -/
theorem isZero_sphereCellCocycle_loopChain_homology {q : ℤ} (hq : q ≠ 0) :
    IsZero (((sphereCellCocycle h k).coefficientCochainComplex
      (loopChain_isDGAlgebra Sph (spherePolePoint h) k).isDGRightModule).homology q) := by
  simpa only [sphereBrownModel_cocycle] using
    (sphereBrownModel h PUnit.{1} k).isZero_coefficientCochainComplex_loopChain_homology hq

/-- *The twisted homology of the sphere with coefficients in its loop chains is {lean}`k` in degree
$`0`.* For the sphere $`S^n`, $`n = m + 2`, the twisted complex of {name}`TauCeti.sphereCellCocycle`
with coefficients in the chains $`C_*(\Omega_b S^n; k)` on the loops, acted on by right
multiplication, has homology {lean}`k` in degree $`0`, as the based path space $`P_b S^n` does; an
equivalence is {name}`TauCeti.BrownModel.coefficientCochainComplexLoopChainHomologyZeroEquiv` for
the Brown model {name}`TauCeti.sphereBrownModel`. -/
theorem nonempty_sphereCellCocycle_loopChain_homology_zero_linearEquiv :
    Nonempty (((sphereCellCocycle h k).coefficientCochainComplex
      (loopChain_isDGAlgebra Sph (spherePolePoint h) k).isDGRightModule).homology 0 ≃ₗ[k] k) :=
  sphereBrownModel_cocycle h PUnit.{1} k ▸
    ⟨(sphereBrownModel h PUnit.{1} k).coefficientCochainComplexLoopChainHomologyZeroEquiv⟩

end TauCeti
