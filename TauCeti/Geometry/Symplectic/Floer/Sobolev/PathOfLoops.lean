/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.WeightCrossing
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.TrajectoryOperator
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.SpectralFlow
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Slice
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Sobolev.Cylinder.Parametrix
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.ContinuousPath
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import TauCeti.LinearAlgebra.Eigenspace.Det
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import scripts.DocRoles

set_option doc.verso true

/-!
# Fredholm property and index of cylinder operators through paths of loops

Let $`F` be a finite-dimensional complex inner product space and
$`S : \mathbb{R} \to C(S^1, F \to F)`, a continuous map from $`\mathbb{R}` to loops of continuous
real-linear maps of $`F`, a path of loops of real-linear maps. The linear Cauchy–Riemann operator

$`D \xi = \partial s \xi + i (\partial t \xi - S(s, t) \xi)`

on the cylinder has two realizations. On sections, it is the first-order operator
{name}`TauCeti.jetOperator` of its coefficient field on jets, from the Sobolev space
$`W^{1,2}(\mathbb{R} \times S^1, F)` ({name}`TauCeti.CylinderSobolev.H1`) to
$`L^2(\mathbb{R} \times S^1, F)`; this is how the linearized Floer operator along a cylinder reads
in a unitary trivialization. On paths of loops, it is the trajectory operator
$`u \mapsto (\iota \circ u)' + A(s) u` of the asymptotic operators $`A(s) = i (d/dt - S(s))`
({name}`TauCeti.CircleSobolev.loopOperator`), from
$`L^2(\mathbb{R}, H^1(S^1, F)) \cap W^{1,2}(\mathbb{R}, H^0(S^1, F))` to
$`L^2(\mathbb{R}, H^0(S^1, F))` ({name}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`, with
$`\iota` the inclusion of $`H^1(S^1, F)` in $`H^0(S^1, F)`); this is the form in which its index is
a spectral flow.

Slicing a section into the path of its slices intertwines the two realizations
({name}`TauCeti.CylinderSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq`), and it is an
isomorphism of Banach spaces on the domains ({name}`TauCeti.CylinderSobolev.sliceH1Equiv`) and on
the targets ({name}`TauCeti.CylinderSobolev.sliceLpEquiv`). So the two realizations are Fredholm
together
({forward (full := TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator)}`CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator`)
and have the same index
({forward (full := TauCeti.CylinderSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator)}`CylinderSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`).

*The weighted trivial cylinder.* For a loop $`S` independent of $`s`, the operator
$`\partial s + i (\partial t - S_t) - \lambda(s)` is the linearized Floer operator along the
stationary cylinder over an orbit, read in a unitary trivialization, after conjugation by an
exponential weight of slope $`\lambda` (the operator
{name}`TauCeti.SymplecticForm.floerWeightedSobolevOperator`). Its trajectory realization is the path
of weight shifts $`A - \lambda(s) \iota`, whose index is a Conley–Zehnder difference
({name}`TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub`). So
on $`W^{1,2}(\mathbb{R} \times S^1, F)` the operator is Fredholm when the limits $`c_-`, $`c_+` of
$`\lambda` are not eigenvalues of $`A`
({forward (full := TauCeti.Floer.isFredholm_jetOperator_stationaryJetCoeff_sub_smul_fst_comp_subtypeL)}`Floer.isFredholm_jetOperator_stationaryJetCoeff_sub_smul_fst_comp_subtypeL`),
with index $`\operatorname{CZ}(\Psi_{c_+}) - \operatorname{CZ}(\Psi_{c_-})` for the propagators
$`\Psi_c` of $`\zeta' = (S_t - c i) \zeta`
({forward (full := TauCeti.Floer.index_jetOperator_stationaryJetCoeff_sub_smul_fst_comp_subtypeL_eq_conleyZehnderIndex_sub)}`Floer.index_jetOperator_stationaryJetCoeff_sub_smul_fst_comp_subtypeL_eq_conleyZehnderIndex_sub`).

*Paths between nondegenerate loops.* Let $`S` be any continuous path of loops converging to $`S_-`
at $`-\infty` and to $`S_+` at $`\infty`, where $`S\pm` are loops of infinitesimally symplectic maps
for $`\operatorname{Im} \langle \cdot, \cdot \rangle` whose return maps have no fixed vector; the
loops $`S(s)` in between are arbitrary. This is the form a first-order operator
$`\partial s + J \partial t + C` along a cylinder takes once it is read in a unitary trivialization
asymptotic to loops of unitary frames at the ends, as the linearized Floer operator along a cylinder
in a symplectic manifold is read in a unitary frame along the cylinder; its zeroth-order term then
need not be the linearized Hamiltonian vector field along a map. Then
$`\partial s + i (\partial t - S(s, t))` is Fredholm on $`W^{1,2}(\mathbb{R} \times S^1, F)`
({forward (full := TauCeti.Floer.isFredholm_jetOperator_comp_subtypeL_of_tendsto)}`Floer.isFredholm_jetOperator_comp_subtypeL_of_tendsto`),
with index $`\operatorname{CZ}(\Psi_+) - \operatorname{CZ}(\Psi_-)` for the propagators $`\Psi\pm`
of $`\zeta' = S\pm_t \zeta`
({forward (full := TauCeti.Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub)}`Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub`):
slicing reduces both to the trajectory operator of the path, whose index depends only on the limits
({name}`TauCeti.Floer.index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub`). If moreover
the limits are $`C^1`, the operator is Fredholm on $`W^{1,p}(\mathbb{R} \times S^1, F)` for every
$`2 \le p < \infty`
({forward (full := TauCeti.Floer.isFredholm_jetOperator_comp_subtypeL_of_tendsto_of_two_le)}`Floer.isFredholm_jetOperator_comp_subtypeL_of_tendsto_of_two_le`),
the exponents of the nonlinear Floer section: the stationary operators of $`S\pm` are invertible on
$`W^{1,p}` ({name}`TauCeti.Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL`), the
operator has their principal part $`\partial s + i \partial t` and is uniformly close to them far
out on the ends, so the parametrix of the cylinder applies
({name}`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_of_isInvertible`).

## Main results

* {forward (full := TauCeti.CylinderSobolev.sliceLpEquiv_comp_jetOperator_comp_subtypeL)}`CylinderSobolev.sliceLpEquiv_comp_jetOperator_comp_subtypeL`:
  slicing conjugates the realization on $`W^{1,2}(\mathbb{R} \times S^1, F)` to the trajectory
  operator.
* {forward (full := TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator)}`CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator`,
  {forward (full := TauCeti.CylinderSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator)}`CylinderSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`:
  the two realizations are Fredholm together, with the same index.
* {forward (full := TauCeti.Floer.index_jetOperator_stationaryJetCoeff_sub_smul_fst_comp_subtypeL_eq_conleyZehnderIndex_sub)}`Floer.index_jetOperator_stationaryJetCoeff_sub_smul_fst_comp_subtypeL_eq_conleyZehnderIndex_sub`:
  the index of the weighted trivial cylinder on $`W^{1,2}(\mathbb{R} \times S^1, F)` is the
  Conley–Zehnder difference of its ends.
* {forward (full := TauCeti.Floer.isFredholm_jetOperator_comp_subtypeL_of_tendsto)}`Floer.isFredholm_jetOperator_comp_subtypeL_of_tendsto`,
  {forward (full := TauCeti.Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub)}`Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub`:
  along a path of loops between nondegenerate loops, the cylinder operator is Fredholm on
  $`W^{1,2}(\mathbb{R} \times S^1, F)`, with index the Conley–Zehnder difference of its ends.
* {forward (full := TauCeti.Floer.isFredholm_jetOperator_comp_subtypeL_of_tendsto_of_two_le)}`Floer.isFredholm_jetOperator_comp_subtypeL_of_tendsto_of_two_le`:
  the same operator is Fredholm on $`W^{1,p}(\mathbb{R} \times S^1, F)` for every
  $`2 \le p < \infty`.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2, on the operator $`\partial s + J \partial t + S` on the
  cylinder as the operator $`d/ds + A(s)` on paths of loops, and its index as a Conley–Zehnder
  difference.
* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1–33.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal InnerProductSpace Topology

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

/-- A finite-dimensional complex space is complete, as slicing needs. -/
local instance instCompleteSpacePathOfLoops : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

variable {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} {M : ℝ × ℝ → F × F × F →L[ℝ] F}

/-- *Slicing conjugates the cylinder operator to the trajectory operator.* For a path {lean}`S` of
loops with essentially bounded coefficient field {lean}`M` of
$`\partial s + i (\partial t - S(s, t))`, its realization $`D` on
$`W^{1,2}(\mathbb{R} \times S^1, F)` and the trajectory operator
$`T : u \mapsto (\iota \circ u)' + A(s) u` of the asymptotic operators $`A(s) = i (d/dt - S(s))`
satisfy {name}`TauCeti.CylinderSobolev.sliceLpEquiv` $`\circ D = T \circ`
{name}`TauCeti.CylinderSobolev.sliceH1Equiv`: the pointwise intertwining
{name}`TauCeti.CylinderSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq` as an identity of
bounded operators. -/
theorem sliceLpEquiv_comp_jetOperator_comp_subtypeL (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ z ∂stripMeasure, ∀ v, M z v = v.2.1 + Complex.I • (v.2.2 - S z.1 z.2 v.1))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ Complex.I • CircleSobolev.loopOperator 1 (S s)) :
    ((sliceLpEquiv F) : Lp F 2 stripMeasure →L[ℝ] Lp (CircleSobolev 0 F) 2 μ₀).comp
        ((jetOperator 2 stripMeasure M).comp (H1 F).subtypeL) =
      (WeakDerivStep.familyDomainTrajectoryOperator
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).comp
        (sliceH1Equiv F : H1 F →L[ℝ] _) := by
  rw [coe_sliceH1Equiv]
  refine ContinuousLinearMap.ext fun x ↦ Lp.ext ?_
  filter_upwards [familyDomainTrajectoryOperator_sliceH1L_ae_eq hMb hM hAL x] with s hs
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, coeFn_sliceLpEquiv,
    Submodule.subtypeL_apply, hs]

/-- *The cylinder operator and the trajectory operator are Fredholm together.* For a path {lean}`S`
of loops whose coefficient field on jets is essentially bounded, the realization of
$`\partial s + i (\partial t - S(s, t))` on $`W^{1,2}(\mathbb{R} \times S^1, F)` is Fredholm exactly
when the trajectory operator $`u \mapsto (\iota \circ u)' + A(s) u` of the asymptotic operators
$`A(s) = i (d/dt - S(s))` is. -/
theorem isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ z ∂stripMeasure, ∀ v, M z v = v.2.1 + Complex.I • (v.2.2 - S z.1 z.2 v.1))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ Complex.I • CircleSobolev.loopOperator 1 (S s)) :
    ((jetOperator 2 stripMeasure M).comp (H1 F).subtypeL).IsFredholm ↔
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).IsFredholm :=
  ContinuousLinearMap.isFredholm_iff_of_comp_eq (sliceH1Equiv F) (sliceLpEquiv F)
    (sliceLpEquiv_comp_jetOperator_comp_subtypeL hMb hM hAL)

/-- *The cylinder operator and the trajectory operator have the same index.* For a path {lean}`S` of
loops whose coefficient field on jets is essentially bounded, the realization of
$`\partial s + i (\partial t - S(s, t))` on $`W^{1,2}(\mathbb{R} \times S^1, F)` and the trajectory
operator $`u \mapsto (\iota \circ u)' + A(s) u` of the asymptotic operators
$`A(s) = i (d/dt - S(s))` have the same index. -/
theorem index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ z ∂stripMeasure, ∀ v, M z v = v.2.1 + Complex.I • (v.2.2 - S z.1 z.2 v.1))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ Complex.I • CircleSobolev.loopOperator 1 (S s)) :
    ((jetOperator 2 stripMeasure M).comp (H1 F).subtypeL).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).index := by
  rw [← ContinuousLinearMap.index_equiv_comp _ (sliceLpEquiv F),
    sliceLpEquiv_comp_jetOperator_comp_subtypeL hMb hM hAL,
    ContinuousLinearMap.index_comp_equiv]

end TauCeti.CylinderSobolev

namespace TauCeti.Floer

open Complex CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

/-- A finite-dimensional complex space is complete, as slicing needs. -/
local instance instCompleteSpacePathOfLoopsFloer : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

variable {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {lam : ℝ → ℝ} {cbot ctop : ℝ}

/-- The coefficient field of the weighted trivial cylinder
$`\partial s + i (\partial t - S_t) - \lambda(s)` is that of
$`\partial s + i (\partial t - S'(s, t))` for the path of loops $`S'(s) = S - \lambda(s) i`. -/
private theorem stationaryJetCoeff_sub_smul_fst_apply (z : ℝ × ℝ) (v : F × F × F) :
    (stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t) z -
        lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)) v =
      v.2.1 + I • (v.2.2 - (S - lam z.1 • ContinuousMap.const (AddCircle (1 : ℝ))
        (I • ContinuousLinearMap.id ℝ F)) (z.2 : AddCircle (1 : ℝ)) v.1) := by
  simp only [sub_apply, stationaryJetCoeff_apply,
    AlmostComplexStructure.ofComplexModule_apply,
    ContinuousMap.const_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst', smul_sub]
  rw [smul_comm I (lam z.1) (I • v.1), smul_smul, I_mul_I, neg_one_smul, smul_neg]
  abel

omit [FiniteDimensional ℂ F] in
/-- The path of loops $`S - \lambda(s) i` of the weighted trivial cylinder is continuous. -/
private theorem continuous_sub_smul_const_I (hlam : Continuous lam) :
    Continuous fun s ↦ S - lam s • ContinuousMap.const (AddCircle (1 : ℝ))
      (I • ContinuousLinearMap.id ℝ F) :=
  continuous_const.sub (hlam.smul continuous_const)

omit [FiniteDimensional ℂ F] in
/-- The path of loops $`S - \lambda(s) i` of the weighted trivial cylinder is bounded. -/
private theorem exists_norm_sub_smul_const_I_apply_le (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop)) :
    ∃ K, ∀ s t, ‖(S - lam s • ContinuousMap.const (AddCircle (1 : ℝ))
      (I • ContinuousLinearMap.id ℝ F)) t‖ ≤ K := by
  obtain ⟨L, hL⟩ := exists_forall_norm_le_of_tendsto hlam hbot htop
  refine ⟨‖S‖ + L * ‖I • ContinuousLinearMap.id ℝ F‖, fun s t ↦ ?_⟩
  rw [sub_apply, smul_apply, ContinuousMap.const_apply]
  refine (norm_sub_le _ _).trans (add_le_add (S.norm_coe_le_norm t) ?_)
  rw [norm_smul]
  gcongr
  exact hL s

/-- The weight shifts $`A - \lambda(s) \iota` of the asymptotic operator $`A = i (d/dt - S)` have an
$`L^\infty` class. -/
private theorem exists_ae_eq_I_smul_loopOperator_sub_smul (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop)) :
    ∃ AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀,
      AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 S -
        lam s • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ := by
  have hc : Continuous fun s ↦ I • CircleSobolev.loopOperator 1 S -
      lam s • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ :=
    continuous_const.sub (hlam.smul continuous_const)
  have hm := hc.memLp_top_of_tendsto (tendsto_const_nhds.sub (hbot.smul_const _))
    (tendsto_const_nhds.sub (htop.smul_const _)) μ₀
  exact ⟨hm.toLp _, hm.coeFn_toLp⟩

/-- The weighted trivial cylinder on $`W^{1,2}(\mathbb{R} \times S^1, F)` is Fredholm exactly when
the trajectory operator of the weight shifts $`A - \lambda(s) \iota` of its asymptotic operator is,
with the same index. -/
private theorem isFredholm_iff_and_index_eq (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 S -
      lam s • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) :
    (((jetOperator 2 stripMeasure fun z ↦
        stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t) z -
          lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)).comp (H1 F).subtypeL).IsFredholm ↔
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).IsFredholm) ∧
    ((jetOperator 2 stripMeasure fun z ↦
        stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t) z -
          lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)).comp (H1 F).subtypeL).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).index := by
  have hAL' : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1
      (S - lam s • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F)) := by
    filter_upwards [hAL] with s hs
    rw [hs, CircleSobolev.I_smul_loopOperator_sub_smul_const_I]
  have hM := ae_of_all stripMeasure fun z ↦
    stationaryJetCoeff_sub_smul_fst_apply (S := S) (lam := lam) z
  have hMb : MemLp (fun z ↦
      stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t) z -
        lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)) ∞ stripMeasure :=
    memLp_of_ae_apply_eq (continuous_sub_smul_const_I hlam)
      (exists_norm_sub_smul_const_I_apply_le (S := S) hlam hbot htop) hM
  exact ⟨isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator
      (S := fun s ↦ S - lam s • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F)) hMb hM hAL',
    index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator
      (S := fun s ↦ S - lam s • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F)) hMb hM hAL'⟩

/-- *The weighted trivial cylinder is Fredholm on $`W^{1,2}`.* Let {lean}`S` be a loop of
infinitesimally symplectic maps for $`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`,
with asymptotic operator $`A = i (d/dt - S)`, and let $`\lambda` be a continuous slope with limits
$`c_-` at $`-\infty` and $`c_+` at $`\infty` that are not eigenvalues of $`A`. Then the operator
$`\partial s + i (\partial t - S_t) - \lambda(s)` is Fredholm from
$`W^{1,2}(\mathbb{R} \times S^1, F)` to $`L^2(\mathbb{R} \times S^1, F)`. -/
theorem isFredholm_jetOperator_stationaryJetCoeff_sub_smul_fst_comp_subtypeL
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hbot' : (I • CircleSobolev.loopOperator 1 S -
        cbot • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (htop' : (I • CircleSobolev.loopOperator 1 S -
        ctop • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible) :
    ((jetOperator 2 stripMeasure fun z ↦
        stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t) z -
          lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)).comp (H1 F).subtypeL).IsFredholm := by
  obtain ⟨AL, hAL⟩ := exists_ae_eq_I_smul_loopOperator_sub_smul (S := S) hlam hbot htop
  exact (isFredholm_iff_and_index_eq hlam hbot htop hAL).1.2
    (WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_sub_smul
      (CircleSobolev.isCompactOperator_inclusion zero_lt_one)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 S hS) hlam hbot htop hbot' htop' hAL)

/-- *The index of the weighted trivial cylinder on $`W^{1,2}` is a Conley–Zehnder difference.* Let
{lean}`S` be a loop of infinitesimally symplectic maps for
$`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`, with asymptotic operator
$`A = i (d/dt - S)`, and let $`\lambda` be a continuous slope with limits $`c_-` at $`-\infty` and
$`c_+` at $`\infty` that are not eigenvalues of $`A`. Let $`\Psi_-` and $`\Psi_+` be the propagators
on $`[0, 1]` of $`\zeta' = (S_t - c_- i) \zeta` and $`\zeta' = (S_t - c_+ i) \zeta`. Then the
operator $`\partial s + i (\partial t - S_t) - \lambda(s)` from $`W^{1,2}(\mathbb{R} \times S^1, F)`
to $`L^2(\mathbb{R} \times S^1, F)`, the linearized Floer operator along the stationary cylinder
over an orbit in a unitary trivialization after conjugation by a weight of slope $`\lambda`, has
index $`\operatorname{CZ}(\Psi_+) - \operatorname{CZ}(\Psi_-)`. -/
theorem index_jetOperator_stationaryJetCoeff_sub_smul_fst_comp_subtypeL_eq_conleyZehnderIndex_sub
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hbot' : (I • CircleSobolev.loopOperator 1 S -
        cbot • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (htop' : (I • CircleSobolev.loopOperator 1 S -
        ctop • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    {Bbot Btop : F →L[ℝ] F} (Ψbot : Path 1 Bbot) (Ψtop : Path 1 Btop)
    (hΨbot : ∀ t u v, imInnerSymplecticForm F (Ψbot t u) (Ψbot t v) = imInnerSymplecticForm F u v)
    (hΨtop : ∀ t u v, imInnerSymplecticForm F (Ψtop t u) (Ψtop t v) = imInnerSymplecticForm F u v)
    (hΨbotf : ∀ t : unitInterval, Ψbot t = dysonSeriesLeft (fun r ↦ S r - cbot •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t)
    (hΨtopf : ∀ t : unitInterval, Ψtop t = dysonSeriesLeft (fun r ↦ S r - ctop •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t) :
    (((jetOperator 2 stripMeasure fun z ↦
        stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t) z -
          lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)).comp (H1 F).subtypeL).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψtop hΨtop -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψbot hΨbot := by
  obtain ⟨AL, hAL⟩ := exists_ae_eq_I_smul_loopOperator_sub_smul (S := S) hlam hbot htop
  rw [(isFredholm_iff_and_index_eq hlam hbot htop hAL).2]
  exact index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub hS hlam hbot htop
    hbot' htop' AL hAL Ψbot Ψtop hΨbot hΨtop hΨbotf hΨtopf

/-! ### Paths of loops between nondegenerate loops -/

section Path

variable {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
  {M : ℝ × ℝ → F × F × F →L[ℝ] F}

/-- The asymptotic operators $`i (d/dt - S(s))` of a continuous path of loops with limits at both
ends have an $`L^\infty` class. -/
private theorem exists_ae_eq_I_smul_loopOperator (hSc : Continuous S)
    (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp)) :
    ∃ AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀,
      AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) := by
  have hm := (CircleSobolev.continuous_I_smul_loopOperator 1 hSc).memLp_top_of_tendsto
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 htop) μ₀
  exact ⟨hm.toLp _, hm.coeFn_toLp⟩

omit [FiniteDimensional ℂ F] in
/-- The coefficient field of $`\partial s + i (\partial t - S(s, t))` along a continuous path of
loops with limits at both ends is essentially bounded. -/
private theorem memLp_of_tendsto (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm))
    (htop : Tendsto S atTop (𝓝 Sp))
    (hM : ∀ᵐ z ∂stripMeasure, ∀ v, M z v = v.2.1 + I • (v.2.2 - S z.1 z.2 v.1)) :
    MemLp M ∞ stripMeasure := by
  obtain ⟨K, hK⟩ := exists_forall_norm_le_of_tendsto (F := C(AddCircle (1 : ℝ), F →L[ℝ] F)) hSc hbot
    htop
  exact memLp_of_ae_apply_eq hSc ⟨K, fun s t ↦ ((S s).norm_coe_le_norm t).trans (hK s)⟩ hM

/-- The coefficient field of $`\partial s + i (\partial t - S(s, t))` differs from that of the
stationary operator $`\partial s + i (\partial t - S'_t)` by at most the distance from the loop
$`S(s)` to {lean}`S'`. -/
private theorem norm_sub_stationaryJetCoeff_le {S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    {z : ℝ × ℝ} (hz : ∀ v, M z v = v.2.1 + I • (v.2.2 - S z.1 z.2 v.1)) :
    ‖M z - stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun t : ℝ ↦ S' t) z‖ ≤ ‖S z.1 - S'‖ := by
  have hMz : M z = stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun t : ℝ ↦ S z.1 t) z := ContinuousLinearMap.ext fun v ↦ by
    rw [hz, stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply]
  rw [hMz]
  exact (norm_stationaryJetCoeff_sub_le _ _ z).trans
    (ContinuousMap.norm_coe_le_norm (S z.1 - S') z.2)

/-- *The cylinder operator of a path of loops is Fredholm on $`W^{1,2}`.* Let {lean}`S` be a
continuous path of loops converging to $`S_-` at $`-\infty` and to $`S_+` at $`\infty`, loops of
infinitesimally symplectic maps for $`\operatorname{Im} \langle \cdot, \cdot \rangle` whose return
maps have no fixed vector. Then the realization of $`\partial s + i (\partial t - S(s, t))` from
$`W^{1,2}(\mathbb{R} \times S^1, F)` to $`L^2(\mathbb{R} \times S^1, F)`, for any coefficient field
{lean}`M` on jets agreeing with it almost everywhere, is Fredholm. The loops $`S(s)` in between need
not be infinitesimally symplectic.
-/
theorem isFredholm_jetOperator_comp_subtypeL_of_tendsto (hSc : Continuous S)
    (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0)
    (hm : ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hp : ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hM : ∀ᵐ z ∂stripMeasure, ∀ v, M z v = v.2.1 + I • (v.2.2 - S z.1 z.2 v.1)) :
    ((jetOperator 2 stripMeasure M).comp (H1 F).subtypeL).IsFredholm := by
  obtain ⟨AL, hAL⟩ := exists_ae_eq_I_smul_loopOperator hSc hbot htop
  rw [isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator
    (memLp_of_tendsto hSc hbot htop hM) hM hAL]
  exact WeakDerivStep.isFredholm_familyDomainTrajectoryOperator
    (CircleSobolev.isCompactOperator_inclusion zero_lt_one)
    (fun x y ↦ by simpa using CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sm hSm x y)
    (isInvertible_I_smul_loopOperator_iff_not_hasEigenvalue.2 hm)
    (fun x y ↦ by simpa using CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sp hSp x y)
    (isInvertible_I_smul_loopOperator_iff_not_hasEigenvalue.2 hp) hAL
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 htop)
    (CircleSobolev.forall_exists_ae_norm_I_smul_loopOperator_sub_apply_le 1 hSc hbot htop Sp)

/-- *The index of the cylinder operator of a path of loops is a Conley–Zehnder difference.* Let
{lean}`S` be a continuous path of loops converging to $`S_-` at $`-\infty` and to $`S_+` at
$`\infty`, loops of infinitesimally symplectic maps for
$`\operatorname{Im} \langle \cdot, \cdot \rangle` whose return maps have no fixed vector, and let
$`\Psi\pm` be the propagators on $`[0, 1]` of $`\zeta' = S\pm_t \zeta`. Then the realization of
$`\partial s + i (\partial t - S(s, t))` from $`W^{1,2}(\mathbb{R} \times S^1, F)` to
$`L^2(\mathbb{R} \times S^1, F)`, for any coefficient field {lean}`M` on jets agreeing with it
almost everywhere, has index $`\operatorname{CZ}(\Psi_+) - \operatorname{CZ}(\Psi_-)`. This is the
index formula for an operator $`\partial s + J \partial t + C` on the cylinder once it is read in a
unitary trivialization, where its zeroth-order term need not come from a Hamiltonian along a map. -/
theorem index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub (hSc : Continuous S)
    (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0)
    (hm : ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hp : ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hM : ∀ᵐ z ∂stripMeasure, ∀ v, M z v = v.2.1 + I • (v.2.2 - S z.1 z.2 v.1))
    {Bm Bp : F →L[ℝ] F} (Ψm : Path 1 Bm) (Ψp : Path 1 Bp)
    (hΨm : ∀ t u v, imInnerSymplecticForm F (Ψm t u) (Ψm t v) = imInnerSymplecticForm F u v)
    (hΨp : ∀ t u v, imInnerSymplecticForm F (Ψp t u) (Ψp t v) = imInnerSymplecticForm F u v)
    (hΨmf : ∀ t : unitInterval, Ψm t = dysonSeriesLeft (fun r : ℝ ↦ Sm r) t)
    (hΨpf : ∀ t : unitInterval, Ψp t = dysonSeriesLeft (fun r : ℝ ↦ Sp r) t) :
    (((jetOperator 2 stripMeasure M).comp (H1 F).subtypeL).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψp hΨp -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψm hΨm := by
  obtain ⟨AL, hAL⟩ := exists_ae_eq_I_smul_loopOperator hSc hbot htop
  rw [index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator
    (memLp_of_tendsto hSc hbot htop hM) hM hAL]
  exact index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub hSc hbot htop hSm hSp hm hp
    hAL Ψm Ψp hΨm hΨp hΨmf hΨpf

/-- *The cylinder operator of a path of loops is Fredholm on $`W^{1,p}`.* Let {lean}`S` be a
continuous path of loops converging to $`S_-` at $`-\infty` and to $`S_+` at $`\infty`, $`C^1` loops
of infinitesimally symplectic maps for $`\operatorname{Im} \langle \cdot, \cdot \rangle` whose
return maps have no fixed vector. Then for every $`2 \le p < \infty` the realization of
$`\partial s + i (\partial t - S(s, t))` from $`W^{1,p}(\mathbb{R} \times S^1, F)` to
$`L^p(\mathbb{R} \times S^1, F)`, for any coefficient field {lean}`M` on jets agreeing with it
almost everywhere, is Fredholm. This is the exponent range of the nonlinear Floer section. -/
theorem isFredholm_jetOperator_comp_subtypeL_of_tendsto_of_two_le (hSc : Continuous S)
    (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm₁ : ContDiff ℝ 1 fun t : ℝ ↦ Sm t) (hSp₁ : ContDiff ℝ 1 fun t : ℝ ↦ Sp t)
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0)
    (hm : ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hp : ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hM : ∀ᵐ z ∂stripMeasure, ∀ v, M z v = v.2.1 + I • (v.2.2 - S z.1 z.2 v.1))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hpt : p ≠ ∞) :
    ((jetOperator p stripMeasure M).comp (CylinderSobolev.W1p F p).subtypeL).IsFredholm := by
  -- The models at the ends are the stationary operators of `S₋` and `S₊`, invertible because the
  -- return maps have no fixed vector, that is `det (1 - P) ≠ 0`.
  have hdet {T : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hT : ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (fun r : ℝ ↦ T r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) :
      LinearMap.det ((1 - dysonSeriesLeft (fun r : ℝ ↦ T r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
    simpa using (Module.End.det_smul_one_sub_ne_zero_iff _ 1).2
      (not_not.1 (Module.End.hasEigenvalue_iff.not.1 hT))
  have hJc : Continuous fun _ : ℝ ↦
      (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap :=
    continuous_const
  -- The operator has the principal part `∂s + i ∂t` of the models.
  have hprin (T : C(AddCircle (1 : ℝ), F →L[ℝ] F)) : ∀ᵐ z ∂stripMeasure, ∀ a b : F,
      M z (0, a, b) = stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ T t) z (0, a, b) := by
    filter_upwards [hM] with z hz a b
    rw [hz, stationaryJetCoeff_apply, AlmostComplexStructure.ofComplexModule_apply]
    simp
  refine isFredholm_jetOperator_comp_subtypeL_of_isInvertible hpt
    (memLp_of_tendsto hSc hbot htop hM) (memLp_stationaryJetCoeff hJc hSm₁.continuous)
    (memLp_stationaryJetCoeff hJc hSp₁.continuous)
    (isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL hSm₁ hSm (hdet hm) hp2 hpt)
    (isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL hSp₁ hSp (hdet hp) hp2 hpt)
    (hprin Sm) (hprin Sp) (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  -- Far out on each end the coefficient field is within the distance of `S(s)` to the limit.
  · obtain ⟨a, ha⟩ := eventually_atBot.1
      (Metric.tendsto_nhds (α := C(AddCircle (1 : ℝ), F →L[ℝ] F)) |>.1 hbot ε hε)
    refine ⟨-a, ?_⟩
    filter_upwards [hM] with z hz hz1
    refine (norm_sub_stationaryJetCoeff_le hz).trans ?_
    exact (dist_eq_norm (S z.1) Sm ▸ ha z.1 (by linarith)).le
  · obtain ⟨a, ha⟩ := eventually_atTop.1
      (Metric.tendsto_nhds (α := C(AddCircle (1 : ℝ), F →L[ℝ] F)) |>.1 htop ε hε)
    refine ⟨a, ?_⟩
    filter_upwards [hM] with z hz hz1
    refine (norm_sub_stationaryJetCoeff_le hz).trans ?_
    exact (dist_eq_norm (S z.1) Sp ▸ ha z.1 hz1.le).le

end Path

end TauCeti.Floer
