/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.PathOfLoops
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConleyZehnder
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.ContinuousPath
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Cylinder
import TauCeti.Geometry.Symplectic.Floer.Sobolev.ModelData
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Topology.Instances.AddCircle.Coe
import scripts.DocRoles

set_option doc.verso true

/-!
# The index of the linearized Floer operator as the index of a trajectory operator

Let $`F` be a finite-dimensional complex inner product space with symplectic form
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle`, and let
$`D_u : W^{1,2}(\mathbb{R} \times S^1, F) \to L^2(\mathbb{R} \times S^1, F)` be the Sobolev
realization ({name}`TauCeti.SymplecticForm.floerSobolevOperator`) of the linearized Floer operator
along a map $`u` of the cylinder, for Floer data $`(J, K_s, K_t)` with compatible almost complex
structures, cylindrical near the ends with end Hamiltonians $`H_-` and $`H_+`, along which $`u` is
asymptotic to nondegenerate one-periodic orbits $`x_-` and $`x_+`. Write
$`S^{\pm}_t = dX_{H^{\pm}_t}(x^{\pm}(t))` for the linearized Hamiltonian vector fields along the
orbits, which are loops of infinitesimally symplectic maps.

This file shows that the index of $`D_u` is the index of the trajectory operator

$`v \mapsto (\iota \circ v)' + A(s) v`,  $`A(s) = i (d/dt - S(s))`,

from $`L^2(\mathbb{R}, H^1(S^1, F)) \cap W^{1,2}(\mathbb{R}, H^0(S^1, F))` to
$`L^2(\mathbb{R}, H^0(S^1, F))` ({name}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`, with
$`\iota` the inclusion of $`H^1(S^1, F)` in $`H^0(S^1, F)` and $`A(s)` the operators $`i` times
{name}`TauCeti.CircleSobolev.loopOperator` with parameter $`1` at $`S(s)` (Lean:
$`i \cdot \operatorname{loopOperator}(1, S(s))`)), for *every* continuous path $`S` of loops from
$`S_-` at $`-\infty` to $`S_+` at $`\infty`
({forward}`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_familyDomainTrajectoryOperator`).
The path need not come from any map or Floer datum, nor consist of infinitesimally symplectic loops.
So the index of the linearized Floer operator along any cylinder between $`x_-` and $`x_+` is
reduced to the index of $`d/ds + A(s)` along a path of asymptotic operators of one's choosing, such
as the segment from $`S_-` to $`S_+`, which is the form in which the index is a spectral flow.

The proof passes through three operators with the same index.

* *Model data.* The index of $`D_u` depends on the data only through the end Hamiltonians
  ({name}`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical_data`), and on the map
  only through its asymptotic orbits
  ({name}`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_of_cylindrical`). So $`D_u` has the
  index of the operator $`D_0` of the model data $`(i, 0, H_{(s, t)})`, with the complex structure
  $`i` and the continuation homotopy $`H` from $`H_-` to $`H_+`
  ({name}`TauCeti.Floer.continuationHomotopy`), along the model map
  $`u_0(s, t) = x_-(t) + \beta(s) (x_+(t) - x_-(t))` ({name}`TauCeti.loopInterpolation`), where
  $`\beta` is {name}`Real.smoothTransition`
  ({name}`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_loopInterpolation`).
* *Paths of loops.* Since $`u_0` and $`H` have period one in $`t`, the linearized vector fields
  $`S_0(s, t) = dX_{H_{(s, t)}}(u_0(s, t))` form a continuous path of loops, equal to $`S_-` for
  $`s \le 0` and to $`S_+` for $`s \ge 1`, and $`D_0` is the realization of
  $`\partial s + i (\partial t - S_0(s, t))`
  ({name}`TauCeti.SymplecticForm.floerJetCoeff_const_eq`). Slicing identifies its index with that of
  the trajectory operator of the path $`S_0`
  ({name}`TauCeti.CylinderSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`).
* *Changing the path.* The asymptotic operators $`i (d/dt - S\pm)` are symmetric through $`\iota`
  ({name}`TauCeti.SymplecticForm.real_inner_I_smul_loopOperator_comm`) and invertible, because the
  orbits are nondegenerate
  ({name}`TauCeti.SymplecticForm.isInvertible_loopOperator_iff_isNondegenerateFixedPt`). The
  difference $`A(s) - i (d/dt - S_+) = -i (S(s) - S_+)` is a multiplication, bounded through
  $`\iota`. So the index of the trajectory operator depends only on the limits $`S\pm`
  ({name}`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq`), and $`S_0` may be
  replaced by any path $`S` with the same limits.

*The Conley–Zehnder difference.* The index of the trajectory operator of a path from $`S_-` to
$`S_+` is $`\operatorname{CZ}(\Psi_+) - \operatorname{CZ}(\Psi_-)`, where $`\Psi\pm` are the
propagators on $`[0, 1]` of the linearized flows $`\zeta' = S^{\pm}_t \zeta`
({name}`TauCeti.Floer.index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub`). So the index
of $`D_u` is $`\operatorname{CZ}(\Psi_+) - \operatorname{CZ}(\Psi_-)`
({forward}`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_conleyZehnderIndex_sub`): this is
the index formula for the linearized Floer operator along a cylinder, with the Conley–Zehnder
indices read in the trivialization of the target $`F`.

*The orbit Conley–Zehnder difference.* The propagators $`\Psi\pm` are the linearized Hamiltonian
flows along the orbits $`x\pm`, whose Conley–Zehnder indices are by definition the Conley–Zehnder
indices of the orbits ({name}`TauCeti.SymplecticForm.orbitConleyZehnderIndex`). So the index of
$`D_u` is $`\operatorname{CZ}(H_+, x_+) - \operatorname{CZ}(H_-, x_-)`
({forward}`TauCeti.SymplecticForm.index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub`), with
no loops of asymptotic operators or propagators among the hypotheses: the index of the linearized
Floer operator along a cylinder depends only on the Conley–Zehnder indices of its asymptotic orbits.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2, on the operator $`\partial s + J \partial t + S` on the
  cylinder as the operator $`d/ds + A(s)` on paths of loops, and on the dependence of its index on
  the asymptotic operators only.
* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1–33.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped NNReal ENNReal Manifold InnerProductSpace

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (stripMeasure)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

/-- The inclusion `H¹(S¹, F) → H⁰(S¹, F)` as a real-linear map. -/
local notation "ι" =>
  ContinuousLinearMap.restrictScalars ℝ (CircleSobolev.inclusion (E := F) zero_le_one)

/-! ### The model data -/

/-- *The linearized vector fields along the model data.* Let {lean}`u₀` be a continuous map of
period one in $`t` which agrees with $`(s, t) \mapsto x_-(t)` near every point with $`s < 0` and
with $`(s, t) \mapsto x_+(t)` near every point with $`s > 1`, and let $`H` be the continuation
homotopy from $`H_-` to $`H_+`. The linearized vector fields $`dX_{H_{(s, t)}}(u_0(s, t))` form a
continuous path of loops from $`S_- = dX_{H_-}(x_-)` at $`-\infty` to $`S_+ = dX_{H_+}(x_+)` at
$`\infty`.
-/
private theorem exists_continuous_eq_fderiv_continuationHomotopy (ω : SymplecticForm F)
    {Hm Hp : ℝ → F → ℝ} (hHm : ContDiff ℝ 2 (uncurry Hm)) (hHmper : Periodic Hm 1)
    (hHp : ContDiff ℝ 2 (uncurry Hp)) (hHpper : Periodic Hp 1) {u₀ : ℝ × ℝ → F}
    (hu₀ : Continuous u₀) (hu₀per : ∀ s t, u₀ (s, t + 1) = u₀ (s, t)) {xm xp : ℝ → F}
    (hu₀m : ∀ z : ℝ × ℝ, z.1 < 0 → u₀ =ᶠ[𝓝 z] fun w ↦ xm w.2)
    (hu₀p : ∀ z : ℝ × ℝ, 1 < z.1 → u₀ =ᶠ[𝓝 z] fun w ↦ xp w.2)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t : ℝ, Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t))
    (hSp : ∀ t : ℝ, Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t)) :
    ∃ S₀ : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F), Continuous S₀ ∧ Tendsto S₀ atBot (𝓝 Sm) ∧
      Tendsto S₀ atTop (𝓝 Sp) ∧ ∀ z : ℝ × ℝ,
        S₀ z.1 z.2 = fderiv ℝ (ω.hamiltonianVectorField (Floer.continuationHomotopy Hm Hp z))
          (u₀ z) := by
  obtain ⟨S₀, hS₀c, hS₀⟩ := ω.exists_continuous_eq_fderiv_hamiltonianVectorField
    (Floer.contDiff_uncurry_continuationHomotopy hHm hHp)
    (fun s t ↦ funext fun y ↦ by simp only [Floer.continuationHomotopy_def, hHmper t, hHpper t])
    hu₀ hu₀per
  have hS₀m (s : ℝ) (hs : s < 0) : S₀ s = Sm := AddCircle.continuousMap_ext_coe fun t ↦ by
    have h := hS₀ (s, t)
    rwa [(hu₀m (s, t) hs).eq_of_nhds, show Floer.continuationHomotopy Hm Hp (s, t) = Hm t from
      funext fun y ↦ Floer.continuationHomotopy_of_nonpos (le_of_lt hs) y, ← hSm t] at h
  have hS₀p (s : ℝ) (hs : 1 < s) : S₀ s = Sp := AddCircle.continuousMap_ext_coe fun t ↦ by
    have h := hS₀ (s, t)
    rwa [(hu₀p (s, t) hs).eq_of_nhds, show Floer.continuationHomotopy Hm Hp (s, t) = Hp t from
      funext fun y ↦ Floer.continuationHomotopy_of_one_le (le_of_lt hs) y, ← hSp t] at h
  exact ⟨S₀, hS₀c,
    tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun s hs ↦ (hS₀m s hs).symm),
    tendsto_const_nhds.congr' ((eventually_gt_atTop 1).mono fun s hs ↦ (hS₀p s hs).symm), hS₀⟩

/-- *The model operator is a trajectory operator.* Let {lean}`u₀` be a $`C^1` map of period one in
$`t` which agrees with $`(s, t) \mapsto x_-(t)` near every point with $`s < 0` and with
$`(s, t) \mapsto x_+(t)` near every point with $`s > 1`. The operator of the model data
$`(i, 0, H_{(s, t)})` along {lean}`u₀` has the index of the trajectory operator
$`v \mapsto (\iota \circ v)' + i (d/dt - S(s)) v` of every continuous path of loops {lean}`S` from
$`S_-` to $`S_+`. -/
private theorem index_continuationHomotopy_eq_familyDomainTrajectoryOperator
    (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {Hm Hp : ℝ → F → ℝ}
    {u₀ : ℝ × ℝ → F} (hu₀ : ContDiff ℝ 1 u₀) (hu₀per : ∀ s t, u₀ (s, t + 1) = u₀ (s, t))
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (hu₀m : ∀ z : ℝ × ℝ, z.1 < 0 → u₀ =ᶠ[𝓝 z] fun w ↦ xm w.2)
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (hu₀p : ∀ z : ℝ × ℝ, 1 < z.1 → u₀ =ᶠ[𝓝 z] fun w ↦ xp w.2)
    {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS : Continuous S)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t : ℝ, Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t))
    (hSp : ∀ t : ℝ, Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t))
    (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s)) :
    (ω.floerSobolevOperator 2
        (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (Floer.continuationHomotopy Hm Hp) u₀).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  -- The linearized vector fields `S₀(s, t) = dX_{H_{(s, t)}}(u₀(s, t))` along the model map form a
  -- path of loops from `S₋` to `S₊`.
  obtain ⟨S₀, hS₀c, hbot₀, htop₀, hS₀⟩ := exists_continuous_eq_fderiv_continuationHomotopy ω
    (hHm.of_le (by norm_num)) hHmper (hHp.of_le (by norm_num)) hHpper hu₀.continuous hu₀per hu₀m
    hu₀p hSm hSp
  -- The model operator is the realization of `∂s + i (∂t - S₀(s, t))`, whose index is that of the
  -- trajectory operator of `S₀`.
  obtain ⟨B, hB⟩ :=
    exists_forall_norm_le_of_tendsto (F := C(AddCircle (1 : ℝ), F →L[ℝ] F)) hS₀c hbot₀ htop₀
  have hM : ∀ᵐ z ∂stripMeasure, ∀ v, ω.floerJetCoeff
      (fun _ _ ↦ (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (Floer.continuationHomotopy Hm Hp) u₀ z v =
        v.2.1 + I • (v.2.2 - S₀ z.1 z.2 v.1) := ae_of_all _ fun z v ↦ by
    rw [floerJetCoeff_const_eq, firstOrderJetCoeff_apply, hS₀ z]
    simp [AlmostComplexStructure.ofComplexModule_apply, sub_eq_add_neg, add_assoc]
  have hMb := memLp_of_ae_apply_eq hS₀c ⟨B, fun s t ↦ ((S₀ s).norm_coe_le_norm t).trans (hB s)⟩ hM
  have hm₀ := (CircleSobolev.continuous_I_smul_loopOperator 1 hS₀c).memLp_top_of_tendsto
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot₀)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 htop₀) μ₀
  rw [floerSobolevOperator_def,
    index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator hMb hM hm₀.coeFn_toLp]
  -- The index of the trajectory operator depends only on the limits `i (d/dt - S±)`.
  have hsymm : ∀ a b, ⟪(I • CircleSobolev.loopOperator 1 Sm) a, ι b⟫_ℝ =
      ⟪ι a, (I • CircleSobolev.loopOperator 1 Sm) b⟫_ℝ := fun a b ↦ by
    simpa only [smul_apply, ContinuousLinearMap.coe_restrictScalars'] using
      ω.real_inner_I_smul_loopOperator_comm hω
        (fun t ↦ ((hHm.of_le (by norm_num)).comp (contDiff_prodMk_right t)).contDiffAt) hSm a b
  have hsymp : ∀ a b, ⟪(I • CircleSobolev.loopOperator 1 Sp) a, ι b⟫_ℝ =
      ⟪ι a, (I • CircleSobolev.loopOperator 1 Sp) b⟫_ℝ := fun a b ↦ by
    simpa only [smul_apply, ContinuousLinearMap.coe_restrictScalars'] using
      ω.real_inner_I_smul_loopOperator_comm hω
        (fun t ↦ ((hHp.of_le (by norm_num)).comp (contDiff_prodMk_right t)).contDiffAt) hSp a b
  have hinvm := (ContinuousLinearMap.isInvertible_I_smul_iff _).2
    ((ω.isInvertible_loopOperator_iff_isNondegenerateFixedPt hXm (hHm.of_le (by norm_num)) hHmper
      hxm hxmper hSm).2 hndm)
  have hinvp := (ContinuousLinearMap.isInvertible_I_smul_iff _).2
    ((ω.isInvertible_loopOperator_iff_isNondegenerateFixedPt hXp (hHp.of_le (by norm_num)) hHpper
      hxp hxpper hSp).2 hndp)
  exact (WeakDerivStep.index_familyDomainTrajectoryOperator_eq
    (CircleSobolev.isCompactOperator_inclusion zero_lt_one) hsymm hinvm hsymp hinvp hAL
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 htop)
    (CircleSobolev.forall_exists_ae_norm_I_smul_loopOperator_sub_apply_le 1 hS hbot htop Sp)
    hm₀.coeFn_toLp
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot₀)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 htop₀)
    (CircleSobolev.forall_exists_ae_norm_I_smul_loopOperator_sub_apply_le 1 hS₀c hbot₀ htop₀
      Sp)).symm

/-! ### The index of the linearized Floer operator -/

/-- *The index of the linearized Floer operator is the index of a trajectory operator.* Let
{lean}`F` be a finite-dimensional complex inner product space whose symplectic form {lean}`ω` is
$`\operatorname{Im} \langle \cdot, \cdot \rangle`. Let the Floer data $`(J, K_s, K_t)` be $`C^1`
(with $`C^2` Hamiltonians) on the whole cylinder, compatible with {lean}`ω`, and cylindrical near
the ends with end Hamiltonians $`H_-` and $`H_+`: one-periodic, jointly $`C^3` time-dependent
Hamiltonians whose suspended vector fields are globally Lipschitz. Let $`x\pm` be one-periodic
orbits of $`H\pm` with $`x\pm(0)` a nondegenerate fixed point of the time-one map, and let {lean}`u`
be a $`C^1` map whose loops converge uniformly to $`x_-` at $`-\infty` and to $`x_+` at $`+\infty`,
with slice defects $`\partial_t u - X_{H^{\pm}_t}(u)` tending uniformly to zero at the corresponding
end. Let {lean}`S` be any continuous path of loops converging to $`S_-` at $`-\infty` and to $`S_+`
at $`\infty`, where $`S^{\pm}_t = dX_{H^{\pm}_t}(x^{\pm}(t))` are the linearized Hamiltonian vector
fields along the orbits. Then the realization
$`D_u : W^{1,2}(\mathbb{R} \times S^1, F) \to L^2(\mathbb{R} \times S^1, F)` of the linearized Floer
operator has the index of the trajectory operator $`v \mapsto (\iota \circ v)' + i (d/dt - S(s)) v`
from $`L^2(\mathbb{R}, H^1(S^1, F)) \cap W^{1,2}(\mathbb{R}, H^0(S^1, F))` to
$`L^2(\mathbb{R}, H^0(S^1, F))`. -/
theorem index_floerSobolevOperator_eq_familyDomainTrajectoryOperator (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F} (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS : Continuous S)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t : ℝ, Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t))
    (hSp : ∀ t : ℝ, Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t))
    (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s)) :
    (ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  -- Pass to the model data `(i, 0, H_{(s, t)})` along the model map
  -- `u₀ = x₋ + β(s) (x₊ - x₋)`, whose index is that of the trajectory operator.
  rw [index_floerSobolevOperator_eq_loopInterpolation ω hω hXm hHm hHmper hXp hHp hHpper hxm
    hxmper hndm hxp hxpper hndp hcyl hJ hKs hKt hJc hu huxm hδm huxp hδp]
  exact index_continuationHomotopy_eq_familyDomainTrajectoryOperator ω hω
    (contDiff_loopInterpolation
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHm.of_le (by norm_num)) hxm)
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHp.of_le (by norm_num)) hxp))
    (periodic_loopInterpolation hxmper hxpper) hXm hHm hHmper hxm
    hxmper hndm (fun _ ↦ eventuallyEq_loopInterpolation_of_fst_neg xm xp) hXp hHp hHpper hxp
    hxpper hndp (fun _ ↦ eventuallyEq_loopInterpolation_of_one_lt_fst xm xp) hS hSm hSp hbot htop
    hAL

/-! ### The index as a Conley–Zehnder difference -/

/-- *The index of the linearized Floer operator is a Conley–Zehnder difference.* Let {lean}`F` be a
finite-dimensional complex inner product space whose symplectic form {lean}`ω` is
$`\operatorname{Im} \langle \cdot, \cdot \rangle`. Let the Floer data $`(J, K_s, K_t)` be $`C^1`
(with $`C^2` Hamiltonians) on the whole cylinder, compatible with {lean}`ω`, and cylindrical near
the ends with end Hamiltonians $`H_-` and $`H_+`: one-periodic, jointly $`C^3` time-dependent
Hamiltonians whose suspended vector fields are globally Lipschitz. Let $`x\pm` be one-periodic
orbits of $`H\pm` with $`x\pm(0)` a nondegenerate fixed point of the time-one map, and let {lean}`u`
be a $`C^1` map whose loops converge uniformly to $`x_-` at $`-\infty` and to $`x_+` at $`+\infty`,
with slice defects $`\partial_t u - X_{H^{\pm}_t}(u)` tending uniformly to zero at the corresponding
end. Let $`\Psi\pm` be the propagators on $`[0, 1]` of the linearized flows
$`\zeta' = S^{\pm}_t \zeta`, where $`S^{\pm}_t = dX_{H^{\pm}_t}(x^{\pm}(t))`. Then the realization
$`D_u : W^{1,2}(\mathbb{R} \times S^1, F) \to L^2(\mathbb{R} \times S^1, F)` of the linearized Floer
operator has index $`\operatorname{CZ}(\Psi_+) - \operatorname{CZ}(\Psi_-)`. -/
theorem index_floerSobolevOperator_eq_conleyZehnderIndex_sub (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F} (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1))
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t : ℝ, Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t))
    (hSp : ∀ t : ℝ, Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t))
    {Bm Bp : F →L[ℝ] F} (Ψm : Path 1 Bm) (Ψp : Path 1 Bp)
    (hΨm : ∀ t v w, imInnerSymplecticForm F (Ψm t v) (Ψm t w) = imInnerSymplecticForm F v w)
    (hΨp : ∀ t v w, imInnerSymplecticForm F (Ψp t v) (Ψp t w) = imInnerSymplecticForm F v w)
    (hΨmf : ∀ t : unitInterval, Ψm t = dysonSeriesLeft (fun r : ℝ ↦ Sm r) t)
    (hΨpf : ∀ t : unitInterval, Ψp t = dysonSeriesLeft (fun r : ℝ ↦ Sp r) t) :
    ((ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψp hΨp -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψm hΨm := by
  -- Read the index along the path of loops `S(s) = S₋ + ψ(s) (S₊ - S₋)`, with `ψ` the smooth
  -- transition, which runs from `S₋` to `S₊`.
  set S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F) := smoothSegmentPath Sm Sp
  have hSc : Continuous S := continuous_smoothSegmentPath Sm Sp
  have hbot : Tendsto S atBot (𝓝 Sm) := tendsto_smoothSegmentPath_atBot Sm Sp
  have htop : Tendsto S atTop (𝓝 Sp) := tendsto_smoothSegmentPath_atTop Sm Sp
  have hm := (CircleSobolev.continuous_I_smul_loopOperator 1 hSc).memLp_top_of_tendsto
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 htop) μ₀
  rw [index_floerSobolevOperator_eq_familyDomainTrajectoryOperator ω hω hcyl hJ hKs hKt hJc hu hXm
    hHm hHmper hxm hxmper hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp hSc hSm hSp hbot
    htop hm.coeFn_toLp]
  exact Floer.index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub
    hSc hbot htop
    (ω.im_inner_apply_add_eq_zero_of_fderiv_hamiltonianVectorField hω
      (fun t ↦ ((hHm.of_le (by norm_num)).comp (contDiff_prodMk_right t)).contDiffAt) hSm)
    (ω.im_inner_apply_add_eq_zero_of_fderiv_hamiltonianVectorField hω
      (fun t ↦ ((hHp.of_le (by norm_num)).comp (contDiff_prodMk_right t)).contDiffAt) hSp)
    ((ω.not_hasEigenvalue_dysonSeriesLeft_iff_isNondegenerateFixedPt hXm
      (hHm.of_le (by norm_num)) hHmper hxm hxmper hSm).2 hndm)
    ((ω.not_hasEigenvalue_dysonSeriesLeft_iff_isNondegenerateFixedPt hXp
      (hHp.of_le (by norm_num)) hHpper hxp hxpper hSp).2 hndp)
    hm.coeFn_toLp Ψm Ψp hΨm hΨp hΨmf hΨpf

/-- *The index of the linearized Floer operator is a difference of orbit Conley–Zehnder indices.*
Let {lean}`F` be a finite-dimensional complex inner product space whose symplectic form {lean}`ω` is
$`\operatorname{Im} \langle \cdot, \cdot \rangle`. Let the Floer data $`(J, K_s, K_t)` be $`C^1`
(with $`C^2` Hamiltonians) on the whole cylinder, compatible with {lean}`ω`, and cylindrical near
the ends with end Hamiltonians $`H_-` and $`H_+`: one-periodic, jointly $`C^3` time-dependent
Hamiltonians whose suspended vector fields are globally Lipschitz. Let $`x\pm` be one-periodic
orbits of $`H\pm` with $`x\pm(0)` a nondegenerate fixed point of the time-one map, and let {lean}`u`
be a $`C^1` map whose loops converge uniformly to $`x_-` at $`-\infty` and to $`x_+` at $`+\infty`,
with slice defects $`\partial_t u - X_{H^{\pm}_t}(u)` tending uniformly to zero at the corresponding
end. Then the realization
$`D_u : W^{1,2}(\mathbb{R} \times S^1, F) \to L^2(\mathbb{R} \times S^1, F)` of the linearized Floer
operator has index $`\operatorname{CZ}(H_+, x_+) - \operatorname{CZ}(H_-, x_-)`, the difference of
the Conley–Zehnder indices of the asymptotic orbits
({name}`TauCeti.SymplecticForm.orbitConleyZehnderIndex`). -/
theorem index_floerSobolevOperator_eq_orbitConleyZehnderIndex_sub (ω : SymplecticForm F)
    (hω : ∀ v w, ω v w = (inner ℂ v w).im) {J : ℝ × ℝ → F → AlmostComplexStructure F}
    {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {Jm Jp : ℝ → F → AlmostComplexStructure F}
    {R : ℝ} {u : ℝ × ℝ → F} (hcyl : Floer.IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u)
    (hJ : ContDiff ℝ 1 fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKs : ContDiff ℝ 2 (uncurry Ks)) (hKt : ContDiff ℝ 2 (uncurry Kt))
    (hJc : ∀ z y, ω.Compatible (J z y)) (hu : ContDiff ℝ 1 u)
    {Km : ℝ≥0} (hXm : LipschitzWith Km (ω.timeDependentHamiltonianSuspension Hm))
    (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t) (hxmper : Periodic xm 1)
    (hndm : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hm hXm 0 1) (xm 0))
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hδm : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hm t)) u (s, t)) 0 atBot
        (Icc 0 1))
    {Kp : ℝ≥0} (hXp : LipschitzWith Kp (ω.timeDependentHamiltonianSuspension Hp))
    (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) (hxpper : Periodic xp 1)
    (hndp : IsNondegenerateFixedPt 𝓘(ℝ, F) (ω.timeDependentHamiltonianFlow Hp hXp 0 1) (xp 0))
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))
    (hδp : TendstoUniformlyOn
      (fun s t ↦ sliceDefect (fun t ↦ ω.hamiltonianVectorField (Hp t)) u (s, t)) 0 atTop
        (Icc 0 1)) :
    ((ω.floerSobolevOperator 2 (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).index : ℝ) =
      ω.orbitConleyZehnderIndex (hHp.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt) -
        ω.orbitConleyZehnderIndex (hHm.of_le (by norm_num))
          (continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt) := by
  have hxmc : Continuous xm := continuous_iff_continuousAt.2 fun t ↦ (hxm t).continuousAt
  have hxpc : Continuous xp := continuous_iff_continuousAt.2 fun t ↦ (hxp t).continuousAt
  -- The linearized vector fields `S±_t = dX_{H±_t}(x±(t))` along the orbits, as loops.
  obtain ⟨Sm, hSm, -⟩ := ω.exists_loop_eq_fderiv_hamiltonianVectorField hHm hHmper
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHm.of_le (by norm_num)) hxm) hxmper
  obtain ⟨Sp, hSp, -⟩ := ω.exists_loop_eq_fderiv_hamiltonianVectorField hHp hHpper
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hHp.of_le (by norm_num)) hxp) hxpper
  -- The propagators of the loops are the linearized flows along the orbits.
  obtain rfl : ω = imInnerSymplecticForm F := SymplecticForm.toBilinForm_injective <|
    LinearMap.ext₂ fun v w ↦ (hω v w).trans (imInnerSymplecticForm_apply v w).symm
  rw [orbitConleyZehnderIndex_def, orbitConleyZehnderIndex_def]
  exact index_floerSobolevOperator_eq_conleyZehnderIndex_sub _ hω hcyl hJ hKs hKt hJc hu hXm hHm
    hHmper hxm hxmper hndm huxm hδm hXp hHp hHpper hxp hxpper hndp huxp hδp hSm hSp _ _
    (apply_linearizedFlowPath_apply _ (hHm.of_le (by norm_num)) hxmc)
    (apply_linearizedFlowPath_apply _ (hHp.of_le (by norm_num)) hxpc)
    (fun t ↦ by
      rw [linearizedFlowPath_apply]; exact congrArg (dysonSeriesLeft · t) (funext hSm).symm)
    (fun t ↦ by
      rw [linearizedFlowPath_apply]; exact congrArg (dysonSeriesLeft · t) (funext hSp).symm)

end TauCeti.SymplecticForm
