/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.Analysis.PDE.Vortex.Divisor.Velocity.Basic
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.RealChart
public import TauCeti.Analysis.PDE.Vortex.Index
public import TauCeti.Analysis.PDE.Vortex.Sobolev.Adjoint.Inverse
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.PDE.Vortex.Divisor.RealCoordinates
import TauCeti.Analysis.Calculus.ContDiff.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import TauCeti.MeasureTheory.Measure.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel frame of the plane vortices over the divisor space

For $`c \in \mathbb{C}^m`, $`m \ge 1`, let $`y_c` be the normalized plane vortex whose zero divisor
has the symmetric coordinates $`c` ({name}`TauCeti.Vortex.normalizedVortex`), collisions of zeros
included. The kernel of the gauge-fixed operator $`L_{y_c} = d_0^* \oplus d_1` has real dimension
$`2m`, and its divisor coordinates $`E_c : \ker L_{y_c} \simeq \mathbb{C}^m`
({name}`TauCeti.Vortex.normalizedVortexKernelEquiv`) identify it with the tangent space of the
divisor space. This file shows that the resulting frames of the kernels move smoothly with the
divisor: the map

$`c \mapsto (v \mapsto [E_c^{-1} v])`, a map from $`\mathbb{C}^m` to the continuous real-linear maps
from $`\mathbb{C}^m` to $`L^2(\mathbb{C}; \mathbb{R}^4)`

({forward}`TauCeti.Vortex.normalizedVortexKernelFrame`), sending divisor coordinates to the $`L^2`
class of the kernel field, is smooth in operator norm
({forward}`TauCeti.Vortex.contDiff_normalizedVortexKernelFrame`). Each frame is injective
({forward}`TauCeti.Vortex.normalizedVortexKernelFrame_injective`) with range the weak $`L^2` kernel
at $`y_c` ({forward}`TauCeti.Vortex.range_normalizedVortexKernelFrame`), so these are smooth bundle
charts of the moving kernel bundle over the divisor space, in its symmetric coordinates. These are
the charts in which Taubes's slow variables, sections of the kernel bundle along a curve, are
written in divisor coordinates.

*The complex structure.* The complex structure $`J` of variations, acting pointwise on $`L^2`
fields, is multiplication by $`i` in divisor coordinates, $`J(F_c(v)) = F_c(i v)`
({forward}`TauCeti.Vortex.compLpL_normalizedVortexKernelFrame_apply`). So it preserves the weak
kernel, as does its adjoint $`J^{-1} = -J`, and the weak kernel reduces $`J`
({forward}`TauCeti.Vortex.isReducing_weakGaugeFixedKernel_compLpL`).

*The proof.* The velocity of the normalized vortices is the kernel field plus an infinitesimal gauge
transformation, $`\partial_v y_c = E_c^{-1} v + d_0 u` with $`u` the gauge velocity
({name}`TauCeti.Vortex.fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity`), and
infinitesimal gauge transformations are $`L^2`-orthogonal to the kernel
({name}`TauCeti.Vortex.integral_inner_eq_zero_of_mem_deformationCoboundaries`). So $`E_c^{-1} v` is
the $`L^2`-orthogonal projection of the velocity onto the kernel. Both factors are smooth in $`c`:

* the real coordinates of $`y_c` in $`A_m^s` ({forward}`TauCeti.Vortex.normalizedVortexRealCoords`)
  are smooth in $`c` ({forward}`TauCeti.Vortex.contDiff_normalizedVortexRealCoords`), and for
  $`s > 1` the field of continuous representatives of real $`H^s` coordinates is a continuous linear
  function of them, both with values in the bounded continuous functions
  ({name}`TauCeti.Vortex.continuousRepFieldBCF`) and in $`L^2`
  ({name}`TauCeti.Vortex.continuousRepFieldLp`). So the change of the $`L^\infty` class of $`y_c` is
  the class of the field of the change of its coordinates
  ({forward}`TauCeti.Vortex.normalizedVortexLp_sub_normalizedVortexLp`), the $`L^\infty` class of
  $`y_c` is smooth in $`c` ({forward}`TauCeti.Vortex.contDiff_normalizedVortexLp`), and so is the
  $`L^2` class of the velocity, the image of the derivative of the coordinates;
* the projection onto the kernel is {forward_lean}`1 - L* R`, where $`R` is the orthogonal left
  inverse of the adjoint realization $`L^* : H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)`
  ({name}`TauCeti.Vortex.id_sub_sobolevGaugeFixedAdjoint_comp_orthogonalLeftInverse`), and both
  $`L^*` and its orthogonal left inverse depend smoothly on the $`L^\infty` coefficient.

*The moving frame.* Along a family $`\sigma` of divisor coordinates and a family $`\gamma` of kernel
coordinates, the kernel fields $`E_{\sigma(x)}^{-1}(\gamma(x))` have derivative the kernel field of
the derivative of $`\gamma` plus the commutator term $`(\partial_{\sigma'} E^{-1})(\gamma(x))`
({forward}`HasFDerivAt.normalizedVortexKernelFrame_apply`). Over a compact window of divisors the
derivative of the frame is bounded, so the commutator is bounded by a constant times
$`|\partial\sigma| |\gamma|`
({forward}`TauCeti.Vortex.exists_forall_norm_fderiv_normalizedVortexKernelFrame_apply_sub_le`): the
term that the derivatives of the moving kernel projections contribute to the slow block of the
normal model along a curve. This bound is an instance of a general fact about $`C^1` operator
families over compact sets ({name}`IsCompact.exists_forall_norm_fderiv_clm_apply_sub_le`).

## Main definitions

* {forward}`TauCeti.Vortex.normalizedVortexRealCoords`: the real coordinates of the normalized
  vortex in $`A_m^s`.
* {forward}`TauCeti.Vortex.normalizedVortexLp`: the $`L^\infty` class of the normalized vortex.
* {forward}`TauCeti.Vortex.normalizedVortexKernelFrame`: the kernel frame $`v \mapsto [E_c^{-1} v]`
  at $`y_c`.

## Main results

* {forward}`TauCeti.Vortex.normalizedVortexLp_sub_normalizedVortexLp`: the change of the $`L^\infty`
  class of $`y_c` is the class of the field of the change of its real coordinates.
* {forward}`TauCeti.Vortex.contDiff_normalizedVortexLp`: the $`L^\infty` class of $`y_c` is smooth
  in $`c`.
* {forward}`TauCeti.Vortex.contDiff_gaugeFixedKernelToLp_normalizedVortexKernelEquiv_symm`: the
  $`L^2` class of each kernel field $`E_c^{-1} v` is smooth in $`c`.
* {forward}`TauCeti.Vortex.contDiff_normalizedVortexKernelFrame`: the kernel frame is smooth in
  $`c`, in operator norm.
* {forward}`TauCeti.Vortex.range_normalizedVortexKernelFrame`: its range is the weak $`L^2` kernel.
* {forward}`TauCeti.Vortex.compLpL_normalizedVortexKernelFrame_apply`: the complex structure of
  variations acts on the kernel frame as multiplication by $`i` on divisor coordinates.
* {forward}`TauCeti.Vortex.isReducing_weakGaugeFixedKernel_compLpL`: the weak kernel reduces the
  complex structure of variations acting on $`L^2` fields.
* {forward}`TauCeti.Vortex.exists_forall_norm_fderiv_normalizedVortexKernelFrame_apply_sub_le`: the
  commutator of the moving frame is bounded by the velocity of the divisor over compact windows.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
* T. M. Samols, _Vortex scattering_, Comm. Math. Phys. 145 (1992), 149–179.
-/

public section

noncomputable section

open MeasureTheory Filter TopologicalSpace BesselPotentialSpace Module Complex
open scoped ENNReal Topology RealInnerProductSpace ContDiff BesselPotentialSpace
  BoundedContinuousFunction

namespace TauCeti.Vortex

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

variable {m : ℕ}

/-! ### The normalized vortices in real Sobolev coordinates -/

section Coordinates

variable {s : ℝ}

/-- *The real coordinates of the normalized vortex* $`y_c` in $`A_m^s`: the coordinates
$`(H^s_{\mathbb{R}})^4` of $`y_c - x_m`, where $`x_m` is the reference field
({name}`TauCeti.Vortex.SobolevFieldSpace.realSubRef`). -/
def normalizedVortexRealCoords (hm : 0 < m) (h : 0 ≤ s) (c : Fin m → ℂ) :
    Fin 4 → realSubmodule ℂ h :=
  (SobolevFieldSpace.normalizedVortex hm default s c).realSubRef h

/-- The real coordinates of $`y_c` are those of the normalized vortex as a point of $`A_m^s`
({name}`TauCeti.Vortex.SobolevFieldSpace.realSubRef`). -/
theorem normalizedVortexRealCoords_def (hm : 0 < m) (h : 0 ≤ s) (c : Fin m → ℂ) :
    normalizedVortexRealCoords hm h c =
      (SobolevFieldSpace.normalizedVortex hm default s c).realSubRef h :=
  (rfl)

/-- The real coordinates of $`y_c` in $`A_m^s` are smooth in the divisor coordinates $`c`. -/
theorem contDiff_normalizedVortexRealCoords (hm : 0 < m) (h : 0 ≤ s) :
    ContDiff ℝ ∞ (normalizedVortexRealCoords hm h) :=
  SobolevFieldSpace.contDiff_realSubRef_normalizedVortex hm default h

/-- For $`s > 1`, the normalized vortex is the reference field plus the field of continuous
representatives of its real coordinates in $`A_m^s`. -/
theorem normalizedVortex_eq_referenceField_add_continuousRepField (hm : 0 < m) (hs : 1 < s)
    (h : 0 ≤ s) (c : Fin m → ℂ) :
    normalizedVortex c =
      referenceField default m + continuousRepField (normalizedVortexRealCoords hm h c) := by
  rw [normalizedVortexRealCoords_def, SobolevFieldSpace.continuousRepField_realSubRef hs,
    SobolevFieldSpace.coe_normalizedVortex]
  abel

end Coordinates

/-! ### The $`L^\infty` class of the normalized vortex -/

section LInfty

/-- The normalized vortex $`y_c` is essentially bounded. -/
theorem memLp_normalizedVortex (hm : 0 < m) (c : Fin m → ℂ) :
    MemLp (normalizedVortex c) ∞ μ⊤ := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_mem_framedFieldSpace one_lt_two
    (normalizedVortex_mem_framedFieldSpace hm default c 2) (contDiff_normalizedVortex c).continuous
  exact memLp_top_of_bound (contDiff_normalizedVortex c).continuous.aestronglyMeasurable C
    (.of_forall hC)

/-- *The $`L^\infty` class of the normalized vortex* $`y_c`, the coefficient of the realization
{name}`TauCeti.Vortex.sobolevGaugeFixedOperator` at $`y_c`. -/
def normalizedVortexLp (hm : 0 < m) (c : Fin m → ℂ) : Lp (EuclideanSpace ℝ (Fin 4)) ∞ μ⊤ :=
  (memLp_normalizedVortex hm c).toLp _

/-- The $`L^\infty` class of $`y_c` is represented by $`y_c`. -/
theorem normalizedVortexLp_ae_eq (hm : 0 < m) (c : Fin m → ℂ) :
    normalizedVortexLp hm c =ᵐ[μ⊤] normalizedVortex c :=
  (memLp_normalizedVortex hm c).coeFn_toLp

/-- *The change of the $`L^\infty` class of the normalized vortex.* For $`s > 1`, the difference of
the $`L^\infty` classes of $`y_c` and $`y_{c_0}` is the class of the field of continuous
representatives of the change of their real coordinates in $`A_m^s`. -/
theorem normalizedVortexLp_sub_normalizedVortexLp (hm : 0 < m) {s : ℝ} (hs : 1 < s) (h : 0 ≤ s)
    (c c₀ : Fin m → ℂ) :
    normalizedVortexLp hm c - normalizedVortexLp hm c₀ =
      BoundedContinuousFunction.toLpTop μ⊤ ℝ (continuousRepFieldBCF hs
        (normalizedVortexRealCoords hm h c - normalizedVortexRealCoords hm h c₀)) := by
  refine Lp.ext ?_
  filter_upwards [normalizedVortexLp_ae_eq hm c, normalizedVortexLp_ae_eq hm c₀,
    Lp.coeFn_sub (normalizedVortexLp hm c) (normalizedVortexLp hm c₀),
    BoundedContinuousFunction.coeFn_toLpTop μ⊤ (𝕜 := ℝ) (continuousRepFieldBCF hs
      (normalizedVortexRealCoords hm h c - normalizedVortexRealCoords hm h c₀))] with z h₁ h₂ h₃ h₄
  rw [h₃, Pi.sub_apply, h₁, h₂, h₄, continuousRepFieldBCF_apply, map_sub, Pi.sub_apply,
    normalizedVortex_eq_referenceField_add_continuousRepField hm hs h c,
    normalizedVortex_eq_referenceField_add_continuousRepField hm hs h c₀]
  simp

/-- *The $`L^\infty` class of the normalized vortex is smooth in the divisor.* For $`m \ge 1`, the
$`L^\infty` class of the normalized vortex $`y_c` is a smooth function of the symmetric coordinates
$`c \in \mathbb{C}^m` of its divisor, collisions of zeros included. -/
theorem contDiff_normalizedVortexLp (hm : 0 < m) : ContDiff ℝ ∞ (normalizedVortexLp hm) := by
  refine contDiff_iff_contDiffAt.2 fun c₀ ↦ ?_
  have h : normalizedVortexLp hm = fun c ↦ normalizedVortexLp hm c₀ +
      BoundedContinuousFunction.toLpTop μ⊤ ℝ (continuousRepFieldBCF one_lt_two
        (normalizedVortexRealCoords hm zero_le_two c -
          normalizedVortexRealCoords hm zero_le_two c₀)) :=
    funext fun c ↦
      eq_add_of_sub_eq' (normalizedVortexLp_sub_normalizedVortexLp hm one_lt_two _ c c₀)
  rw [h]
  exact (contDiff_const.add (((BoundedContinuousFunction.toLpTop μ⊤ ℝ).comp
    (continuousRepFieldBCF one_lt_two)).contDiff.comp
      ((contDiff_normalizedVortexRealCoords hm _).sub contDiff_const))).contDiffAt

/-- *The adjoint block at a normalized vortex has a continuous left inverse.* For $`m \ge 1`, at the
normalized vortex $`y_c`, $`L_{y_c}^* : H^1(\mathbb{C})^4 \to L^2(\mathbb{C}; \mathbb{R}^4)` is
injective with closed range, so it has a continuous left inverse. -/
theorem hasLeftInverse_sobolevGaugeFixedAdjoint_normalizedVortexLp (hm : 0 < m)
    (c : Fin m → ℂ) : (sobolevGaugeFixedAdjoint (normalizedVortexLp hm c)).HasLeftInverse :=
  hasLeftInverse_sobolevGaugeFixedAdjoint ((contDiff_normalizedVortex c).of_le (by simp))
    (equation_normalizedVortex hm c) (tendsto_normSq_normalizedVortex hm c)
    (normalizedVortexLp_ae_eq hm c)

end LInfty

/-! ### The velocity of the normalized vortices in $`L^2` -/

section Velocity

/-- The $`L^2` class of the velocity $`\partial_v y_c`. -/
private def velocityLp (hm : 0 < m) (c v : Fin m → ℂ) : Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤ :=
  castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure ℂ)).symm
    (continuousRepFieldLp _ (fderiv ℝ (normalizedVortexRealCoords hm zero_le_two) c v))

private theorem velocityLp_ae_eq (hm : 0 < m) (c v : Fin m → ℂ) :
    velocityLp hm c v =ᵐ[μ⊤] fun z ↦ fderiv ℝ (fun c' ↦ normalizedVortex c' z) c v := by
  rw [← SobolevFieldSpace.continuousRepField_fderiv_realSubRef_normalizedVortex hm default
    one_lt_two (h := zero_le_two) c v]
  filter_upwards [ae_restrict_of_ae (coeFn_continuousRepFieldLp one_lt_two
    (fderiv ℝ (normalizedVortexRealCoords hm zero_le_two) c v))] with z hz
  rw [velocityLp, coeFn_castLpₗᵢ]
  exact hz

private theorem contDiff_velocityLp (hm : 0 < m) (v : Fin m → ℂ) :
    ContDiff ℝ ∞ fun c ↦ velocityLp hm c v :=
  (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure ℂ)).symm).contDiff.comp
    ((continuousRepFieldLp _).contDiff.comp
      (((contDiff_normalizedVortexRealCoords hm zero_le_two).fderiv_right le_rfl).clm_apply
        contDiff_const))

end Velocity

/-! ### The kernel fields as projections of the velocities -/

section Projection

variable (hm : 0 < m) (c : Fin m → ℂ)

/-- The identification of the kernel of the realization at $`y_c` with the classical kernel. -/
private abbrev kerEquiv :
    (sobolevGaugeFixedOperator (normalizedVortexLp hm c)).ker ≃ₗ[ℝ]
      gaugeFixedKernel (normalizedVortex c) :=
  kerSobolevGaugeFixedOperatorEquiv (contDiff_normalizedVortex c)
    (fun i n _ ↦ exists_bound_iteratedFDeriv_normalizedVortex hm c i n)
    (normalizedVortexLp_ae_eq hm c)

private theorem sobolevFieldValues_ae_eq_kerEquiv
    (y : (sobolevGaugeFixedOperator (normalizedVortexLp hm c)).ker) :
    sobolevFieldValues y.val =ᵐ[μ⊤] (kerEquiv hm c y : ℂ → EuclideanSpace ℝ (Fin 4)) := by
  filter_upwards [sobolevFieldValues_ae_eq y.val, ae_all_iff.2
    (kerSobolevGaugeFixedOperatorEquiv_apply_ae (contDiff_normalizedVortex c)
      (fun i n _ ↦ exists_bound_iteratedFDeriv_normalizedVortex hm c i n)
      (normalizedVortexLp_ae_eq hm c) y)] with z h₁ h₂
  rw [h₁]
  ext j
  simp [h₂ j]

private instance :
    FiniteDimensional ℝ (sobolevGaugeFixedOperator (normalizedVortexLp hm c)).ker :=
  ((kerEquiv hm c).trans (normalizedVortexKernelEquiv hm c)).symm.finiteDimensional

/-- The $`L^2`-orthogonal projection onto the values of the kernel at $`y_c` sends the velocity
$`\partial_v y_c` to the kernel field $`E^{-1} v`: the velocity differs from it by an infinitesimal
gauge transformation, which is $`L^2`-orthogonal to the kernel. -/
private theorem starProjection_velocityLp (v : Fin m → ℂ) :
    ((sobolevGaugeFixedOperator (normalizedVortexLp hm c)).ker.map
        sobolevFieldValues.toLinearMap).starProjection (velocityLp hm c v) =
      sobolevFieldValues
        ((kerEquiv hm c).symm ((normalizedVortexKernelEquiv hm c).symm v)).val := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.mem_map_of_mem (Subtype.prop _)) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hu := gaugeVelocity_mem_realSobolevFunctions hm c v ((3 : ℕ) + 2 : ℝ)
  have hu3 : ContDiff ℝ 3 (gaugeVelocity hm c v) :=
    contDiff_infty.1 (contDiff_gaugeVelocity hm c v) 3
  have hvel := fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity hm c v
  generalize gaugeVelocity hm c v = u at hu hu3 hvel
  set K := (normalizedVortexKernelEquiv hm c).symm v
  set Y := kerEquiv hm c ⟨y, hy⟩
  have hK : sobolevFieldValues ((kerEquiv hm c).symm K).val =ᵐ[μ⊤]
      (K : ℂ → EuclideanSpace ℝ (Fin 4)) := by
    simpa using sobolevFieldValues_ae_eq_kerEquiv hm c ((kerEquiv hm c).symm K)
  have hY := sobolevFieldValues_ae_eq_kerEquiv hm c ⟨y, hy⟩
  rw [L2.inner_def]
  calc ∫ z, ⟪(velocityLp hm c v - sobolevFieldValues ((kerEquiv hm c).symm K).val) z,
        (sobolevFieldValues.toLinearMap y) z⟫ ∂μ⊤
      = ∫ z, ⟪gaugeDirection (normalizedVortex c) u z, Y.val z⟫ ∂μ⊤ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (velocityLp hm c v)
            (sobolevFieldValues ((kerEquiv hm c).symm K).val), velocityLp_ae_eq hm c v, hK, hY]
          with z h₁ h₂ h₃ h₄
        rw [h₁, Pi.sub_apply, h₂, h₃, ContinuousLinearMap.coe_coe, h₄, congrFun hvel z]
        simp [Y]
    _ = ∫ z, ⟪gaugeDirection (normalizedVortex c) u z, Y.val z⟫ := by
        rw [Measure.restrict_coe_opens_top]
    _ = 0 := integral_inner_eq_zero_of_mem_deformationCoboundaries (k := 3) (by norm_num)
        (normalizedVortex_mem_framedFieldSpace hm default c _)
        (mem_deformationCoboundaries.2 ⟨u, hu, hu3, rfl⟩) Y.property

/-- The projection {forward_lean}`1 - L* R` onto the kernel at $`y_c`, with $`R` the orthogonal left
inverse of the adjoint realization $`L^*`, sends the velocity $`\partial_v y_c` to the kernel field
$`E^{-1} v`. -/
private theorem id_sub_comp_orthogonalLeftInverse_velocityLp (v : Fin m → ℂ) :
    (ContinuousLinearMap.id ℝ (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) -
        sobolevGaugeFixedAdjoint (normalizedVortexLp hm c) ∘L
          (sobolevGaugeFixedAdjoint (normalizedVortexLp hm c)).orthogonalLeftInverse)
        (velocityLp hm c v) =
      sobolevFieldValues
        ((kerEquiv hm c).symm ((normalizedVortexKernelEquiv hm c).symm v)).val := by
  rw [id_sub_sobolevGaugeFixedAdjoint_comp_orthogonalLeftInverse
    ((contDiff_normalizedVortex c).of_le (by simp)) (equation_normalizedVortex hm c)
    (tendsto_normSq_normalizedVortex hm c) (normalizedVortexLp_ae_eq hm c),
    starProjection_velocityLp]

end Projection

/-! ### Smoothness of the kernel frame -/

/-- *The kernel fields in divisor coordinates are smooth in the divisor.* For $`m \ge 1` and
$`v \in \mathbb{C}^m`, the $`L^2` class of the kernel element $`E_c^{-1} v` of the gauge-fixed
operator at the normalized vortex $`y_c`, namely the kernel element with coordinates {lean}`v` under
$`E_c` ({name}`TauCeti.Vortex.normalizedVortexKernelEquiv`), is a smooth function of the symmetric
coordinates $`c \in \mathbb{C}^m` of the divisor of $`y_c`, collisions of zeros included. -/
theorem contDiff_gaugeFixedKernelToLp_normalizedVortexKernelEquiv_symm (hm : 0 < m)
    (v : Fin m → ℂ) :
    ContDiff ℝ ∞ fun c ↦
      gaugeFixedKernelToLp (normalizedVortex c) ((normalizedVortexKernelEquiv hm c).symm v) := by
  have hL := contDiff_sobolevGaugeFixedAdjoint.comp (contDiff_normalizedVortexLp hm)
  have hP : ContDiff ℝ ∞ fun c ↦ ContinuousLinearMap.id ℝ (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) -
      sobolevGaugeFixedAdjoint (normalizedVortexLp hm c) ∘L
        (sobolevGaugeFixedAdjoint (normalizedVortexLp hm c)).orthogonalLeftInverse :=
    contDiff_const.sub (hL.clm_comp (hL.orthogonalLeftInverse
      (hasLeftInverse_sobolevGaugeFixedAdjoint_normalizedVortexLp hm)))
  set e := castLpₗᵢ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 4)) (p := 2)
    (Measure.restrict_coe_opens_top (volume : Measure ℂ))
  have key : (fun c ↦
      gaugeFixedKernelToLp (normalizedVortex c) ((normalizedVortexKernelEquiv hm c).symm v)) =
      fun c ↦ e ((ContinuousLinearMap.id ℝ (Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤) -
        sobolevGaugeFixedAdjoint (normalizedVortexLp hm c) ∘L
          (sobolevGaugeFixedAdjoint (normalizedVortexLp hm c)).orthogonalLeftInverse)
            (velocityLp hm c v)) := by
    funext c
    rw [id_sub_comp_orthogonalLeftInverse_velocityLp]
    refine Lp.ext ?_
    have h := ae_mono (Measure.restrict_coe_opens_top (volume : Measure ℂ)).ge
      (sobolevFieldValues_ae_eq_kerEquiv hm c
        ((kerEquiv hm c).symm ((normalizedVortexKernelEquiv hm c).symm v)))
    filter_upwards [coeFn_gaugeFixedKernelToLp ((normalizedVortexKernelEquiv hm c).symm v), h]
      with z h₁ h₂
    rw [h₁, coeFn_castLpₗᵢ, h₂, LinearEquiv.apply_symm_apply]
  rw [key]
  exact e.contDiff.comp (hP.clm_apply (contDiff_velocityLp hm v))

/-! ### The kernel frame -/

section Frame

variable (hm : 0 < m)

/-- *The kernel frame at the normalized vortex* $`y_c`: the real-linear map
$`\mathbb{C}^m \to L^2(\mathbb{C}; \mathbb{R}^4)` sending divisor coordinates $`v` to the $`L^2`
class of the kernel field $`E_c^{-1} v` of the gauge-fixed operator at $`y_c`
({name}`TauCeti.Vortex.normalizedVortexKernelEquiv`). It is injective with range the weak $`L^2`
kernel at $`y_c`. -/
def normalizedVortexKernelFrame (c : Fin m → ℂ) :
    (Fin m → ℂ) →L[ℝ] Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ) :=
  LinearMap.toContinuousLinearMap ((gaugeFixedKernelToLp (normalizedVortex c)).comp
    (normalizedVortexKernelEquiv hm c).symm.toLinearMap)

@[simp]
theorem normalizedVortexKernelFrame_apply (c v : Fin m → ℂ) :
    normalizedVortexKernelFrame hm c v =
      gaugeFixedKernelToLp (normalizedVortex c) ((normalizedVortexKernelEquiv hm c).symm v) :=
  (rfl)

/-- The kernel frame at $`y_c` is injective. -/
theorem normalizedVortexKernelFrame_injective (c : Fin m → ℂ) :
    Function.Injective (normalizedVortexKernelFrame hm c) :=
  (gaugeFixedKernelToLp_injective _).comp (normalizedVortexKernelEquiv hm c).symm.injective

/-- The kernel frame at $`y_c` spans the weak $`L^2` kernel of the gauge-fixed operator at $`y_c`.
-/
theorem range_normalizedVortexKernelFrame (c : Fin m → ℂ) :
    LinearMap.range (normalizedVortexKernelFrame hm c : (Fin m → ℂ) →ₗ[ℝ] _) =
      weakGaugeFixedKernel (normalizedVortex c) := by
  rw [← range_gaugeFixedKernelToLp (contDiff_normalizedVortex c)
    fun i n _ ↦ exists_bound_iteratedFDeriv_normalizedVortex hm c i n]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)

/-- *The kernel frame is smooth in the divisor.* For $`m \ge 1`, the kernel frame
$`v \mapsto E_c^{-1} v` of the normalized vortex $`y_c` is a smooth function of the symmetric
coordinates $`c \in \mathbb{C}^m` of its divisor, in operator norm, collisions of zeros included: a
smooth chart of the bundle of kernels over the divisor space. -/
theorem contDiff_normalizedVortexKernelFrame :
    ContDiff ℝ ∞ (normalizedVortexKernelFrame hm) :=
  contDiff_clm_apply_iff.2 fun v ↦ by
    simpa only [normalizedVortexKernelFrame_apply] using
      contDiff_gaugeFixedKernelToLp_normalizedVortexKernelEquiv_symm hm v

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- *The derivative of a kernel field along a moving divisor.* Let {lean}`σ` be a family of divisor
coordinates and {lean}`γ` a family of coordinates in the kernel, depending on a parameter {lean}`x`.
The kernel fields $`E_{\sigma(x)}^{-1}(\gamma(x))` have derivative the kernel field of the
derivative of {lean}`γ` plus the _commutator term_ $`(\partial_{\sigma'} E^{-1})(\gamma(x))` coming
from the motion of the kernel with the divisor. -/
theorem _root_.HasFDerivAt.normalizedVortexKernelFrame_apply {σ γ : X → Fin m → ℂ} {x : X}
    {σ' γ' : X →L[ℝ] Fin m → ℂ} (hσ : HasFDerivAt σ σ' x) (hγ : HasFDerivAt γ γ' x) :
    HasFDerivAt (fun y ↦ normalizedVortexKernelFrame hm (σ y) (γ y))
      ((normalizedVortexKernelFrame hm (σ x)).comp γ' +
        ((fderiv ℝ (normalizedVortexKernelFrame hm) (σ x)).comp σ').flip (γ x)) x :=
  ((((contDiff_normalizedVortexKernelFrame hm).differentiable (by simp)) (σ x)).hasFDerivAt.comp
    x hσ).clm_apply hγ

/-- *The commutator of the moving kernel frame is bounded by the velocity of the divisor.* Over a
compact window {lean}`S` of divisor coordinates there is a constant $`C` such that, for all families
of divisor coordinates $`\sigma` and of kernel coordinates $`\gamma` differentiable at $`x` with
$`\sigma x \in S`, the derivative of the kernel fields $`E_{\sigma(y)}^{-1}(\gamma(y))` in a
direction $`d` differs from the kernel field of the derivative of $`\gamma` by at most
$`C |\partial_d \sigma| |\gamma(x)|`. -/
theorem exists_forall_norm_fderiv_normalizedVortexKernelFrame_apply_sub_le {S : Set (Fin m → ℂ)}
    (hS : IsCompact S) :
    ∃ C, ∀ (σ γ : X → Fin m → ℂ) (x d : X), σ x ∈ S → DifferentiableAt ℝ σ x →
      DifferentiableAt ℝ γ x →
      ‖fderiv ℝ (fun y ↦ normalizedVortexKernelFrame hm (σ y) (γ y)) x d -
          normalizedVortexKernelFrame hm (σ x) (fderiv ℝ γ x d)‖ ≤
        C * ‖fderiv ℝ σ x d‖ * ‖γ x‖ :=
  hS.exists_forall_norm_fderiv_clm_apply_sub_le (by simp) fun c _ ↦
    (contDiff_normalizedVortexKernelFrame hm).contDiffAt

end Frame

/-! ### The complex structure of variations on the kernel frame -/

section ComplexStructure

local notation "L²ℝ⁴" => Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)

/-- The complex structure `J` of variations as a bounded operator on `ℝ⁴`. -/
local notation "Jℝ⁴" =>
  (variationComplexStructure : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

variable (hm : 0 < m)

/-- *The complex structure of variations is multiplication by $`i` on the kernel frame.* The
complex structure $`J` of variations, acting pointwise on $`L^2` fields, sends the kernel field
$`F_c v` at the normalized vortex $`y_c` to the kernel field $`F_c(i v)`. -/
theorem compLpL_normalizedVortexKernelFrame_apply (c v : Fin m → ℂ) :
    (Jℝ⁴).compLpL 2 volume (normalizedVortexKernelFrame hm c v) =
      normalizedVortexKernelFrame hm c (I • v) := by
  simp only [normalizedVortexKernelFrame_apply]
  refine compLpL_gaugeFixedKernelToLp _ _ _ fun z ↦ ?_
  rw [normalizedVortexKernelEquiv_symm_I_smul, coe_gaugeFixedKernelAlmostComplexStructure_apply,
    LinearIsometryEquiv.coe_coe'']

/-- The inverse of the complex structure of variations sends the kernel field $`F_c v` to
$`F_c (-(i v))`. -/
theorem compLpL_symm_normalizedVortexKernelFrame_apply (c v : Fin m → ℂ) :
    ((variationComplexStructure.symm : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).compLpL 2 volume
        (normalizedVortexKernelFrame hm c v) =
      normalizedVortexKernelFrame hm c (-(I • v)) := by
  simp only [normalizedVortexKernelFrame_apply]
  refine compLpL_gaugeFixedKernelToLp _ _ _ fun z ↦ ?_
  rw [map_neg, Submodule.coe_neg, Pi.neg_apply, normalizedVortexKernelEquiv_symm_I_smul,
    coe_gaugeFixedKernelAlmostComplexStructure_apply]
  exact variationComplexStructure_symm_apply _

include hm in
/-- The weak kernel at $`y_c` reduces the complex structure of variations acting on $`L^2` fields:
it is preserved by $`J` and by its adjoint $`J^{-1} = -J`. -/
theorem isReducing_weakGaugeFixedKernel_compLpL (c : Fin m → ℂ) :
    (weakGaugeFixedKernel (normalizedVortex c)).IsReducing
      ((Jℝ⁴).compLpL 2 volume : L²ℝ⁴ →L[ℝ] L²ℝ⁴) := by
  rw [ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint,
    ContinuousLinearMap.adjoint_compLpL, LinearIsometryEquiv.adjoint_eq_symm,
    ← range_normalizedVortexKernelFrame hm c]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩ <;> obtain ⟨v, rfl⟩ := hu
  · exact ⟨I • v, (compLpL_normalizedVortexKernelFrame_apply hm c v).symm⟩
  · exact ⟨-(I • v), (compLpL_symm_normalizedVortexKernelFrame_apply hm c v).symm⟩

end ComplexStructure

end TauCeti.Vortex
