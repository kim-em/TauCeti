/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Expansion
public import TauCeti.Analysis.PDE.Vortex.Divisor.Kernel.Metric
public import TauCeti.Analysis.PDE.Vortex.Divisor.Velocity.Basic
public import TauCeti.Analysis.PDE.Vortex.WeakKernel
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.PDE.Vortex.FramedGauge.GaugeLaplacian
import TauCeti.Analysis.PDE.Vortex.Kernel.Coboundary
import TauCeti.MeasureTheory.Function.L2Space
import scripts.DocRoles

set_option doc.verso true

/-!
# The flat limiting equations along a moving family of plane vortices

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on $`V = \mathbb{C}_{\mathrm{base}} \times \mathbb{C}_{\mathrm{normal}}` by plane vortices
in the normal factor whose zero divisors move with the base point. A family
$`\Phi : \mathbb{C} \times \mathbb{C} \to \mathbb{R}^4` of plane fields over the base,
$`\Phi (w, \cdot)` being the plane field over the base point $`w`, is pulled back to the pair on
$`V` with connection $`\Phi_0 e^2 + \Phi_1 e^3` and spinor $`\alpha_{\Phi} u_0`, evaluated at the
base and normal coordinates $`(w(y), z(y))`
($`\operatorname{familyNormalModelConnection}(e, \Phi, 0)`,
$`\operatorname{familyNormalModelSpinor}(e, u_0, \Phi, 0)`). This file computes the flat limiting
equations

$`D_b \psi = 0`,  $`F + {\star F} + q(\psi) / 2 = \omega / 8`,  $`F = -db`

({name}`TauCeti.SeibergWitten.flatDirac`, {name}`TauCeti.SeibergWitten.flatCurvature`) on such a
pair exactly.

*The defect of a moving family.* At a point $`y` over the base point $`w_0 = w(y)`, let
$`x = \Phi (w_0, \cdot)` be the slice of the family there. Then $`\Phi` is the base-independent
family $`x` plus a family that vanishes over $`w_0`. Since the flat equations are quadratic with no
further terms ({name}`TauCeti.SeibergWitten.flatDirac_add_eq_add_flatDeformationDirac_add`,
{name}`TauCeti.SeibergWitten.flatCurvature_add`) and the quadratic remainders vanish where the
spinor variation does, the equations at $`y` are those of the base-independent pullback of $`x`,
plus the normal model rows of the variation at $`x`. Of these rows only the base coupling of the
paired row survives ({name}`TauCeti.SeibergWitten.flatDeformationDirac_familyNormalModel`), so with

$`P = \operatorname{pairedBaseCoupling}(D_w(\Phi)) = \partial_s \Phi + J \partial_t \Phi` at
$`(w_0, z(y))`, $`w = s + i t`,

where $`J` is the complex structure of variations
({name}`TauCeti.Vortex.variationComplexStructure`):

* the Dirac operator is that of the frozen slice plus $`2 (P_2 + i P_3) c(e_0) u_0`
  ({forward (full := TauCeti.SeibergWitten.flatDirac_familyNormalModel_eq_add)}`flatDirac_familyNormalModel_eq_add`);
* the curvature side pairs with $`e_0 \land e_1` as that of the frozen slice, and with
  $`e_0 \land e_2` and $`e_0 \land e_3` as that of the frozen slice minus $`P_0` and $`P_1`
  ({forward (full := TauCeti.SeibergWitten.inner_flatCurvature_familyNormalModel_zero_one)}`inner_flatCurvature_familyNormalModel_zero_one`
  and its companions).

The base-independent pullback of a plane field solves the flat equations at $`y` exactly when the
field solves the normalized plane vortex equations at $`z(y)`
({forward (full := TauCeti.SeibergWitten.flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero)}`flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero`,
the case $`r = 1 / 2` of
{name}`TauCeti.SeibergWitten.sum_covariantDeriv_smul_ι_apply_eq_zero_and_add_hodgeStar_eq_iff`).
More precisely, with $`E` the defects of the normalized plane vortex equations of the field at
$`z(y)` ({name}`TauCeti.Vortex.equation`), the flat Dirac operator of the pullback is
$`2 (E_1 + i E_2) c(e_2) u_0` and its flat curvature side is $`(1 / 8 + E_0) \omega`
({forward (full := TauCeti.SeibergWitten.flatDirac_normalModel_eq)}`flatDirac_normalModel_eq`,
{forward (full := TauCeti.SeibergWitten.flatCurvature_normalModel_eq)}`flatCurvature_normalModel_eq`).
So if the slice $`x` is a vortex at $`z(y)`, the moving family solves the flat equations at $`y`
exactly when $`P` vanishes
({forward (full := TauCeti.SeibergWitten.flatDirac_eq_zero_and_flatCurvature_eq_iff_pairedBaseCoupling_eq_zero)}`flatDirac_eq_zero_and_flatCurvature_eq_iff_pairedBaseCoupling_eq_zero`):
the whole defect of a moving family of plane vortices lies in the paired rows.

*A paired connection.* The same holds with a paired family {forward_lean}`Η` added to the variation,
as long as the section $`\alpha_H` of {forward_lean}`Η` vanishes at $`(w_0, z(y))`: then the spinor
of the variation still vanishes at $`y`, so the flat equations still have no quadratic remainder
there, and the rows of the variation are
$`P = L_x^* H(w_0, \cdot) + \operatorname{pairedBaseCoupling}(D_w(\Phi))` and
$`N = \operatorname{normalBaseCoupling}(D_w(H))`. The Dirac operator gains
$`2 (N_2 + i N_3) c(e_2) u_0`
({forward (full := TauCeti.SeibergWitten.flatDirac_familyNormalModel_eq_add_of_sectionValue_eq_zero)}`flatDirac_familyNormalModel_eq_add_of_sectionValue_eq_zero`),
and the curvature side pairs with $`e_0 \land e_1` as that of the frozen slice plus $`N_1`
({forward (full := TauCeti.SeibergWitten.inner_flatCurvature_familyNormalModel_zero_one_of_sectionValue_eq_zero)}`inner_flatCurvature_familyNormalModel_zero_one_of_sectionValue_eq_zero`
and its companions). So if the slice $`x` is a vortex at $`z(y)`, the pullback solves the flat
equations at $`y` exactly when $`P` and $`N_1, N_2, N_3` vanish
({forward (full := TauCeti.SeibergWitten.flatDirac_eq_zero_and_flatCurvature_eq_iff_of_sectionValue_eq_zero)}`flatDirac_eq_zero_and_flatCurvature_eq_iff_of_sectionValue_eq_zero`).

*The normalized vortex family.* For $`m \ge 1` let $`y_c` be the normalized plane vortex with
divisor coordinates $`c \in \mathbb{C}^m` ({name}`TauCeti.Vortex.normalizedVortex`), and let
$`\sigma : \mathbb{C} \to \mathbb{C}^m` describe a moving divisor. For the family
$`\Phi (w, z) = y_{\sigma w} (z)` the velocity of the vortices
({name}`TauCeti.Vortex.fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity`) is the kernel
field of its divisor coordinates $`E^{-1} v` ({name}`TauCeti.Vortex.normalizedVortexKernelEquiv`)
plus the infinitesimal gauge transformation $`d_0 u_c(v)` of its gauge velocity $`u_c(v)`
({name}`TauCeti.Vortex.gaugeVelocity`), the smooth phase decaying at infinity in Coulomb gauge,
which is real-linear in $`v`; and $`J E^{-1} v = E^{-1}(i v)`. Hence, with $`c = \sigma w`,

$`P = E^{-1}(\partial_s \sigma + i \partial_t \sigma) + d_0 u_c(\partial_s \sigma) + J d_0 u_c(\partial_t \sigma)`

({forward (full := TauCeti.SeibergWitten.pairedBaseCoupling_fderiv_normalizedVortex_eq)}`pairedBaseCoupling_fderiv_normalizedVortex_eq`).
So, apart from an infinitesimal gauge transformation and the rotation by $`J` of another, both
determined linearly by $`\partial_s \sigma` and $`\partial_t \sigma`, the defect of the moving
normalized vortices is the kernel field with divisor coordinates
$`\partial_s \sigma + i \partial_t \sigma = 2 \partial\operatorname{bar}(\sigma)`, the term behind
Taubes's leading slow equation $`\partial\operatorname{bar}(\sigma) = 0` for the divisor of a vortex
along a curve. The frozen version, for kernel-valued variations of one vortex, is
{name (scope := "TauCeti.Analysis.PDE.SeibergWitten.NormalModel.SlowFamily")}`TauCeti.SeibergWitten.pairedBaseCoupling_fderiv_gaugeFixedKernelEquivCoeff_symm`.

*The kernel component.* Infinitesimal gauge transformations and their rotations by $`J` are
$`L^2`-orthogonal to the kernel of $`L_{y_{\sigma w}}`. The projection theorem
{name}`TauCeti.Vortex.starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add` therefore
gives the weak kernel projection of $`P` as $`E^{-1}(2 \partial\operatorname{bar}(\sigma))`
({forward (full := TauCeti.SeibergWitten.starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex)}`starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex`).
This is also the projection onto the image of the classical kernel
({forward (full := TauCeti.SeibergWitten.starProjection_pairedBaseCoupling_fderiv_normalizedVortex)}`starProjection_pairedBaseCoupling_fderiv_normalizedVortex`),
since the two subspaces coincide. Pairing $`P` with any kernel field gives the same integral as
pairing $`E^{-1}(2 \partial\operatorname{bar}(\sigma))` with that field
({forward (full := TauCeti.SeibergWitten.integral_inner_pairedBaseCoupling_fderiv_normalizedVortex)}`integral_inner_pairedBaseCoupling_fderiv_normalizedVortex`).
Thus $`P` is orthogonal to the kernel exactly when $`\partial\operatorname{bar}(\sigma) = 0`
({forward (full := TauCeti.SeibergWitten.forall_integral_inner_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff)}`forall_integral_inner_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff`).
In divisor coordinates, read by the orthogonal left inverse of the kernel frame
({name}`TauCeti.Vortex.normalizedVortexKernelFrame`), the defect is
$`\partial_s \sigma + i \partial_t \sigma` itself
({forward (full := TauCeti.SeibergWitten.orthogonalLeftInverse_normalizedVortexKernelFrame_pairedBaseCoupling_fderiv_normalizedVortex)}`orthogonalLeftInverse_normalizedVortexKernelFrame_pairedBaseCoupling_fderiv_normalizedVortex`).

*The gauge-velocity correction.* The gauge part of the defect is removed by a paired connection
along the base. On the connection components, $`L_x^*` acts as the formal adjoint $`d_0` of the
gauge-fixing row $`d_0^*`, so for the paired family

$`H(w, z) = (-u_{\sigma w}(\partial_s \sigma)(z), u_{\sigma w}(\partial_t \sigma)(z), 0, 0)`,

the connection $`-(u(\partial_s \sigma) e^0 + u(\partial_t \sigma) e^1)` along the base with no
section
({forward (full := TauCeti.SeibergWitten.gaugeVelocityCorrection)}`gaugeVelocityCorrection`),
$`L_x^* H(w, \cdot) = -(d_0 u(\partial_s \sigma) + J d_0 u(\partial_t \sigma))`
({forward (full := TauCeti.SeibergWitten.gaugeFixedAdjoint_gaugeVelocityCorrection)}`gaugeFixedAdjoint_gaugeVelocityCorrection`).
Since the gauge velocity is jointly smooth in the divisor, the direction and the point, the
correction of a $`C^{n+1}` divisor is $`C^n` in $`(w, z)`
({forward (full := TauCeti.SeibergWitten.contDiff_gaugeVelocityCorrection)}`contDiff_gaugeVelocityCorrection`).
Hence the paired row of the variation with this paired family is exactly the kernel field
$`E^{-1}(2 \partial\operatorname{bar}(\sigma))`
({forward (full := TauCeti.SeibergWitten.gaugeFixedAdjoint_gaugeVelocityCorrection_add_pairedBaseCoupling)}`gaugeFixedAdjoint_gaugeVelocityCorrection_add_pairedBaseCoupling`):
{forward_lean}`Η` solves the leading fast equation $`L_x^* H = -(1 - \Pi) P`, $`\Pi` the $`L^2`
projection onto the kernel of $`L_x`. The same holds at $`z` for a paired family agreeing with the
correction near $`z`
({forward (full := TauCeti.SeibergWitten.gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection)}`gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection`).
Along the moving normalized vortices with a paired family {forward_lean}`Η` whose slice over $`w(y)`
agrees with the correction near $`z(y)`, the flat Dirac operator at $`y` is
$`2 (K_2 + i K_3) c(e_0) u_0 + 2 (N_2 + i N_3) c(e_2) u_0` and the curvature side minus
$`\omega / 8` pairs with $`e_0 \land e_1`, $`e_0 \land e_2`, $`e_0 \land e_3` to $`N_1`, $`-K_0`,
$`-K_1`, where $`K = E^{-1}(2 \partial\operatorname{bar}(\sigma))` at $`z(y)` and
$`N = \operatorname{normalBaseCoupling}(D_w(H))`
({forward (full := TauCeti.SeibergWitten.flatDirac_familyNormalModel_normalizedVortex_eq)}`flatDirac_familyNormalModel_normalizedVortex_eq`,
{forward (full := TauCeti.SeibergWitten.inner_flatCurvature_familyNormalModel_normalizedVortex_sub_kahlerForm_zero_one)}`inner_flatCurvature_familyNormalModel_normalizedVortex_sub_kahlerForm_zero_one`
and its companions). So the corrected family solves the flat equations at $`y` exactly when $`K` and
$`N_1, N_2, N_3` vanish there
({forward (full := TauCeti.SeibergWitten.flatDirac_eq_zero_and_flatCurvature_eq_iff_of_eventuallyEq_gaugeVelocityCorrection)}`flatDirac_eq_zero_and_flatCurvature_eq_iff_of_eventuallyEq_gaugeVelocityCorrection`).
When $`\partial\operatorname{bar}(\sigma) = 0` at $`w(y)` only $`N` remains
({forward (full := TauCeti.SeibergWitten.flatDirac_eq_zero_and_flatCurvature_eq_iff_of_dbar_eq_zero)}`flatDirac_eq_zero_and_flatCurvature_eq_iff_of_dbar_eq_zero`):
it involves the base derivative of the correction, which is of second order in the derivatives of
$`\sigma`, while the gauge part of the uncorrected defect is of first order. The statements only ask
that {forward_lean}`Η` be differentiable at the point and agree with the correction over $`w(y)`
near $`z(y)`, so they apply to versions of the correction cut off in the normal direction as well.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open exteriorPower

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex
open scoped RealInnerProductSpace Topology

section FlatEquations

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-! ### Subtracting the frozen slice -/

section Slice

variable {Φ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {y : V}

/-- The family minus its slice over a base point, made constant along the base, is differentiable
where the family is. -/
private theorem differentiableAt_sub_comp_snd
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y)) :
    DifferentiableAt ℝ (Φ - (fun z ↦ Φ (baseCoord e y, z)) ∘ Prod.snd)
      (baseCoord e y, normalCoord e y) :=
  hΦ.sub (differentiableAt_comp_snd_iff.2 hΦ.hasFDerivAt_slice_snd.differentiableAt)

/-- The connection of a family is the base-independent connection of its slice over a base point
plus the connection of the family minus that slice, with the same paired family. -/
private theorem familyNormalModelConnection_eq_add (w₀ : ℂ) :
    familyNormalModelConnection e Φ Η =
      normalModelConnection e (fun z ↦ Φ (w₀, z)) 0 +
        familyNormalModelConnection e (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd) Η := by
  rw [← familyNormalModelConnection_comp_snd, ← familyNormalModelConnection_add, Pi.zero_comp,
    zero_add, add_sub_cancel]

/-- The slice over a base point of the family minus that slice vanishes. -/
private theorem slice_sub_comp_snd_eq_zero (w₀ : ℂ) :
    (fun z ↦ (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (w₀, z)) =
      0 := by
  funext z
  simp

/-- The base derivative of the family minus its slice over a base point is that of the family. -/
private theorem fderiv_sub_comp_snd (w₀ z₀ : ℂ) :
    fderiv ℝ (fun w ↦ (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd :
      ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (w, z₀)) w₀ =
      fderiv ℝ (fun w ↦ Φ (w, z₀)) w₀ := by
  simp only [Pi.sub_apply, Function.comp_apply]
  exact fderiv_sub_const _

/-- Over the base point {lean}`w₀`, the normal row of the normal model at the slice
$`\Phi (w_0, \cdot)`, on the family minus that slice, is the base coupling of the paired family. -/
private theorem normalRow_sub_comp_snd (w₀ z₀ : ℂ) :
    Vortex.gaugeFixedOperator (fun z ↦ Φ (w₀, z))
        (fun z ↦ (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (w₀, z))
        z₀ +
      normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, z₀)) w₀) =
      normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, z₀)) w₀) := by
  rw [slice_sub_comp_snd_eq_zero, Vortex.gaugeFixedOperator_zero, Pi.zero_apply, zero_add]

variable [Fact (finrank ℝ V = 4)]

/-- The spinor of a family is the base-independent spinor of its slice over a base point plus the
spinor of the family minus that slice, with the same paired family. -/
private theorem familyNormalModelSpinor_eq_add (u₀ : positiveHalfSpinors o ρ) (w₀ : ℂ) :
    familyNormalModelSpinor e u₀ Φ Η =
      normalModelSpinor e u₀ (fun z ↦ Φ (w₀, z)) 0 +
        familyNormalModelSpinor e u₀ (Φ - (fun z ↦ Φ (w₀, z)) ∘ Prod.snd) Η := by
  rw [← familyNormalModelSpinor_comp_snd, ← familyNormalModelSpinor_add, Pi.zero_comp, zero_add,
    add_sub_cancel]

/-- The spinor of the family minus its slice over the base point of {lean}`y`, with a paired family
whose section vanishes at the coordinates of {lean}`y`, vanishes at {lean}`y`. -/
private theorem familyNormalModelSpinor_sub_comp_snd_apply (u₀ : positiveHalfSpinors o ρ)
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0) :
    familyNormalModelSpinor e u₀ (Φ - (fun z ↦ Φ (baseCoord e y, z)) ∘ Prod.snd) Η y = 0 := by
  rw [familyNormalModelSpinor_apply, slice_sub_comp_snd_eq_zero, hα]
  simp [Vortex.sectionValue_apply]

end Slice

section MovingFamily

variable [Fact (finrank ℝ V = 4)] {Φ Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {y : V}

variable [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)

/-! ### The frozen slice -/

include hQ h₀ h₂ hu₀ in
/-- *The Dirac operator of a pulled-back plane field.* Let {lean}`x` be a plane field,
differentiable at the normal coordinate $`z(y)` of {lean}`y`. The flat Dirac operator of its
base-independent pullback, with connection $`x_0 e^2 + x_1 e^3` and spinor $`\alpha_x u_0`, is
$`2 (E_1 + i E_2) c(e_2) u_0` at {lean}`y`, where $`E_1`, $`E_2` are the complex-equation defects of
{lean}`x` at $`z(y)`: twice $`\partial\operatorname{bar}_a(\alpha)` on $`e_2`. -/
theorem flatDirac_normalModel_eq {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : DifferentiableAt ℝ x (normalCoord e y)) :
    flatDirac ρ (normalModelConnection e x 0) (fun y' ↦ (normalModelSpinor e u₀ x 0 y' : W)) y =
      (2 * ((Vortex.equation x (normalCoord e y) 1 : ℂ) +
        Vortex.equation x (normalCoord e y) 2 * I)) • ρ (ι Q (e 2)) u₀ := by
  have hα : DifferentiableAt ℝ (Vortex.sectionValue x ∘ normalCoord e) y :=
    (Vortex.differentiableAt_sectionValue_of_differentiableAt hx).comp y
      (normalCoord e).differentiableAt
  have hD := flatDirac_smul_const (ρ := ρ) (b := normalConnection e x) hα (u₀ : W) e
  -- `∂bar_a α` on `e₀` vanishes and on `e₂` is `E₁ + i E₂`, since `z(e₀) = 0` and `z(e₂) = 1`.
  have hd₀ := covariantDBar_normalConnection_apply h₀ h₂ hx (e 0)
  have hd₂ := covariantDBar_normalConnection_apply h₀ h₂ hx (e 2)
  rw [covariantDBar_apply, h₀, normalCoord_apply_zero, (starRingEnd ℂ).map_zero, zero_mul] at hd₀
  rw [covariantDBar_apply, h₂, normalCoord_apply_two, (starRingEnd ℂ).map_one, one_mul] at hd₂
  simp only [Function.comp_apply] at hD
  simp only [normalModelConnection_zero_right, normalModelSpinor_zero_right, Submodule.coe_smul,
    hD, AlmostComplexStructure.sum_smul_ι_apply_of_bivectorExterior_apply hQ h₀ h₂
      (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hu₀)]
  rw [show covariantDeriv (normalConnection e x) (Vortex.sectionValue x ∘ normalCoord e) y (e 0) +
      I * covariantDeriv (normalConnection e x) (Vortex.sectionValue x ∘ normalCoord e) y (e 1) =
        0 by linear_combination 2 * hd₀,
    show covariantDeriv (normalConnection e x) (Vortex.sectionValue x ∘ normalCoord e) y (e 2) +
      I * covariantDeriv (normalConnection e x) (Vortex.sectionValue x ∘ normalCoord e) y (e 3) =
        2 * ((Vortex.equation x (normalCoord e y) 1 : ℂ) +
          Vortex.equation x (normalCoord e y) 2 * I) by linear_combination 2 * hd₂,
    zero_smul, zero_add]

include hQ hkl he h₀ h₂ hρ hu₀ in
/-- *The flat curvature side of a pulled-back plane field.* Let {lean}`x` be a plane field,
differentiable at the normal coordinate $`z(y)` of {lean}`y`. The curvature side
$`F + {\star F} + q(\psi) / 2` of the flat limiting equations on its base-independent pullback is
$`(1 / 8 + E_0) \omega` at {lean}`y`, where $`E_0` is the curvature defect of {lean}`x` at $`z(y)`:
the curvature $`F = -({*i F_a}) e_2 \land e_3` satisfies $`F + {\star F} = -({*i F_a}) \omega`, and
$`q(\alpha u_0) = (|\alpha|^2 / 4) \omega`. -/
theorem flatCurvature_normalModel_eq (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hu₀₁ : ‖u₀‖ = 1) {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hx : DifferentiableAt ℝ x (normalCoord e y)) :
    flatCurvature o ρ hkl (normalModelConnection e x 0) (normalModelSpinor e u₀ x 0) y =
      ((8⁻¹ : ℝ) + Vortex.equation x (normalCoord e y) 0) • J.kahlerForm := by
  have hω := AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂ hkl he
  have hαu₀ : cliffordProjection o ρ J.kahlerForm
      (Vortex.sectionValue x (normalCoord e y) • u₀) =
        Vortex.sectionValue x (normalCoord e y) • u₀ := by
    rw [map_smul, hu₀]
  rw [flatCurvature_def, normalModelConnection_zero_right, normalModelSpinor_zero_right,
    alternatingFormEquiv_symm_neg_extDeriv_normalConnection hx,
    coe_quadraticTwoForm_of_cliffordProjection_apply_eq_self o hQ hkl hω hW hρ hαu₀, map_smul,
    o.hodgeStar_ιMulti_two_three hkl he,
    AlmostComplexStructure.kahlerForm_eq_ιMulti_add_ιMulti h₀ h₂, norm_smul, hu₀₁, mul_one,
    Vortex.sq_norm_sectionValue, Vortex.equation_apply_zero, Vortex.curvature_apply]
  module

include hQ hkl he h₀ h₂ hρ hu₀ in
/-- *The base-independent pullback of a plane field solves the flat equations exactly where it is a
vortex.* Let {lean}`x` be a plane field, differentiable at the normal coordinate $`z(y)` of
{lean}`y`. Its base-independent pullback, with connection $`x_0 e^2 + x_1 e^3` and spinor
$`\alpha_x u_0`, solves the flat limiting equations $`D_b \psi = 0`,
$`F + {\star F} + q(\psi) / 2 = \omega / 8` at {lean}`y` exactly when {lean}`x` solves the
normalized plane vortex equations $`\partial\operatorname{bar}_a(\alpha) = 0`,
$`{*i F_a} = (1 - |\alpha|^2) / 8` at $`z(y)`. This is
{name}`TauCeti.SeibergWitten.sum_covariantDeriv_smul_ι_apply_eq_zero_and_add_hodgeStar_eq_iff` at
$`r = 1 / 2`, in terms of {name}`flatDirac` and {name}`flatCurvature`. -/
theorem flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : DifferentiableAt ℝ x (normalCoord e y)) :
    (flatDirac ρ (normalModelConnection e x 0) (fun y' ↦ (normalModelSpinor e u₀ x 0 y' : W)) y =
          0 ∧
        flatCurvature o ρ hkl (normalModelConnection e x 0) (normalModelSpinor e u₀ x 0) y =
          (8⁻¹ : ℝ) • J.kahlerForm) ↔
      Vortex.equation x (normalCoord e y) = 0 := by
  -- The flat equations at `r = 1 / 2` are the normalized plane vortex equations.
  have h := sum_covariantDeriv_smul_ι_apply_eq_zero_and_add_hodgeStar_eq_iff (hQ := hQ)
    (hkl := hkl) (he := he) (h₀ := h₀) (h₂₃ := h₂) (r := 1 / 2) (by norm_num) hW hρ hu₀ hu₀₁ hx
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Vortex.coupledEquation_one] at h
  rw [← h]
  refine and_congr ?_ ?_
  · have hα : DifferentiableAt ℝ (Vortex.sectionValue x ∘ normalCoord e) y :=
      (Vortex.differentiableAt_sectionValue_of_differentiableAt hx).comp y
        (normalCoord e).differentiableAt
    have hD := flatDirac_smul_const (ρ := ρ) (b := normalConnection e x) hα (u₀ : W) e
    simp only [Function.comp_apply] at hD
    simp [hD]
  · have hq : (quadraticTwoForm o ρ hkl (((√(1 / 2) : ℝ) : ℂ) •
        (Vortex.sectionValue x (normalCoord e y) • u₀)) : ⋀[ℝ]^2 V) =
        (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (Vortex.sectionValue x (normalCoord e y) • u₀) :
          ⋀[ℝ]^2 V) := by
      rw [quadraticTwoForm_smul, Submodule.coe_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
      norm_num
    rw [flatCurvature_eq_iff, normalModelConnection_zero_right, normalModelSpinor_zero_right, hq]
    norm_num

/-! ### The Dirac defect -/

include hQ h₀ h₂ hu₀ in
/-- *The Dirac operator along a moving family with a paired connection.* Let {lean}`Φ` be a family
of plane fields over the base and {lean}`Η` a paired family, both differentiable at the coordinates
$`(w(y), z(y))` of {lean}`y`, the section $`\alpha_H` of {lean}`Η` vanishing there, and let
$`x = \Phi (w(y), \cdot)` be the slice of {lean}`Φ` over the base point of {lean}`y`. The flat Dirac
operator of the pullback of {lean}`(Φ, Η)` at {lean}`y` is that of the base-independent pullback of
$`x`, plus $`2 (P_2 + i P_3) c(e_0) u_0 + 2 (N_2 + i N_3) c(e_2) u_0`, where, at $`(w(y), z(y))`,
$`P = L_x^* H(w(y), \cdot) + \operatorname{pairedBaseCoupling}(D_w(\Phi))` is the paired row and
$`N = \operatorname{normalBaseCoupling}(D_w(H))` the normal row of the variation. Since the spinor
of the variation vanishes at {lean}`y`, the flat equations have no quadratic remainder there. -/
theorem flatDirac_familyNormalModel_eq_add_of_sectionValue_eq_zero
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0) :
    flatDirac ρ (familyNormalModelConnection e Φ Η)
        (fun y' ↦ (familyNormalModelSpinor e u₀ Φ Η y' : W)) y =
      flatDirac ρ (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (fun y' ↦ (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0 y' : W)) y +
        (2 * (((Vortex.gaugeFixedAdjoint (fun z ↦ Φ (baseCoord e y, z))
              (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) +
            pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 2 :
              ℂ) +
          (Vortex.gaugeFixedAdjoint (fun z ↦ Φ (baseCoord e y, z))
              (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) +
            pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 3 *
              I)) • ρ (ι Q (e 0)) u₀ +
        (2 * ((normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 2 :
              ℂ) +
          normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 3 *
            I)) • ρ (ι Q (e 2)) u₀ := by
  have hΞ := differentiableAt_sub_comp_snd hΦ
  rw [familyNormalModelConnection_eq_add (baseCoord e y),
    familyNormalModelSpinor_eq_add u₀ (baseCoord e y),
    flatDirac_add_eq_add_flatDeformationDirac_add e
      (differentiableAt_normalModelSpinor hΦ.hasFDerivAt_slice_snd.differentiableAt
        (differentiableAt_zero _))
      (differentiableAt_familyNormalModelSpinor u₀ hΞ hΗ),
    familyNormalModelSpinor_sub_comp_snd_apply u₀ hα,
    flatDeformationDirac_familyNormalModel hQ h₀ h₂ hu₀ _ hΞ hΗ, normalRow_sub_comp_snd,
    fderiv_sub_comp_snd]
  simp [flatDirac_eq_sum ρ e, covariantDeriv_apply, add_assoc]

include hQ h₀ h₂ hu₀ in
/-- *The Dirac operator along a moving family.* Let {lean}`Φ` be a family of plane fields over the
base, differentiable at the coordinates $`(w(y), z(y))` of {lean}`y`, and $`x = \Phi (w(y), \cdot)`
its slice over the base point of {lean}`y`. The flat Dirac operator of the pullback of {lean}`Φ` at
{lean}`y` is that of the base-independent pullback of $`x`, plus $`2 (P_2 + i P_3) c(e_0) u_0`,
where $`P = \operatorname{pairedBaseCoupling}(D_w(\Phi)) = \partial_s \Phi + J \partial_t \Phi` is
the base coupling of the paired row at $`(w(y), z(y))`. -/
theorem flatDirac_familyNormalModel_eq_add
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y)) :
    flatDirac ρ (familyNormalModelConnection e Φ 0)
        (fun y' ↦ (familyNormalModelSpinor e u₀ Φ 0 y' : W)) y =
      flatDirac ρ (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (fun y' ↦ (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0 y' : W)) y +
        (2 * ((pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)) 2 :
            ℂ) + pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y))
              (baseCoord e y)) 3 * I)) • ρ (ι Q (e 0)) u₀ := by
  rw [flatDirac_familyNormalModel_eq_add_of_sectionValue_eq_zero hQ h₀ h₂ hu₀ hΦ
    (differentiableAt_zero _) (Vortex.sectionValue_zero _)]
  simp

/-! ### The curvature defect -/

/-- The flat curvature side on a family is that of the base-independent pullback of its slice over
the base point of {lean}`y`, plus the curvature row of the family minus that slice, when the section
of the paired family vanishes at the coordinates of {lean}`y`. -/
private theorem flatCurvature_familyNormalModel_eq_add
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0) :
    flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η) (familyNormalModelSpinor e u₀ Φ Η)
        y =
      flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y +
        flatDeformationCurvature o ρ hkl
          (familyNormalModelConnection e (Φ - (fun z ↦ Φ (baseCoord e y, z)) ∘ Prod.snd) Η)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0)
          (familyNormalModelSpinor e u₀ (Φ - (fun z ↦ Φ (baseCoord e y, z)) ∘ Prod.snd) Η) y := by
  rw [familyNormalModelConnection_eq_add (baseCoord e y),
    familyNormalModelSpinor_eq_add u₀ (baseCoord e y),
    flatCurvature_add hkl
      (differentiableAt_normalModelConnection hΦ.hasFDerivAt_slice_snd.differentiableAt
        (differentiableAt_zero _))
      (differentiableAt_familyNormalModelConnection (differentiableAt_sub_comp_snd hΦ) hΗ),
    familyNormalModelSpinor_sub_comp_snd_apply u₀ hα, quadraticTwoForm_zero]
  simp

include hQ hkl he h₀ h₂ hρ hu₀

/-- *The flat curvature along a moving family with a paired connection, along $`e_0 \land e_1`.* For
a family {lean}`Φ` of plane fields and a paired family {lean}`Η`, both differentiable at the
coordinates of {lean}`y`, the section $`\alpha_H` of {lean}`Η` vanishing there, the curvature side
of the flat limiting equations on the pullback of {lean}`(Φ, Η)` pairs with $`e_0 \land e_1` at
{lean}`y` as that on the base-independent pullback of the slice $`\Phi (w(y), \cdot)`, plus the
component $`N_1 = \partial_s H_1 + \partial_t H_0` of the base coupling
$`N = \operatorname{normalBaseCoupling}(D_w(H))`. -/
theorem inner_flatCurvature_familyNormalModel_zero_one_of_sectionValue_eq_zero (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0) :
    ⟪flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η)
        (familyNormalModelSpinor e u₀ Φ Η) y, ιMulti ℝ 2 ![e 0, e 1]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y, ιMulti ℝ 2 ![e 0, e 1]⟫ +
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 1 := by
  rw [flatCurvature_familyNormalModel_eq_add hkl hΦ hΗ hα, inner_add_left,
    inner_flatDeformationCurvature_familyNormalModel_zero_one hQ hkl he h₀ h₂ hρ hu₀ _ hu₀₁
      (differentiableAt_sub_comp_snd hΦ) hΗ,
    normalRow_sub_comp_snd]

/-- *The flat curvature along a moving family with a paired connection, along $`e_0 \land e_2`.* For
a family {lean}`Φ` of plane fields and a paired family {lean}`Η`, both differentiable at the
coordinates of {lean}`y`, the section $`\alpha_H` of {lean}`Η` vanishing there, the curvature side
of the flat limiting equations on the pullback of {lean}`(Φ, Η)` pairs with $`e_0 \land e_2` at
{lean}`y` as that on the base-independent pullback of the slice $`x = \Phi (w(y), \cdot)`, minus the
component $`P_0` of the paired row
$`P = L_x^* H(w(y), \cdot) + \operatorname{pairedBaseCoupling}(D_w(\Phi))`. -/
theorem inner_flatCurvature_familyNormalModel_zero_two_of_sectionValue_eq_zero (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0) :
    ⟪flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η)
        (familyNormalModelSpinor e u₀ Φ Η) y, ιMulti ℝ 2 ![e 0, e 2]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y, ιMulti ℝ 2 ![e 0, e 2]⟫ -
        (Vortex.gaugeFixedAdjoint (fun z ↦ Φ (baseCoord e y, z)) (fun z ↦ Η (baseCoord e y, z))
            (normalCoord e y) +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 0 := by
  rw [flatCurvature_familyNormalModel_eq_add hkl hΦ hΗ hα, inner_add_left,
    inner_flatDeformationCurvature_familyNormalModel_zero_two hQ hkl he h₀ h₂ hρ hu₀ _ hu₀₁
      (differentiableAt_sub_comp_snd hΦ) hΗ,
    fderiv_sub_comp_snd, sub_eq_add_neg]

/-- *The flat curvature along a moving family with a paired connection, along $`e_0 \land e_3`.* For
a family {lean}`Φ` of plane fields and a paired family {lean}`Η`, both differentiable at the
coordinates of {lean}`y`, the section $`\alpha_H` of {lean}`Η` vanishing there, the curvature side
of the flat limiting equations on the pullback of {lean}`(Φ, Η)` pairs with $`e_0 \land e_3` at
{lean}`y` as that on the base-independent pullback of the slice $`x = \Phi (w(y), \cdot)`, minus the
component $`P_1` of the paired row
$`P = L_x^* H(w(y), \cdot) + \operatorname{pairedBaseCoupling}(D_w(\Phi))`. -/
theorem inner_flatCurvature_familyNormalModel_zero_three_of_sectionValue_eq_zero (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0) :
    ⟪flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η)
        (familyNormalModelSpinor e u₀ Φ Η) y, ιMulti ℝ 2 ![e 0, e 3]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y, ιMulti ℝ 2 ![e 0, e 3]⟫ -
        (Vortex.gaugeFixedAdjoint (fun z ↦ Φ (baseCoord e y, z)) (fun z ↦ Η (baseCoord e y, z))
            (normalCoord e y) +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))) 1 := by
  rw [flatCurvature_familyNormalModel_eq_add hkl hΦ hΗ hα, inner_add_left,
    inner_flatDeformationCurvature_familyNormalModel_zero_three hQ hkl he h₀ h₂ hρ hu₀ _ hu₀₁
      (differentiableAt_sub_comp_snd hΦ) hΗ,
    fderiv_sub_comp_snd, sub_eq_add_neg]

/-- *The flat curvature along a moving family, along $`e_0 \land e_1`.* For a family {lean}`Φ` of
plane fields differentiable at the coordinates of {lean}`y`, the curvature side of the flat limiting
equations on its pullback pairs with $`e_0 \land e_1` at {lean}`y` as that on the base-independent
pullback of its slice $`\Phi (w(y), \cdot)`. -/
theorem inner_flatCurvature_familyNormalModel_zero_one (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y)) :
    ⟪flatCurvature o ρ hkl (familyNormalModelConnection e Φ 0)
        (familyNormalModelSpinor e u₀ Φ 0) y, ιMulti ℝ 2 ![e 0, e 1]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
        (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y, ιMulti ℝ 2 ![e 0, e 1]⟫ := by
  rw [inner_flatCurvature_familyNormalModel_zero_one_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ
    hu₀ hu₀₁ hΦ (differentiableAt_zero _) (Vortex.sectionValue_zero _)]
  simp

/-- *The flat curvature along a moving family, along $`e_0 \land e_2`.* For a family {lean}`Φ` of
plane fields differentiable at the coordinates of {lean}`y`, the curvature side of the flat limiting
equations on its pullback pairs with $`e_0 \land e_2` at {lean}`y` as that on the base-independent
pullback of its slice $`\Phi (w(y), \cdot)`, minus the component
$`P_0 = \partial_s \Phi_0 - \partial_t \Phi_1` of the base coupling
$`P = \operatorname{pairedBaseCoupling}(D_w(\Phi))`. -/
theorem inner_flatCurvature_familyNormalModel_zero_two (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y)) :
    ⟪flatCurvature o ρ hkl (familyNormalModelConnection e Φ 0)
        (familyNormalModelSpinor e u₀ Φ 0) y, ιMulti ℝ 2 ![e 0, e 2]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y, ιMulti ℝ 2 ![e 0, e 2]⟫ -
        pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)) 0 := by
  rw [inner_flatCurvature_familyNormalModel_zero_two_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ
    hu₀ hu₀₁ hΦ (differentiableAt_zero _) (Vortex.sectionValue_zero _)]
  simp

/-- *The flat curvature along a moving family, along $`e_0 \land e_3`.* For a family {lean}`Φ` of
plane fields differentiable at the coordinates of {lean}`y`, the curvature side of the flat limiting
equations on its pullback pairs with $`e_0 \land e_3` at {lean}`y` as that on the base-independent
pullback of its slice $`\Phi (w(y), \cdot)`, minus the component
$`P_1 = \partial_s \Phi_1 + \partial_t \Phi_0` of the base coupling
$`P = \operatorname{pairedBaseCoupling}(D_w(\Phi))`. -/
theorem inner_flatCurvature_familyNormalModel_zero_three (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y)) :
    ⟪flatCurvature o ρ hkl (familyNormalModelConnection e Φ 0)
        (familyNormalModelSpinor e u₀ Φ 0) y, ιMulti ℝ 2 ![e 0, e 3]⟫ =
      ⟪flatCurvature o ρ hkl (normalModelConnection e (fun z ↦ Φ (baseCoord e y, z)) 0)
          (normalModelSpinor e u₀ (fun z ↦ Φ (baseCoord e y, z)) 0) y, ιMulti ℝ 2 ![e 0, e 3]⟫ -
        pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)) 1 := by
  rw [inner_flatCurvature_familyNormalModel_zero_three_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ
    hu₀ hu₀₁ hΦ (differentiableAt_zero _) (Vortex.sectionValue_zero _)]
  simp

/-! ### Vanishing of the moving defect -/

/-- *A moving family of plane vortices with a paired connection solves the flat equations exactly
where its rows vanish.* Let {lean}`Φ` be a family of plane fields over the base and {lean}`Η` a
paired family, both differentiable at the coordinates $`(w(y), z(y))` of {lean}`y`, the section
$`\alpha_H` of {lean}`Η` vanishing there, and let the slice $`x = \Phi (w(y), \cdot)` solve the
plane vortex equations $`\partial\operatorname{bar}_a(\alpha) = 0`,
$`{*i F_a} = (1 - |\alpha|^2) / 8` at $`z(y)`. Then the pullback of {lean}`(Φ, Η)` solves the flat
limiting equations $`D_b \psi = 0`, $`F + {\star F} + q(\psi) / 2 = \omega / 8` at {lean}`y` exactly
when, at $`(w(y), z(y))`, the paired row
$`P = L_x^* H(w(y), \cdot) + \operatorname{pairedBaseCoupling}(D_w(\Phi))` vanishes and so do the
last three components of the normal row $`N = \operatorname{normalBaseCoupling}(D_w(H))`. -/
theorem flatDirac_eq_zero_and_flatCurvature_eq_iff_of_sectionValue_eq_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hα : Vortex.sectionValue (fun z ↦ Η (baseCoord e y, z)) (normalCoord e y) = 0)
    (hx : Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (normalCoord e y) = 0) :
    (flatDirac ρ (familyNormalModelConnection e Φ Η)
          (fun y' ↦ (familyNormalModelSpinor e u₀ Φ Η y' : W)) y = 0 ∧
        flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η)
          (familyNormalModelSpinor e u₀ Φ Η) y = (8⁻¹ : ℝ) • J.kahlerForm) ↔
      Vortex.gaugeFixedAdjoint (fun z ↦ Φ (baseCoord e y, z)) (fun z ↦ Η (baseCoord e y, z))
          (normalCoord e y) +
          pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)) = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 1 = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 2 = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 3 = 0 := by
  set P := Vortex.gaugeFixedAdjoint (fun z ↦ Φ (baseCoord e y, z)) (fun z ↦ Η (baseCoord e y, z))
      (normalCoord e y) +
    pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y))
  set N := normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y))
  obtain ⟨hfD, hfC⟩ := (flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero hQ hkl he h₀
    h₂ hρ hu₀ hW hu₀₁ hΦ.hasFDerivAt_slice_snd.differentiableAt).2 hx
  have hu₀' : (u₀ : W) ≠ 0 := by
    rw [Ne, ZeroMemClass.coe_eq_zero, ← norm_eq_zero, hu₀₁]
    exact one_ne_zero
  -- The Dirac defect `A c(e₀) u₀ + B c(e₂) u₀` vanishes exactly when `A` and `B` do.
  have hD (A B : ℂ) : A • ρ (ι Q (e 0)) u₀ + B • ρ (ι Q (e 2)) u₀ = 0 ↔ A = 0 ∧ B = 0 := by
    have h := sum_smul_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_self hQ h₀ h₂
      hu₀ ![A, 0, B, 0]
    simpa [Fin.sum_univ_four, hu₀'] using h
  have hC (a b : ℝ) : (2 * ((a : ℂ) + b * I) = 0) ↔ a = 0 ∧ b = 0 := by
    simp [Complex.ext_iff]
  -- The curvature defect is self-dual, with pairings `N₁`, `-P₀` and `-P₁`.
  have hF : flatCurvature o ρ hkl (familyNormalModelConnection e Φ Η)
      (familyNormalModelSpinor e u₀ Φ Η) y = (8⁻¹ : ℝ) • J.kahlerForm ↔
        N 1 = 0 ∧ P 0 = 0 ∧ P 1 = 0 := by
    rw [← hfC, ← sub_eq_zero, o.eq_zero_iff_of_hodgeStar_eq_self hkl he
        (by rw [map_sub, hodgeStar_flatCurvature, hodgeStar_flatCurvature]),
      inner_sub_left, inner_sub_left, inner_sub_left,
      inner_flatCurvature_familyNormalModel_zero_one_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ
        hu₀ hu₀₁ hΦ hΗ hα,
      inner_flatCurvature_familyNormalModel_zero_two_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ
        hu₀ hu₀₁ hΦ hΗ hα,
      inner_flatCurvature_familyNormalModel_zero_three_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ
        hu₀ hu₀₁ hΦ hΗ hα,
      add_sub_cancel_left, sub_sub_cancel_left, sub_sub_cancel_left, neg_eq_zero, neg_eq_zero]
  have hvec : P = 0 ↔ P 0 = 0 ∧ P 1 = 0 ∧ P 2 = 0 ∧ P 3 = 0 := by
    simp [PiLp.ext_iff, Fin.forall_fin_succ]
  rw [flatDirac_familyNormalModel_eq_add_of_sectionValue_eq_zero hQ h₀ h₂ hu₀ hΦ hΗ hα, hfD,
    zero_add, hD, hC, hC, hF, hvec]
  tauto

/-- *A moving family of plane vortices solves the flat equations exactly where its base coupling
vanishes.* Let {lean}`Φ` be a family of plane fields over the base, differentiable at the
coordinates $`(w(y), z(y))` of {lean}`y`, whose slice $`\Phi (w(y), \cdot)` solves the plane vortex
equations $`\partial\operatorname{bar}_a(\alpha) = 0`, $`{*i F_a} = (1 - |\alpha|^2) / 8` at
$`z(y)`. Then the pullback of {lean}`Φ` solves the flat limiting equations $`D_b \psi = 0`,
$`F + {\star F} + q(\psi) / 2 = \omega / 8` at {lean}`y` exactly when the base coupling
$`\operatorname{pairedBaseCoupling}(D_w(\Phi)) = \partial_s \Phi + J \partial_t \Phi` vanishes at
$`(w(y), z(y))`. -/
theorem flatDirac_eq_zero_and_flatCurvature_eq_iff_pairedBaseCoupling_eq_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (baseCoord e y, normalCoord e y))
    (hx : Vortex.equation (fun z ↦ Φ (baseCoord e y, z)) (normalCoord e y) = 0) :
    (flatDirac ρ (familyNormalModelConnection e Φ 0)
          (fun y' ↦ (familyNormalModelSpinor e u₀ Φ 0 y' : W)) y = 0 ∧
        flatCurvature o ρ hkl (familyNormalModelConnection e Φ 0)
          (familyNormalModelSpinor e u₀ Φ 0) y = (8⁻¹ : ℝ) • J.kahlerForm) ↔
      pairedBaseCoupling (fderiv ℝ (fun w ↦ Φ (w, normalCoord e y)) (baseCoord e y)) = 0 := by
  rw [flatDirac_eq_zero_and_flatCurvature_eq_iff_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ hu₀ hW
    hu₀₁ hΦ (differentiableAt_zero _) (Vortex.sectionValue_zero _) hx]
  simp [← Pi.zero_def, Vortex.gaugeFixedAdjoint_zero]

end MovingFamily

end FlatEquations

/-! ### The moving normalized vortices -/

section NormalizedVortex

variable {m : ℕ}

/-- *The base coupling of the moving normalized vortices.* For $`m \ge 1` let
$`\sigma : \mathbb{C} \to \mathbb{C}^m` be real differentiable at {lean}`w`, and consider the family
$`\Phi (w', z) = y_{\sigma w'} (z)` of normalized plane vortices with divisor coordinates
$`\sigma w'` ({name}`TauCeti.Vortex.normalizedVortex`). Let
$`E : \ker L_{y_{\sigma w}} \simeq \mathbb{C}^m` be the divisor coordinates of the kernel of the
gauge-fixed operator at $`y_{\sigma w}` ({name}`TauCeti.Vortex.normalizedVortexKernelEquiv`), and
$`u_{\sigma w}` the gauge velocity at $`y_{\sigma w}` ({name}`TauCeti.Vortex.gaugeVelocity`). At
every point {lean}`z` of the normal plane, the base coupling
$`\operatorname{pairedBaseCoupling}(D_w(\Phi)) = \partial_s \Phi + J \partial_t \Phi` is

$`E^{-1}(\partial_s \sigma + i \partial_t \sigma)(z) + d_0 u_{\sigma w}(\partial_s \sigma)(z) + J(d_0 u_{\sigma w}(\partial_t \sigma)(z))`,

the kernel field with divisor coordinates $`2 \partial\operatorname{bar}(\sigma)` plus an
infinitesimal gauge transformation and the rotation by $`J` of another, with phases real-linear in
the derivative of {lean}`σ`. -/
theorem pairedBaseCoupling_fderiv_normalizedVortex_eq (hm : 0 < m) {σ : ℂ → Fin m → ℂ} {w : ℂ}
    (hσ : DifferentiableAt ℝ σ w) (z : ℂ) :
    pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w) =
      ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
          (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I) : ℂ → EuclideanSpace ℝ (Fin 4)) z +
        Vortex.gaugeDirection (Vortex.normalizedVortex (σ w))
          (Vortex.gaugeVelocity hm (σ w) (fderiv ℝ σ w 1)) z +
        Vortex.variationComplexStructure (Vortex.gaugeDirection (Vortex.normalizedVortex (σ w))
          (Vortex.gaugeVelocity hm (σ w) (fderiv ℝ σ w I)) z) := by
  have hchain : fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w =
      (fderiv ℝ (fun c ↦ Vortex.normalizedVortex c z) (σ w)).comp (fderiv ℝ σ w) :=
    ((Vortex.differentiableAt_normalizedVortex_apply (σ w) z).hasFDerivAt.comp w
      hσ.hasFDerivAt).fderiv
  rw [pairedBaseCoupling_apply, hchain, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,
    congrFun (Vortex.fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity hm (σ w)
      (fderiv ℝ σ w 1)) z,
    congrFun (Vortex.fderiv_normalizedVortex_eq_add_gaugeDirection_gaugeVelocity hm (σ w)
      (fderiv ℝ σ w I)) z,
    map_add, Submodule.coe_add, Vortex.normalizedVortexKernelEquiv_symm_I_smul]
  simp only [Pi.add_apply, Vortex.coe_gaugeFixedKernelAlmostComplexStructure_apply, map_add]
  abel

/-! ### The kernel component of the defect -/

section KernelComponent

open _root_.MeasureTheory

variable {σ : ℂ → Fin m → ℂ} {w : ℂ}

/-- The defect $`\partial_s \Phi + J \partial_t \Phi` of the moving normalized vortices
$`\Phi (w', z) = y_{\sigma w'} (z)` at {lean}`w` is square integrable over the normal plane. -/
theorem memLp_pairedBaseCoupling_fderiv_normalizedVortex (hm : 0 < m)
    (hσ : DifferentiableAt ℝ σ w) :
    MemLp (fun z ↦ pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w))
      2 := by
  simp_rw [pairedBaseCoupling_fderiv_normalizedVortex_eq hm hσ]
  refine Vortex.memLp_add_gaugeDirection_add ?_
    (Vortex.memLp_of_mem_gaugeFixedKernel (Subtype.prop _))
    (Vortex.gaugeVelocity_mem_realSobolevFunctions hm _ _ _)
    ((Vortex.contDiff_gaugeVelocity hm _ _).of_le (by simp))
    (Vortex.gaugeVelocity_mem_realSobolevFunctions hm _ _ _)
    ((Vortex.contDiff_gaugeVelocity hm _ _).of_le (by simp))
  simpa [Measure.restrict_coe_opens_top] using Vortex.memLp_normalizedVortex hm (σ w)

/-- *The projection of the defect of the moving normalized vortices onto the weak kernel.* For
$`m \ge 1` and $`\sigma : \mathbb{C} \to \mathbb{C}^m` real differentiable at {lean}`w`, the
$`L^2`-orthogonal projection onto the weak $`L^2` kernel of the gauge-fixed operator at
$`y_{\sigma w}` sends the base coupling $`P = \partial_s \Phi + J \partial_t \Phi` of the family
$`\Phi (w', z) = y_{\sigma w'} (z)` to the class of the kernel field
$`E^{-1}(\partial_s \sigma + i \partial_t \sigma)`, where $`E` is the divisor coordinates of the
kernel ({name}`TauCeti.Vortex.normalizedVortexKernelEquiv`).
-/
theorem starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex
    (hm : 0 < m) (hσ : DifferentiableAt ℝ σ w) :
    (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ w))).starProjection
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hm hσ).toLp _) =
      Vortex.gaugeFixedKernelToLp _ ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)) := by
  have h := Vortex.starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add
    (Vortex.contDiff_normalizedVortex (σ w))
    (Vortex.exists_bound_iteratedFDeriv_normalizedVortex hm (σ w))
    ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
      (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)).property
    (Vortex.gaugeVelocity_mem_realSobolevFunctions hm (σ w) (fderiv ℝ σ w 1) _)
    ((Vortex.contDiff_gaugeVelocity hm _ _).of_le (by simp))
    (Vortex.gaugeVelocity_mem_realSobolevFunctions hm (σ w) (fderiv ℝ σ w I) _)
    ((Vortex.contDiff_gaugeVelocity hm _ _).of_le (by simp))
  refine Eq.trans ?_ h
  apply congrArg
  exact MemLp.toLp_congr _ _ (.of_forall (pairedBaseCoupling_fderiv_normalizedVortex_eq hm hσ))

/-- *The kernel component of the defect of the moving normalized vortices vanishes exactly when
$`\partial\operatorname{bar}(\sigma) = 0`.* For $`m \ge 1` and
$`\sigma : \mathbb{C} \to \mathbb{C}^m` real differentiable at {lean}`w`, the $`L^2`-orthogonal
projection of the base coupling $`\partial_s \Phi + J \partial_t \Phi` of
$`\Phi (w', z) = y_{\sigma w'} (z)` onto the weak $`L^2` kernel of the gauge-fixed operator at
$`y_{\sigma w}` vanishes if and only if $`\partial_s \sigma + i \partial_t \sigma = 0` at {lean}`w`.
-/
theorem starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff
    (hm : 0 < m) (hσ : DifferentiableAt ℝ σ w) :
    (Vortex.weakGaugeFixedKernel (Vortex.normalizedVortex (σ w))).starProjection
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hm hσ).toLp _) = 0 ↔
      fderiv ℝ σ w 1 + I • fderiv ℝ σ w I = 0 := by
  rw [starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex hm hσ,
    map_eq_zero_iff _ (Vortex.gaugeFixedKernelToLp_injective _), LinearEquiv.map_eq_zero_iff]

/-- *The $`L^2` projection of the defect of the moving normalized vortices onto the kernel.* For
$`m \ge 1` let $`\sigma : \mathbb{C} \to \mathbb{C}^m` be real differentiable at {lean}`w`, and let
$`P = \partial_s \Phi + J \partial_t \Phi` be the base coupling of the family
$`\Phi (w', z) = y_{\sigma w'} (z)` of normalized plane vortices at {lean}`w`. The $`L^2`-orthogonal
projection of $`P` onto the kernel of $`L_{y_{\sigma w}}` is the kernel field with divisor
coordinates $`\partial_s \sigma + i \partial_t \sigma = 2 \partial\operatorname{bar}(\sigma)`, the
leading term of Taubes's slow equation for the divisor of a vortex along a curve. -/
theorem starProjection_pairedBaseCoupling_fderiv_normalizedVortex (hm : 0 < m)
    (hσ : DifferentiableAt ℝ σ w) :
    letI := (Vortex.normalizedVortexKernelEquiv hm (σ w)).symm.finiteDimensional
    (LinearMap.range (Vortex.gaugeFixedKernelToLp (Vortex.normalizedVortex (σ w)))).starProjection
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hm hσ).toLp _) =
      Vortex.gaugeFixedKernelToLp _ ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)) := by
  simp only [Vortex.range_gaugeFixedKernelToLp (Vortex.contDiff_normalizedVortex (σ w))
    fun i n _ ↦ Vortex.exists_bound_iteratedFDeriv_normalizedVortex hm (σ w) i n]
  exact starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex hm hσ

/-- *The kernel component of the defect of the moving normalized vortices is
$`2 \partial\operatorname{bar}(\sigma)`.* For $`m \ge 1` let $`\sigma : \mathbb{C} \to \mathbb{C}^m`
be real differentiable at {lean}`w`, and let $`P = \partial_s \Phi + J \partial_t \Phi` be the base
coupling of the family $`\Phi (w', z) = y_{\sigma w'} (z)` of normalized plane vortices at
{lean}`w`. Pairing $`P` with any element {lean}`κ` of the kernel of $`L_{y_{\sigma w}}` gives the
same as pairing the kernel field $`E^{-1}(\partial_s \sigma + i \partial_t \sigma)` with {lean}`κ`:
the infinitesimal gauge transformations in
{name}`TauCeti.SeibergWitten.pairedBaseCoupling_fderiv_normalizedVortex_eq`, and their rotations by
$`J`, are $`L^2`-orthogonal to the kernel. -/
theorem integral_inner_pairedBaseCoupling_fderiv_normalizedVortex (hm : 0 < m)
    (hσ : DifferentiableAt ℝ σ w) {κ : ℂ → EuclideanSpace ℝ (Fin 4)}
    (hκ : κ ∈ Vortex.gaugeFixedKernel (Vortex.normalizedVortex (σ w))) :
    ∫ z, ⟪pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w), κ z⟫ =
      ∫ z, ⟪((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I) : ℂ → EuclideanSpace ℝ (Fin 4)) z, κ z⟫ := by
  have h := Submodule.starProjection_inner_eq_zero
    ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hm hσ).toLp _)
    (Vortex.gaugeFixedKernelToLp _ ⟨κ, hκ⟩)
    (Vortex.gaugeFixedKernelToLp_mem_weakGaugeFixedKernel
      (Vortex.contDiff_normalizedVortex (σ w)).continuous _)
  rw [starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex hm hσ,
    inner_sub_left, sub_eq_zero, Vortex.gaugeFixedKernelToLp_apply
      ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm _),
    L2.toLp_inner_of_ae_eq _ (Vortex.coeFn_gaugeFixedKernelToLp ⟨κ, hκ⟩),
    L2.toLp_inner_of_ae_eq _ (Vortex.coeFn_gaugeFixedKernelToLp ⟨κ, hκ⟩)] at h
  exact h

/-- *The defect of the moving normalized vortices is orthogonal to the kernel exactly where
$`\partial\operatorname{bar}(\sigma) = 0`.* For $`m \ge 1` let
$`\sigma : \mathbb{C} \to \mathbb{C}^m` be real differentiable at {lean}`w`. The defect
$`\partial_s \Phi + J \partial_t \Phi` of the family $`\Phi (w', z) = y_{\sigma w'} (z)` of
normalized plane vortices at {lean}`w` is $`L^2`-orthogonal to the kernel of $`L_{y_{\sigma w}}`
exactly when {lean}`σ` satisfies the Cauchy–Riemann equation
$`\partial_s \sigma + i \partial_t \sigma = 0` at {lean}`w`. -/
theorem forall_integral_inner_pairedBaseCoupling_fderiv_normalizedVortex_eq_zero_iff
    (hm : 0 < m) (hσ : DifferentiableAt ℝ σ w) :
    (∀ κ ∈ Vortex.gaugeFixedKernel (Vortex.normalizedVortex (σ w)),
      ∫ z, ⟪pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w), κ z⟫ =
        0) ↔
      fderiv ℝ σ w 1 + I • fderiv ℝ σ w I = 0 := by
  set E := Vortex.normalizedVortexKernelEquiv hm (σ w)
  refine ⟨fun h ↦ ?_, fun h κ hκ ↦ ?_⟩
  · -- Pairing with the kernel field `E⁻¹ (2 ∂bar σ)` itself gives its squared `L²` norm.
    set K := E.symm (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I)
    have h0 : ∫ z, ‖(K : ℂ → EuclideanSpace ℝ (Fin 4)) z‖ ^ 2 = 0 := by
      simp_rw [← real_inner_self_eq_norm_sq]
      rw [← integral_inner_pairedBaseCoupling_fderiv_normalizedVortex hm hσ K.property]
      exact h K K.property
    have hK : K = 0 := Vortex.gaugeFixedKernelToLp_injective _ (by
      rw [map_zero, ← norm_eq_zero, Vortex.norm_gaugeFixedKernelToLp, h0, Real.sqrt_zero])
    rwa [LinearEquiv.symm_apply_eq, map_zero] at hK
  · rw [integral_inner_pairedBaseCoupling_fderiv_normalizedVortex hm hσ hκ, h, map_zero]
    simp

/-- *The divisor coordinates of the defect of the moving normalized vortices are
$`\partial_s \sigma + i \partial_t \sigma`.* For $`m \ge 1` and
$`\sigma : \mathbb{C} \to \mathbb{C}^m` real differentiable at {lean}`w`, the orthogonal left
inverse of the kernel frame at $`y_{\sigma w}` ({name}`TauCeti.Vortex.normalizedVortexKernelFrame`)
sends the base coupling $`P = \partial_s \Phi + J \partial_t \Phi` of the family
$`\Phi (w', z) = y_{\sigma w'} (z)` to $`\partial_s \sigma + i \partial_t \sigma` at {lean}`w`: the
slow component of the defect, read in divisor coordinates, is twice
$`\partial\operatorname{bar}(\sigma)`. -/
theorem orthogonalLeftInverse_normalizedVortexKernelFrame_pairedBaseCoupling_fderiv_normalizedVortex
    (hm : 0 < m) (hσ : DifferentiableAt ℝ σ w) :
    (Vortex.normalizedVortexKernelFrame hm (σ w)).orthogonalLeftInverse
        ((memLp_pairedBaseCoupling_fderiv_normalizedVortex hm hσ).toLp _) =
      fderiv ℝ σ w 1 + I • fderiv ℝ σ w I := by
  rw [← Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_starProjection,
    starProjection_weakGaugeFixedKernel_pairedBaseCoupling_fderiv_normalizedVortex hm hσ,
    ← Vortex.normalizedVortexKernelFrame_apply,
    Vortex.orthogonalLeftInverse_normalizedVortexKernelFrame_apply]

end KernelComponent

end NormalizedVortex

/-! ### The gauge-velocity correction -/

section GaugeVelocityCorrection

variable {m : ℕ}

/-- *The gauge-velocity correction of the moving normalized vortices.* For $`m \ge 1` and a moving
divisor $`\sigma : \mathbb{C} \to \mathbb{C}^m`, the paired family
$`(w, z) \mapsto (-u(\partial_s \sigma)(z), u(\partial_t \sigma)(z), 0, 0)`, where
$`u = u_{\sigma w}` is the gauge velocity at the normalized vortex $`y_{\sigma w}`
({name}`TauCeti.Vortex.gaugeVelocity`) and $`w = s + i t`. In the normal model it is the connection
$`-(u(\partial_s \sigma) e^0 + u(\partial_t \sigma) e^1)` along the base, with no section. Added to
the paired family of the moving normalized vortices $`\Phi (w, z) = y_{\sigma w} (z)`, it cancels
the gauge part of their defect, leaving the kernel field with divisor coordinates
$`2 \partial\operatorname{bar}(\sigma)`
({forward}`gaugeFixedAdjoint_gaugeVelocityCorrection_add_pairedBaseCoupling`). -/
def gaugeVelocityCorrection (hm : 0 < m) (σ : ℂ → Fin m → ℂ) (p : ℂ × ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[-Vortex.gaugeVelocity hm (σ p.1) (fderiv ℝ σ p.1 1) p.2,
    Vortex.gaugeVelocity hm (σ p.1) (fderiv ℝ σ p.1 I) p.2, 0, 0]

variable (hm : 0 < m) (σ : ℂ → Fin m → ℂ)

@[simp]
theorem gaugeVelocityCorrection_apply_zero (p : ℂ × ℂ) :
    gaugeVelocityCorrection hm σ p 0 = -Vortex.gaugeVelocity hm (σ p.1) (fderiv ℝ σ p.1 1) p.2 :=
  (rfl)

@[simp]
theorem gaugeVelocityCorrection_apply_one (p : ℂ × ℂ) :
    gaugeVelocityCorrection hm σ p 1 = Vortex.gaugeVelocity hm (σ p.1) (fderiv ℝ σ p.1 I) p.2 :=
  (rfl)

@[simp]
theorem gaugeVelocityCorrection_apply_two (p : ℂ × ℂ) : gaugeVelocityCorrection hm σ p 2 = 0 :=
  (rfl)

@[simp]
theorem gaugeVelocityCorrection_apply_three (p : ℂ × ℂ) : gaugeVelocityCorrection hm σ p 3 = 0 :=
  (rfl)

/-- The gauge-velocity correction carries no section: $`\alpha = 2 (H_2 + i H_3) = 0`. -/
@[simp]
theorem sectionValue_gaugeVelocityCorrection (w z : ℂ) :
    Vortex.sectionValue (fun z' ↦ gaugeVelocityCorrection hm σ (w, z')) z = 0 := by
  simp [Vortex.sectionValue_apply]

/-- *The gauge-velocity correction of a dilated divisor.* The correction of the divisor
$`w \mapsto \sigma(h w)` over {lean}`w` is {lean}`h` times that of {lean}`σ` over {lean}`h • w`,
since the gauge velocity is linear in the velocity of the divisor. -/
theorem gaugeVelocityCorrection_comp_smul (h : ℝ) (w z : ℂ) :
    gaugeVelocityCorrection hm (fun w' ↦ σ (h • w')) (w, z) =
      h • gaugeVelocityCorrection hm σ (h • w, z) := by
  have hd (v : ℂ) : fderiv ℝ (fun w' ↦ σ (h • w')) w v = h • fderiv ℝ σ (h • w) v := by
    rw [fderiv_comp_smul, smul_apply]
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gaugeVelocityCorrection_apply_zero,
      gaugeVelocityCorrection_apply_one, gaugeVelocityCorrection_apply_two,
      gaugeVelocityCorrection_apply_three, PiLp.smul_apply, hd, map_smul, Pi.smul_apply,
      smul_eq_mul, mul_neg, mul_zero]

/-- *$`L_x^*` of the gauge-velocity correction.* For every plane field {lean}`x`, $`L_x^*` applied
to the slice over {lean}`w` of the gauge-velocity correction is minus
$`d_0 u(\partial_s \sigma) + J d_0 u(\partial_t \sigma)`, the infinitesimal gauge transformations at
{lean}`x` of the gauge velocities $`u = u_{\sigma w}` of $`\partial_s \sigma` and
$`\partial_t \sigma`, the second rotated by the complex structure $`J` of variations: on the
connection slot adjoint to the gauge-fixing row $`d_0^*`, $`L_x^*` acts as $`d_0`. -/
theorem gaugeFixedAdjoint_gaugeVelocityCorrection (x : ℂ → EuclideanSpace ℝ (Fin 4)) (w z : ℂ) :
    Vortex.gaugeFixedAdjoint x (fun z' ↦ gaugeVelocityCorrection hm σ (w, z')) z =
      -(Vortex.gaugeDirection x (Vortex.gaugeVelocity hm (σ w) (fderiv ℝ σ w 1)) z +
        Vortex.variationComplexStructure
          (Vortex.gaugeDirection x (Vortex.gaugeVelocity hm (σ w) (fderiv ℝ σ w I)) z)) := by
  ext i
  fin_cases i <;> simp <;> ring

variable {σ}

/-- *The gauge-velocity correction is one order less regular than the divisor.* For $`m \ge 1` and a
$`C^{n+1}` moving divisor {lean}`σ`, the gauge-velocity correction
$`(w, z) \mapsto (-u_{\sigma w}(\partial_s \sigma)(z), u_{\sigma w}(\partial_t \sigma)(z), 0, 0)` is
$`C^n` jointly in the base and normal coordinates $`(w, z)`. -/
theorem contDiff_gaugeVelocityCorrection {n : ℕ∞} (hσ : ContDiff ℝ (n + 1) σ) :
    ContDiff ℝ n (gaugeVelocityCorrection hm σ) := by
  have hu := (Vortex.contDiff_gaugeVelocity_uncurry hm).of_le (m := n)
    (by exact_mod_cast le_top)
  have hdσ (v : ℂ) : ContDiff ℝ n fun p : ℂ × ℂ ↦ Vortex.gaugeVelocity hm (σ p.1)
      (fderiv ℝ σ p.1 v) p.2 :=
    hu.comp (((hσ.of_le le_self_add).comp contDiff_fst).prodMk
      ((((hσ.fderiv_right le_rfl).clm_apply contDiff_const).comp contDiff_fst).prodMk
        contDiff_snd))
  refine contDiff_euclidean.2 fun i ↦ ?_
  fin_cases i
  · simpa using (hdσ 1).neg
  · simpa using hdσ I
  · simpa using contDiff_const
  · simpa using contDiff_const

/-- *The gauge-velocity correction cancels the gauge part of the defect of the moving vortices.* For
$`m \ge 1` let $`\sigma : \mathbb{C} \to \mathbb{C}^m` be real differentiable at {lean}`w`, and let
$`\Phi (w', z) = y_{\sigma w'} (z)` be the moving normalized vortices. Over {lean}`w`, the paired
row $`L_x^* H(w, \cdot) + \operatorname{pairedBaseCoupling}(D_w(\Phi))` of the normal model at
$`x = y_{\sigma w}`, on the variation with paired family the gauge-velocity correction
{forward_lean}`Η`, is the kernel field $`E^{-1}(\partial_s \sigma + i \partial_t \sigma)` with
divisor coordinates $`2 \partial\operatorname{bar}(\sigma)`
({name}`TauCeti.Vortex.normalizedVortexKernelEquiv`): the correction solves the leading fast
equation $`L_x^* H(w, \cdot) = -(1 - \Pi)(\partial_s \Phi + J \partial_t \Phi)`, $`\Pi` the $`L^2`
projection onto the kernel of $`L_x`
({name}`starProjection_pairedBaseCoupling_fderiv_normalizedVortex`). -/
theorem gaugeFixedAdjoint_gaugeVelocityCorrection_add_pairedBaseCoupling {w : ℂ}
    (hσ : DifferentiableAt ℝ σ w) (z : ℂ) :
    Vortex.gaugeFixedAdjoint (Vortex.normalizedVortex (σ w))
        (fun z' ↦ gaugeVelocityCorrection hm σ (w, z')) z +
      pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w) =
      ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I) : ℂ → EuclideanSpace ℝ (Fin 4)) z := by
  rw [gaugeFixedAdjoint_gaugeVelocityCorrection,
    pairedBaseCoupling_fderiv_normalizedVortex_eq hm hσ]
  abel

/-- *A paired family agreeing with the gauge-velocity correction near a point has paired row the
kernel field there.* For $`m \ge 1` let $`\sigma : \mathbb{C} \to \mathbb{C}^m` be real
differentiable at {lean}`w`, let $`\Phi (w', z) = y_{\sigma w'} (z)` be the moving normalized
vortices, and let {lean}`Η` be a paired family whose slice over {lean}`w` agrees near {lean}`z` with
that of the gauge-velocity correction (for example a cut-off of the correction). Then at {lean}`z`
the paired row $`L_x^* H(w, \cdot) + \operatorname{pairedBaseCoupling}(D_w(\Phi))` of the normal
model at $`x = y_{\sigma w}` is the kernel field $`E^{-1}(\partial_s \sigma + i \partial_t \sigma)`,
as for the correction itself
({name}`gaugeFixedAdjoint_gaugeVelocityCorrection_add_pairedBaseCoupling`). -/
theorem gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection
    {Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {w z : ℂ} (hσ : DifferentiableAt ℝ σ w)
    (hΗσ : (fun z' ↦ Η (w, z')) =ᶠ[𝓝 z] fun z' ↦ gaugeVelocityCorrection hm σ (w, z')) :
    Vortex.gaugeFixedAdjoint (Vortex.normalizedVortex (σ w)) (fun z' ↦ Η (w, z')) z +
      pairedBaseCoupling (fderiv ℝ (fun w' ↦ Vortex.normalizedVortex (σ w') z) w) =
      ((Vortex.normalizedVortexKernelEquiv hm (σ w)).symm
        (fderiv ℝ σ w 1 + I • fderiv ℝ σ w I) : ℂ → EuclideanSpace ℝ (Fin 4)) z := by
  rw [Vortex.gaugeFixedAdjoint_congr_nhds _ hΗσ]
  exact gaugeFixedAdjoint_gaugeVelocityCorrection_add_pairedBaseCoupling hm hσ z

/-- A paired family agreeing with the correction on a slice near {lean}`z` has zero section there.
-/
private theorem sectionValue_slice_of_eventuallyEq_gaugeVelocityCorrection
    {Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {w z : ℂ}
    (hΗσ : (fun z' ↦ Η (w, z')) =ᶠ[𝓝 z] fun z' ↦ gaugeVelocityCorrection hm σ (w, z')) :
    Vortex.sectionValue (fun z' ↦ Η (w, z')) z = 0 := by
  rw [Vortex.sectionValue_apply, hΗσ.eq_of_nhds]
  simp

end GaugeVelocityCorrection

/-! ### The flat equations along the corrected moving vortices -/

section CorrectedFamily

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {m : ℕ} [Fact (finrank ℝ V = 4)] {σ : ℂ → Fin m → ℂ}
  {Η : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {y : V}

variable [FiniteDimensional ℂ W] (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (he : e.toBasis.orientation = o) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
  (hm : 0 < m)

include hQ h₀ h₂ hu₀ in
/-- *The Dirac operator along the corrected moving vortices.* For $`m \ge 1` let
$`\sigma : \mathbb{C} \to \mathbb{C}^m` be real differentiable at the base point $`w = w(y)` of
{lean}`y`, let $`\Phi (w', z) = y_{\sigma w'} (z)` be the moving normalized vortices, and let
{lean}`Η` be a paired family differentiable at $`(w(y), z(y))` whose slice over $`w` agrees near
$`z(y)` with that of the gauge-velocity correction ({name}`gaugeVelocityCorrection`). The flat Dirac
operator of the pullback of {forward_lean}`(Φ, Η)` at {lean}`y` is
$`2 (K_2 + i K_3) c(e_0) u_0 + 2 (N_2 + i N_3) c(e_2) u_0`, where $`K` is the kernel field
$`E^{-1}(\partial_s \sigma + i \partial_t \sigma)` at $`z(y)` and
$`N = \operatorname{normalBaseCoupling}(D_w(H))` at $`(w(y), z(y))`. -/
theorem flatDirac_familyNormalModel_normalizedVortex_eq
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z)) :
    flatDirac ρ (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
        (fun y' ↦ (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η y' :
          W)) y =
      (2 * ((((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
              (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
                ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y) 2 : ℂ) +
          ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
              (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
                ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y) 3 * I)) • ρ (ι Q (e 0)) u₀ +
        (2 * ((normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 2 :
              ℂ) +
          normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 3 *
            I)) • ρ (ι Q (e 2)) u₀ := by
  rw [flatDirac_familyNormalModel_eq_add_of_sectionValue_eq_zero hQ h₀ h₂ hu₀
    (Vortex.differentiableAt_normalizedVortex_comp hσ) hΗ
    (sectionValue_slice_of_eventuallyEq_gaugeVelocityCorrection hm hΗσ)]
  dsimp only
  rw [gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection hm hσ hΗσ,
    flatDirac_normalModel_eq hQ h₀ h₂ hu₀
      ((Vortex.contDiff_normalizedVortex _).differentiable (by simp) _),
    Vortex.equation_normalizedVortex hm]
  simp

include hQ hkl he h₀ h₂ hρ hu₀

include hm in
/-- The curvature side of the flat limiting equations on the base-independent pullback of a
normalized vortex is $`\omega / 8`: the curvature half of
{name}`flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero`, since normalized vortices solve
the vortex equations ({name}`TauCeti.Vortex.equation_normalizedVortex`). -/
private theorem flatCurvature_normalModel_normalizedVortex
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1) (c : Fin m → ℂ) :
    flatCurvature o ρ hkl (normalModelConnection e (Vortex.normalizedVortex c) 0)
      (normalModelSpinor e u₀ (Vortex.normalizedVortex c) 0) y = (8⁻¹ : ℝ) • J.kahlerForm :=
  ((flatDirac_eq_zero_and_flatCurvature_eq_iff_equation_eq_zero hQ hkl he h₀ h₂ hρ hu₀ hW hu₀₁
    ((Vortex.contDiff_normalizedVortex _).differentiable (by simp) _)).2
      (Vortex.equation_normalizedVortex hm _ _)).2

/-- *The flat curvature along the corrected moving vortices, along $`e_0 \land e_1`.* For the moving
normalized vortices $`\Phi (w', z) = y_{\sigma w'} (z)` with a paired family {lean}`Η`,
differentiable at $`(w(y), z(y))`, whose slice over $`w = w(y)` agrees near $`z(y)` with that of the
gauge-velocity correction, the curvature side of the flat limiting equations on the pullback of
{forward_lean}`(Φ, Η)` minus $`\omega / 8` pairs with $`e_0 \land e_1` at {lean}`y` to the component
$`N_1` of $`N = \operatorname{normalBaseCoupling}(D_w(H))`. -/
theorem inner_flatCurvature_familyNormalModel_normalizedVortex_sub_kahlerForm_zero_one
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z)) :
    ⟪flatCurvature o ρ hkl
        (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
        (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η) y -
          (8⁻¹ : ℝ) • J.kahlerForm, ιMulti ℝ 2 ![e 0, e 1]⟫ =
      normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 1 := by
  rw [inner_sub_left,
    inner_flatCurvature_familyNormalModel_zero_one_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ hu₀
      hu₀₁ (Vortex.differentiableAt_normalizedVortex_comp hσ) hΗ
      (sectionValue_slice_of_eventuallyEq_gaugeVelocityCorrection hm hΗσ)]
  dsimp only
  rw [flatCurvature_normalModel_normalizedVortex hQ hkl he h₀ h₂ hρ hu₀ hm hW hu₀₁]
  abel

/-- *The flat curvature along the corrected moving vortices, along $`e_0 \land e_2`.* For the moving
normalized vortices $`\Phi (w', z) = y_{\sigma w'} (z)` with a paired family {lean}`Η`,
differentiable at $`(w(y), z(y))`, whose slice over $`w = w(y)` agrees near $`z(y)` with that of the
gauge-velocity correction, the curvature side of the flat limiting equations on the pullback of
{forward_lean}`(Φ, Η)` minus $`\omega / 8` pairs with $`e_0 \land e_2` at {lean}`y` to minus the
component $`K_0` of the kernel field $`K = E^{-1}(\partial_s \sigma + i \partial_t \sigma)` at
$`z(y)`. -/
theorem inner_flatCurvature_familyNormalModel_normalizedVortex_sub_kahlerForm_zero_two
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z)) :
    ⟪flatCurvature o ρ hkl
        (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
        (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η) y -
          (8⁻¹ : ℝ) • J.kahlerForm, ιMulti ℝ 2 ![e 0, e 2]⟫ =
      -((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
          (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
            ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y) 0 := by
  rw [inner_sub_left,
    inner_flatCurvature_familyNormalModel_zero_two_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ hu₀
      hu₀₁ (Vortex.differentiableAt_normalizedVortex_comp hσ) hΗ
      (sectionValue_slice_of_eventuallyEq_gaugeVelocityCorrection hm hΗσ)]
  dsimp only
  rw [flatCurvature_normalModel_normalizedVortex hQ hkl he h₀ h₂ hρ hu₀ hm hW hu₀₁,
    gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection hm hσ hΗσ]
  abel

/-- *The flat curvature along the corrected moving vortices, along $`e_0 \land e_3`.* For the moving
normalized vortices $`\Phi (w', z) = y_{\sigma w'} (z)` with a paired family {lean}`Η`,
differentiable at $`(w(y), z(y))`, whose slice over $`w = w(y)` agrees near $`z(y)` with that of the
gauge-velocity correction, the curvature side of the flat limiting equations on the pullback of
{forward_lean}`(Φ, Η)` minus $`\omega / 8` pairs with $`e_0 \land e_3` at {lean}`y` to minus the
component $`K_1` of the kernel field $`K = E^{-1}(\partial_s \sigma + i \partial_t \sigma)` at
$`z(y)`. -/
theorem inner_flatCurvature_familyNormalModel_normalizedVortex_sub_kahlerForm_zero_three
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z)) :
    ⟪flatCurvature o ρ hkl
        (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
        (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η) y -
          (8⁻¹ : ℝ) • J.kahlerForm, ιMulti ℝ 2 ![e 0, e 3]⟫ =
      -((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
          (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
            ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y) 1 := by
  rw [inner_sub_left,
    inner_flatCurvature_familyNormalModel_zero_three_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ hu₀
      hu₀₁ (Vortex.differentiableAt_normalizedVortex_comp hσ) hΗ
      (sectionValue_slice_of_eventuallyEq_gaugeVelocityCorrection hm hΗσ)]
  dsimp only
  rw [flatCurvature_normalModel_normalizedVortex hQ hkl he h₀ h₂ hρ hu₀ hm hW hu₀₁,
    gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection hm hσ hΗσ]
  abel

/-- *The corrected moving vortices solve the flat equations exactly where the slow defect and the
normal base coupling vanish.* For $`m \ge 1` let $`\sigma : \mathbb{C} \to \mathbb{C}^m` be real
differentiable at the base point $`w = w(y)` of {lean}`y`, let $`\Phi (w', z) = y_{\sigma w'} (z)`
be the moving normalized vortices, and let {lean}`Η` be a paired family differentiable at
$`(w(y), z(y))` whose slice over $`w` agrees near $`z(y)` with that of the gauge-velocity
correction. The pullback of {forward_lean}`(Φ, Η)` solves the flat limiting equations
$`D_b \psi = 0`, $`F + {\star F} + q(\psi) / 2 = \omega / 8` at {lean}`y` exactly when the kernel
field $`K = E^{-1}(\partial_s \sigma + i \partial_t \sigma)` vanishes at $`z(y)` and the last three
components of $`N = \operatorname{normalBaseCoupling}(D_w(H))` vanish at $`(w(y), z(y))`. This is
{name}`flatDirac_eq_zero_and_flatCurvature_eq_iff_of_sectionValue_eq_zero`, with the paired row $`K`
({name}`gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection`). -/
theorem flatDirac_eq_zero_and_flatCurvature_eq_iff_of_eventuallyEq_gaugeVelocityCorrection
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z)) :
    (flatDirac ρ (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
          (fun y' ↦ (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η
            y' : W)) y = 0 ∧
        flatCurvature o ρ hkl
          (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
          (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η) y =
            (8⁻¹ : ℝ) • J.kahlerForm) ↔
      ((Vortex.normalizedVortexKernelEquiv hm (σ (baseCoord e y))).symm
          (fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I) :
            ℂ → EuclideanSpace ℝ (Fin 4)) (normalCoord e y) = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 1 = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 2 = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 3 = 0 := by
  rw [flatDirac_eq_zero_and_flatCurvature_eq_iff_of_sectionValue_eq_zero hQ hkl he h₀ h₂ hρ hu₀ hW
    hu₀₁ (Vortex.differentiableAt_normalizedVortex_comp hσ) hΗ
      (sectionValue_slice_of_eventuallyEq_gaugeVelocityCorrection hm hΗσ)
    (Vortex.equation_normalizedVortex hm (σ (baseCoord e y)) _)]
  dsimp only
  rw [gaugeFixedAdjoint_add_pairedBaseCoupling_of_eventuallyEq_gaugeVelocityCorrection hm hσ hΗσ]

/-- *Along a holomorphic divisor, the corrected moving vortices fail the flat equations only through
the base derivative of the correction.* For $`m \ge 1` let $`\sigma : \mathbb{C} \to \mathbb{C}^m`
be real differentiable at the base point $`w = w(y)` of {lean}`y` with
$`\partial_s \sigma + i \partial_t \sigma = 0` there, let $`\Phi (w', z) = y_{\sigma w'} (z)` be the
moving normalized vortices, and let {lean}`Η` be a paired family differentiable at $`(w(y), z(y))`
whose slice over $`w` agrees near $`z(y)` with that of the gauge-velocity correction. The pullback
of {forward_lean}`(Φ, Η)` solves the flat limiting equations at {lean}`y` exactly when the last
three components of $`N = \operatorname{normalBaseCoupling}(D_w(H))` vanish at $`(w(y), z(y))`.
Without the correction, the defect of the moving vortices also contains the gauge part
$`d_0 u(\partial_s \sigma) + J d_0 u(\partial_t \sigma)`, which is first order in the derivative of
{lean}`σ` ({name}`pairedBaseCoupling_fderiv_normalizedVortex_eq`). -/
theorem flatDirac_eq_zero_and_flatCurvature_eq_iff_of_dbar_eq_zero
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (hσ : DifferentiableAt ℝ σ (baseCoord e y))
    (hσ' : fderiv ℝ σ (baseCoord e y) 1 + I • fderiv ℝ σ (baseCoord e y) I = 0)
    (hΗ : DifferentiableAt ℝ Η (baseCoord e y, normalCoord e y))
    (hΗσ : (fun z ↦ Η (baseCoord e y, z)) =ᶠ[𝓝 (normalCoord e y)]
      fun z ↦ gaugeVelocityCorrection hm σ (baseCoord e y, z)) :
    (flatDirac ρ (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
          (fun y' ↦ (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η
            y' : W)) y = 0 ∧
        flatCurvature o ρ hkl
          (familyNormalModelConnection e (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η)
          (familyNormalModelSpinor e u₀ (fun p ↦ Vortex.normalizedVortex (σ p.1) p.2) Η) y =
            (8⁻¹ : ℝ) • J.kahlerForm) ↔
      normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 1 = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 2 = 0 ∧
        normalBaseCoupling (fderiv ℝ (fun w ↦ Η (w, normalCoord e y)) (baseCoord e y)) 3 = 0 := by
  rw [flatDirac_eq_zero_and_flatCurvature_eq_iff_of_eventuallyEq_gaugeVelocityCorrection hQ hkl he
    h₀ h₂ hρ hu₀ hm hW hu₀₁ hσ hΗ hΗσ, hσ', map_zero]
  simp

end CorrectedFamily

end TauCeti.SeibergWitten
