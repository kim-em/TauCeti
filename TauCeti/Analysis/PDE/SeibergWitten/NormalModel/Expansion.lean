/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.FlatWeitzenbock
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Basic
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.PDE.SeibergWitten.Rescaling
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact quadratic expansion of the flat limiting Seiberg–Witten equations

After rescaling by $`h = (2r)^{-1/2}`, Taubes's large-parameter Seiberg–Witten equations near a
pseudoholomorphic curve become, to leading order, the *flat limiting equations* on an oriented
Euclidean four-space $`V`, for a real connection form $`b` (the imaginary connection $`a = i b` on
the trivial line) and a positive half-spinor field $`\psi`:

$`D_b \psi = 0`,  $`F + \star F + q(\psi) / 2 = \omega / 8`,  $`F = -db`,

where $`D_b = \sum_k c(e_k) \nabla_{e_k}` is the flat Dirac operator
({name}`TauCeti.SeibergWitten.flatDirac`), $`q` the quadratic two-form
({name}`TauCeti.SeibergWitten.quadraticTwoForm`) and $`\omega` the Kähler form; these are the
equations satisfied by limits of rescaled solutions (in the namespace TauCeti.SeibergWitten:
{name (full := TauCeti.SeibergWitten.sum_sum_covariantDeriv_smul_eq_zero_and_add_hodgeStar_eq_of_tendsto_rescale)}`sum_sum_covariantDeriv_smul_eq_zero_and_add_hodgeStar_eq_of_tendsto_rescale`).
The left side of the curvature equation is $`\operatorname{flatCurvature}(b, \psi)`, a self-dual
two-vector
({forward (full := TauCeti.SeibergWitten.hodgeStar_flatCurvature)}`hodgeStar_flatCurvature`). The
gauge-fixed normal model of {module}`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Basic` is built
from the rows
{name (full := TauCeti.SeibergWitten.flatDeformationCurvature)}`flatDeformationCurvature` and
{name (full := TauCeti.SeibergWitten.flatDeformationDirac)}`flatDeformationDirac`, introduced there
as the linearizations of these two equations. This file proves that they are, and that the equations
have no terms beyond the quadratic ones. The rows are linear in the variation $`(b', \zeta)`
({forward (full := TauCeti.SeibergWitten.flatDeformationDirac_add)}`flatDeformationDirac_add`,
{forward (full := TauCeti.SeibergWitten.flatDeformationDirac_smul)}`flatDeformationDirac_smul`,
{forward (full := TauCeti.SeibergWitten.flatDeformationCurvature_add)}`flatDeformationCurvature_add`,
{forward (full := TauCeti.SeibergWitten.flatDeformationCurvature_smul)}`flatDeformationCurvature_smul`).

* *Dirac row.* For fields differentiable at the point,
  $`D_{b + b'} (\psi + \zeta) = D_b \psi + D'_{(b, \psi)}(b', \zeta) + i c(b') \zeta`
  ({forward (full := TauCeti.SeibergWitten.flatDirac_add_eq_add_flatDeformationDirac_add)}`flatDirac_add_eq_add_flatDeformationDirac_add`),
  where $`D'` is {name (full := TauCeti.SeibergWitten.flatDeformationDirac)}`flatDeformationDirac`
  and the remainder $`i c(b') \zeta` is the flat Dirac operator of the constant field $`\zeta x` for
  the connection $`b'`. The linear row itself is $`D_b \zeta + i c(b') \psi`
  ({forward (full := TauCeti.SeibergWitten.flatDeformationDirac_eq_flatDirac_add_flatDirac)}`flatDeformationDirac_eq_flatDirac_add_flatDirac`).
* *Curvature row.* For connection forms differentiable at the point,
  $`\operatorname{flatCurvature}(b + b', \psi + \zeta) = \operatorname{flatCurvature}(b, \psi) + F'_\psi(b', \zeta) + q(\zeta) / 2`
  ({forward (full := TauCeti.SeibergWitten.flatCurvature_add)}`flatCurvature_add`), where $`F'` is
  {name (full := TauCeti.SeibergWitten.flatDeformationCurvature)}`flatDeformationCurvature`, since
  the curvature is linear in $`b` and $`q(\psi + \zeta) = q(\psi) + q(\zeta) + q'(\psi, \zeta)`.
* *Lines.* Along $`t \mapsto (b + t b', \psi + t \zeta)` both rows are exact quadratic polynomials
  in $`t` ({forward (full := TauCeti.SeibergWitten.flatDirac_add_smul)}`flatDirac_add_smul`,
  {forward (full := TauCeti.SeibergWitten.flatCurvature_add_smul)}`flatCurvature_add_smul`), so the
  deformation rows are the first variations at $`t = 0`
  ({forward (full := TauCeti.SeibergWitten.hasDerivAt_flatDirac_add_smul)}`hasDerivAt_flatDirac_add_smul`,
  {forward (full := TauCeti.SeibergWitten.hasDerivAt_flatCurvature_add_smul)}`hasDerivAt_flatCurvature_add_smul`),
  the analogue of {name}`TauCeti.Vortex.hasDerivAt_equation` for the plane vortex equations.

The two remainders are the bilinear map $`(b', \zeta) \mapsto i c(b') \zeta` and the quadratic map
$`\zeta \mapsto q(\zeta) / 2`. Pointwise, $`\|i c(b') \zeta\| = \|b'\| \|\zeta\|`
({name}`TauCeti.SeibergWitten.norm_flatDirac_const`) and
$`\|q(\zeta)\| = \|\zeta\|^2 / (2 \sqrt{2})` ({name}`TauCeti.SeibergWitten.norm_quadraticTwoForm`),
and their differences obey the quadratic Lipschitz bounds
$`\|i c(b_1) \zeta_1 - i c(b_2) \zeta_2\| \le \|b_1 - b_2\| \|\zeta_1\| + \|b_2\| \|\zeta_1 - \zeta_2\|`
({name}`TauCeti.SeibergWitten.norm_flatDirac_const_sub_flatDirac_const_le`) and
$`\|q(\zeta_1) - q(\zeta_2)\| \le \|\zeta_1 - \zeta_2\| (\|\zeta_1\| + \|\zeta_2\|) / (2 \sqrt{2})`
({name}`TauCeti.SeibergWitten.norm_quadraticTwoForm_sub_le`). So the nonlinear part $`N` of each row
at a fixed pair $`(b, \psi)`, the row at $`(b + b', \psi + \zeta)` minus its deformation row,
satisfies the quadratic estimate
$`\|N(b_1, \zeta_1) - N(b_2, \zeta_2)\| \le \|b_1 - b_2\| \|\zeta_1\| + \|b_2\| \|\zeta_1 - \zeta_2\|`
for the Dirac row
({forward (full := TauCeti.SeibergWitten.norm_flatDirac_sub_flatDeformationDirac_sub_le)}`norm_flatDirac_sub_flatDeformationDirac_sub_le`)
and
$`\|N(b_1, \zeta_1) - N(b_2, \zeta_2)\| \le \|\zeta_1 - \zeta_2\| (\|\zeta_1\| + \|\zeta_2\|) / (4 \sqrt{2})`
for the curvature row
({forward (full := TauCeti.SeibergWitten.norm_flatCurvature_sub_flatDeformationCurvature_sub_le)}`norm_flatCurvature_sub_flatDeformationCurvature_sub_le`),
at every point. This is the pointwise form of the quadratic estimate on the nonlinear part used by
the contraction mapping argument of Taubes's gluing construction.

## Main definitions

* {forward}`TauCeti.SeibergWitten.flatCurvature`: the curvature side $`F + \star F + q(\psi) / 2` of
  the flat limiting curvature equation.
* {forward}`TauCeti.SeibergWitten.cliffordMulL`: Clifford multiplication
  $`(\beta, \varphi) \mapsto i c(\beta) \varphi`, the flat Dirac operator of constant fields, as a
  continuous real-bilinear map ({forward}`TauCeti.SeibergWitten.flatDirac_const_eq_cliffordMulL`).

## Main results

* {forward}`TauCeti.SeibergWitten.flatDirac_add_eq_add_flatDeformationDirac_add`,
  {forward}`TauCeti.SeibergWitten.flatCurvature_add`: the exact expansions of the two rows.
* {forward}`TauCeti.SeibergWitten.hasDerivAt_flatDirac_add_smul`,
  {forward}`TauCeti.SeibergWitten.hasDerivAt_flatCurvature_add_smul`: the deformation rows of the
  normal model are the first variations of the flat limiting equations.
* {forward}`TauCeti.SeibergWitten.flatCurvature_comp_add_smul`: the curvature side of the flat
  limiting equations under affine dilations.
* {forward}`TauCeti.SeibergWitten.norm_flatDirac_sub_flatDeformationDirac_sub_le`,
  {forward}`TauCeti.SeibergWitten.norm_flatCurvature_sub_flatDeformationCurvature_sub_le`: the
  pointwise quadratic estimates on the nonlinear parts of the two rows.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.
-/

public section

noncomputable section

open exteriorPower

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {b b' : V → V [⋀^Fin 1]→L[ℝ] ℝ} {x : V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable [Fact (finrank ℝ V = 4)] {ψ ζ : V → positiveHalfSpinors o ρ}

/-- The field into {lean}`W` underlying a sum of half-spinor fields is the sum of the underlying
fields. -/
private theorem coe_comp_add (ψ ζ : V → positiveHalfSpinors o ρ) :
    (fun y ↦ ((ψ + ζ) y : W)) = (fun y ↦ (ψ y : W)) + fun y ↦ (ζ y : W) :=
  rfl

/-- The field into {lean}`W` underlying a real multiple of a half-spinor field is the corresponding
complex multiple of the underlying field. -/
private theorem coe_comp_smul (t : ℝ) (ζ : V → positiveHalfSpinors o ρ) :
    (fun y ↦ ((t • ζ) y : W)) = (t : ℂ) • fun y ↦ (ζ y : W) :=
  funext fun _ ↦ (Complex.coe_smul t _).symm

/-! ### The Dirac row -/

section Dirac

variable (ρ) in
/-- *The Dirac row of the normal model through the flat Dirac operator*:
{name}`flatDeformationDirac` at $`(b, \psi)` applied to $`(b', \zeta)` is
$`D_b \zeta + i c(b') \psi`, the flat Dirac operator of {lean}`ζ` plus the Clifford multiplication
of {lean}`ψ` by {lean}`b'`. -/
theorem flatDeformationDirac_eq_flatDirac_add_flatDirac (b b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ ζ : V → positiveHalfSpinors o ρ) (x : V) :
    flatDeformationDirac e b b' ψ ζ x =
      flatDirac ρ b (fun y ↦ (ζ y : W)) x + flatDirac ρ b' (fun _ ↦ (ψ x : W)) x := by
  rw [flatDeformationDirac_def, flatDirac_eq_sum ρ e, flatDirac_eq_sum ρ e,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [covariantDeriv_apply, fderiv_fun_const, zero_apply, zero_add,
    ← map_add, mul_comm I, mul_smul, Complex.coe_smul]

/-- The Dirac row of the normal model is linear in the variation $`(b', \zeta)`: scaling both by
{lean}`t` scales the row by {lean}`t`. -/
theorem flatDeformationDirac_smul (t : ℝ) :
    flatDeformationDirac e b (t • b') ψ (t • ζ) x = t • flatDeformationDirac e b b' ψ ζ x := by
  rw [flatDeformationDirac_eq_flatDirac_add_flatDirac ρ, coe_comp_smul, flatDirac_smul,
    Complex.coe_smul, flatDirac_smul_connection_const,
    flatDeformationDirac_eq_flatDirac_add_flatDirac ρ, smul_add]

/-- The Dirac row of the normal model is additive in the variation $`(b', \zeta)`, for spinor
variations differentiable at the point. -/
theorem flatDeformationDirac_add {b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {ζ₁ ζ₂ : V → positiveHalfSpinors o ρ} (hζ₁ : DifferentiableAt ℝ (fun y ↦ (ζ₁ y : W)) x)
    (hζ₂ : DifferentiableAt ℝ (fun y ↦ (ζ₂ y : W)) x) :
    flatDeformationDirac e b (b₁ + b₂) ψ (ζ₁ + ζ₂) x =
      flatDeformationDirac e b b₁ ψ ζ₁ x + flatDeformationDirac e b b₂ ψ ζ₂ x := by
  simp only [flatDeformationDirac_eq_flatDirac_add_flatDirac ρ]
  rw [coe_comp_add, flatDirac_add ρ hζ₁ hζ₂, flatDirac_add_connection]
  abel

variable (e) in
/-- *The exact expansion of the flat Dirac operator*: for spinor fields {lean}`ψ` and {lean}`ζ`
differentiable at {lean}`x`,

$`D_{b + b'} (\psi + \zeta) = D_b \psi + D'_{(b, \psi)}(b', \zeta) + i c(b') \zeta`,

where $`D'` is the Dirac row of the normal model ({name}`flatDeformationDirac`) and the remainder
$`i c(b') \zeta` is the flat Dirac operator of the constant field with value {lean}`ζ x` for the
connection {lean}`b'`. -/
theorem flatDirac_add_eq_add_flatDeformationDirac_add
    (hψ : DifferentiableAt ℝ (fun y ↦ (ψ y : W)) x)
    (hζ : DifferentiableAt ℝ (fun y ↦ (ζ y : W)) x) :
    flatDirac ρ (b + b') (fun y ↦ ((ψ + ζ) y : W)) x =
      flatDirac ρ b (fun y ↦ (ψ y : W)) x + flatDeformationDirac e b b' ψ ζ x +
        flatDirac ρ b' (fun _ ↦ (ζ x : W)) x := by
  have hconst : flatDirac ρ b' (fun _ ↦ (ψ x : W) + (ζ x : W)) x =
      flatDirac ρ b' (fun _ ↦ (ψ x : W)) x + flatDirac ρ b' (fun _ ↦ (ζ x : W)) x :=
    flatDirac_add ρ (differentiableAt_const _) (differentiableAt_const _)
  rw [coe_comp_add, flatDirac_add_connection, flatDirac_add ρ hψ hζ, Pi.add_apply, hconst,
    flatDeformationDirac_eq_flatDirac_add_flatDirac ρ]
  abel

variable (e) in
/-- *The flat Dirac operator along a line is quadratic*: for spinor fields {lean}`ψ` and {lean}`ζ`
differentiable at {lean}`x` and every real {lean}`t`,

$`D_{b + t b'} (\psi + t \zeta) = D_b \psi + t D'_{(b, \psi)}(b', \zeta) + t^2 i c(b') \zeta`. -/
theorem flatDirac_add_smul (hψ : DifferentiableAt ℝ (fun y ↦ (ψ y : W)) x)
    (hζ : DifferentiableAt ℝ (fun y ↦ (ζ y : W)) x) (t : ℝ) :
    flatDirac ρ (b + t • b') (fun y ↦ ((ψ + t • ζ) y : W)) x =
      flatDirac ρ b (fun y ↦ (ψ y : W)) x + t • flatDeformationDirac e b b' ψ ζ x +
        t ^ 2 • flatDirac ρ b' (fun _ ↦ (ζ x : W)) x := by
  have htζ : DifferentiableAt ℝ (fun y ↦ ((t • ζ) y : W)) x := by
    rw [coe_comp_smul]
    exact hζ.const_smul _
  have hconst : (fun _ : V ↦ ((t • ζ) x : W)) = (t : ℂ) • fun _ ↦ (ζ x : W) :=
    coe_comp_smul t fun _ ↦ ζ x
  rw [flatDirac_add_eq_add_flatDeformationDirac_add e hψ htζ, flatDeformationDirac_smul, hconst,
    flatDirac_smul, Complex.coe_smul, flatDirac_smul_connection_const, smul_smul, ← sq]

variable (e) in
/-- *The Dirac row of the normal model is the first variation of the flat Dirac operator*: for
spinor fields differentiable at {lean}`x`, the derivative of
$`t \mapsto D_{b + t b'} (\psi + t \zeta)` at {lean}`x` at $`t = 0` is {name}`flatDeformationDirac`
at $`(b, \psi)` applied to $`(b', \zeta)`. -/
theorem hasDerivAt_flatDirac_add_smul (hψ : DifferentiableAt ℝ (fun y ↦ (ψ y : W)) x)
    (hζ : DifferentiableAt ℝ (fun y ↦ (ζ y : W)) x) :
    HasDerivAt (fun t : ℝ ↦ flatDirac ρ (b + t • b') (fun y ↦ ((ψ + t • ζ) y : W)) x)
      (flatDeformationDirac e b b' ψ ζ x) 0 := by
  simp_rw [flatDirac_add_smul e hψ hζ]
  exact hasDerivAt_add_smul_add_sq_smul _ _ _

variable (e) in
/-- *The quadratic estimate for the nonlinear part of the flat Dirac operator*: at a pair
$`(b, \psi)`, the nonlinear part $`D_{b + b'} (\psi + \zeta) - D'_{(b, \psi)}(b', \zeta)` of the
flat Dirac operator, compared at two variations $`(b_1, \zeta_1)` and $`(b_2, \zeta_2)`
differentiable at {lean}`x`, satisfies
$`\|N(b_1, \zeta_1) - N(b_2, \zeta_2)\| \le \|b_1 - b_2\| \|\zeta_1\| + \|b_2\| \|\zeta_1 - \zeta_2\|`
at {lean}`x`. -/
theorem norm_flatDirac_sub_flatDeformationDirac_sub_le [FiniteDimensional ℂ W]
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    {b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {ζ₁ ζ₂ : V → positiveHalfSpinors o ρ} (hψ : DifferentiableAt ℝ (fun y ↦ (ψ y : W)) x)
    (hζ₁ : DifferentiableAt ℝ (fun y ↦ (ζ₁ y : W)) x)
    (hζ₂ : DifferentiableAt ℝ (fun y ↦ (ζ₂ y : W)) x) :
    ‖(flatDirac ρ (b + b₁) (fun y ↦ ((ψ + ζ₁) y : W)) x - flatDeformationDirac e b b₁ ψ ζ₁ x) -
        (flatDirac ρ (b + b₂) (fun y ↦ ((ψ + ζ₂) y : W)) x -
          flatDeformationDirac e b b₂ ψ ζ₂ x)‖ ≤
      ‖b₁ x - b₂ x‖ * ‖ζ₁ x‖ + ‖b₂ x‖ * ‖ζ₁ x - ζ₂ x‖ := by
  have h : (flatDirac ρ (b + b₁) (fun y ↦ ((ψ + ζ₁) y : W)) x -
        flatDeformationDirac e b b₁ ψ ζ₁ x) -
      (flatDirac ρ (b + b₂) (fun y ↦ ((ψ + ζ₂) y : W)) x - flatDeformationDirac e b b₂ ψ ζ₂ x) =
        flatDirac ρ b₁ (fun _ ↦ (ζ₁ x : W)) x - flatDirac ρ b₂ (fun _ ↦ (ζ₂ x : W)) x := by
    rw [flatDirac_add_eq_add_flatDeformationDirac_add e hψ hζ₁,
      flatDirac_add_eq_add_flatDeformationDirac_add e hψ hζ₂]
    abel
  rw [h, ← Submodule.norm_coe (ζ₁ x), ← Submodule.norm_coe (ζ₁ x - ζ₂ x), Submodule.coe_sub]
  exact norm_flatDirac_const_sub_flatDirac_const_le ρ hQ hρ b₁ b₂ _ _

section CliffordMul

variable [FiniteDimensional ℂ W]

variable (o ρ) in
/-- Clifford multiplication $`(\beta, \varphi) \mapsto i c(\beta) \varphi` of a positive spinor by a
covector, as a continuous real-bilinear map: the flat Dirac operator of the constant fields $`\beta`
and $`\varphi`. -/
def cliffordMulL :
    (V [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] positiveHalfSpinors o ρ →L[ℝ] W :=
  LinearMap.toContinuousBilinearMap <| LinearMap.mk₂ ℝ
    (fun β (φ : positiveHalfSpinors o ρ) ↦ flatDirac ρ (fun _ ↦ β) (fun _ ↦ (φ : W)) 0)
    (fun β₁ β₂ φ ↦ flatDirac_add_connection ρ (fun _ ↦ β₁) (fun _ ↦ β₂) _ 0)
    (fun c β φ ↦ flatDirac_smul_connection_const (b := fun _ ↦ β) ρ c _)
    (fun β φ₁ φ₂ ↦ by
      simp only [Submodule.coe_add]
      exact flatDirac_add ρ (differentiableAt_const _) (differentiableAt_const _))
    (fun c β φ ↦ by
      simp only [Submodule.coe_smul_of_tower, ← Complex.coe_smul]
      exact flatDirac_smul ρ (c : ℂ))

/-- {name}`cliffordMulL` is the Clifford multiplication $`i c(\beta) \varphi`, with the covector
{lean}`β` read as a vector through the inner product. -/
theorem cliffordMulL_apply (β : V [⋀^Fin 1]→L[ℝ] ℝ) (φ : positiveHalfSpinors o ρ) :
    cliffordMulL o ρ β φ = I • ρ (ι Q ((InnerProductSpace.toDual ℝ V).symm
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
        (0 : Fin 1)).symm β))) (φ : W) := by
  rw [cliffordMulL, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply,
    flatDirac_const_eq_smul_ι]

/-- The flat Dirac operator of a constant field {lean}`φ` for the connection {lean}`b` at {lean}`x`
is the Clifford multiplication $`i c(b x) \varphi`. -/
theorem flatDirac_const_eq_cliffordMulL (b : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (φ : positiveHalfSpinors o ρ) (x : V) :
    flatDirac ρ b (fun _ ↦ (φ : W)) x = cliffordMulL o ρ (b x) φ := by
  rw [cliffordMulL_apply, flatDirac_const_eq_smul_ι]

end CliffordMul

end Dirac

/-! ### The curvature row -/

section Curvature

variable [FiniteDimensional ℂ W] (hkl : 2 + 2 = finrank ℝ V) (hQ : ∀ v, Q v = -‖v‖ ^ 2)

variable (o ρ) in
/-- The *curvature side of the flat limiting curvature equation* at a pair $`(b, \psi)`:
$`F + \star F + q(\psi) / 2`, with the real curvature $`F = -db` read as a two-vector. The flat
limiting curvature equation is $`\operatorname{flatCurvature}(b, \psi, x) = \omega / 8`
({forward}`flatCurvature_eq_iff`). -/
def flatCurvature (b : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ : V → positiveHalfSpinors o ρ) (x : V) :
    ⋀[ℝ]^2 V :=
  (alternatingFormEquiv V 2).symm (-extDeriv b x) +
      o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) +
    (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ψ x) : ⋀[ℝ]^2 V)

theorem flatCurvature_def (b : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ : V → positiveHalfSpinors o ρ)
    (x : V) :
    flatCurvature o ρ hkl b ψ x =
      (alternatingFormEquiv V 2).symm (-extDeriv b x) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) +
        (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ψ x) : ⋀[ℝ]^2 V) :=
  (rfl)

/-- The flat limiting curvature equation $`\operatorname{flatCurvature}(b, \psi, x) = \omega / 8` is
the equation $`F + \star F = \omega / 8 - q(\psi) / 2` of the rescaled limits. -/
theorem flatCurvature_eq_iff (ω : ⋀[ℝ]^2 V) :
    flatCurvature o ρ hkl b ψ x = (8⁻¹ : ℝ) • ω ↔
      (alternatingFormEquiv V 2).symm (-extDeriv b x) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
        (8⁻¹ : ℝ) • ω - (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ψ x) : ⋀[ℝ]^2 V) := by
  rw [flatCurvature_def, eq_sub_iff_add_eq]

variable (o ρ) in
/-- *The curvature side of the flat limiting equations under an affine dilation.* Pulling a pair
$`(b, \psi)` back along $`z \mapsto x_0 + c \cdot z` multiplies the curvature $`F = -db` by $`c^2`
and leaves the quadratic term alone: the curvature side $`F + \star F + q(\psi) / 2` at {lean}`y`
becomes $`c^2 (F + \star F) + q(\psi) / 2` evaluated at $`x_0 + c \cdot y`. For $`c = h` and
$`r = 1 / (2 h^2)` this is the curvature side of the large-parameter equation at parameter $`r`,
multiplied by $`h^2`. -/
theorem flatCurvature_comp_add_smul (x₀ : V) (c : ℝ) (b : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ : V → positiveHalfSpinors o ρ) (y : V) :
    flatCurvature o ρ hkl (fun z ↦ c • b (x₀ + c • z)) (fun z ↦ ψ (x₀ + c • z)) y =
      c ^ 2 • ((alternatingFormEquiv V 2).symm (-extDeriv b (x₀ + c • y)) +
          o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b (x₀ + c • y)))) +
        (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ψ (x₀ + c • y)) : ⋀[ℝ]^2 V) := by
  rw [flatCurvature_def, alternatingFormEquiv_symm_neg_extDeriv_comp_add_smul, map_smul,
    smul_add]

/-- The curvature side of the flat limiting curvature equation is self-dual. -/
@[simp]
theorem hodgeStar_flatCurvature (b : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ : V → positiveHalfSpinors o ρ)
    (x : V) : o.hodgeStar hkl (flatCurvature o ρ hkl b ψ x) = flatCurvature o ρ hkl b ψ x := by
  rw [flatCurvature_def, map_add, map_add, map_smul,
    o.hodgeStar_hodgeStar_of_even even_two hkl, o.hodgeStar_coe_of_mem_eigenspace_one hkl]
  abel

/-- The curvature row of the normal model is linear in the variation $`(b', \zeta)`: scaling both by
{lean}`t` scales the row by {lean}`t`. -/
theorem flatDeformationCurvature_smul (t : ℝ) :
    flatDeformationCurvature o ρ hkl (t • b') ψ (t • ζ) x =
      t • flatDeformationCurvature o ρ hkl b' ψ ζ x := by
  simp only [flatDeformationCurvature_def, extDeriv_smul, ← smul_neg, map_smul, Pi.smul_apply,
    Submodule.coe_smul, smul_add, smul_comm t (2⁻¹ : ℝ)]

/-- The curvature row of the normal model is additive in the variation $`(b', \zeta)`, for
connection variations differentiable at the point. -/
theorem flatDeformationCurvature_add {b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {ζ₁ ζ₂ : V → positiveHalfSpinors o ρ} (hb₁ : DifferentiableAt ℝ b₁ x)
    (hb₂ : DifferentiableAt ℝ b₂ x) :
    flatDeformationCurvature o ρ hkl (b₁ + b₂) ψ (ζ₁ + ζ₂) x =
      flatDeformationCurvature o ρ hkl b₁ ψ ζ₁ x + flatDeformationCurvature o ρ hkl b₂ ψ ζ₂ x := by
  simp only [flatDeformationCurvature_def, extDeriv_add hb₁ hb₂, Pi.add_apply, neg_add, map_add,
    Submodule.coe_add, smul_add]
  abel

/-- *The exact expansion of the flat curvature equation*: for connection forms {lean}`b` and
{lean}`b'` differentiable at {lean}`x`,

$`\operatorname{flatCurvature}(b + b', \psi + \zeta) = \operatorname{flatCurvature}(b, \psi) + F'_\psi(b', \zeta) + q(\zeta) / 2`,

where $`F'` is the curvature row of the normal model ({name}`flatDeformationCurvature`). -/
theorem flatCurvature_add (hb : DifferentiableAt ℝ b x) (hb' : DifferentiableAt ℝ b' x) :
    flatCurvature o ρ hkl (b + b') (ψ + ζ) x =
      flatCurvature o ρ hkl b ψ x + flatDeformationCurvature o ρ hkl b' ψ ζ x +
        (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ x) : ⋀[ℝ]^2 V) := by
  rw [flatCurvature_def, flatCurvature_def, flatDeformationCurvature_def, extDeriv_add hb hb',
    Pi.add_apply, quadraticTwoForm_add]
  simp only [neg_add, map_add, Submodule.coe_add, smul_add]
  abel

/-- *The flat curvature equation along a line is quadratic*: for connection forms {lean}`b` and
{lean}`b'` differentiable at {lean}`x` and every real {lean}`t`,

$`\operatorname{flatCurvature}(b + t b', \psi + t \zeta) = \operatorname{flatCurvature}(b, \psi) + t F'_\psi(b', \zeta) + t^2 q(\zeta) / 2`.
-/
theorem flatCurvature_add_smul (hb : DifferentiableAt ℝ b x) (hb' : DifferentiableAt ℝ b' x)
    (t : ℝ) :
    flatCurvature o ρ hkl (b + t • b') (ψ + t • ζ) x =
      flatCurvature o ρ hkl b ψ x + t • flatDeformationCurvature o ρ hkl b' ψ ζ x +
        t ^ 2 • (2⁻¹ : ℝ) • (quadraticTwoForm o ρ hkl (ζ x) : ⋀[ℝ]^2 V) := by
  have hq : quadraticTwoForm o ρ hkl ((t • ζ) x) = t ^ 2 • quadraticTwoForm o ρ hkl (ζ x) := by
    rw [Pi.smul_apply, ← Complex.coe_smul, quadraticTwoForm_smul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [flatCurvature_add hkl hb (hb'.const_smul t), flatDeformationCurvature_smul, hq,
    Submodule.coe_smul, smul_comm (2⁻¹ : ℝ)]

/-- *The curvature row of the normal model is the first variation of the flat curvature equation*:
for connection forms differentiable at {lean}`x`, the derivative of
$`t \mapsto \operatorname{flatCurvature}(b + t b', \psi + t \zeta, x)` at $`t = 0` is
{name}`flatDeformationCurvature` at {lean}`ψ` applied to $`(b', \zeta)`. -/
theorem hasDerivAt_flatCurvature_add_smul (hb : DifferentiableAt ℝ b x)
    (hb' : DifferentiableAt ℝ b' x) :
    HasDerivAt (fun t : ℝ ↦ flatCurvature o ρ hkl (b + t • b') (ψ + t • ζ) x)
      (flatDeformationCurvature o ρ hkl b' ψ ζ x) 0 := by
  simp_rw [flatCurvature_add_smul hkl hb hb']
  exact hasDerivAt_add_smul_add_sq_smul _ _ _

include hQ in
/-- *The quadratic estimate for the nonlinear part of the flat curvature equation*: at a pair
$`(b, \psi)`, the nonlinear part
$`\operatorname{flatCurvature}(b + b', \psi + \zeta) - F'_\psi(b', \zeta)`, compared at two
variations $`(b_1, \zeta_1)` and $`(b_2, \zeta_2)` with connection forms differentiable at
{lean}`x`, satisfies
$`\|N(b_1, \zeta_1) - N(b_2, \zeta_2)\| \le \|\zeta_1 - \zeta_2\| (\|\zeta_1\| + \|\zeta_2\|) / (4 \sqrt{2})`
at {lean}`x`. -/
theorem norm_flatCurvature_sub_flatDeformationCurvature_sub_le
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    {b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ζ₁ ζ₂ : V → positiveHalfSpinors o ρ}
    (hb : DifferentiableAt ℝ b x) (hb₁ : DifferentiableAt ℝ b₁ x) (hb₂ : DifferentiableAt ℝ b₂ x) :
    ‖(flatCurvature o ρ hkl (b + b₁) (ψ + ζ₁) x - flatDeformationCurvature o ρ hkl b₁ ψ ζ₁ x) -
        (flatCurvature o ρ hkl (b + b₂) (ψ + ζ₂) x - flatDeformationCurvature o ρ hkl b₂ ψ ζ₂ x)‖ ≤
      ‖ζ₁ x - ζ₂ x‖ * (‖ζ₁ x‖ + ‖ζ₂ x‖) / (4 * √2) := by
  have h : (flatCurvature o ρ hkl (b + b₁) (ψ + ζ₁) x -
        flatDeformationCurvature o ρ hkl b₁ ψ ζ₁ x) -
      (flatCurvature o ρ hkl (b + b₂) (ψ + ζ₂) x - flatDeformationCurvature o ρ hkl b₂ ψ ζ₂ x) =
        (2⁻¹ : ℝ) •
          (↑(quadraticTwoForm o ρ hkl (ζ₁ x) - quadraticTwoForm o ρ hkl (ζ₂ x)) : ⋀[ℝ]^2 V) := by
    rw [flatCurvature_add hkl hb hb₁, flatCurvature_add hkl hb hb₂, Submodule.coe_sub, smul_sub]
    abel
  rw [h, norm_smul, Submodule.norm_coe]
  calc ‖(2⁻¹ : ℝ)‖ * ‖quadraticTwoForm o ρ hkl (ζ₁ x) - quadraticTwoForm o ρ hkl (ζ₂ x)‖
      ≤ 2⁻¹ * (‖ζ₁ x - ζ₂ x‖ * (‖ζ₁ x‖ + ‖ζ₂ x‖) / (2 * √2)) := by
        rw [Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left
          (norm_quadraticTwoForm_sub_le o hQ hkl hρ _ _) (by norm_num)
    _ = ‖ζ₁ x - ζ₂ x‖ * (‖ζ₁ x‖ + ‖ζ₂ x‖) / (4 * √2) := by ring

end Curvature

end TauCeti.SeibergWitten
