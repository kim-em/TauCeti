/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.ChargeConjugation
public import TauCeti.Analysis.PDE.SeibergWitten.FlatWeitzenbock
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Basic
import Mathlib.Analysis.Normed.Affine.MazurUlam
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Expansion
import scripts.DocRoles

set_option doc.verso true

/-!
# Charge conjugation of the flat Seiberg–Witten equations

Charge conjugation sends a Seiberg–Witten configuration $`(A, \psi)` with forcing $`\eta` to
$`(\operatorname{conj}(A), j(\psi))` with forcing $`-\eta`, where $`j` is a conjugate-linear
isometry of the spinors commuting with Clifford multiplication, such as the quaternionic structure
of the spinors of $`\operatorname{Spin}^c(4)`. The pointwise algebra of the curvature equation is
{module}`TauCeti.Analysis.PDE.SeibergWitten.ChargeConjugation`: $`q(j \psi) = -q(\psi)`. This file
adds the differential part, on a flat chart. As in
{module}`TauCeti.Analysis.PDE.SeibergWitten.FlatWeitzenbock`, the imaginary connection form
$`a = i b` is indexed by a real one-form $`b`, with covariant derivative
$`\nabla_v \psi = d\psi(v) + i b(v) \psi` ({name}`TauCeti.SeibergWitten.covariantDeriv`) and Dirac
operator $`D_b \psi = \sum_k c(e_k) \nabla_{e_k} \psi` ({name}`TauCeti.SeibergWitten.flatDirac`).
Conjugating the connection $`d + i b` gives $`d - i b`, the connection of the real form $`-b`.

*The Dirac intertwining law.* Let $`L : W \simeq W'` be a continuous real-linear equivalence with
$`L(i w) = -i L(w)`. Since $`L` conjugates the scalar $`i`, it carries the connection term
$`i b(v) \psi` to $`-i b(v) L \psi`, and it commutes with differentiation, so for every field
$`\psi`

$`\nabla^{-b}_v (L \psi) = L(\nabla^b_v \psi)`

({forward}`TauCeti.SeibergWitten.covariantDeriv_neg_continuousLinearEquiv_comp`). If moreover $`L`
commutes with Clifford multiplication, $`L(c(v) w) = c'(v) (L(w))`, then

$`D_{-b} (L \psi) = L(D_b \psi)`

({forward}`TauCeti.SeibergWitten.flatDirac_neg_continuousLinearEquiv_comp`). A conjugate-linear
isometric equivalence $`j` is such an $`L`.

*The equations.* In dimension four, for a spinor field $`\psi` with values in the positive
half-spinors $`W^+`, write $`j \psi` for the field with values in $`W'^+` obtained by charge
conjugation ({name}`CliffordAlgebra.positiveHalfSpinorsConjEquiv`). With the real curvature
$`F_b = -db` read as a two-vector, as in {module}`TauCeti.Analysis.PDE.SeibergWitten.FlatLimit`:

* the Dirac equation is preserved: $`D_{-b} (j \psi) = j(D_b \psi)`
  ({forward}`TauCeti.SeibergWitten.flatDirac_neg_positiveHalfSpinorsConjEquiv`), so
  $`D_{-b} (j \psi) = 0` exactly when $`D_b \psi = 0`
  ({forward}`TauCeti.SeibergWitten.flatDirac_neg_positiveHalfSpinorsConjEquiv_eq_zero_iff`);
* the curvature equation with forcing $`\eta` becomes the one with forcing $`-\eta`:
  $`F_b + \star F_b = c\, q(\psi) + \eta` exactly when
  $`F_{-b} + \star F_{-b} = c\, q(j \psi) - \eta`, for every real constant $`c`
  ({forward}`TauCeti.SeibergWitten.add_hodgeStar_neg_eq_smul_quadraticTwoForm_sub_iff`). For
  $`c = -1/2` and $`\eta = \omega / 8` this is the flat limiting curvature equation.

*The linearization.* The gauge-fixed linearization of the flat equations at $`(b, \psi)` has three
rows ({name}`TauCeti.SeibergWitten.flatDeformationGauge`,
{name}`TauCeti.SeibergWitten.flatDeformationCurvature`,
{name}`TauCeti.SeibergWitten.flatDeformationDirac`). Conjugating the base point to $`(-b, j \psi)`
and the variation $`(b', \zeta)` to $`(-b', j \zeta)` multiplies the gauge row and the curvature row
by $`-1` and applies $`j` to the Dirac row
({forward}`TauCeti.SeibergWitten.flatDeformationGauge_neg_positiveHalfSpinorsConjEquiv`,
{forward}`TauCeti.SeibergWitten.flatDeformationCurvature_neg_positiveHalfSpinorsConjEquiv`,
{forward}`TauCeti.SeibergWitten.flatDeformationDirac_neg_positiveHalfSpinorsConjEquiv`). So charge
conjugation acts on the domain of the linearization by $`(-1) \times j` and on its target by
$`(-1) \times (-1) \times j`, intertwining the linearizations at the two configurations; these are
the maps whose action on determinant lines gives the charge-conjugation sign of
{module -checked}`TauCeti.Analysis.PDE.SeibergWitten.ConjugationSign`.

## Main results

* {forward}`TauCeti.SeibergWitten.covariantDeriv_neg_continuousLinearEquiv_comp`:
  $`\nabla^{-b}_v (L \psi) = L(\nabla^b_v \psi)` when $`L(i w) = -i L(w)`.
* {forward}`TauCeti.SeibergWitten.flatDirac_neg_continuousLinearEquiv_comp`:
  $`D_{-b} (L \psi) = L(D_b \psi)` when moreover $`L` commutes with Clifford multiplication.
* {forward}`TauCeti.SeibergWitten.flatDirac_neg_positiveHalfSpinorsConjEquiv`:
  $`D_{-b} (j \psi) = j(D_b \psi)` for half-spinor fields.
* {forward}`TauCeti.SeibergWitten.add_hodgeStar_neg_eq_smul_quadraticTwoForm_sub_iff`: charge
  conjugation carries the curvature equation with forcing $`\eta` to the one with forcing $`-\eta`.
* {forward}`TauCeti.SeibergWitten.flatDeformationDirac_neg_positiveHalfSpinorsConjEquiv` and its
  companions: charge conjugation intertwines the gauge-fixed linearizations.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996.
* C. H. Taubes, _GR = SW: counting curves and connections_, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open exteriorPower

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex
open scoped RealInnerProductSpace InnerProductSpace ComplexConjugate

/-! ### The covariant derivative -/

section CovariantDeriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℂ W']
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ψ : V → W} {x : V}

/-- *Charge conjugation of the covariant derivative.* A real-linear equivalence {lean}`L` that
conjugates the scalar $`i`, $`L(i w) = -i L(w)`, carries the covariant derivative of the connection
$`d + i b` to that of the conjugate connection $`d - i b`:
$`\nabla^{-b}_v (L \psi) = L(\nabla^b_v \psi)`. -/
theorem covariantDeriv_neg_continuousLinearEquiv_comp (L : W ≃L[ℝ] W')
    (hL : ∀ w, L (I • w) = -(I • L w)) (v : V) :
    covariantDeriv (-b) (fun y ↦ L (ψ y)) x v = L (covariantDeriv b ψ x v) := by
  have H : fderiv ℝ (fun y ↦ L (ψ y)) x = (L : W →L[ℝ] W').comp (fderiv ℝ ψ x) :=
    L.comp_fderiv
  simp [covariantDeriv_apply, H, hL]

end CovariantDeriv

/-! ### The Dirac operator -/

section Dirac

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Q : QuadraticForm ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
  (ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W')
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ψ : V → W} {x : V}

/-- *The Dirac intertwining law of charge conjugation.* A real-linear equivalence {lean}`L` that
conjugates the scalar $`i` and commutes with Clifford multiplication carries the flat Dirac operator
of the connection $`d + i b` to that of the conjugate connection: $`D_{-b} (L \psi) = L(D_b \psi)`.
-/
theorem flatDirac_neg_continuousLinearEquiv_comp (L : W ≃L[ℝ] W')
    (hL : ∀ w, L (I • w) = -(I • L w)) (hLρ : ∀ v w, L (ρ (ι Q v) w) = ρ' (ι Q v) (L w)) :
    flatDirac ρ' (-b) (fun y ↦ L (ψ y)) x = L (flatDirac ρ b ψ x) := by
  simp only [flatDirac_eq_sum _ (stdOrthonormalBasis ℝ V), map_sum, hLρ,
    covariantDeriv_neg_continuousLinearEquiv_comp L hL]

end Dirac

/-! ### The flat Seiberg–Witten equations in dimension four -/

section SeibergWitten

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 4))
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
  (ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W')
  (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ψ : V → positiveHalfSpinors o ρ} {x : V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-- *Charge conjugation preserves the Dirac equation*: for a half-spinor field {lean}`ψ`, the flat
Dirac operator of the conjugate connection on the conjugate field is
$`D_{-b} (j \psi) = j(D_b \psi)`. -/
theorem flatDirac_neg_positiveHalfSpinorsConjEquiv :
    flatDirac ρ' (-b) (fun y ↦ (positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ψ y) : W')) x =
      j (flatDirac ρ b (fun y ↦ (ψ y : W)) x) := by
  simpa using flatDirac_neg_continuousLinearEquiv_comp ρ ρ'
    (j.toIsometryEquiv.toRealLinearIsometryEquivOfMapZero (by simp)).toContinuousLinearEquiv
    (by simp [LinearIsometryEquiv.map_smulₛₗ]) (by simpa using hj) (ψ := fun y ↦ (ψ y : W))
    (b := b) (x := x)

/-- A half-spinor field solves the flat Dirac equation for the connection $`d + i b` exactly when
its charge conjugate solves it for the conjugate connection $`d - i b`. -/
theorem flatDirac_neg_positiveHalfSpinorsConjEquiv_eq_zero_iff :
    flatDirac ρ' (-b) (fun y ↦ (positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ψ y) : W')) x = 0 ↔
      flatDirac ρ b (fun y ↦ (ψ y : W)) x = 0 := by
  rw [flatDirac_neg_positiveHalfSpinorsConjEquiv o ρ ρ' j hj,
    LinearIsometryEquiv.map_eq_zero_iff]

/-- *Charge conjugation of the gauge-fixing row*: conjugating the base spinor and the variation
$`(b', \zeta)` to $`(-b', j \zeta)` negates
$`d_0^*(b', \zeta) = \operatorname{div} b' + \operatorname{Re}\langle i \psi, \zeta\rangle / 4`. -/
theorem flatDeformationGauge_neg_positiveHalfSpinorsConjEquiv (e : OrthonormalBasis (Fin 4) ℝ V)
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatDeformationGauge e (-b') (fun y ↦ positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ψ y))
        (fun y ↦ positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ζ y)) y =
      -flatDeformationGauge e b' ψ ζ y := by
  have hinner : ⟪I • j (ψ y : W), j (ζ y : W)⟫_ℂ = conj ⟪-(I • (ψ y : W)), (ζ y : W)⟫_ℂ := by
    rw [← j.toLinearIsometry.inner_map_map_eq_conj]
    simp [LinearIsometryEquiv.map_smulₛₗ]
  simp only [flatDeformationGauge_def, coe_positiveHalfSpinorsConjEquiv_apply, Pi.neg_apply,
    neg_apply, fderiv_fun_neg, neg_apply, Finset.sum_neg_distrib, hinner,
    conj_re, inner_neg_left, neg_re]
  ring

/-- *Charge conjugation of the Dirac row*: conjugating the base point $`(b, \psi)` to
$`(-b, j \psi)` and the variation $`(b', \zeta)` to $`(-b', j \zeta)` applies {lean}`j` to the
derivative $`\sum_k c(e_k) (\nabla_{e_k} \zeta + i b'(e_k) \psi)` of the flat Dirac operator. -/
theorem flatDeformationDirac_neg_positiveHalfSpinorsConjEquiv
    (e : OrthonormalBasis (Fin 4) ℝ V) (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatDeformationDirac e (-b) (-b') (fun y ↦ positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ψ y))
        (fun y ↦ positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ζ y)) y =
      j (flatDeformationDirac e b b' ψ ζ y) := by
  rw [flatDeformationDirac_eq_flatDirac_add_flatDirac ρ',
    flatDeformationDirac_eq_flatDirac_add_flatDirac ρ, map_add,
    flatDirac_neg_positiveHalfSpinorsConjEquiv o ρ ρ' j hj,
    flatDirac_neg_positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ψ := fun _ ↦ ψ y)]

variable [FiniteDimensional ℂ W] [FiniteDimensional ℂ W'] (hkl : 2 + 2 = finrank ℝ V)

/-- *Charge conjugation of the curvature equation.* With the real curvature $`F_b = -db` read as a
two-vector, $`F_b + \star F_b = c\, q(\psi) + \eta` holds exactly when the conjugate configuration
satisfies the curvature equation with forcing $`-\eta`:
$`F_{-b} + \star F_{-b} = c\, q(j \psi) - \eta`. -/
theorem add_hodgeStar_neg_eq_smul_quadraticTwoForm_sub_iff (c : ℝ) (η : ⋀[ℝ]^2 V) :
    (alternatingFormEquiv V 2).symm (-extDeriv (-b) x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv (-b) x)) =
      c • (quadraticTwoForm o ρ' hkl (positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ψ x)) :
        ⋀[ℝ]^2 V) - η ↔
    (alternatingFormEquiv V 2).symm (-extDeriv b x) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b x)) =
      c • (quadraticTwoForm o ρ hkl (ψ x) : ⋀[ℝ]^2 V) + η := by
  rw [extDeriv_neg, quadraticTwoForm_positiveHalfSpinorsConjEquiv]
  simp only [neg_neg, map_neg, Submodule.coe_neg, smul_neg, ← neg_add, ← neg_add',
    neg_eq_iff_eq_neg]

/-- *Charge conjugation of the curvature row*: conjugating the base spinor and the variation
$`(b', \zeta)` to $`(-b', j \zeta)` negates $`F' + \star F' + q'(\psi, \zeta) / 2`, $`F' = -db'`. -/
theorem flatDeformationCurvature_neg_positiveHalfSpinorsConjEquiv
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatDeformationCurvature o ρ' hkl (-b')
        (fun y ↦ positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ψ y))
        (fun y ↦ positiveHalfSpinorsConjEquiv o ρ ρ' j hj (ζ y)) y =
      -flatDeformationCurvature o ρ hkl b' ψ ζ y := by
  rw [flatDeformationCurvature_def, flatDeformationCurvature_def, extDeriv_neg,
    quadraticTwoFormPolar_positiveHalfSpinorsConjEquiv]
  simp only [neg_neg, map_neg, Submodule.coe_neg, smul_neg, neg_add]

end SeibergWitten

end TauCeti.SeibergWitten
