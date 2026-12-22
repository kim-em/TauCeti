/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.MatrixCoefficient
public import TauCeti.Algebra.HopfAlgebra.Module.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix coefficients composed with the antipode

Let $`H` be a Hopf algebra over a commutative semiring $`R` with antipode $`S`, and $`M` an
$`H`-module. Precomposing a matrix coefficient $`c_{\varphi,m}(a) = \varphi (a \cdot m)` of $`M`
with $`S` gives a matrix coefficient of the contragredient module
{name}`TauCeti.BialgebraModule.Dual` applied to $`R`, $`H` and $`M`, on which $`a` acts by
$`(a \cdot \varphi)(m) = \varphi (S(a) \cdot m)`: with $`ev_m` the evaluation at $`m`,

$`c_{\varphi,m} \circ S = c_{ev_m, \varphi}`.

So the span of the matrix coefficients of a family of modules closed under contragredients is stable
under precomposition with the antipode. Together with the multiplicativity of matrix coefficients in
{module}`TauCeti.Algebra.Bialgebra.Module.MatrixCoefficient`, this is the closure of the
representative functions of a Hopf algebra under its transposed antipode.

## Main results

* {forward}`TauCeti.ConvolutionDual.matrixCoefficient_dual`:
  $`c_{ev_m, \varphi} = c_{\varphi,m} \circ S`.
* {forward}`TauCeti.ConvolutionDual.comp_antipode_mem_matrixCoefficientSubmodule_dual`:
  precomposition with the antipode maps the matrix coefficients of $`M` into those of its
  contragredient.

## References

* J. C. Jantzen, _Lectures on Quantum Groups_, Graduate Studies in Mathematics 6, AMS, 1996,
  §7.11.
* C. Kassel, _Quantum Groups_, Graduate Texts in Mathematics 155, Springer, 1995, Section III.5,
  for the contragredient action.
-/

public section

namespace TauCeti.ConvolutionDual

open BialgebraModule

variable {R : Type*} (H : Type*) {M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Module H M] [IsScalarTower R H M]

/-- The matrix coefficient of the contragredient module at a functional {lean}`φ`, for evaluation at
{lean}`m`, is the matrix coefficient $`c_{\varphi,m}` precomposed with the antipode. -/
theorem matrixCoefficient_dual (φ : Module.Dual R M) (m : M) :
    matrixCoefficient H (Module.Dual.eval R M m ∘ₗ (dualEquiv R H M).toLinearMap)
        ((dualEquiv R H M).symm φ) =
      WithConv.toConv ((matrixCoefficient H φ m).ofConv ∘ₗ HopfAlgebra.antipode R) :=
  WithConv.ofConv_injective <| LinearMap.ext fun a => by simp

/-- Precomposition with the antipode sends the span of the matrix coefficients of {lean}`M` into the
span of the matrix coefficients of its contragredient module. -/
theorem comp_antipode_mem_matrixCoefficientSubmodule_dual {c : ConvolutionDual R H}
    (hc : c ∈ matrixCoefficientSubmodule R H M) :
    WithConv.toConv (c.ofConv ∘ₗ HopfAlgebra.antipode R) ∈
      matrixCoefficientSubmodule R H (Dual R H M) := by
  induction hc using matrixCoefficientSubmodule_induction with
  | coeff φ m =>
    rw [← matrixCoefficient_dual]
    exact matrixCoefficient_mem_submodule H _ _
  | zero => simp
  | add c d _ _ hc hd =>
    simpa [LinearMap.add_comp] using Submodule.add_mem _ hc hd
  | smul r c _ hc =>
    simpa [WithConv.ofConv_smul, LinearMap.smul_comp] using Submodule.smul_mem _ r hc

end TauCeti.ConvolutionDual
