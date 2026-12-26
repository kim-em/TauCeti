/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.RepresentationTheory.SU2.Euler.Basic
public import TauCeti.RepresentationTheory.SU2.MatrixElement.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The characters of $`\operatorname{SU}(2)` from the matrix elements

The diagonal matrix elements $`D^j_{mm}(g)` of the unitary model of spin $`j = d / 2` sum to the
character $`\chi_j(g)` of $`\operatorname{Sym}^d(\mathbb{C}^2)`: the unitary model is the
weight-basis model transported by a diagonal rescaling, which leaves the trace unchanged. With Tau
Ceti's Chebyshev form of the characters this gives $`\chi_j(g) = U_{2j}(tr g / 2)`, with $`U` the
Chebyshev polynomial of the second kind, and in Euler angles
$`\chi_j = U_{2j}(\cos(\beta/2) \cos((\alpha + \gamma)/2))`, since the trace of
{forward_lean (ns := TauCeti.SU2)}`euler α β γ` is $`2 \cos(\beta/2) \cos((\alpha + \gamma)/2)`.

## Main results

* {forward}`TauCeti.SU2.sum_matrixElement_self`: $`\Sigma_m D^j_{mm}(g) = \chi_j(g)`.
* {forward}`TauCeti.SU2.sum_matrixElement_self_eq_chebyshevU`:
  $`\Sigma_m D^j_{mm}(g) = U_{2j}(tr g / 2)`.
* {forward}`TauCeti.SU2.sum_matrixElement_self_euler`:
  $`\Sigma_m D^j_{mm}(\operatorname{euler}(\alpha, \beta, \gamma)) = U_{2j}(\cos(\beta/2) \cos((\alpha + \gamma)/2))`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 1,
  Kluwer, 1991, §6.9.2, p. 358, and §6.9.3, p. 360.
* A. U. Klimyk and N. Ja. Vilenkin, _Representations of Lie groups and special functions_, in
  A. A. Kirillov (ed.), _Representation Theory and Noncommutative Harmonic Analysis II_,
  Encyclopaedia of Mathematical Sciences 59, Springer, 1995, §2.2, p. 179, (22).
* A. Wawrzyńczyk, _Group Representations and Special Functions_, Reidel, 1984, Chapter 8.
-/

public section

open Polynomial
open scoped InnerProductSpace

namespace TauCeti.SU2

variable (d : ℕ)

/-- *The trace of $`D^j` is the character:* the diagonal matrix elements of the unitary model of
spin $`j = d / 2` sum to the character of $`\operatorname{Sym}^d(\mathbb{C}^2)`. -/
theorem sum_matrixElement_self (g : SU2) :
    ∑ i, matrixElement d i i g = (symPower d).character g := by
  rw [← symPowerCharacter_apply, ← character_symPowerModel, ContRepresentation.character_apply,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun _ ℂ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matrixElement_eq_monomialNorm_div_mul_symPowerModel_apply,
    div_self (monomialNorm_pos d i).ne', Complex.ofReal_one, one_mul]
  simp [EuclideanSpace.inner_single_left]

/-- *The characters are Chebyshev polynomials:* $`\Sigma_m D^j_{mm}(g) = U_{2j}(tr g / 2)`, for $`U`
the Chebyshev polynomial of the second kind and $`d = 2j`. -/
theorem sum_matrixElement_self_eq_chebyshevU (g : SU2) :
    ∑ i, matrixElement d i i g =
      (Chebyshev.U ℂ d).eval (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) / 2) := by
  rw [sum_matrixElement_self, character_symPower_eq_chebyshevU_eval]

/-- *The character in Euler angles:*
$`\Sigma_m D^j_{mm}(\operatorname{euler}(\alpha, \beta, \gamma)) = U_{2j}(\cos(\beta/2) \cos((\alpha + \gamma)/2))`,
for $`U` the real Chebyshev polynomial of the second kind and $`d = 2j`. -/
theorem sum_matrixElement_self_euler (α β γ : ℝ) :
    ∑ i, matrixElement d i i (euler α β γ) =
      (((Chebyshev.U ℝ d).eval (Real.cos (β / 2) * Real.cos ((α + γ) / 2)) : ℝ) : ℂ) := by
  have h : ((2 * Real.cos (β / 2) * Real.cos ((α + γ) / 2) : ℝ) : ℂ) / 2 =
      ((Real.cos (β / 2) * Real.cos ((α + γ) / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [sum_matrixElement_self_eq_chebyshevU, trace_euler, h,
    ← Chebyshev.map_U Complex.ofRealHom, ← Complex.ofRealHom_eq_coe, eval_map_apply,
    Complex.ofRealHom_eq_coe]

end TauCeti.SU2
