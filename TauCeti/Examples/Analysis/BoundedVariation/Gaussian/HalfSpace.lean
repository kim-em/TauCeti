/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Weighted.HalfSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: the Gaussian perimeter of half-spaces

With $`\varphi = \operatorname{gaussianPDFReal}(0, 1)`,
$`\Phi = \operatorname{cdf}(\operatorname{gaussianReal}(0, 1))` and the Gaussian isoperimetric
function $`I = \varphi \circ \Phi^{-1}`, the half-space $`\{x \mid \langle x, \nu\rangle < c\}` of a
unit vector $`\nu` has Gaussian measure $`\Phi(c)` and Gaussian perimeter $`\varphi(c)`
({name}`TauCeti.gaussianPerimeter_setOf_inner_lt`).

* A half-space of Gaussian measure $`v` has Gaussian perimeter $`I(v)`
  ({name}`TauCeti.gaussianPerimeter_setOf_inner_lt_eq_gaussianIsoperimetricProfile`).
* The half-space through the origin has perimeter $`\varphi(0) = I(1/2)`.
* In $`\mathbb{R}^2`, the half-plane {forward_lean}`{x | 1 < x₀}` has perimeter $`\varphi(1)`, and
  {forward_lean}`{x | x₀ < 1}` too.
* Gaussian perimeter is not translation invariant: translating
  $`\{x \mid \langle x, \nu\rangle < 0\}` by a unit vector $`\nu` changes the perimeter from
  $`\varphi(0)` to $`\varphi(1) < \varphi(0)`.
* The half-spaces $`U_k = \{x \mid \langle x, \nu\rangle < k\}` have perimeters $`\varphi(k) \to 0`
  and Gaussian measures tending to $`1`, so $`U_k \to E` in $`L^1(\gamma)`, and
  $`P_{\gamma}(E) = 0`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal RealInnerProductSpace Topology

namespace TauCeti.Examples.GaussianHalfSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A half-space of Gaussian measure `v` has Gaussian perimeter `I(v)`. -/
example (ν : E) (c : ℝ) :
    gaussianPerimeter {x : E | ⟪x, ν⟫ < c} =
      ENNReal.ofReal (gaussianIsoperimetricProfile ((stdGaussian E).real {x | ⟪x, ν⟫ < c})) :=
  gaussianPerimeter_setOf_inner_lt_eq_gaussianIsoperimetricProfile ν c

/-- The half-space through the origin has Gaussian perimeter $`\varphi(0) = I(1/2)`. -/
theorem gaussianPerimeter_setOf_inner_lt_zero {ν : E} (hν : ν ≠ 0) :
    gaussianPerimeter {x : E | ⟪x, ν⟫ < 0} = ENNReal.ofReal (gaussianIsoperimetricProfile 2⁻¹) := by
  rw [gaussianPerimeter_setOf_inner_lt_of_ne_zero hν, zero_div, gaussianIsoperimetricProfile_half]

/-- The coordinate $`x_0` of $`\mathbb{R}^2` is the inner product with the unit vector $`e_0`. -/
private theorem inner_single (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    ⟪x, EuclideanSpace.single 0 a⟫ = x 0 * a := by
  simp [EuclideanSpace.inner_single_right, mul_comm]

private theorem norm_single (a : ℝ) (ha : |a| = 1) :
    ‖EuclideanSpace.single (0 : Fin 2) a‖ = 1 := by
  simp [ha]

/-- In $`\mathbb{R}^2`, the half-plane $`\{x \mid x_0 < c\}` has Gaussian perimeter $`\varphi(c)`.
-/
theorem gaussianPerimeter_setOf_lt (c : ℝ) :
    gaussianPerimeter {x : EuclideanSpace ℝ (Fin 2) | x 0 < c} =
      ENNReal.ofReal (gaussianPDFReal 0 1 c) := by
  rw [← gaussianPerimeter_setOf_inner_lt (norm_single 1 (by simp)) c]
  simp [inner_single]

/-- In $`\mathbb{R}^2`, the half-plane $`\{x \mid c < x_0\}` has Gaussian perimeter $`\varphi(c)`.
-/
theorem gaussianPerimeter_setOf_gt (c : ℝ) :
    gaussianPerimeter {x : EuclideanSpace ℝ (Fin 2) | c < x 0} =
      ENNReal.ofReal (gaussianPDFReal 0 1 c) := by
  rw [← gaussianPDFReal_zero_neg, ← gaussianPerimeter_setOf_inner_lt (norm_single (-1) (by simp))]
  congr 1
  ext x
  simp [inner_single]

/-- The half-plane `{x | 1 < x₀}` has Gaussian perimeter `φ(1)`. -/
example : gaussianPerimeter {x : EuclideanSpace ℝ (Fin 2) | 1 < x 0} =
    ENNReal.ofReal (gaussianPDFReal 0 1 1) :=
  gaussianPerimeter_setOf_gt 1

/-- $`\varphi(1) < \varphi(0)`. -/
theorem gaussianPDFReal_one_lt_gaussianPDFReal_zero :
    gaussianPDFReal 0 1 1 < gaussianPDFReal 0 1 0 := by
  rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
  gcongr
  norm_num

/-- *Gaussian perimeter is not translation invariant.* For a unit vector {lean}`ν`, translating
{lean}`{x | ⟪x, ν⟫ < 0}` by {lean}`ν` gives {lean}`{x | ⟪x, ν⟫ < 1}`, whose Gaussian perimeter
$`\varphi(1)` is smaller than $`\varphi(0)`. -/
theorem gaussianPerimeter_setOf_inner_lt_one_lt_gaussianPerimeter_setOf_inner_lt_zero {ν : E}
    (hν : ‖ν‖ = 1) :
    gaussianPerimeter {x : E | ⟪x, ν⟫ < 1} < gaussianPerimeter {x : E | ⟪x, ν⟫ < 0} := by
  rw [gaussianPerimeter_setOf_inner_lt hν, gaussianPerimeter_setOf_inner_lt hν]
  exact (ENNReal.ofReal_lt_ofReal_iff (gaussianPDFReal_pos _ _ _ one_ne_zero)).2
    gaussianPDFReal_one_lt_gaussianPDFReal_zero

/-- For a unit vector {lean}`ν`, the half-spaces $`U_k = \{x \mid \langle x, \nu\rangle < k\}` have
Gaussian perimeters $`\varphi(k) \to 0`. -/
theorem tendsto_gaussianPerimeter_setOf_inner_lt {ν : E} (hν : ‖ν‖ = 1) :
    Tendsto (fun k : ℕ => gaussianPerimeter {x : E | ⟪x, ν⟫ < k}) atTop (𝓝 0) := by
  have hφ := (tendsto_gaussianPDFReal_cocompact 0 1).mono_left atTop_le_cocompact
  simp_rw [gaussianPerimeter_setOf_inner_lt hν]
  rw [← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal (hφ.comp tendsto_natCast_atTop_atTop)

/-- For a unit vector {lean}`ν`, the half-spaces $`U_k = \{x \mid \langle x, \nu\rangle < k\}`
converge to {lean}`E` in $`L^1(\gamma)`: the Gaussian measure of the complement
$`\{x \mid k \le \langle x, \nu\rangle\}` is $`1 - \Phi(k) \to 0`.
-/
theorem tendsto_measureReal_stdGaussian_compl_setOf_inner_lt {ν : E} (hν : ‖ν‖ = 1) :
    Tendsto (fun k : ℕ => (stdGaussian E).real {x | ⟪x, ν⟫ < k}ᶜ) atTop (𝓝 0) := by
  have h (k : ℕ) : (stdGaussian E).real {x | ⟪x, ν⟫ < k}ᶜ = 1 - cdf (gaussianReal 0 1) k := by
    rw [measureReal_compl (measurableSet_lt (by fun_prop) measurable_const), probReal_univ,
      measureReal_stdGaussian_setOf_inner_lt hν]
  simp_rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_cdf_atTop (gaussianReal 0 1)).comp tendsto_natCast_atTop_atTop)

/-- The limit `E` of the half-spaces `U_k` has Gaussian perimeter `0`. -/
example : gaussianPerimeter (univ : Set E) = 0 :=
  gaussianPerimeter_univ

end TauCeti.Examples.GaussianHalfSpace
