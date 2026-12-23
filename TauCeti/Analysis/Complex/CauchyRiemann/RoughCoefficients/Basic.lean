/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# The coefficient of the differentiated Cauchy–Riemann system

Write $`z = s + i t` on $`\mathbb{C}` and $`D \xi = \partial_s \xi + J \partial_t \xi + S \xi` for
coefficient fields $`J, S` from $`\mathbb{C}` to the continuous $`\mathbb{R}`-linear maps from $`V`
to $`V`. Differentiating $`D \xi = \eta` shows that the pair
$`\Xi = (\partial_s \xi, \partial_t \xi)` solves
$`\partial_s \Xi + J_2 \partial_t \Xi + S_2 \Xi = (\partial_s \eta - (\partial_s S) \xi, \partial_t \eta - (\partial_t S) \xi)`
with $`J_2 = \operatorname{diag}(J, J)` and
$`S_2 = \begin{pmatrix} S & \partial_s J \\ 0 & S + \partial_t J \end{pmatrix}`. This file defines
the coefficient $`S_2` pointwise and records its elementary algebra.

## Main declarations

* {forward}`TauCeti.differentiatedCRCoefficient`: the coefficient
  $`S_2 = \begin{pmatrix} S & \partial_s J \\ 0 & S + \partial_t J \end{pmatrix}`, as a function of
  $`S` and of the derivative $`DJ` of $`J` at a point.
* {forward}`TauCeti.differentiatedCRCoefficientL`: $`S_2` as a continuous linear map of the pair
  $`(S, DJ)`.
* {forward}`TauCeti.differentiatedCRCoefficient_ne_prodMap`: $`S_2 \ne \operatorname{diag}(S, S)` as
  soon as $`\partial_s J \ne 0`.

The differentiated system itself is
{name (scope := "TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Examples")}`TauCeti.crOperator_differentiated_system`
for $`C^2` maps and
{name (scope := "TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Differentiated")}`TauCeti.ae_differentiated_cauchyRiemann`
for Sobolev data.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Proposition B.4.9.
-/

public section

open Complex

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The zeroth-order coefficient
$`S_2 = \begin{pmatrix} S & \partial_s J \\ 0 & S + \partial_t J \end{pmatrix}` of the
differentiated Cauchy–Riemann system on $`V \times V`, built from the value {lean}`S` of the
zeroth-order coefficient and the derivative {lean}`DJ` of the complex structure at a point, with
$`\partial_s J` given by {lean}`DJ 1` and $`\partial_t J` given by {lean}`DJ I`. -/
noncomputable def differentiatedCRCoefficient (S : V →L[ℝ] V) (DJ : ℂ →L[ℝ] V →L[ℝ] V) :
    V × V →L[ℝ] V × V :=
  (S.coprod (DJ 1)).prod ((0 : V →L[ℝ] V).coprod (S + DJ I))

/-- The two rows of $`S_2`: $`S_2(a, b) = (S(a) + (\partial_s J)(b), S(b) + (\partial_t J)(b))`. -/
@[simp]
theorem differentiatedCRCoefficient_apply (S : V →L[ℝ] V) (DJ : ℂ →L[ℝ] V →L[ℝ] V) (x : V × V) :
    differentiatedCRCoefficient S DJ x = (S x.1 + DJ 1 x.2, S x.2 + DJ I x.2) := by
  simp [differentiatedCRCoefficient]

/-- The coefficient $`S_2` depends continuously and linearly on the pair $`(S, DJ)`. -/
noncomputable def differentiatedCRCoefficientL :
    (V →L[ℝ] V) × (ℂ →L[ℝ] V →L[ℝ] V) →L[ℝ] (V × V →L[ℝ] V × V) :=
  let coprodL := (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := V) (F := V) (G := V)
    ℝ).toContinuousLinearMap
  let fst := ContinuousLinearMap.fst ℝ (V →L[ℝ] V) (ℂ →L[ℝ] V →L[ℝ] V)
  let snd := ContinuousLinearMap.snd ℝ (V →L[ℝ] V) (ℂ →L[ℝ] V →L[ℝ] V)
  let ev (v : ℂ) := (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) v).comp snd
  (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := V × V) (F := V) (G := V)
    ℝ).toContinuousLinearMap.comp
    ((coprodL.comp (fst.prod (ev 1))).prod (coprodL.comp ((0 : _ →L[ℝ] V →L[ℝ] V).prod
      (fst + ev I))))

/-- {name}`differentiatedCRCoefficientL` evaluates to {name}`differentiatedCRCoefficient`. -/
@[simp]
theorem differentiatedCRCoefficientL_apply (x : (V →L[ℝ] V) × (ℂ →L[ℝ] V →L[ℝ] V)) :
    differentiatedCRCoefficientL x = differentiatedCRCoefficient x.1 x.2 := by
  ext <;> simp [differentiatedCRCoefficientL]

/-- *Check: the coupling term cannot be dropped.* If $`\partial_s J \ne 0` at a point, then the
coefficient $`S_2` differs from the plausible wrong $`\operatorname{diag}(S, S)`: its first row
contains $`\partial_s J`. -/
theorem differentiatedCRCoefficient_ne_prodMap (S : V →L[ℝ] V) {DJ : ℂ →L[ℝ] V →L[ℝ] V}
    (hDJ : DJ 1 ≠ 0) : differentiatedCRCoefficient S DJ ≠ S.prodMap S := by
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 hDJ
  intro h
  exact hb (by simpa using congr(($h (0, b)).1))

/-- For a constant complex structure and $`S = 0` the coefficient $`S_2` vanishes. -/
@[simp]
theorem differentiatedCRCoefficient_zero_zero :
    differentiatedCRCoefficient (0 : V →L[ℝ] V) 0 = 0 := by
  ext <;> simp

end TauCeti
