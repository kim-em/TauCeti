/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.Rat
public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.RingTheory.Semisimple.PositiveInvolution
import scripts.DocRoles

set_option doc.verso true

/-!
# Positivity of an involution after extension of scalars to $`\mathbb{R}`

Let $`B` be a finite-dimensional $`\mathbb{Q}`-algebra with an involution $`x \mapsto x^*` (a
{name}`StarRing` structure). The involution extends $`\mathbb{R}`-linearly to
$`B_{\mathbb{R}} = \mathbb{R} \otimes_{\mathbb{Q}} B` ($`r \otimes x \mapsto r \otimes x^*`,
Mathlib's {name}`StarRing` instance on tensor products of algebras), and the reduced trace
$`\operatorname{Trd}_{B/\mathbb{Q}}` extends to the $`\mathbb{R}`-linear functional
$`\operatorname{Trd}_{\mathbb{R}}(r \otimes x) = r \operatorname{Trd}(x)` on $`B_{\mathbb{R}}`,
Mathlib's {name}`Module.Dual.baseChange` over {lean}`ℝ` of
{name (full := TauCeti.Algebra.semisimpleReducedTrace)}`semisimpleReducedTrace` for {lean}`ℚ` and
$`B`.

The involution is positive, $`\operatorname{Trd}(x x^*) > 0` for every nonzero $`x \in B`, exactly
when its extension is positive on $`B_{\mathbb{R}}`: $`\operatorname{Trd}_{\mathbb{R}}(v v^*) > 0`
for every nonzero $`v \in B_{\mathbb{R}}` ({forward}`TauCeti.PositiveInvolution.iff_real`). Both
conditions are positive definiteness of a quadratic form, $`x \mapsto \operatorname{Trd}(x x^*)` on
$`B` and its real extension on $`B_{\mathbb{R}}`
({forward}`TauCeti.Algebra.semisimpleReducedTraceStarForm_baseChange_apply`), and positive
definiteness of a rational form is preserved and reflected by extension of scalars to $`\mathbb{R}`
({name}`LinearMap.BilinForm.posDef_toQuadraticMap_baseChange_iff`). The form need not be symmetric.

## Main declarations

* {forward}`TauCeti.Algebra.semisimpleReducedTraceStarForm`: the $`\mathbb{Q}`-bilinear form
  $`(x, y) \mapsto \operatorname{Trd}(x y^*)`.
* {forward}`TauCeti.Algebra.semisimpleReducedTraceStarForm_baseChange_apply`: the real extension of
  the form is $`(v, w) \mapsto \operatorname{Trd}_{\mathbb{R}}(v w^*)`.
* {forward}`TauCeti.PositiveInvolution.iff_real`: positivity of the involution is positivity of its
  real extension.
* {forward}`TauCeti.PositiveInvolution.baseChange_semisimpleReducedTrace_mul_star_pos`,
  {forward}`TauCeti.PositiveInvolution.ofReal`: the two directions for bundled positive involutions.

## References

* J. S. Milne, _Introduction to Shimura varieties_, Proposition 8.10 and Definition 8.11.
-/

public section

namespace TauCeti

open TensorProduct

variable (B : Type*) [Ring B] [Algebra ℚ B]

namespace Algebra

variable [StarRing B]

/-- The $`\mathbb{Q}`-bilinear trace form $`(x, y) \mapsto \operatorname{Trd}(x y^*)` of an
involution. -/
noncomputable def semisimpleReducedTraceStarForm : LinearMap.BilinForm ℚ B :=
  LinearMap.mk₂ ℚ (fun x y ↦ semisimpleReducedTrace ℚ B (x * star y))
    (fun x x' y ↦ by rw [add_mul, map_add])
    (fun c x y ↦ by rw [smul_mul_assoc, map_smul])
    (fun x y y' ↦ by rw [star_add, mul_add, map_add])
    (fun c x y ↦ by rw [star_rat_smul, mul_smul_comm, map_smul])

variable {B}

@[simp]
theorem semisimpleReducedTraceStarForm_apply (x y : B) :
    semisimpleReducedTraceStarForm B x y = semisimpleReducedTrace ℚ B (x * star y) :=
  (rfl)

/-- The real extension of the trace form is
$`(v, w) \mapsto \operatorname{Trd}_{\mathbb{R}}(v w^*)`, for the real extension of the involution.
-/
@[simp]
theorem semisimpleReducedTraceStarForm_baseChange_apply (v w : ℝ ⊗[ℚ] B) :
    (semisimpleReducedTraceStarForm B).baseChange ℝ v w =
      Module.Dual.baseChange ℝ (semisimpleReducedTrace ℚ B) (v * star w) := by
  induction v using TensorProduct.inductionOn with
  | add v v' hv hv' => simp [hv, hv', add_mul]
  | tmul r x =>
    induction w using TensorProduct.inductionOn with
    | add w w' hw hw' => simp [hw, hw', mul_add]
    | tmul s y =>
      simp [LinearMap.BilinForm.baseChange_tmul, Rat.smul_def]

end Algebra

namespace PositiveInvolution

variable {B} [StarRing B] [FiniteDimensional ℚ B]

/-- *Positivity after extension to $`\mathbb{R}`.* An involution of a finite-dimensional
$`\mathbb{Q}`-algebra is positive, $`\operatorname{Trd}(x x^*) > 0` for every nonzero $`x \in B`,
exactly when its $`\mathbb{R}`-linear extension is positive on $`\mathbb{R} \otimes_{\mathbb{Q}} B`:
$`\operatorname{Trd}_{\mathbb{R}}(v v^*) > 0` for every nonzero $`v`. -/
theorem iff_real :
    (∀ x : B, x ≠ 0 → 0 < Algebra.semisimpleReducedTrace ℚ B (x * star x)) ↔
      ∀ v : ℝ ⊗[ℚ] B, v ≠ 0 →
        0 < Module.Dual.baseChange ℝ (Algebra.semisimpleReducedTrace ℚ B) (v * star v) := by
  have h := (Algebra.semisimpleReducedTraceStarForm B).posDef_toQuadraticMap_baseChange_iff (K := ℝ)
  simp only [QuadraticMap.PosDef, LinearMap.BilinMap.toQuadraticMap_apply,
    Algebra.semisimpleReducedTraceStarForm_baseChange_apply,
    Algebra.semisimpleReducedTraceStarForm_apply] at h
  exact h.symm

end PositiveInvolution

variable {B} [FiniteDimensional ℚ B]

/-- *A positive involution is positive on $`\mathbb{R} \otimes_{\mathbb{Q}} B`.* -/
theorem PositiveInvolution.baseChange_semisimpleReducedTrace_mul_star_pos (P : PositiveInvolution B)
    {v : ℝ ⊗[ℚ] B} (hv : v ≠ 0) :
    letI := P.toStarRing
    0 < Module.Dual.baseChange ℝ (Algebra.semisimpleReducedTrace ℚ B) (v * star v) := by
  let := P.toStarRing
  exact iff_real.1 P.semisimpleReducedTrace_mul_star_pos v hv

/-- *An involution positive on $`\mathbb{R} \otimes_{\mathbb{Q}} B` is a positive involution.* -/
def PositiveInvolution.ofReal [StarRing B]
    (h : ∀ v : ℝ ⊗[ℚ] B, v ≠ 0 →
      0 < Module.Dual.baseChange ℝ (Algebra.semisimpleReducedTrace ℚ B) (v * star v)) :
    PositiveInvolution B :=
  .ofStarRing (iff_real.2 h)

@[simp]
theorem PositiveInvolution.ofReal_toStarRing [inst : StarRing B]
    (h : ∀ v : ℝ ⊗[ℚ] B, v ≠ 0 →
      0 < Module.Dual.baseChange ℝ (Algebra.semisimpleReducedTrace ℚ B) (v * star v)) :
    (PositiveInvolution.ofReal h).toStarRing = inst :=
  (rfl)

end TauCeti
