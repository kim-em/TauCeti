/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex.StructureVariation
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.Standard.Compatible
public import TauCeti.Geometry.Symplectic.TameMetric

import TauCeti.Analysis.Normed.Algebra.NilpotentExponential
import scripts.DocRoles

set_option doc.verso true

/-!
# A path of tame structures on $`\mathbb{R}^4` that leaves the compatible ones

On $`\mathbb{R}^4 = \mathbb{R}^2 \times \mathbb{R}^2` with the split symplectic form
$`\omega = \omega_0 \oplus \omega_0`, $`\omega_0((a, b), (a', b')) = a b' - b a'`, and the standard
compatible structure $`J_0 = j \oplus j`, $`j(a, b) = (-b, a)`, consider the variation

$`Y (v_1, v_2) = (C v_2, 0)`, $`C = [[0, -2], [-2, 0]]`

({forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.shearDirection`). All declarations of
this file live in the namespace TauCeti.SymplecticForm.TameNotCompatibleExample, since they concern
this one fixed example. The variation $`Y` anticommutes with $`J_0`, so it is a tangent vector to
the space of complex structures at $`J_0`
({forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.shearDirection_mem_tangentSpace`), but it
is not skew-adjoint for $`\omega`, so it is not tangent to the compatible structures
({forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.shearDirection_notMem_compatibleTangentSpace`).

Its tangent path $`J_{\varepsilon} = \exp(\varepsilon B) J_0 \exp(-\varepsilon B)`,
$`B = \tfrac{1}{2} J_0 Y` ({name}`TauCeti.AlmostComplexStructure.tangentPath`), is the family
{forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.shearComplexStructure`. Here
$`B(v_1, v_2) = (\operatorname{diag}(1, -1) v_2, 0)` squares to zero, so $`\exp(\varepsilon B)` is
the shear $`[[I, \varepsilon \operatorname{diag}(1, -1)], [0, I]]`, and the path is the straight
line $`J_{\varepsilon} = J_0 + \varepsilon Y`
({forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.shearComplexStructure_apply`), that is
$`J_{\varepsilon} = [[j, \varepsilon C], [0, j]]`; at $`\varepsilon = 0` it is $`J_0`
({forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.shearComplexStructure_zero`). Along it

$`\omega(v, J_{\varepsilon} v) = |v|^2 + \varepsilon \omega_0(v_1, C v_2) = |v|^2 + 2 \varepsilon (b d - a c)`
for $`v = ((a, b), (c, d))`

({forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.apply_shearComplexStructure_self`). Since
$`|\omega_0(v_1, C v_2)| \le |v|^2`, this gives:

* {forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.tames_shearComplexStructure_iff`:
  $`\omega` tames $`J_{\varepsilon}` exactly when $`|\varepsilon| < 1`. At $`\varepsilon = 1` the
  vector $`v = ((1, 0), (1, 0))` has $`\omega(v, J_1 v) = 0`, so the unscaled shear is not tame.
* {forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.compatible_shearComplexStructure_iff`:
  $`\omega` is compatible with $`J_{\varepsilon}` only for $`\varepsilon = 0`, since
  $`\omega(J_{\varepsilon} e_3, J_{\varepsilon} e_4) = 1 - 4 \varepsilon^2` while
  $`\omega(e_3, e_4) = 1`
  ({forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.invariant_shearComplexStructure_iff`).
* {forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.gradientOperator_ne_shearComplexStructure`:
  for $`0 < |\varepsilon| < 1` the gradient operator of the tame pair $`(\omega, J_{\varepsilon})`
  is not $`J_{\varepsilon}`, so $`J_{\varepsilon} (\gamma' - X_H)` is not the gradient of the action
  for the symmetrized metric of $`(\omega, J_{\varepsilon})`.

So this particular path, through an anti-$`J_0` direction that is not tangent to the compatible
structures, is tame exactly on the bounded interval $`|\varepsilon| < 1`. By contrast, the tangent
path of a compatible structure in a compatible direction stays compatible for all times
({name}`TauCeti.SymplecticForm.Compatible.tangentPath`), while for a tame structure and an arbitrary
direction the general result {name}`TauCeti.SymplecticForm.Tames.eventually_tangentPath` only gives
tameness for small times. On $`\mathbb{R}^4` the tame structures are therefore strictly more than
the compatible ones, while in dimension $`2` they coincide
({name (scope := "TauCeti.Geometry.Symplectic.AlmostComplex.TangentFinrank")}`TauCeti.SymplecticForm.Tames.compatible_of_finrank_le_two`).

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Sections 2.1 and 2.5 (tame and compatible structures and the
  metric of a tame structure).
-/

public section

namespace TauCeti.SymplecticForm.TameNotCompatibleExample

open NormedSpace

/-- The variation $`Y (v_1, v_2) = (C v_2, 0)` of the standard complex structure of
$`\mathbb{R}^2 \times \mathbb{R}^2`, with $`C = [[0, -2], [-2, 0]]`. It anticommutes with
$`J_0 = j \oplus j`
({forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.shearDirection_mem_tangentSpace`), and is
not skew-adjoint for $`\omega_0 \oplus \omega_0`
({forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.shearDirection_notMem_compatibleTangentSpace`).
-/
noncomputable def shearDirection : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ((-2 * v.2.2, -2 * v.2.1), 0)
      map_add' := fun v w ↦ by ext <;> simp <;> ring
      map_smul' := fun c v ↦ by ext <;> simp <;> ring }

@[simp]
theorem shearDirection_apply (v : (ℝ × ℝ) × (ℝ × ℝ)) :
    shearDirection v = ((-2 * v.2.2, -2 * v.2.1), 0) :=
  (rfl)

/-- The variation $`Y` anticommutes with the standard complex structure $`J_0 = j \oplus j`, so it
is tangent to the space of complex structures at $`J_0`. -/
theorem shearDirection_mem_tangentSpace :
    (shearDirection : Module.End ℝ ((ℝ × ℝ) × (ℝ × ℝ))) ∈
      ((AlmostComplexStructure.product ℝ).prod
        (AlmostComplexStructure.product ℝ)).tangentSpace := by
  refine AlmostComplexStructure.mem_tangentSpace_iff_apply.2 fun v ↦ ?_
  ext <;> simp

/-- The variation $`Y` is not skew-adjoint for $`\omega_0 \oplus \omega_0`, so it is not tangent to
the compatible structures at $`J_0`. -/
theorem shearDirection_notMem_compatibleTangentSpace :
    (shearDirection : Module.End ℝ ((ℝ × ℝ) × (ℝ × ℝ))) ∉
      ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm).compatibleTangentSpace
        ((AlmostComplexStructure.product ℝ).prod (AlmostComplexStructure.product ℝ)) := by
  intro h
  have := (SymplecticForm.mem_compatibleTangentSpace.1 h).2 ((0, 0), (1, 0)) ((1, 0), (0, 0))
  norm_num at this

/-- The family $`J_{\varepsilon}` of complex structures on $`\mathbb{R}^2 \times \mathbb{R}^2`: the
tangent path $`\exp(\varepsilon B) J_0 \exp(-\varepsilon B)`, $`B = \tfrac{1}{2} J_0 Y`, of the
standard structure $`J_0 = j \oplus j` in the direction
{forward_lean}`Y = TauCeti.SymplecticForm.TameNotCompatibleExample.shearDirection`. It is the
straight line $`J_0 + \varepsilon Y`
({forward}`TauCeti.SymplecticForm.TameNotCompatibleExample.shearComplexStructure_apply`). -/
noncomputable def shearComplexStructure (ε : ℝ) :
    AlmostComplexStructure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  ((AlmostComplexStructure.product ℝ).prod (AlmostComplexStructure.product ℝ)).tangentPath
    shearDirection ε

/-- At $`\varepsilon = 0` the shear path is the standard structure $`J_0 = j \oplus j`. -/
@[simp]
theorem shearComplexStructure_zero :
    shearComplexStructure 0 =
      (AlmostComplexStructure.product ℝ).prod (AlmostComplexStructure.product ℝ) :=
  AlmostComplexStructure.tangentPath_zero _ _

/-- *The shear path is a straight line*: $`J_{\varepsilon} = J_0 + \varepsilon Y`, that is
$`J_{\varepsilon} ((a, b), (c, d)) = ((-b - 2 \varepsilon d, a - 2 \varepsilon c), (-d, c))`. -/
@[simp]
theorem shearComplexStructure_apply (ε : ℝ) (v : (ℝ × ℝ) × (ℝ × ℝ)) :
    shearComplexStructure ε v =
      (AlmostComplexStructure.product ℝ).prod (AlmostComplexStructure.product ℝ) v +
        ε • shearDirection v := by
  set B : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) := (2⁻¹ : ℝ) •
    (LinearMap.toContinuousLinearMap
      ((AlmostComplexStructure.product ℝ).prod (AlmostComplexStructure.product ℝ)).toLinearMap *
        shearDirection) with hB
  have hsq (t : ℝ) : (t • B) ^ 2 = 0 := by
    ext <;> simp [sq, hB]
  have h := congrArg (· v) (AlmostComplexStructure.toContinuousLinearMap_tangentPath
    ((AlmostComplexStructure.product ℝ).prod (AlmostComplexStructure.product ℝ)) shearDirection ε)
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  rw [shearComplexStructure, h, ← hB, exp_eq_one_add_of_sq_eq_zero ℝ (hsq ε), ← neg_smul,
    exp_eq_one_add_of_sq_eq_zero ℝ (hsq (-ε))]
  ext <;> simp [hB] <;> ring

/-- The diagonal of $`\omega_0 \oplus \omega_0` along the shear path:
$`\omega(v, J_{\varepsilon} v) = |v|^2 + 2 \varepsilon (b d - a c)` for $`v = ((a, b), (c, d))`. -/
theorem apply_shearComplexStructure_self (ε : ℝ) (v : (ℝ × ℝ) × (ℝ × ℝ)) :
    ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm) v (shearComplexStructure ε v) =
      v.1.1 ^ 2 + v.1.2 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 +
        2 * ε * (v.1.2 * v.2.2 - v.1.1 * v.2.1) := by
  simp
  ring

/-- *The shear path is tame exactly for $`|\varepsilon| < 1`.* The cross term
$`2 \varepsilon (b d - a c)` of $`\omega(v, J_{\varepsilon} v)` is bounded by
$`|\varepsilon| |v|^2`, and at $`|\varepsilon| \ge 1` the vector $`((1, 0), (\pm1, 0))` has
$`\omega(v, J_{\varepsilon} v) = 2 - 2 |\varepsilon| \le 0`. -/
theorem tames_shearComplexStructure_iff {ε : ℝ} :
    ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm).Tames (shearComplexStructure ε) ↔
      |ε| < 1 := by
  refine ⟨fun h ↦ ?_, fun hε v hv ↦ ?_⟩
  · by_contra! hε
    rcases le_abs'.1 hε with hε | hε
    · have := h ((1, 0), (-1, 0)) (by simp)
      rw [apply_shearComplexStructure_self] at this
      norm_num at this
      linarith
    · have := h ((1, 0), (1, 0)) (by simp)
      rw [apply_shearComplexStructure_self] at this
      norm_num at this
      linarith
  · rw [apply_shearComplexStructure_self]
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := v
    -- `|v|² > 0` is the tameness of `J₀`, the member `ε = 0` of the path.
    have hS : 0 < a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
      have h₀ := (SymplecticForm.prod_compatible stdSymplecticForm_compatible_product
        stdSymplecticForm_compatible_product).tames _ hv
      rw [← shearComplexStructure_zero, apply_shearComplexStructure_self] at h₀
      simpa using h₀
    obtain ⟨hε₁, hε₂⟩ := abs_lt.1 hε
    rcases le_total 0 ε with h0 | h0
    · nlinarith [mul_pos (sub_pos.2 hε₂) hS,
        mul_nonneg h0 (add_nonneg (sq_nonneg (b + d)) (sq_nonneg (a - c)))]
    · nlinarith [mul_pos (neg_lt_iff_pos_add.1 hε₁) hS,
        mul_nonneg (neg_nonneg.2 h0) (add_nonneg (sq_nonneg (b - d)) (sq_nonneg (a + c)))]

/-- *$`\omega_0 \oplus \omega_0` is invariant under $`J_{\varepsilon}` only at $`\varepsilon = 0`*:
for the last two basis vectors
$`\omega(J_{\varepsilon} e_3, J_{\varepsilon} e_4) = 1 - 4 \varepsilon^2`, while
$`\omega(e_3, e_4) = 1`. -/
theorem invariant_shearComplexStructure_iff {ε : ℝ} :
    ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm).Invariant (shearComplexStructure ε) ↔
      ε = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have := (SymplecticForm.invariant_iff _ _).1 h ((0, 0), (1, 0)) ((0, 0), (0, 1))
    simp at this
    nlinarith [sq_nonneg ε]
  · rintro rfl
    simpa using
      SymplecticForm.prod_invariant stdSymplecticForm_invariant_product
        stdSymplecticForm_invariant_product

/-- *$`J_{\varepsilon}` is compatible with $`\omega_0 \oplus \omega_0` only at $`\varepsilon = 0`*,
where it is the standard structure. So for $`0 < |\varepsilon| < 1` the structure $`J_{\varepsilon}`
is tame but not compatible
({name}`TauCeti.SymplecticForm.TameNotCompatibleExample.tames_shearComplexStructure_iff`). -/
theorem compatible_shearComplexStructure_iff {ε : ℝ} :
    ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm).Compatible (shearComplexStructure ε) ↔
      ε = 0 := by
  refine ⟨fun h ↦ invariant_shearComplexStructure_iff.1 h.invariant, ?_⟩
  rintro rfl
  simpa using
    SymplecticForm.prod_compatible stdSymplecticForm_compatible_product
      stdSymplecticForm_compatible_product

/-- For $`\varepsilon \ne 0` with $`\omega_0 \oplus \omega_0` taming $`J_{\varepsilon}` (that is,
$`0 < |\varepsilon| < 1`), the gradient operator of the tame pair is not $`J_{\varepsilon}`: the
gradient of the action for the symmetrized metric of $`(\omega, J_{\varepsilon})` is not
$`J_{\varepsilon} (\gamma' - X_H)`. -/
theorem gradientOperator_ne_shearComplexStructure {ε : ℝ}
    (h : ((stdSymplecticForm (V := ℝ)).prod stdSymplecticForm).Tames (shearComplexStructure ε))
    (hε : ε ≠ 0) :
    h.gradientOperator ≠ (shearComplexStructure ε).toLinearMap :=
  fun h' ↦ hε (compatible_shearComplexStructure_iff.1 (h.gradientOperator_eq_iff.1 h'))

end TauCeti.SymplecticForm.TameNotCompatibleExample
