/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.InnerProductSpace.FullFockSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Real field operators on complexified full Fock space

Embedding a real inner product space $`H` isometrically into its $`L^2` complexification
{forward_lean (ns := TauCeti.FullFockSpace)}`WithLp 2 (Complexification H)` via
{name}`WithLp.complexificationOfRealₗᵢ` applied to $`H` attaches to each vector $`h : H` the bounded
self-adjoint _real field operator_
$`\operatorname{realField}(h) = \operatorname{field}(\mathbb{C}, \operatorname{complexificationOfReal}(H, h))`
on the complex Hilbert space
$`\operatorname{FullFockSpace}(\mathbb{C}, \operatorname{WithLp}(2, \operatorname{Complexification}(H)))`.

Both $`\operatorname{field}(\mathbb{C})` and
{forward (full := TauCeti.FullFockSpace.realField)}`FullFockSpace.realField` are
$`\mathbb{R}`-linear (while $`\operatorname{field}(\mathbb{C})` is not $`\mathbb{C}`-linear because
annihilation is conjugate-linear). Starting from a real inner product space $`H`,
{forward (full := TauCeti.FullFockSpace.realField)}`realField` bundles into the continuous
$`\mathbb{R}`-linear map
{forward_lean (ns := TauCeti)}`FullFockSpace.realFieldCLM H` of exact pointwise operator norm
$`\|\operatorname{realField}(h)\| = 2 \|h\|`, and its second vacuum moments reproduce the real inner
product:
$`\operatorname{vacuumState}(\mathbb{C}, \_)(\operatorname{realField}(h) \cdot \operatorname{realField}(k)) = \langle h, k\rangle_{\mathbb{R}}`.
No completeness assumption on $`H` is needed.

## Main definitions

* {forward}`TauCeti.FullFockSpace.realField`: the self-adjoint real field operator on
  $`\operatorname{FullFockSpace}(\mathbb{C}, \operatorname{WithLp}(2, \operatorname{Complexification}(H)))`
  attached to $`h : H`.
* {forward}`TauCeti.FullFockSpace.realFieldCLM`:
  {forward (full := TauCeti.FullFockSpace.realField)}`realField` bundled as a continuous
  $`\mathbb{R}`-linear map into bounded operators on
  $`\operatorname{FullFockSpace}(\mathbb{C}, \operatorname{WithLp}(2, \operatorname{Complexification}(H)))`.

## Main results

* {forward}`TauCeti.FullFockSpace.norm_realField`: $`\|\operatorname{realField}(h)\| = 2 \|h\|`.
* {forward}`TauCeti.FullFockSpace.vacuumState_realField`,
  {forward}`TauCeti.FullFockSpace.vacuumState_realField_mul_realField`, and
  {forward}`TauCeti.FullFockSpace.vacuumState_realField_sq`: first and second vacuum moments of
  {forward (full := TauCeti.FullFockSpace.realField)}`realField`.

## References

* D. V. Voiculescu, K. J. Dykema, A. Nica, _Free Random Variables_, CRM Monograph Series, Vol. 1,
  American Mathematical Society, 1992, §2.6.
* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, London Mathematical
  Society Lecture Note Series, Vol. 335, Cambridge University Press, 2006, Lecture 7.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace TauCeti

universe v

namespace FullFockSpace

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The self-adjoint _real field operator_ on the complex Fock space
{lean}`FullFockSpace ℂ (WithLp 2 (Complexification H))` attached to a vector {lean}`h` in a real
inner product space {lean}`H`, defined via the isometric real inclusion
{lean}`WithLp.complexificationOfRealₗᵢ H`. -/
def realField (h : H) :
    FullFockSpace ℂ (WithLp 2 (Complexification H)) →L[ℂ]
      FullFockSpace ℂ (WithLp 2 (Complexification H)) :=
  field ℂ (WithLp.complexificationOfRealₗᵢ H h)

theorem realField_def (h : H) :
    realField h = field ℂ (WithLp.complexificationOfRealₗᵢ H h) :=
  (rfl)

@[simp]
theorem adjoint_realField (h : H) : (realField h).adjoint = realField h :=
  adjoint_field _

@[simp]
theorem star_realField (h : H) : star (realField h) = realField h :=
  star_field _

theorem isSelfAdjoint_realField (h : H) : IsSelfAdjoint (realField h) :=
  isSelfAdjoint_field _

@[simp]
theorem realField_zero : realField (0 : H) = 0 := by
  simp [realField_def]

@[simp]
theorem realField_add (h k : H) : realField (h + k) = realField h + realField k := by
  rw [realField_def, map_add, field_add, ← realField_def, ← realField_def]

@[simp]
theorem realField_neg (h : H) : realField (-h) = -realField h := by
  rw [realField_def, map_neg, field_neg, ← realField_def]

@[simp]
theorem realField_sub (h k : H) : realField (h - k) = realField h - realField k := by
  rw [realField_def, map_sub, field_sub, ← realField_def, ← realField_def]

@[simp]
theorem realField_smul (r : ℝ) (h : H) : realField (r • h) = r • realField h := by
  rw [realField_def, map_smul, ← Complex.coe_smul,
    field_smul_of_isSelfAdjoint (by simp [IsSelfAdjoint]), ← realField_def]
  ext x n
  simp only [smul_apply]
  exact Complex.coe_smul r (realField h x n)

/-- Each real field operator {lean}`realField h` has exact operator norm $`2 \cdot \|h\|`. -/
@[simp]
theorem norm_realField (h : H) : ‖realField h‖ = 2 * ‖h‖ := by
  simp [realField_def]

theorem realField_injective : Function.Injective (realField (H := H)) := fun _ _ h =>
  (WithLp.complexificationOfRealₗᵢ H).injective (field_injective h)

@[simp]
theorem realField_eq_zero_iff {h : H} : realField h = 0 ↔ h = 0 :=
  ⟨fun hh => realField_injective (hh.trans realField_zero.symm), fun hh => hh ▸ realField_zero⟩

variable (H) in
/-- {name}`FullFockSpace.realField` bundled as a continuous $`\mathbb{R}`-linear map of operator
norm at most $`2` into bounded operators on {lean}`FullFockSpace ℂ (WithLp 2 (Complexification H))`.
-/
def realFieldCLM :
    H →L[ℝ]
      (FullFockSpace ℂ (WithLp 2 (Complexification H)) →L[ℂ]
        FullFockSpace ℂ (WithLp 2 (Complexification H))) :=
  LinearMap.mkContinuous
    { toFun := realField
      map_add' := realField_add
      map_smul' := realField_smul }
    2 fun h => (norm_realField h).le

@[simp]
theorem realFieldCLM_apply (h : H) : realFieldCLM H h = realField h :=
  (rfl)

theorem realField_vacuum (h : H) :
    realField h vacuum = creation ℂ (WithLp.complexificationOfRealₗᵢ H h) vacuum :=
  field_vacuum _

theorem inner_vacuum_realField (h : H)
    (x : FullFockSpace ℂ (WithLp 2 (Complexification H))) :
    ⟪vacuum, realField h x⟫_ℂ =
      ⟪vacuum, annihilation ℂ (WithLp.complexificationOfRealₗᵢ H h) x⟫_ℂ :=
  inner_vacuum_field _ x

@[simp]
theorem inner_vacuum_realField_vacuum (h : H) :
    ⟪vacuum, realField h vacuum⟫_ℂ = 0 :=
  inner_vacuum_field_vacuum _

@[simp]
theorem inner_vacuum_realField_realField_vacuum (h k : H) :
    ⟪vacuum, realField h (realField k vacuum)⟫_ℂ = (⟪h, k⟫_ℝ : ℂ) := by
  simpa [realField_def] using
    vacuumState_field_mul_field (𝕜 := ℂ)
      (WithLp.complexificationOfRealₗᵢ H h) (WithLp.complexificationOfRealₗᵢ H k)

@[simp]
theorem inner_vacuum_realField_sq (h : H) :
    ⟪vacuum, (realField h ^ 2) vacuum⟫_ℂ = (‖h‖ ^ 2 : ℂ) := by
  simp [realField_def]

/-- Real field operators have zero vacuum expectation. -/
theorem vacuumState_realField (h : H) :
    vacuumState ℂ (WithLp 2 (Complexification H)) (realField h) = 0 := by
  simp

/-- Second vacuum moment of real field operators:
$`\omega_\Omega(\operatorname{realField}(h) \cdot \operatorname{realField}(k)) = \langle h, k\rangle_{\mathbb{R}}`.
-/
theorem vacuumState_realField_mul_realField (h k : H) :
    vacuumState ℂ (WithLp 2 (Complexification H)) (realField h * realField k) =
      (⟪h, k⟫_ℝ : ℂ) := by
  simp

/-- Vacuum variance of a real field operator {lean}`realField h`. -/
theorem vacuumState_realField_sq (h : H) :
    vacuumState ℂ (WithLp 2 (Complexification H)) (realField h ^ 2) = (‖h‖ ^ 2 : ℂ) := by
  simp

end FullFockSpace

end TauCeti
