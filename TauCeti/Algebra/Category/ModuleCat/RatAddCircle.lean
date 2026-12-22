/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Topology.Instances.AddCircle.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# The short exact sequence $`0 \to \mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 0`

The inclusion of the integers into the rationals followed by reduction modulo $`1`, with
$`\mathbb{Q}/\mathbb{Z}` realized as the rational circle {lean}`AddCircle (1 : ℚ)`, is a short exact
sequence of $`\mathbb{Z}`-modules.

## Main definitions

* {forward}`ModuleCat.ratAddCircleShortComplex`: the short complex
  $`\mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z}` of $`\mathbb{Z}`-modules.
* {forward}`ModuleCat.ratAddCircleMul`: the pairing
  $`\mathbb{Q} \otimes \mathbb{Q} \longrightarrow \mathbb{Q}/\mathbb{Z}`, multiplication followed by
  reduction modulo $`1`.

## Main results

* {forward}`ModuleCat.ratAddCircleShortComplex_shortExact`:
  $`0 \to \mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 0` is short exact.
* {forward}`ModuleCat.isIso_zsmul_id_rat`: multiplication by a nonzero integer is an automorphism of
  $`\mathbb{Q}`.
* {forward}`ModuleCat.whiskerRight_ratAddCircleShortComplex_f_comp_ratAddCircleMul` and
  {forward}`ModuleCat.whiskerLeft_ratAddCircleShortComplex_f_comp_ratAddCircleMul`: on
  $`\mathbb{Z} \otimes \mathbb{Q}` and on $`\mathbb{Q} \otimes \mathbb{Z}`, the pairing
  $`\mathbb{Q} \otimes \mathbb{Q} \longrightarrow \mathbb{Q}/\mathbb{Z}` is the action of
  $`\mathbb{Z}` on $`\mathbb{Q}/\mathbb{Z}` after reduction modulo $`1`.
-/

public noncomputable section

open CategoryTheory

namespace ModuleCat

/-- The short complex $`\mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z}` of
$`\mathbb{Z}`-modules, with $`\mathbb{Q}/\mathbb{Z}` the rational circle {lean}`AddCircle (1 : ℚ)`:
the inclusion of the integers followed by reduction modulo $`1`. -/
abbrev ratAddCircleShortComplex : ShortComplex (ModuleCat.{0} ℤ) where
  X₁ := .of ℤ ℤ
  X₂ := .of ℤ ℚ
  X₃ := .of ℤ (AddCircle (1 : ℚ))
  f := ofHom (Int.castAddHom ℚ).toIntLinearMap
  g := ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap
  zero := by ext; simp

/-- The sequence $`0 \to \mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 0` of
$`\mathbb{Z}`-modules is short exact. -/
theorem ratAddCircleShortComplex_shortExact : ratAddCircleShortComplex.ShortExact :=
  -- exactness at `ℚ`: `x : ℚ` vanishes modulo `1` iff it lies in `zmultiples 1`, the image of
  -- `Int.cast`
  shortComplex_shortExact _ (fun _ ↦ by simp [AddSubgroup.mem_zmultiples_iff])
    (by simpa using Int.cast_injective) (by simpa using QuotientAddGroup.mk_surjective)

/-- Multiplication by a nonzero integer is an automorphism of the $`\mathbb{Z}`-module
$`\mathbb{Q}`. -/
theorem isIso_zsmul_id_rat {m : ℤ} (hm : m ≠ 0) : IsIso (m • 𝟙 (ModuleCat.of ℤ ℚ)) := by
  have hm' : (m : ℚ) ≠ 0 := Int.cast_ne_zero.2 hm
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(m : ℚ)⁻¹ * y, ?_⟩⟩
  · simp only [hom_smul, hom_id, zsmul_eq_mul] at hxy
    exact mul_left_cancel₀ hm' hxy
  · simp only [hom_smul, hom_id, zsmul_eq_mul]
    exact mul_inv_cancel_left₀ hm' y

open MonoidalCategory

/-- The pairing $`\mathbb{Q} \otimes \mathbb{Q} \longrightarrow \mathbb{Q}/\mathbb{Z}` of
$`\mathbb{Z}`-modules: multiplication of rationals followed by reduction modulo $`1`. Together with
the actions of $`\mathbb{Z}` on $`\mathbb{Q}/\mathbb{Z}`, to which it restricts on
$`\mathbb{Z} \otimes \mathbb{Q}` and on $`\mathbb{Q} \otimes \mathbb{Z}`, it is a pairing of the
sequence $`0 \to \mathbb{Z} \to \mathbb{Q} \to \mathbb{Q}/\mathbb{Z} \to 0` with itself. -/
def ratAddCircleMul : of ℤ ℚ ⊗ of ℤ ℚ ⟶ of ℤ (AddCircle (1 : ℚ)) :=
  ofHom (LinearMap.mul' ℤ ℚ) ≫ ratAddCircleShortComplex.g

/-- The pairing $`\mathbb{Q} \otimes \mathbb{Q} \longrightarrow \mathbb{Q}/\mathbb{Z}` sends
$`a \otimes b` to the class of $`a \cdot b` modulo $`1`. -/
@[simp]
theorem ratAddCircleMul_tmul (a b : ℚ) :
    ratAddCircleMul.hom (a ⊗ₜ b) = ((a * b : ℚ) : AddCircle (1 : ℚ)) :=
  (rfl)

/-- On $`\mathbb{Z} \otimes \mathbb{Q}`, the pairing
$`\mathbb{Q} \otimes \mathbb{Q} \longrightarrow \mathbb{Q}/\mathbb{Z}` is the action of
$`\mathbb{Z}` on $`\mathbb{Q}/\mathbb{Z}` after reduction modulo $`1`:
$`m \otimes b \mapsto m \cdot b`. -/
theorem whiskerRight_ratAddCircleShortComplex_f_comp_ratAddCircleMul :
    (ratAddCircleShortComplex.f ▷ of ℤ ℚ) ≫ ratAddCircleMul =
      (of ℤ ℤ ◁ ratAddCircleShortComplex.g) ≫ (λ_ (of ℤ (AddCircle (1 : ℚ)))).hom := by
  refine MonoidalCategory.tensor_ext fun m b ↦ ?_
  -- The whiskering, unitor and `ratAddCircleMul_tmul` lemmas are `@[simp]`, but `simp` leaves
  -- these applications untouched, so they are rewritten with `rw`.
  simp only [hom_comp, LinearMap.comp_apply]
  rw [MonoidalCategory.whiskerRight_apply, MonoidalCategory.whiskerLeft_apply, ratAddCircleMul_tmul,
    MonoidalCategory.leftUnitor_hom_apply]
  simp [← zsmul_eq_mul]

/-- On $`\mathbb{Q} \otimes \mathbb{Z}`, the pairing
$`\mathbb{Q} \otimes \mathbb{Q} \longrightarrow \mathbb{Q}/\mathbb{Z}` is the action of
$`\mathbb{Z}` on $`\mathbb{Q}/\mathbb{Z}` after reduction modulo $`1`:
$`a \otimes m \mapsto m \cdot a`. -/
theorem whiskerLeft_ratAddCircleShortComplex_f_comp_ratAddCircleMul :
    (of ℤ ℚ ◁ ratAddCircleShortComplex.f) ≫ ratAddCircleMul =
      (ratAddCircleShortComplex.g ▷ of ℤ ℤ) ≫ (ρ_ (of ℤ (AddCircle (1 : ℚ)))).hom := by
  refine MonoidalCategory.tensor_ext fun a m ↦ ?_
  -- The whiskering, unitor and `ratAddCircleMul_tmul` lemmas are `@[simp]`, but `simp` leaves
  -- these applications untouched, so they are rewritten with `rw`.
  simp only [hom_comp, LinearMap.comp_apply]
  rw [MonoidalCategory.whiskerLeft_apply, MonoidalCategory.whiskerRight_apply, ratAddCircleMul_tmul,
    MonoidalCategory.rightUnitor_hom_apply]
  simp [mul_comm a, ← zsmul_eq_mul]

end ModuleCat
