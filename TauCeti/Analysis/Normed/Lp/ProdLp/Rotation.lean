/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Rotations of the Euclidean plane {lean}`WithLp 2 (ℝ × ℝ)` in coordinates

For real numbers $`\alpha` and $`\beta` with $`\alpha^2 + \beta^2 = 1`,
{forward_lean}`TauCeti.prodRotation α β h` is the linear isometry of {lean}`WithLp 2 (ℝ × ℝ)` with
matrix {forward_lean}`!![α, β; -β, α]`, and {forward_lean}`TauCeti.prodRecentredRotation α β h p` is
the rigid motion {forward_lean (ns := TauCeti)}`fun x ↦ prodRotation α β h (x - p)`, which moves
$`p` to the origin. Mathlib's
{name (scope := "Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation")}`Orientation.rotation` and
{name (scope := "Mathlib.Analysis.Complex.Isometry")}`rotation` describe plane rotations of an
oriented two-dimensional inner product space and of $`\mathbb{C}` by an angle or a unit complex
number; the definitions here record the explicit coordinates on the $`L^2` product, as needed to
write boundary charts of planar domains.

## Main definitions

* {forward_lean}`TauCeti.prodRotation α β h`: the rotation of {lean}`WithLp 2 (ℝ × ℝ)` with first
  row $`(\alpha, \beta)`.
* {forward_lean}`TauCeti.prodRecentredRotation α β h p`: the rigid motion
  {forward_lean (ns := TauCeti)}`fun x ↦ prodRotation α β h (x - p)`.
-/

public section

noncomputable section

namespace TauCeti

/-- The rotation of {lean}`WithLp 2 (ℝ × ℝ)` with first row $`(\alpha, \beta)`, that is with matrix
{lean}`!![α, β; -β, α]`. -/
def prodRotation (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) where
  toFun x := WithLp.toLp 2 (α * x.fst + β * x.snd, -β * x.fst + α * x.snd)
  invFun z := WithLp.toLp 2 (α * z.fst - β * z.snd, β * z.fst + α * z.snd)
  map_add' x y := WithLp.ofLp_injective 2 <| Prod.ext (by simp; ring) (by simp; ring)
  map_smul' c x := WithLp.ofLp_injective 2 <| Prod.ext (by simp; ring) (by simp; ring)
  left_inv x := WithLp.ofLp_injective 2 <| Prod.ext (by simp; linear_combination x.fst * h)
    (by simp; linear_combination x.snd * h)
  right_inv z := WithLp.ofLp_injective 2 <| Prod.ext (by simp; linear_combination z.fst * h)
    (by simp; linear_combination z.snd * h)
  norm_map' x := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.prod_norm_eq_of_L2,
      WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
    congr 1
    linear_combination (x.fst ^ 2 + x.snd ^ 2) * h

/-- The first coordinate of {lean}`TauCeti.prodRotation α β h x` is $`\alpha x_1 + \beta x_2`. -/
@[simp]
theorem prodRotation_apply_fst (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) (x : WithLp 2 (ℝ × ℝ)) :
    (prodRotation α β h x).fst = α * x.fst + β * x.snd :=
  (rfl)

/-- The second coordinate of {lean}`TauCeti.prodRotation α β h x` is $`-\beta x_1 + \alpha x_2`. -/
@[simp]
theorem prodRotation_apply_snd (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) (x : WithLp 2 (ℝ × ℝ)) :
    (prodRotation α β h x).snd = -β * x.fst + α * x.snd :=
  (rfl)

/-- The first coordinate of the inverse rotation applied to {lean}`z` is $`\alpha z_1 - \beta z_2`.
-/
@[simp]
theorem prodRotation_symm_apply_fst (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) (z : WithLp 2 (ℝ × ℝ)) :
    ((prodRotation α β h).symm z).fst = α * z.fst - β * z.snd :=
  (rfl)

/-- The second coordinate of the inverse rotation applied to {lean}`z` is $`\beta z_1 + \alpha z_2`.
-/
@[simp]
theorem prodRotation_symm_apply_snd (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) (z : WithLp 2 (ℝ × ℝ)) :
    ((prodRotation α β h).symm z).snd = β * z.fst + α * z.snd :=
  (rfl)

/-- The rigid motion {forward_lean (ns := TauCeti)}`fun x ↦ prodRotation α β h (x - p)` of
{lean}`WithLp 2 (ℝ × ℝ)`, which moves {lean}`p` to the origin and then rotates. -/
def prodRecentredRotation (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) (p : WithLp 2 (ℝ × ℝ)) :
    WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ) :=
  (AffineIsometryEquiv.constVAdd ℝ _ (-p)).trans (prodRotation α β h).toAffineIsometryEquiv

/-- {lean}`TauCeti.prodRecentredRotation α β h p` translates {lean}`p` to the origin and then
rotates. -/
theorem prodRecentredRotation_apply (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1) (p x : WithLp 2 (ℝ × ℝ)) :
    prodRecentredRotation α β h p x = prodRotation α β h (x - p) := by
  simp [prodRecentredRotation, sub_eq_neg_add]

/-- {lean}`TauCeti.prodRecentredRotation α β h p` moves {lean}`p` to the origin. -/
@[simp]
theorem prodRecentredRotation_apply_self (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1)
    (p : WithLp 2 (ℝ × ℝ)) : prodRecentredRotation α β h p p = 0 := by
  simp [prodRecentredRotation_apply]

/-- The first coordinate of {lean}`TauCeti.prodRecentredRotation α β h p x`. -/
@[simp]
theorem prodRecentredRotation_apply_fst (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1)
    (p x : WithLp 2 (ℝ × ℝ)) :
    (prodRecentredRotation α β h p x).fst = α * (x.fst - p.fst) + β * (x.snd - p.snd) := by
  rw [prodRecentredRotation_apply, prodRotation_apply_fst, WithLp.sub_fst, WithLp.sub_snd]

/-- The second coordinate of {lean}`TauCeti.prodRecentredRotation α β h p x`. -/
@[simp]
theorem prodRecentredRotation_apply_snd (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1)
    (p x : WithLp 2 (ℝ × ℝ)) :
    (prodRecentredRotation α β h p x).snd = -β * (x.fst - p.fst) + α * (x.snd - p.snd) := by
  rw [prodRecentredRotation_apply, prodRotation_apply_snd, WithLp.sub_fst, WithLp.sub_snd]

/-- The inverse of {lean}`TauCeti.prodRecentredRotation α β h p` rotates back and then translates
the origin to {lean}`p`. -/
theorem prodRecentredRotation_symm_apply (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1)
    (p z : WithLp 2 (ℝ × ℝ)) :
    (prodRecentredRotation α β h p).symm z = p + (prodRotation α β h).symm z := by
  rw [AffineIsometryEquiv.symm_apply_eq, prodRecentredRotation_apply, add_sub_cancel_left,
    LinearIsometryEquiv.apply_symm_apply]

/-- The first coordinate of the inverse of {lean}`TauCeti.prodRecentredRotation α β h p`. -/
@[simp]
theorem prodRecentredRotation_symm_apply_fst (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1)
    (p z : WithLp 2 (ℝ × ℝ)) :
    ((prodRecentredRotation α β h p).symm z).fst = p.fst + (α * z.fst - β * z.snd) := by
  simp [prodRecentredRotation_symm_apply]

/-- The second coordinate of the inverse of {lean}`TauCeti.prodRecentredRotation α β h p`. -/
@[simp]
theorem prodRecentredRotation_symm_apply_snd (α β : ℝ) (h : α ^ 2 + β ^ 2 = 1)
    (p z : WithLp 2 (ℝ × ℝ)) :
    ((prodRecentredRotation α β h p).symm z).snd = p.snd + (β * z.fst + α * z.snd) := by
  simp [prodRecentredRotation_symm_apply]

end TauCeti
