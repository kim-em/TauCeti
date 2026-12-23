/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import TauCeti.Topology.Algebra.ProperAction.Orbit
import scripts.DocRoles

set_option doc.verso true

/-!
# The splitting $`\mathbb{H} \times K \simeq_{t} \operatorname{SL}(2, \mathbb{R})`

The group $`\operatorname{SL}(2, \mathbb{R})` acts transitively on the upper half-plane
$`\mathbb{H}`, and the stabilizer $`K` of $`i` is compact, since the action is proper. Mathlib's
continuous section {name}`UpperHalfPlane.toSL2R` of the orbit map $`g \mapsto g \cdot i` splits
$`\operatorname{SL}(2, \mathbb{R})` as $`\mathbb{H} \times K`: every $`g` is uniquely
{forward_lean (ns := UpperHalfPlane)}`toSL2R z * k` with $`z = g \cdot i` and $`k \in K`, and both
coordinates depend continuously on $`g`.

## Main definitions

* {forward}`UpperHalfPlane.toSL2RMulHomeomorph`: the splitting
  $`\mathbb{H} \times K \simeq_{t} \operatorname{SL}(2, \mathbb{R})`, $`(z, k) \mapsto`
  {forward_lean (ns := UpperHalfPlane)}`toSL2R z * k`, with $`K` the stabilizer of $`i`.

## Main results

* {forward}`UpperHalfPlane.instCompactSpaceStabilizerI`: the stabilizer of $`i` in
  $`\operatorname{SL}(2, \mathbb{R})` is compact.
* {forward}`UpperHalfPlane.toSL2RMulHomeomorph_symm_apply_fst`,
  {forward}`UpperHalfPlane.toSL2RMulHomeomorph_symm_apply_snd_coe`: the coordinates of $`g` are
  $`g \cdot i` and {forward_lean (ns := UpperHalfPlane)}`(toSL2R (g • i))⁻¹ * g`.
-/

public section

noncomputable section

open scoped MatrixGroups

namespace UpperHalfPlane

/-- The stabilizer of $`i` in $`\operatorname{SL}(2, \mathbb{R})` is a compact space, as a
stabilizer of the proper action of $`\operatorname{SL}(2, \mathbb{R})` on $`\mathbb{H}`. -/
instance instCompactSpaceStabilizerI :
    CompactSpace (MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I) :=
  isCompact_iff_compactSpace.mp (ProperSMul.isCompact_stabilizer UpperHalfPlane.I)

/-- {forward_lean}`(toSL2R z)⁻¹ * g` fixes $`i` when $`g \cdot i = z`. -/
theorem toSL2R_inv_mul_mem_stabilizer (g : SL(2, ℝ)) :
    (toSL2R (g • UpperHalfPlane.I))⁻¹ * g ∈ MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, toSL2R_smul_I]

/-- Right multiplication by an element of the stabilizer of $`i` does not move
{forward_lean}`toSL2R z • i = z`. -/
@[simp]
theorem toSL2R_mul_smul_I (z : ℍ) (k : MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I) :
    (toSL2R z * k) • UpperHalfPlane.I = z := by
  rw [mul_smul, MulAction.mem_stabilizer_iff.mp k.property, toSL2R_smul_I]

/-- If {lean}`a * b = (toSL2R w)⁻¹`, then $`a^{-1}` and {lean}`b` carry $`i` and {lean}`w` to the
same point. -/
theorem inv_smul_I_eq_smul_of_mul_eq_toSL2R_inv {a b : SL(2, ℝ)} {w : ℍ}
    (h : a * b = (toSL2R w)⁻¹) : a⁻¹ • UpperHalfPlane.I = b • w := by
  rw [← toSL2R_smul_I w, ← inv_inv (toSL2R w), ← h, mul_inv_rev, mul_smul, smul_inv_smul]

/-- *The splitting $`\mathbb{H} \times K \simeq_{t} \operatorname{SL}(2, \mathbb{R})`*,
$`(z, k) \mapsto` {forward_lean (ns := UpperHalfPlane)}`toSL2R z * k`. Every
$`g \in \operatorname{SL}(2, \mathbb{R})` is uniquely {forward_lean}`toSL2R z * k`, with
$`z = g \cdot i` and $`k` in the stabilizer $`K` of $`i`. -/
def toSL2RMulHomeomorph : ℍ × MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I ≃ₜ SL(2, ℝ) where
  toFun p := toSL2R p.1 * p.2
  invFun g := (g • UpperHalfPlane.I,
    ⟨(toSL2R (g • UpperHalfPlane.I))⁻¹ * g, toSL2R_inv_mul_mem_stabilizer g⟩)
  left_inv p := by ext <;> simp
  right_inv g := by simp
  continuous_toFun :=
    (continuous_toSL2R.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)
  continuous_invFun := by
    refine (continuous_id.smul continuous_const).prodMk (Continuous.subtype_mk ?_ _)
    exact ((continuous_toSL2R.comp (continuous_id.smul continuous_const)).inv).mul continuous_id

@[simp]
theorem toSL2RMulHomeomorph_apply (p : ℍ × MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I) :
    toSL2RMulHomeomorph p = toSL2R p.1 * p.2 :=
  by rfl

/-- The $`\mathbb{H}`-coordinate of {lean}`g` in the splitting
$`\mathbb{H} \times K \simeq_{t} \operatorname{SL}(2, \mathbb{R})` is $`g \cdot i`.
-/
@[simp]
theorem toSL2RMulHomeomorph_symm_apply_fst (g : SL(2, ℝ)) :
    (toSL2RMulHomeomorph.symm g).1 = g • UpperHalfPlane.I :=
  by rfl

/-- The $`K`-coordinate of {lean}`g` in the splitting
$`\mathbb{H} \times K \simeq_{t} \operatorname{SL}(2, \mathbb{R})` is
{forward_lean}`(toSL2R (g • i))⁻¹ * g`. -/
@[simp]
theorem toSL2RMulHomeomorph_symm_apply_snd_coe (g : SL(2, ℝ)) :
    ((toSL2RMulHomeomorph.symm g).2 : SL(2, ℝ)) = (toSL2R (g • UpperHalfPlane.I))⁻¹ * g :=
  by rfl

end UpperHalfPlane
