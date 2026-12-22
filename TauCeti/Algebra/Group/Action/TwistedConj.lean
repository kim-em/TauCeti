/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.Group.Prod
public import Mathlib.GroupTheory.GroupAction.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted conjugation

A group endomorphism $`F` defines a left action by
$`y \bullet \delta = y \cdot \delta \cdot F(y)^{-1}`. This is the pullback of the commuting actions
by left and right multiplication. Acting by the inverse gives {forward}`MonoidHom.twistedConjugate`,
with formula $`y^{-1} \cdot \delta \cdot F(y)`. Its interaction with multiplication of the
conjugating element on either side, and with homomorphisms intertwining two endomorphisms, is
recorded here.
-/

public section

namespace MonoidHom

variable {G : Type*} [Group G]

/-- The left twisted conjugation action $`y \bullet \delta = y \cdot \delta \cdot F(y)^{-1}`. Acting
by $`y^{-1}` gives the convention $`y^{-1} \cdot \delta \cdot F(y)` for twisted conjugacy. -/
@[instance_reducible] def twistedConjAction (F : G →* G) : MulAction G G :=
  letI := MulAction.prodOfSMulCommClass G Gᵐᵒᵖ G
  MulAction.compHom G ((MonoidHom.id G).prod ((MulEquiv.inv' G).toMonoidHom.comp F))

/-- The pointwise formula for twisted conjugation. Install the {name}`SMul` field locally to use
$`\bullet` for this action rather than for the default action by multiplication. -/
@[simp] theorem twistedConjAction_smul (F : G →* G) (y δ : G) :
    letI := F.twistedConjAction.toSMul
    y • δ = y * δ * (F y)⁻¹ :=
  (mul_assoc _ _ _).symm

/-- Membership in the stabilizer of {lean}`b` under twisted conjugation, the {lean}`F`-centralizer
of {lean}`b`, is the equation {lean}`j * b * (F j)⁻¹ = b`. -/
theorem mem_stabilizer_twistedConjAction_iff (F : G →* G) (b j : G) :
    j ∈ @MulAction.stabilizer G G _ F.twistedConjAction b ↔ j * b * (F j)⁻¹ = b := by
  let := F.twistedConjAction
  rw [MulAction.mem_stabilizer_iff, twistedConjAction_smul]

/-- The twisted conjugate of {lean}`b` by {lean}`g`: the {lean}`σ`-twisted action of $`g^{-1}` on
{lean}`b`. -/
def twistedConjugate (σ : G →* G) (b g : G) : G :=
  letI := σ.twistedConjAction.toSMul
  g⁻¹ • b

/-- For the endomorphism {lean}`σ`, the twisted conjugate is {lean}`g⁻¹ * b * σ g`. -/
@[simp] theorem twistedConjugate_apply (σ : G →* G) (b g : G) :
    σ.twistedConjugate b g = g⁻¹ * b * σ g := by
  rw [twistedConjugate, twistedConjAction_smul, map_inv, inv_inv]

/-- Right multiplication of the conjugating element gives a two-sided translation
of the twisted conjugate. -/
theorem twistedConjugate_mul (σ : G →* G) (b g i : G) :
    σ.twistedConjugate b (g * i) = i⁻¹ * σ.twistedConjugate b g * σ i := by
  simp only [twistedConjugate_apply, mul_inv_rev, map_mul, mul_assoc]

/-- Left multiplication of the conjugating element by {lean}`h` is compensated by replacing
{lean}`b` with its {lean}`σ`-conjugate {lean}`h * b * (σ h)⁻¹`. -/
theorem twistedConjugate_mul_left (σ : G →* G) (b h g : G) :
    σ.twistedConjugate (h * b * (σ h)⁻¹) (h * g) = σ.twistedConjugate b g := by
  simp only [twistedConjugate_apply, mul_inv_rev, map_mul, mul_assoc, inv_mul_cancel_left]

/-- A homomorphism intertwining {lean}`σ` with {lean}`τ` carries {lean}`σ`-twisted conjugates to
{lean}`τ`-twisted conjugates. -/
theorem map_twistedConjugate {G' : Type*} [Group G'] {σ : G →* G} {τ : G' →* G'}
    (κ : G →* G') (hκ : κ.comp σ = τ.comp κ) (b g : G) :
    κ (σ.twistedConjugate b g) = τ.twistedConjugate (κ b) (κ g) := by
  simp only [twistedConjugate_apply, map_mul, map_inv, ← MonoidHom.comp_apply, hκ]

end MonoidHom
