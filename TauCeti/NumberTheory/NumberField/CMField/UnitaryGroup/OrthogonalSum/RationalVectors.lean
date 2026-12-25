/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational vectors of an orthogonal sum

Let $`V_1` and $`V_2` be hermitian spaces with an adelic frame over a CM field $`E`, and
$`V_1 \oplus V_2` their orthogonal sum ({name}`TauCeti.FramedHermitianSpace.sum`). The frame of
$`V_1 \oplus V_2` is block diagonal, so the rational vectors of $`V_1 \oplus V_2` are those of
$`V_1` and of $`V_2`, joined along the splitting
$`\mathbb{A}^{n_1} \times \mathbb{A}^{n_2} \simeq \mathbb{A}^{n_1 \oplus n_2}`
({name}`TauCeti.adelicSplitEquiv`).

## Main results

* {forward}`TauCeti.FramedHermitianSpace.rationalVectors_sum`: the rational vectors of
  $`V_1 \oplus V_2` split as those of $`V_1` and $`V_2`.
-/

public section

open NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} (V₁ : FramedHermitianSpace E s₁) (V₂ : FramedHermitianSpace E s₂)

/-- *The rational vectors of an orthogonal sum split*: the rational vector of {lean}`Sum.elim γ₁ γ₂`
for $`V_1 \oplus V_2` joins the rational vectors of {lean}`γ₁` for {lean}`V₁` and of {lean}`γ₂` for
{lean}`V₂` along the splitting
$`\mathbb{A}^{n_1} \times \mathbb{A}^{n_2} \simeq \mathbb{A}^{n_1 \oplus n_2}`. -/
theorem rationalVectors_sum (γ₁ : n₁ → E) (γ₂ : n₂ → E) :
    (V₁.sum V₂).rationalVectors (Sum.elim γ₁ γ₂) =
      adelicSplitEquiv E (Equiv.refl _) (V₁.rationalVectors γ₁, V₂.rationalVectors γ₂) := by
  ext (i | i) <;> simp [rationalVectors_apply, ← map_inv, coe_fromBlocksGL,
    Matrix.fromBlocks_mulVec, Function.comp_def]

end TauCeti.FramedHermitianSpace
