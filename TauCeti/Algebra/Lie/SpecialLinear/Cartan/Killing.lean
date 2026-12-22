/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.SpecialLinear.Cartan.Basic

import TauCeti.Algebra.Lie.SpecialLinear.Killing
import TauCeti.LinearAlgebra.Matrix.Trace.Positive
import scripts.DocRoles

set_option doc.verso true

/-!
# Negative transpose is a Cartan involution of {forward_lean (ns := LieAlgebra.SpecialLinear)}`sl n`

On the special linear Lie algebra $`\operatorname{sl}(n, R)`, the twisted Killing form of the
negative-transpose involution {name}`LieAlgebra.SpecialLinear.cartanInvolution` is
$`B_\theta(X, Y) = 2 n \operatorname{trace}(X \cdot Y^T)`
({forward}`LieAlgebra.SpecialLinear.twistedKillingForm_cartanInvolution_apply`) over every
commutative ring $`R`.

Over any ordered field $`K`, $`\operatorname{trace}(X \cdot X^T) > 0` for nonzero $`X` makes
$`X \mapsto -X^T` a Cartan involution of $`\operatorname{sl}(n, K)`
({forward}`LieAlgebra.SpecialLinear.isCartanInvolution_cartanInvolution`), whereas
{name}`LieEquiv.refl` is not a Cartan involution whenever $`1 < \operatorname{card}(n)`
({forward}`LieAlgebra.SpecialLinear.not_isCartanInvolution_refl`).

## Main results

* {forward}`LieAlgebra.SpecialLinear.twistedKillingForm_cartanInvolution_apply`: explicit formula
  for the twisted Killing form $`B_\theta(X, Y) = 2 n \operatorname{trace}(X \cdot Y^T)`.
* {forward}`LieAlgebra.SpecialLinear.isCartanInvolution_cartanInvolution`: $`X \mapsto -X^T` is a
  Cartan involution of $`\operatorname{sl}(n, K)` over every ordered field $`K`.
* {forward}`LieAlgebra.SpecialLinear.not_isCartanInvolution_refl`: {name}`LieEquiv.refl` is not a
  Cartan involution of $`\operatorname{sl}(n, K)` when $`1 < \operatorname{card}(n)`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter VI, §1–2.
-/

public section

namespace LieAlgebra.SpecialLinear

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section CommRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The twisted Killing form of $`X \mapsto -X^T` on {lean}`sl n R` is
$`B_\theta(X, Y) = 2 n \operatorname{trace}(X \cdot Y^T)`. -/
theorem twistedKillingForm_cartanInvolution_apply (X Y : sl n R) :
    (cartanInvolution n R).twistedKillingForm X Y =
      2 * Fintype.card n * ((X : Matrix n n R) * (Y : Matrix n n R)ᵀ).trace := by
  rw [LieEquiv.twistedKillingForm_apply, killingForm_apply, coe_cartanInvolution, mul_neg,
    trace_neg, mul_neg, neg_neg]

end CommRing

section OrderedField

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K]

/-- *$`X \mapsto -X^T` is a Cartan involution of {lean}`sl n K`* over every ordered field {lean}`K`.
-/
theorem isCartanInvolution_cartanInvolution :
    (cartanInvolution n K).IsCartanInvolution := by
  rw [LieEquiv.isCartanInvolution_iff]
  refine ⟨cartanInvolution_cartanInvolution, fun X hX ↦ ?_⟩
  rw [← neg_pos, ← LieEquiv.twistedKillingForm_apply, twistedKillingForm_cartanInvolution_apply]
  have hne : Nonempty n := not_isEmpty_iff.mp fun h ↦ by
    have := h
    exact hX (Subtype.ext (Subsingleton.elim _ _))
  have : (0 : K) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have htr : 0 < ((X : Matrix n n K) * (X : Matrix n n K)ᵀ).trace :=
    Matrix.trace_mul_transpose_pos fun h ↦ hX (Subtype.ext h)
  positivity

/-- The identity automorphism is *not* a Cartan involution of {lean}`sl n K` whenever
{lean}`1 < Fintype.card n` (in particular for {lean}`sl (Fin 2) K`): a nonzero diagonal trace-zero
matrix $`h = E_{ii} - E_{jj}` lies in {name (full := LieEquiv.cartanP)}`cartanP` of
$`X \mapsto -X^T`, so $`B(h, h) > 0` while $`B_{\operatorname{id}}(h, h) = -B(h, h)`. -/
theorem not_isCartanInvolution_refl (hn : 1 < Fintype.card n) :
    ¬ (LieEquiv.refl : sl n K ≃ₗ⁅K⁆ sl n K).IsCartanInvolution := by
  intro hθ
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hn
  let H : sl n K := singleSubSingle i j (1 : K)
  have hH0 : H ≠ 0 := by
    intro h0
    have hentry := congrArg (fun M : sl n K ↦ (M : Matrix n n K) i i) h0
    simp [H, Matrix.single, hij.symm] at hentry
  have hH_symm : H ∈ (cartanInvolution n K).cartanP := by
    rw [mem_cartanP_cartanInvolution_iff]
    simp [H, val_singleSubSingle]
  have hpos : 0 < killingForm K (sl n K) H H :=
    isCartanInvolution_cartanInvolution.killingForm_apply_self_pos_of_mem_cartanP hH_symm hH0
  have hneg : killingForm K (sl n K) H H < 0 := by
    simpa only [LinearMap.BilinMap.toQuadraticMap_apply, LieEquiv.twistedKillingForm_refl,
      LinearMap.neg_apply, neg_pos] using hθ.posDef_twistedKillingForm H hH0
  exact lt_asymm hpos hneg

end OrderedField

end LieAlgebra.SpecialLinear
