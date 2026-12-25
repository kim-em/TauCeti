/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicVectors
import TauCeti.LinearAlgebra.Matrix.Block.Submatrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Adapted points on the core of an isotropic splitting

Let $`D` be an isotropic splitting of a framed hermitian space $`V` of signs $`s` over a framed
hermitian space $`V_0` of signs $`s_0`, along $`p`. A point $`g \in G(s)` adapted to
$`t \in \operatorname{GL}_p(\mathbb{A})`, as given by
{name}`TauCeti.IsotropicSplitting.exists_isAdapted`, has, with its columns reordered along a
bijection $`e : (p \oplus p) \oplus n_0 \simeq n`, the matrix
$`(x^{-1}(l), x^{-1}(k), x^{-1}(\iota, x_0)) \cdot \operatorname{diag}(X, 1)`, where
$`X = \operatorname{diag}((t^{-1})^*, t) \cdot x_H` with $`x_H` the adelic frame of the hyperbolic
space $`H_p` (so $`X = x_H` at $`t = 1`), and $`1` is the identity on the core coordinates. This
file records that every $`g \in G(s)` whose reordered matrix has this form, for any matrix block
$`X` acting on the coordinates of $`H_p`, sends the embedded core vector
$`\operatorname{adelicSplitEquiv}(E, e, (0, w))` to the adelic vector $`x^{-1} \iota x_0 w` of the
core ({name}`TauCeti.IsotropicSplitting.coreVec`). For any $`g \in G(s)`, the adelic frames of $`D`
seen from $`g` and scaled by $`t` ({name}`TauCeti.IsotropicSplitting.adelicFramesAt`), moved back by
$`g`, likewise send the parts $`a`, $`b`, $`w` to $`x^{-1}(l (t^{-1})^* a + k t b + \iota x_0 w)`.

## Main results

* {forward}`TauCeti.IsotropicSplitting.smul_adelicSplitEquiv_zero`:
  $`g \cdot (0, w) = x^{-1} \iota x_0 w`.
* {forward}`TauCeti.IsotropicSplitting.smul_adelicMulVec_adelicFramesAt`:
  $`g \cdot F(a, b, w) = x^{-1}(l (t^{-1})^* a + k t b + \iota x_0 w)`.

## References

Ported from [src/Lib/Weil/MixedModel/ZeroTerm.lean][ZeroTerm] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[ZeroTerm]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ZeroTerm.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

/-- Let $`g \in G(s)` have, with columns reordered by $`e : (p \oplus p) \oplus n_0 \simeq n`, the
matrix $`(x^{-1}(l), x^{-1}(k), x^{-1}(\iota, x_0)) \cdot \operatorname{diag}(X, 1)`, where
{lean}`X` is a matrix block acting on the coordinates of $`H_p` and $`1` is the identity on the core
coordinates. Then {lean}`g` sends the embedded core vector {lean}`adelicSplitEquiv E e (0, w)` to
$`x^{-1} \iota x_0 w`. -/
theorem smul_adelicSplitEquiv_zero {g : adelicUnitaryGroup E s} {e : (p ⊕ p) ⊕ n₀ ≃ n}
    {X : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E) × Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]}
    (hg₁ : (adelicFrames V V₀ D).1 * fromBlocks X.1 0 0 1 =
      (g.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e)
    (hg₂ : (adelicFrames V V₀ D).2 * fromBlocks X.2 0 0 1 =
      (g.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e)
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    g • adelicSplitEquiv E e (0, w) = D.coreVec w := by
  rw [adelicFrames_fst_eq_fromCols_infiniteSplitting] at hg₁
  rw [adelicFrames_snd_eq_fromCols_finiteSplitting] at hg₂
  rw [adelicUnitaryGroup.smul_eq_mulVec, adelicSplitEquiv_apply, coreVec_apply, Prod.fst_zero,
    Prod.snd_zero, mulVec_sumElim_zero_comp_symm, mulVec_sumElim_zero_comp_symm,
    submatrix_comp_inr_eq_of_fromCols_mul_fromBlocks hg₁,
    submatrix_comp_inr_eq_of_fromCols_mul_fromBlocks hg₂]

variable (g : adelicUnitaryGroup E s) (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])

/-- The adelic frames of {lean}`D` seen from {lean}`g` and scaled by {lean}`t`, moved back by
{lean}`g`, send the parts {lean}`a`, {lean}`b`, {lean}`w` to
$`x^{-1}(l (t^{-1})^* a + k t b + \iota x_0 w)`. -/
theorem smul_adelicMulVec_adelicFramesAt (a b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E]))
    (w : (n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) :
    g • (D.adelicFramesAt g t).adelicMulVec
        (Sum.elim (Sum.elim a.1 b.1) w.1, Sum.elim (Sum.elim a.2 b.2) w.2) =
      D.lVec (((↑t.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ,
          (↑t.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec a) + D.coreVec w +
        D.kVec (Prod.adelicMulVec ((↑t.1 : Matrix p p (InfiniteAdeleRing E)),
          (↑t.2 : Matrix p p 𝔸ᶠ[E])) b) := by
  rw [adelicUnitaryGroup.smul_eq_mulVec, Prod.adelicMulVec_apply, lVec_apply, kVec_apply,
    coreVec_apply, Prod.adelicMulVec_apply, Prod.adelicMulVec_apply]
  refine Prod.ext ?_ ?_ <;>
    simp only [adelicFramesAt_fst,
      adelicFramesAt_snd, adelicFrames_fst_eq_fromCols_infiniteSplitting,
      adelicFrames_snd_eq_fromCols_finiteSplitting, InvMemClass.coe_inv, Prod.fst_inv,
      Prod.snd_inv, Prod.fst_add, Prod.snd_add, mulVec_inv_mul_fromCols_mul_frameScaling_mulVec]

end IsotropicSplitting

end TauCeti
