/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# The dyadic group ring $`\mathbb{Z}_2[C_2]` and its splitting over $`\mathbb{Q}_2`

For {forward_lean}`C₂ = Multiplicative (ZMod 2)` with generator $`\sigma`, the group ring
$`\mathbb{Q}_2[C_2]` splits as $`\mathbb{Q}_2 \times \mathbb{Q}_2` through the idempotents
$`(1 \pm \sigma)/2`, the two eigenspaces of the involution $`\sigma`. Over $`\mathbb{Z}_2` those
idempotents are not available, because $`2` is not a unit of $`\mathbb{Z}_2`, and there is no
integral splitting: the only idempotents of $`\mathbb{Z}_2[C_2]` are $`0` and $`1`.

The ring $`\mathbb{Z}_2[C_2]` is the coefficient ring of the completed group algebra
$`\mathbb{Z}_2[[C_2 \times \mathbb{Z}_2]] \cong \mathbb{Z}_2[C_2][[T]]` of the orientation image
$`\{\pm 1\} \times U^{(f)}`, the setting of Labute's treatment of the even-rank Demushkin groups
with $`q = 2`. Labute works integrally, over $`\mathbb{Z}_2`; the two facts recorded here describe
that coefficient ring: it decomposes as a direct product only after $`2` is inverted, so an argument
that reads $`\mathbb{Z}_2[C_2]`-coefficients in the two $`\mathbb{Q}_2`-eigenspaces must clear the
resulting denominators afterwards, and no direct-product decomposition is available over
$`\mathbb{Z}_2` itself.

## Main declarations

* {forward}`TauCeti.monoidAlgebraRatPadicCyclicTwoEquiv`:
  $`\mathbb{Q}_2[C_2] \simeq_{\mathbb{Q}_2\text{-alg}} \mathbb{Q}_2 \times \mathbb{Q}_2`.
* {forward}`TauCeti.monoidAlgebraPadicIntCyclicTwo_isIdempotentElem_iff`: the idempotents of
  $`\mathbb{Z}_2[C_2]` are exactly $`0` and $`1`.

## References

J. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), §4, p. 122.
-/

public section

namespace TauCeti

/-- Over $`\mathbb{Q}_2`, the idempotents $`(1 \pm \sigma)/2` split the group ring of $`C_2` into
the two eigenspaces of $`\sigma`:
$`\mathbb{Q}_2[C_2] \simeq_{\mathbb{Q}_2\text{-alg}} \mathbb{Q}_2 \times \mathbb{Q}_2`. This is
{name}`MonoidAlgebra.cyclicTwoEquivProd` for the field $`\mathbb{Q}_2`, in which $`2` is invertible.
-/
noncomputable def monoidAlgebraRatPadicCyclicTwoEquiv :
    MonoidAlgebra ℚ_[2] (Multiplicative (ZMod 2)) ≃ₐ[ℚ_[2]] ℚ_[2] × ℚ_[2] :=
  MonoidAlgebra.cyclicTwoEquivProd ℚ_[2]

/-- The dyadic splitting sends the monomial $`r\cdot g` to $`(r, r \cdot \operatorname{sign}(g))`.
-/
@[simp]
theorem monoidAlgebraRatPadicCyclicTwoEquiv_single (g : Multiplicative (ZMod 2)) (r : ℚ_[2]) :
    monoidAlgebraRatPadicCyclicTwoEquiv (MonoidAlgebra.single g r) =
      (r, r * cyclicTwoSign ℚ_[2] g) := by
  unfold monoidAlgebraRatPadicCyclicTwoEquiv
  rw [MonoidAlgebra.cyclicTwoEquivProd_apply, MonoidAlgebra.cyclicTwoToProd_single]

/-- The dyadic splitting sends $`a + b\sigma` to $`(a + b, a - b)`, where $`a` and $`b` are the
coefficients at $`1` and at the generator $`\sigma`. -/
-- Not a simp lemma: it would rewrite the left-hand side of the simp rule
-- `monoidAlgebraRatPadicCyclicTwoEquiv_single` into conditional coefficients of `single`.
theorem monoidAlgebraRatPadicCyclicTwoEquiv_apply
    (x : MonoidAlgebra ℚ_[2] (Multiplicative (ZMod 2))) :
    monoidAlgebraRatPadicCyclicTwoEquiv x =
      (x.coeff 1 + x.coeff (Multiplicative.ofAdd 1),
        x.coeff 1 - x.coeff (Multiplicative.ofAdd 1)) := by
  unfold monoidAlgebraRatPadicCyclicTwoEquiv
  rw [MonoidAlgebra.cyclicTwoEquivProd_apply, MonoidAlgebra.cyclicTwoToProd_apply]

/-- The inverse dyadic splitting sends $`(x, y)` to $`(x + y)/2 + ((x - y)/2) \sigma`. -/
@[simp]
theorem monoidAlgebraRatPadicCyclicTwoEquiv_symm_apply (z : ℚ_[2] × ℚ_[2]) :
    monoidAlgebraRatPadicCyclicTwoEquiv.symm z =
      MonoidAlgebra.single 1 ((z.1 + z.2) / 2) +
        MonoidAlgebra.single (Multiplicative.ofAdd 1) ((z.1 - z.2) / 2) := by
  unfold monoidAlgebraRatPadicCyclicTwoEquiv
  rw [MonoidAlgebra.cyclicTwoEquivProd_symm_apply]
  simp only [invOf_eq_inv, div_eq_mul_inv, mul_comm]

/-- There is no integral splitting of $`\mathbb{Z}_2[C_2]`: since $`2` is not a unit of
$`\mathbb{Z}_2`, the idempotents $`(1 \pm \sigma)/2` are not available, and the only idempotents of
$`\mathbb{Z}_2[C_2]` are $`0` and $`1`. -/
@[simp]
theorem monoidAlgebraPadicIntCyclicTwo_isIdempotentElem_iff
    {e : MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2))} : IsIdempotentElem e ↔ e = 0 ∨ e = 1 :=
  MonoidAlgebra.isIdempotentElem_cyclicTwo_iff ℤ_[2] <| by
    simpa [mem_nonunits_iff] using PadicInt.p_nonunit (p := 2)

end TauCeti
