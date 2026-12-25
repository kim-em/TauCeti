/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Sign.Defs
public import TauCeti.RingTheory.Polynomial.RootEnumeration
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import scripts.DocRoles

set_option doc.verso true

/-!
# Sign polynomials at the characteristic roots of a matrix

For a matrix $`y` over a commutative ring $`R` and a ring homomorphism $`\varphi` from $`R` to
$`\mathbb{C}`, the complex roots of the image of the characteristic polynomial of $`y` under
$`\varphi` are numbered once and for all by the index type $`n`
({name}`Polynomial.rootEnumeration`). For signs $`\varepsilon : n \to \operatorname{SignType}`, the
*sign polynomial* {forward}`Matrix.signPolynomial` applied to φ, y and ε is the Lagrange
interpolation polynomial of the values $`\varepsilon i` at the numbered roots. When the image of the
characteristic polynomial is separable, the roots are distinct and the sign polynomial takes the
value $`\varepsilon i` at the $`i`-th root.

## Main definitions

* {forward}`Matrix.signPolynomial` applied to φ, y and ε: the Lagrange interpolation polynomial of
  the values $`\varepsilon i` at the numbered complex roots of the characteristic polynomial of $`y`
  under $`\varphi`.

## Main results

* {forward}`Matrix.eval_signPolynomial_rootEnumeration`: the sign polynomial takes the value
  $`\varepsilon i` at the $`i`-th root when the image of the characteristic polynomial under
  $`\varphi` is separable.
* {forward}`Matrix.degree_signPolynomial_lt`, {forward}`Matrix.eq_signPolynomial_of_eval_eq`: under
  the same hypothesis, it is the unique polynomial of degree less than the size of $`y` with these
  values.

## Provenance

The interpolation construction follows grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC),
[src/Lib/Adelic/TraceFormula/ChangingSigns.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Adelic/TraceFormula/ChangingSigns.lean);
the formal proofs here are written independently.
-/

public section

open Polynomial Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The *sign polynomial* of {lean}`ε : n → SignType` for a matrix {lean}`y` over {lean}`R` and a
ring homomorphism {lean}`φ : R →+* ℂ`: the Lagrange interpolation polynomial of the values
$`\varepsilon i` at the complex roots of the characteristic polynomial of {lean}`y` under {lean}`φ`,
in the numbering {name}`Polynomial.rootEnumeration` of these roots. It takes the value
$`\varepsilon i` at the $`i`-th root when these roots are distinct
({forward}`Matrix.eval_signPolynomial_rootEnumeration`). -/
noncomputable def signPolynomial (φ : R →+* ℂ) (y : Matrix n n R) (ε : n → SignType) : ℂ[X] :=
  Lagrange.interpolate univ ((y.charpoly.map φ).rootEnumeration ℂ n) fun i ↦ (ε i : ℂ)

/-- If the image of the characteristic polynomial of {lean}`y` under {lean}`φ` is separable, the
sign polynomial of {lean}`ε` takes the value {lean}`ε i` at the {lean}`i`-th complex root under
{lean}`φ`. -/
@[simp]
theorem eval_signPolynomial_rootEnumeration {φ : R →+* ℂ} {y : Matrix n n R}
    (hy : (y.charpoly.map φ).Separable) (ε : n → SignType) (i : n) :
    (signPolynomial φ y ε).eval ((y.charpoly.map φ).rootEnumeration ℂ n i) = ε i :=
  Lagrange.eval_interpolate_at_node _
    (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy).injOn (mem_univ i)

/-- The sign polynomial has degree less than the size of the matrix, when the image of the
characteristic polynomial under {lean}`φ` is separable. -/
theorem degree_signPolynomial_lt {φ : R →+* ℂ} {y : Matrix n n R}
    (hy : (y.charpoly.map φ).Separable) (ε : n → SignType) :
    (signPolynomial φ y ε).degree < Fintype.card n :=
  card_univ (α := n) ▸ Lagrange.degree_interpolate_lt _
    (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy).injOn

/-- *Uniqueness of the sign polynomial.* If the image of the characteristic polynomial of {lean}`y`
under {lean}`φ` is separable, a complex polynomial of degree less than the size of {lean}`y` taking
the value $`\varepsilon i` at the $`i`-th root is the sign polynomial of {lean}`ε`. -/
theorem eq_signPolynomial_of_eval_eq {φ : R →+* ℂ} {y : Matrix n n R}
    (hy : (y.charpoly.map φ).Separable) {ε : n → SignType} {p : ℂ[X]}
    (hp : p.degree < Fintype.card n)
    (hev : ∀ i, p.eval ((y.charpoly.map φ).rootEnumeration ℂ n i) = ε i) :
    p = signPolynomial φ y ε :=
  Lagrange.eq_interpolate_of_eval_eq _
    (injective_rootEnumeration_charpoly_map (IsAlgClosed.splits _) hy).injOn
    (card_univ (α := n) ▸ hp) fun i _ ↦ hev i

end Matrix
