/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Polynomial.Opposites

import Mathlib.Algebra.Polynomial.Eval.Coeff
import scripts.DocRoles

set_option doc.verso true

/-!
# Degree, monicity, and coefficient maps for opposite polynomials

This file supplements {module}`Mathlib.RingTheory.Polynomial.Opposites` with compatibility of
{name}`Polynomial.opRingEquiv`, the ring isomorphism
$`R[X]^{\mathrm{mop}} \cong R^{\mathrm{mop}}[X]`, with polynomial degree, monicity,
and coefficient maps along a ring homomorphism.

## Main results

* {forward}`Polynomial.degree_opRingEquiv`: $`\operatorname{opRingEquiv}(R)` preserves
  {name}`Polynomial.degree`.
* {forward}`Polynomial.monic_opRingEquiv_iff`: $`\operatorname{opRingEquiv}(R)` preserves
  {name}`Polynomial.Monic`.
* {forward}`Polynomial.opRingEquiv_op_map`: {forward_lean (ns := Polynomial)}`opRingEquiv`
  intertwines {name}`Polynomial.map` $`f` with {name}`Polynomial.map` of {name}`RingHom.op` $`f`.
-/

public section

open MulOpposite

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- The opposite-ring equivalence {lean}`opRingEquiv R` preserves polynomial degree. -/
@[simp]
theorem degree_opRingEquiv (p : R[X]ᵐᵒᵖ) : (opRingEquiv R p).degree = (unop p).degree := by
  simp only [Polynomial.degree, support_opRingEquiv]

/-- An opposite polynomial maps under {lean}`opRingEquiv R` to a monic polynomial if and only if the
underlying polynomial is monic. -/
@[simp]
theorem monic_opRingEquiv_iff (p : R[X]ᵐᵒᵖ) : (opRingEquiv R p).Monic ↔ (unop p).Monic := by
  simp [Monic, leadingCoeff_opRingEquiv]

/-- Mapping coefficients along a ring homomorphism {lean}`f : R →+* S` commutes with
{name}`opRingEquiv`. -/
theorem opRingEquiv_op_map {S : Type*} [Semiring S] (f : R →+* S) (p : R[X]) :
    opRingEquiv S (op (p.map f)) = (opRingEquiv R (op p)).map f.op := by
  ext n
  simp [coeff_opRingEquiv]

end Polynomial
