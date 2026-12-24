/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.BoundedProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The C⋆-algebra $`\prod_n M_{n+1} / \bigoplus_n M_{n+1}`

For the family
{forward_lean (ns := TauCeti.MatrixQuotientC0Example)}`M n = CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ`,
instance search finds the unital C⋆-algebra structure of the quotient $`\ell^\infty(M) / c_0(M)`
({name}`lp.QuotientC0` of {name}`lp` at $`p = \infty` by {name}`lp.c0Ideal`) and the structures it
projects to, and the quotient norm of {name}`lp.QuotientC0.norm_mk` applies.
-/

public section

open Filter
open scoped ENNReal ComplexOrder

namespace TauCeti.MatrixQuotientC0Example

/-- The matrix algebras $`M_{n+1}(\mathbb{C})` with their C⋆-norm. -/
abbrev M (n : ℕ) : Type := CStarMatrix (Fin (n + 1)) (Fin (n + 1)) ℂ

noncomputable example : CStarAlgebra (lp.QuotientC0 M) := inferInstance

noncomputable example : StarRing (lp.QuotientC0 M) := inferInstance

noncomputable example : NormedAlgebra ℂ (lp.QuotientC0 M) := inferInstance

example (a : lp.QuotientC0 M) : ‖star a * a‖ = ‖a‖ * ‖a‖ :=
  CStarRing.norm_star_mul_self

example (a : lp M ∞) : ‖lp.QuotientC0.mk M a‖ = limsup (fun n ↦ ‖a n‖) cofinite :=
  lp.QuotientC0.norm_mk a

end TauCeti.MatrixQuotientC0Example
