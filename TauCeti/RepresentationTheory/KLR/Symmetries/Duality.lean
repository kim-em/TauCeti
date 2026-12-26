/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.TwistedDual
public import TauCeti.RepresentationTheory.KLR.Symmetries.Grading
import scripts.DocRoles

set_option doc.verso true

/-!
# The duality $`\circledast` on graded quiver Hecke modules

For a graded module $`M` over the quiver Hecke algebra $`R_n`, finite over $`k`, the module
$`M^{\circledast} = \bigoplus_d \operatorname{Hom}_k(M_{-d}, k)` with
$`(a \cdot f)(m) = f(\omega(a) \cdot m)`, where $`\omega` is the anti-involution fixing the
generators, is the twisted graded dual
$`\operatorname{twistedDual}(\operatorname{reverseOpEquiv}(P, n), \_, M)` of
{module}`TauCeti.Algebra.Category.GradedModuleCat.TwistedDual`; $`\omega` has degree zero
({name}`TauCeti.KLR.QuiverHeckeAlgebra.unop_reverseOpEquiv_mem_gradedPiece`) for all parameters.

Since $`\omega` fixes every sequence idempotent $`e(\mathbf{i})`, over a field the graded dimension
of $`e(\mathbf{i})M^{\circledast}` is that of $`e(\mathbf{i})M` with $`q` replaced by $`q^{-1}`
({forward}`TauCeti.KLR.QuiverHeckeAlgebra.smulGradedDimension_e_twistedDual`): the character of
$`M^{\circledast}` is the bar conjugate of the character of $`M`; this is the input for choosing the
self-dual shift of each graded simple module.

## References

* M. Khovanov and A. Lauda, _A diagrammatic approach to categorification of quantum groups I_,
  Represent. Theory 13 (2009), 309–347, for the duality $`\circledast` and its effect on characters.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open MulOpposite LaurentPolynomial TauCeti.GradedModuleCat

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n : ℕ}

/-- *Characters of $`\circledast`-duals.* Over a field, the graded dimension of
$`e(\mathbf{i})M^{\circledast}` is that of $`e(\mathbf{i})M` with $`q` replaced by $`q^{-1}`, where
$`M^{\circledast}` is the dual twisted by the anti-involution $`\omega` fixing the generators. -/
theorem smulGradedDimension_e_twistedDual (M : GradedModuleCat (gradedPiece P n))
    [Module.Finite k M] (i : Fin n → I) :
    (twistedDual (reverseOpEquiv P n) (fun _ _ ↦ unop_reverseOpEquiv_mem_gradedPiece)
        M).smulGradedDimension (e i) =
      invert (M.smulGradedDimension (e i)) :=
  smulGradedDimension_twistedDual _ _ M (e_mem_gradedPiece P i) (by simp)

end TauCeti.KLR.QuiverHeckeAlgebra
