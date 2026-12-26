/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Weight.HighestWeight
import scripts.DocRoles

set_option doc.verso true

/-!
# Schur modules on the unitary group

Weyl's unitarian trick preserves irreducibility and distinguishes the nonzero Schur modules by their
Young diagrams after restriction from $`\operatorname{GL} n \mathbb{C}` to $`U(n)`. Both statements
are the $`\operatorname{GL} n \mathbb{C}` ones transported along
{name}`TauCeti.IsRationalRep.isIrreducible_comp_toUnits_iff` and
{name}`TauCeti.IsRationalRep.nonempty_equiv_comp_toUnits_iff`.

## Main results

* {forward}`TauCeti.isIrreducible_weylRepOfShape_comp_toUnits_iff`: the restriction to $`U(n)` of
  the Schur module of $`\mu` is irreducible exactly when $`\mu` has at most $`n` rows.
* {forward}`TauCeti.nonempty_equiv_weylRepOfShape_comp_toUnits_iff`: on $`U(n)`, a nonzero Schur
  module determines its shape.

## References

* The pairing of unitary irreducibility with shape recognition is that of the source's lemma
  GlobalTheory.GLDuality.irreducibleDistinct\_unitary in Levent Alpöge's Lean formalization of the
  Riemann hypothesis for Dirichlet L-functions,
  {url}`https://github.com/leanprover-community/riemann-hypothesis`, commit
  [9c9f665][riemannhypothesis-9c9f665], in
  [src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/](https://github.com/leanprover-community/riemann-hypothesis/tree/9c9f665/src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula)
  [IrreducibleDistinctUnitary.lean][IrreducibleDistinctUnitary].

[riemannhypothesis-9c9f665]: https://github.com/leanprover-community/riemann-hypothesis/tree/9c9f665ed79ce0fa8da61bd803b7a4bf1ad62ed0
[IrreducibleDistinctUnitary]: https://github.com/leanprover-community/riemann-hypothesis/blob/9c9f665ed79ce0fa8da61bd803b7a4bf1ad62ed0/src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IrreducibleDistinctUnitary.lean
-/

public section

open Representation

namespace TauCeti

/-- The restriction of a Schur module to $`U(n)` is irreducible exactly when its diagram has
at most {lean}`n` rows. -/
@[simp] theorem isIrreducible_weylRepOfShape_comp_toUnits_iff {n : ℕ} {μ : YoungDiagram} :
    Representation.IsIrreducible (k := ℂ) (V := (weylModuleOfShape ℂ n μ).toSubmodule)
      ((weylRepOfShape ℂ n μ).comp Unitary.toUnits) ↔ μ.colLen 0 ≤ n :=
  (isPolynomialRep_weylRepOfShape n μ).isRationalRep.isIrreducible_comp_toUnits_iff.trans
    (isIrreducible_weylRepOfShape_iff μ)

/-- On the unitary group, a nonzero Schur module still determines its shape. -/
@[simp] theorem nonempty_equiv_weylRepOfShape_comp_toUnits_iff {n : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) :
    Nonempty (Representation.Equiv ((weylRepOfShape ℂ n μ).comp Unitary.toUnits)
      ((weylRepOfShape ℂ n ν).comp Unitary.toUnits)) ↔ μ = ν := by
  rw [← nonempty_equiv_weylRepOfShape_iff ℂ hμ]
  exact IsRationalRep.nonempty_equiv_comp_toUnits_iff (W := (weylModuleOfShape ℂ n μ).toSubmodule)
    (W' := (weylModuleOfShape ℂ n ν).toSubmodule) (isPolynomialRep_weylRepOfShape n μ).isRationalRep
    (isPolynomialRep_weylRepOfShape n ν).isRationalRep

end TauCeti
