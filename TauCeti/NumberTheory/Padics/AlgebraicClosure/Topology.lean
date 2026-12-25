/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
import TauCeti.Analysis.Normed.Field.Approximation
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.FieldTheory.IsAlgClosed.Factor
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of automorphisms of $`\mathbb{Q}_p^{alg}` and dense subfields of $`\mathbb{Q}_p^{alg}`

The automorphisms of $`\mathbb{Q}_p^{alg}` = {forward_lean}`PadicAlgCl p` over $`\mathbb{Q}_p` are
continuous, being isometries. An embedding of an algebraically closed field in $`\mathbb{Q}_p^{alg}`
has dense image.

## Main results

* {forward}`PadicAlgCl.denselyNormedField`: the algebraic closure is densely normed.
* {forward}`AlgEquiv.continuous_padicAlgCl`: an automorphism of $`\mathbb{Q}_p^{alg}` over
  $`\mathbb{Q}_p` is continuous.
* {forward}`RingHom.denseRange_padicAlgCl`: an embedding of an algebraically closed field in
  $`\mathbb{Q}_p^{alg}` has dense image.

## Provenance

{forward}`RingHom.denseRange_padicAlgCl` is the counterpart, for any algebraically closed field, of
[New.denseRange\_emb\_padicAlgCl][DecompositionCompletion-120] in
leanprover-community/riemann-hypothesis at commit bc0e48a9c6
([src/Lib/ClassField/Places/DecompositionCompletion.lean][DecompositionCompletion]), which descends
from grh-lean (https://github.com/lsernau/grh-lean), Apache 2.0, Copyright 2026 Anthropic, PBC.

[DecompositionCompletion-120]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/ClassField/Places/DecompositionCompletion.lean#L120
[DecompositionCompletion]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/ClassField/Places/DecompositionCompletion.lean
-/

public section

variable {p : ℕ} [Fact p.Prime]

/-- An automorphism of $`\mathbb{Q}_p^{alg}` over $`\mathbb{Q}_p` is continuous, being an isometry.
-/
theorem AlgEquiv.continuous_padicAlgCl (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    Continuous g :=
  (AddMonoidHomClass.isometry_of_norm g (AlgEquiv.norm_apply g)).continuous

/-- *An embedding of an algebraically closed field in $`\mathbb{Q}_p^{alg}` has dense image.* The
image contains every element of $`\mathbb{Q}_p^{alg}` algebraic over $`\mathbb{Q}`, and these are
dense since $`\mathbb{Q}` is dense in $`\mathbb{Q}_p`. -/
theorem RingHom.denseRange_padicAlgCl {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    (e : Ω →+* PadicAlgCl p) : DenseRange e := by
  have : CharZero Ω := (RingHom.charZero_iff e.injective).mpr inferInstance
  let := e.toAlgebra
  have : IsScalarTower ℚ Ω (PadicAlgCl p) := .of_algebraMap_eq fun q ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  have h_range : {y : PadicAlgCl p | IsAlgebraic ℚ y} ⊆ Set.range e := fun y hy ↦
    (TauCeti.IsAlgClosed.isIntegral_iff_mem_range (K := Ω)).mp hy.isIntegral.tower_top
  intro x
  exact closure_mono h_range ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) x)
    |>.mem_closure_setOf_isAlgebraic (Padic.denseRange_ratCast p))

namespace PadicAlgCl

variable (p)

/-- *{lean}`PadicAlgCl p` is densely normed*: as an algebraically closed nontrivially normed field,
its positive norms are dense in $`(0, \infty)`. -/
noncomputable instance denselyNormedField : DenselyNormedField (PadicAlgCl p) where
  -- `by` enters a private proof context, keeping `Analysis.Normed.Field.Basic` a private import
  lt_norm_lt _ _ := by exact NormedField.exists_lt_norm_lt_of_isAlgClosed (PadicAlgCl p)

-- Ensure that `DenselyNormedField` induces the existing nontrivially normed field instance on
-- `PadicAlgCl p`.
example :
    (inferInstance : NontriviallyNormedField (PadicAlgCl p)) =
      PadicAlgCl.nontriviallyNormedField p := by
  with_reducible_and_instances rfl

end PadicAlgCl
