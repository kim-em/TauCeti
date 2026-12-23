/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.RingTheory.SimpleRing.Defs
public import TauCeti.Algebra.Star.StarAlgHom
public import TauCeti.Analysis.CStarAlgebra.InductiveLimit.Basic
public import TauCeti.LinearAlgebra.Matrix.TensorProduct
public import TauCeti.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.InductiveLimit.Ideal
import TauCeti.Topology.Algebra.Ring.TwoSidedIdeal.Basic

set_option doc.verso true

/-!
# The CAR algebra as a C⋆-inductive limit

The CAR algebra is the C⋆-inductive limit of the matrix algebras $`M_{2^n}` along the unital
embeddings $`a \mapsto a \otimes 1_2`. It is the UHF algebra of type $`2^\infty`.

## Main definitions

* {forward_lean (ns := TauCeti.CARAlgebra)}`Stage n`: the matrix algebra $`M_{2^n}`, as a
  C⋆-algebra.
* {forward_lean (ns := TauCeti.CARAlgebra)}`step n`: the injective unital ⋆-homomorphism
  $`M_{2^n} \to M_{2^{n+1}}`, $`a \mapsto a \otimes 1_2`.
* {forward}`TauCeti.CARAlgebra`: the C⋆-inductive limit of the stages along the composites
  {forward_lean (ns := TauCeti.CARAlgebra)}`StarAlgHom.natLERec step` of these maps.

## Main statements

* {forward}`TauCeti.CARAlgebra.isometry_of`: the canonical maps from $`M_{2^n}` to
  {forward}`TauCeti.CARAlgebra` are isometric.
* {forward}`TauCeti.CARAlgebra.forall_isClosed_eq_bot_or_eq_top`,
  {forward}`TauCeti.CARAlgebra.instIsSimpleRing`: the CAR algebra is simple, since every stage
  $`M_{2^n}` is.

## References

* K. R. Davidson, _C⋆-Algebras by Example_, §III.5.
* B. Blackadar, _Operator Algebras: Theory of C⋆-Algebras and von Neumann Algebras_, II.8.2.5.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker

namespace TauCeti.CARAlgebra

/-- The matrix algebra $`M_{2^n}`, as a C⋆-algebra. -/
abbrev Stage (n : ℕ) : Type := CStarMatrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

/-- The connecting map $`M_{2^n} \to M_{2^{n+1}}`, $`a \mapsto a \otimes 1_2`. -/
def step (n : ℕ) : Stage n →⋆ₐ[ℂ] Stage (n + 1) :=
  (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp
      ((Matrix.reindexStarAlgEquiv ℂ ℂ (finProdFinTwoEquiv n)).toStarAlgHom.comp
        (Matrix.kroneckerOneStarAlgHom ℂ (Fin 2) (m := Fin (2 ^ n))))).comp
    CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom

@[simp]
theorem step_apply (n : ℕ) (a : Stage n) :
    step n a = CStarMatrix.ofMatrix (Matrix.reindex (finProdFinTwoEquiv n)
      (finProdFinTwoEquiv n) (CStarMatrix.ofMatrix.symm a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  simp only [step, StarAlgHom.comp_apply, Matrix.kroneckerOneStarAlgHom_apply]
  -- `CStarMatrix.ofMatrixStarAlgEquiv` and its inverse are `CStarMatrix.ofMatrix` and its inverse
  rfl

/-- The connecting map $`a \mapsto a \otimes 1_2` is injective. -/
theorem step_injective (n : ℕ) : Function.Injective (step n) :=
  CStarMatrix.ofMatrixStarAlgEquiv.injective.comp
    ((Matrix.reindexStarAlgEquiv ℂ ℂ (finProdFinTwoEquiv n)).injective.comp
      (Matrix.kroneckerOneStarAlgHom_injective.comp
        CStarMatrix.ofMatrixStarAlgEquiv.symm.injective))

end TauCeti.CARAlgebra

namespace TauCeti

open CARAlgebra

/-- The *CAR algebra*, the C⋆-inductive limit of the matrix algebras $`M_{2^n}` along the unital
embeddings $`a \mapsto a \otimes 1_2`. -/
abbrev CARAlgebra : Type := CStarInductiveLimit Stage (StarAlgHom.natLERec step)

/-- The canonical maps $`M_{2^n}` → {name}`CARAlgebra` are isometric. -/
theorem CARAlgebra.isometry_of (n : ℕ) :
    Isometry (CStarInductiveLimit.of Stage (StarAlgHom.natLERec step) n) :=
  CStarInductiveLimit.isometry_of (StarAlgHom.natLERec_injective step_injective n)

/-- *The CAR algebra is simple*: its only closed two-sided ideals are
{lean}`(⊥ : TwoSidedIdeal CARAlgebra)` and {lean}`(⊤ : TwoSidedIdeal CARAlgebra)`, because every
stage $`M_{2^n}` is a simple ring (Blackadar, II.8.2.5). -/
theorem CARAlgebra.forall_isClosed_eq_bot_or_eq_top (J : TwoSidedIdeal CARAlgebra)
    (hJ : IsClosed (J : Set CARAlgebra)) : J = ⊥ ∨ J = ⊤ :=
  CStarInductiveLimit.forall_isClosed_eq_bot_or_eq_top
    (fun _ I _ ↦ IsSimpleOrder.eq_bot_or_eq_top I) J hJ

/-- The CAR algebra is a simple ring: being unital, its proper two-sided ideals have proper
closures, so simplicity for closed ideals gives simplicity for all ideals. -/
instance CARAlgebra.instIsSimpleRing : IsSimpleRing CARAlgebra :=
  .of_eq_bot_or_eq_top <| TwoSidedIdeal.eq_bot_or_eq_top_of_forall_isClosed Units.isOpen
    CARAlgebra.forall_isClosed_eq_bot_or_eq_top

end TauCeti
