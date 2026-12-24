/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.SimpleRing.Basic
public import TauCeti.Analysis.CStarAlgebra.Calkin
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.RingTheory.Semisimple.EndAlgebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Sanity checks for compact-operator ideals and the Calkin algebra

This file collects concrete typeclass synthesis and specialization checks for
{name}`TauCeti.compactOperatorIdeal` and {name}`TauCeti.CalkinAlgebra`:
* $`\operatorname{compactOperatorIdeal}(\mathbb{C}, H)` synthesizes {name}`NonUnitalCStarAlgebra`
  and $`\operatorname{CalkinAlgebra}(\mathbb{C}, H)` synthesizes {name}`CStarAlgebra`.
* On {forward_lean}`EuclideanSpace ℂ (Fin d)`,
  {name (full := TauCeti.compactOperatorIdeal)}`compactOperatorIdeal` is $`\top`, on
  {lean}`EuclideanSpace ℂ (Fin 2)` the endomorphism algebra has only $`\bot` and $`\top` as
  two-sided ideals, and for finite $`n` the Calkin algebra
  $`\operatorname{CalkinAlgebra}(\mathbb{C}, \operatorname{EuclideanSpace}(\mathbb{C}, n))` is a
  subsingleton.
* On $`\mathcal{l}^2(\mathbb{N}, \mathbb{C})`,
  $`\operatorname{CalkinAlgebra}(\mathbb{C}, \ell^2(\mathbb{N}, \mathbb{C}))` synthesizes
  {name}`IsSimpleRing` with zero hypotheses.
-/

public noncomputable section

open scoped lp

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- Verify that `↥(compactOperatorIdeal ℂ H)` automatically carries a `NonUnitalCStarAlgebra`
-- structure.
example : NonUnitalCStarAlgebra ↥(TauCeti.compactOperatorIdeal ℂ H) := inferInstance

-- Verify that `CalkinAlgebra ℂ H` inherits a unital `CStarAlgebra` structure automatically.
example : CStarAlgebra (TauCeti.CalkinAlgebra ℂ H) := inferInstance

end

section

-- Sanity checks on finite-dimensional complex Euclidean spaces.
example (d : ℕ) : TauCeti.compactOperatorIdeal ℂ (EuclideanSpace ℂ (Fin d)) = ⊤ :=
  TauCeti.compactOperatorIdeal_eq_top

example (I : TwoSidedIdeal (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) :
    I = ⊥ ∨ I = ⊤ :=
  letI : IsSimpleRing (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    IsSimpleRing.of_ringEquiv (Module.End.toContinuousLinearMap _).toRingEquiv
      IsSimpleRing.moduleEnd
  IsSimpleOrder.eq_bot_or_eq_top I

example (n : Type*) [Fintype n] :
    Subsingleton (TauCeti.CalkinAlgebra ℂ (EuclideanSpace ℂ n)) :=
  inferInstance

end

-- Non-vacuity check on `ℓ²(ℕ, ℂ)` with zero hypotheses.
example : IsSimpleRing (TauCeti.CalkinAlgebra ℂ ℓ²(ℕ, ℂ)) := inferInstance

end
