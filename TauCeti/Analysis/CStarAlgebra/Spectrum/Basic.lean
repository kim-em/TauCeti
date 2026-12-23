/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Unitization
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectral radius in nonunital C⋆-algebras

Mathlib's {name}`IsStarNormal.spectralRadius_eq_nnNorm` and
{name}`IsSelfAdjoint.spectralRadius_eq_nnNorm` identify the spectral radius of a normal or
self-adjoint element of a unital C⋆-algebra with its norm. Since {name}`spectralRadius` is defined
through the quasispectrum, the same holds in a possibly nonunital C⋆-algebra: pass to
{forward_lean}`Unitization ℂ A`, which has the same spectral radius and norm on $`A`
({name}`Unitization.spectralRadius_inr`, {name}`Unitization.nnNorm_inr`).
-/

public section

/-- In a possibly nonunital C⋆-algebra, the spectral radius of a normal element is its norm. -/
theorem IsStarNormal.spectralRadius_eq_eNorm {A : Type*} [NonUnitalCStarAlgebra A] (a : A)
    [IsStarNormal a] : spectralRadius ℂ a = ‖a‖ₑ := by
  have : IsStarNormal (a : Unitization ℂ A) := Unitization.isStarNormal_inr.mpr ‹_›
  rw [← Unitization.spectralRadius_inr, IsStarNormal.spectralRadius_eq_nnNorm,
    Unitization.nnNorm_inr, eNorm_eq_nnNorm]

/-- In a possibly nonunital C⋆-algebra, the spectral radius of a self-adjoint element is its
norm. -/
theorem IsSelfAdjoint.spectralRadius_eq_eNorm {A : Type*} [NonUnitalCStarAlgebra A] {a : A}
    (ha : IsSelfAdjoint a) : spectralRadius ℂ a = ‖a‖ₑ :=
  have := ha.isStarNormal
  IsStarNormal.spectralRadius_eq_eNorm a
