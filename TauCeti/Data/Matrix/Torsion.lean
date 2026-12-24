/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Data.Matrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsion-freeness of matrices

This file provides the {name}`Module.IsTorsionFree` instance for {forward_lean}`Matrix m n M` over a
semiring $`R` whenever $`M` is a torsion-free $`R`-module, inferred from the corresponding Pi-type
instance.
-/

public section

/-- Matrices over a torsion-free {lean}`R`-module are torsion-free over {lean}`R`. -/
instance Matrix.instIsTorsionFree {R M m n : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.IsTorsionFree R M] : Module.IsTorsionFree R (Matrix m n M) :=
  inferInstanceAs (Module.IsTorsionFree R (m → n → M))
