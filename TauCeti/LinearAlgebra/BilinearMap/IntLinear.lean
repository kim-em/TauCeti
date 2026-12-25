/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Biadditive maps as integer-bilinear maps

A biadditive map $`\mu : M \to_{+} N \to_{+} P` of additive commutative groups is
$`\mathbb{Z}`-bilinear, since the $`\mathbb{Z}`-module structure of an additive group is its own
addition. This file packages that as {forward}`AddMonoidHom.toIntLinearMap₂`,
the two-variable counterpart of Mathlib's
{name}`AddMonoidHom.toIntLinearMap`, so that constructions stated for bilinear maps over a ring can
be fed a biadditive pairing directly.
-/

public section

namespace AddMonoidHom

variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- Reinterpret a biadditive map as a $`\mathbb{Z}`-bilinear map. -/
def toIntLinearMap₂ (μ : M →+ N →+ P) : M →ₗ[ℤ] N →ₗ[ℤ] P :=
  LinearMap.mk₂ ℤ (fun m n ↦ μ m n) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp]
theorem toIntLinearMap₂_apply (μ : M →+ N →+ P) (m : M) (n : N) :
    μ.toIntLinearMap₂ m n = μ m n := by
  rw [toIntLinearMap₂, LinearMap.mk₂_apply]

end AddMonoidHom
