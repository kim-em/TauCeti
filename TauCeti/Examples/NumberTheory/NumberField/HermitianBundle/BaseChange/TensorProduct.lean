/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.BaseChange.TensorProduct

set_option doc.verso true

/-!
# Checks for base change of tensor products of hermitian vector bundles

* The inverse isometry sends $`(a \otimes x) \otimes (b \otimes y)` to
  $`(a b) \otimes (x \otimes y)`.
* At a complex embedding $`\tau` of $`L`, the norm of $`(a \otimes x) \otimes (1 \otimes y)` in
  $`E_{\mathcal{O} L} \otimes F_{\mathcal{O} L}` is the norm of $`a \otimes (x \otimes y)` in
  $`(E \otimes F)_{\mathcal{O} L}`, namely $`|\tau a| \|x\|_{\tau|K} \|y\|_{\tau|K}`.
-/

public section

namespace TauCeti.Examples.HermitianBaseChangeTmul

open TauCeti HermitianMetric NumberField
open scoped TensorProduct

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {E F : Type*} [AddCommGroup E] [Module (𝓞 K) E] [AddCommGroup F] [Module (𝓞 K) F]
  (h : HermitianMetric K E) (h' : HermitianMetric K F)

/-- The inverse multiplies the two scalars. -/
example (a b : 𝓞 L) (x : E) (y : F) :
    (h.isometryEquivBaseChangeTmul h').symm ((a ⊗ₜ x) ⊗ₜ (b ⊗ₜ y)) = (a * b) ⊗ₜ (x ⊗ₜ y) :=
  isometryEquivBaseChangeTmul_symm_tmul h h' a b x y

/-- The norm of `(a ⊗ x) ⊗ (1 ⊗ y)` is `|τ a| ‖x‖_{τ|K} ‖y‖_{τ|K}`. -/
example (τ : L →+* ℂ) (a : 𝓞 L) (x : E) (y : F) :
    (h.baseChange.tmul h'.baseChange).norm τ (1 ⊗ₜ ((a ⊗ₜ x) ⊗ₜ (1 ⊗ₜ y))) =
      ‖τ a‖ * h.norm (τ.comp (algebraMap K L)) (1 ⊗ₜ x) *
        h'.norm (τ.comp (algebraMap K L)) (1 ⊗ₜ y) := by
  rw [← isometryEquivBaseChangeTmul_tmul, (h.isometryEquivBaseChangeTmul h').norm_tmul_map,
    norm_baseChange_tmul_tmul, norm_tmul_tmul, mul_assoc]

end TauCeti.Examples.HermitianBaseChangeTmul
