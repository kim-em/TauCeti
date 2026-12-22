/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Monoid algebras mapping into a tensor product

Let $`B` be a commutative semiring, $`R` a $`B`-algebra and $`m : M \to R` a monoid homomorphism. A
ring map $`\sigma : S \to T` to a commutative $`B`-algebra $`T` extends to the ring map
$`S[M] \to T \otimes_{B} R` sending $`\operatorname{single}(g, s)` to $`\sigma s \otimes m g`, so
that an element $`f` of $`S[M]` goes to $`\sum_g \sigma(f g) \otimes m g`. This is the coefficient
change along $`\sigma` followed by the scalar extension of $`m`; it is natural in $`\sigma`.

## Main definitions

* {forward}`MonoidAlgebra.sumTmul`: the ring map $`S[M] \to T \otimes_{B} R`,
  $`\operatorname{single}(g, s) \mapsto \sigma(s) \otimes m(g)`.

## Main results

* {forward}`MonoidAlgebra.sumTmul_single`, {forward}`MonoidAlgebra.sumTmul_ofCoeff`: its values on
  generators and on arbitrary finitely supported functions.
* {forward}`MonoidAlgebra.sumTmul_smul`: it is semilinear along $`\sigma`.
* {forward}`MonoidAlgebra.sumTmul_mapRingHom`: naturality in the coefficient rings.
-/

public section

open TensorProduct

namespace MonoidAlgebra

variable (B : Type*) {R M S T : Type*} [CommSemiring B] [Semiring R] [Algebra B R] [Monoid M]
  [CommSemiring S] [CommSemiring T] [Algebra B T] (m : M →* R)

/-- The ring map $`S[M] \to T \otimes_{B} R` sending $`\operatorname{single}(g, s)` to
$`\sigma(s) \otimes m(g)`. -/
noncomputable def sumTmul (σ : S →+* T) : MonoidAlgebra S M →+* T ⊗[B] R :=
  MonoidAlgebra.liftNCRingHom (Algebra.TensorProduct.includeLeftRingHom.comp σ)
    ((Algebra.TensorProduct.includeRight : R →ₐ[B] T ⊗[B] R).toMonoidHom.comp m)
    fun s g ↦ by
      simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]

variable {B}

/-- {name}`sumTmul` sends the generator {lean}`single g s` to $`\sigma(s) \otimes m(g)`. -/
@[simp]
theorem sumTmul_single (σ : S →+* T) (g : M) (s : S) :
    sumTmul B m σ (MonoidAlgebra.single g s) = σ s ⊗ₜ m g := by
  simp [sumTmul, Algebra.TensorProduct.tmul_mul_tmul]

/-- {name}`sumTmul` sends a finitely supported function {lean}`f` to
$`\sum_g \sigma(f(g)) \otimes m(g)`. -/
theorem sumTmul_ofCoeff (σ : S →+* T) (f : M →₀ S) :
    sumTmul B m σ (MonoidAlgebra.ofCoeff f) = f.sum fun g s ↦ σ s ⊗ₜ m g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    rw [MonoidAlgebra.ofCoeff_add, map_add, h₁, h₂,
      Finsupp.sum_add_index' (by simp) (by simp [add_tmul])]
  | single g s => simp [MonoidAlgebra.ofCoeff_single]

/-- {name}`sumTmul` is semilinear along {lean}`σ`. -/
theorem sumTmul_smul (σ : S →+* T) (s : S) (x : MonoidAlgebra S M) :
    sumTmul B m σ (s • x) = σ s • sumTmul B m σ x := by
  rw [Algebra.smul_def s x, _root_.map_mul, Algebra.smul_def]
  congr 1
  simp [MonoidAlgebra.coe_algebraMap, Algebra.TensorProduct.algebraMap_apply]

/-- Naturality of {name}`sumTmul` in the coefficient rings: changing the coefficients along
{lean}`φ` before {lean}`σ'` agrees with changing them along {lean}`ψ` after {lean}`σ`. -/
theorem sumTmul_mapRingHom {S' T' : Type*} [CommSemiring S'] [CommSemiring T'] [Algebra B T']
    (σ : S →+* T) (σ' : S' →+* T') (φ : S →+* S') (ψ : T →ₐ[B] T')
    (h : ∀ s, σ' (φ s) = ψ (σ s)) (x : MonoidAlgebra S M) :
    sumTmul B m σ' (MonoidAlgebra.mapRingHom M φ x) =
      ψ.toLinearMap.rTensor R (sumTmul B m σ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g s => simp [h]

end MonoidAlgebra
