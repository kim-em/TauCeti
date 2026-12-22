/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.Algebra.TrivSqZeroExt.Semilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient maps on dual numbers

An algebra homomorphism $`f` from $`A` to $`B` over $`R` induces a homomorphism
$`A[\varepsilon] \to B[\varepsilon]` of $`R`-algebras by applying $`f` to both coefficients and
preserving $`\varepsilon`. This is the morphism of trivial first-order deformations, constructed
with Mathlib's universal property {name}`DualNumber.lift`.

For the endomorphism of $`R[\varepsilon]` that {name}`TrivSqZeroExt.map` induces from an
$`R`-linear map $`g : R \to R`, the image of $`\varepsilon` is $`g 1 \cdot \varepsilon`
({forward}`LinearMap.trivSqZeroExtMap_eps`).
-/

public section

open TrivSqZeroExt DualNumber

namespace AlgHom

variable {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- Apply an algebra homomorphism to both coefficients of a dual number, fixing $`\varepsilon`. -/
def dualNumberMap (f : A →ₐ[R] B) : A[ε] →ₐ[R] B[ε] :=
  DualNumber.lift ⟨((inlAlgHom R B B).comp f, ε), eps_mul_eps,
    fun _ ↦ commute_eps_left _⟩

@[simp]
theorem dualNumberMap_fst (f : A →ₐ[R] B) (z : A[ε]) :
    (f.dualNumberMap z).fst = f z.fst := by
  simp [dualNumberMap, DualNumber.lift_apply_apply]

@[simp]
theorem dualNumberMap_snd (f : A →ₐ[R] B) (z : A[ε]) :
    (f.dualNumberMap z).snd = f z.snd := by
  simp [dualNumberMap, DualNumber.lift_apply_apply]

@[simp]
theorem dualNumberMap_inl (f : A →ₐ[R] B) (a : A) :
    f.dualNumberMap (inl a) = inl (f a) := by
  ext <;> simp

@[simp]
theorem dualNumberMap_eps (f : A →ₐ[R] B) : f.dualNumberMap ε = ε := by
  ext <;> simp

@[simp]
theorem dualNumberMap_id : (AlgHom.id R A).dualNumberMap = AlgHom.id R A[ε] := by
  ext z <;> simp

@[simp]
theorem dualNumberMap_comp (f : A →ₐ[R] B) (g : B →ₐ[R] C) :
    (g.comp f).dualNumberMap = g.dualNumberMap.comp f.dualNumberMap := by
  ext z <;> simp

/-- For commutative algebras $`A` and $`B`, {lean}`f.dualNumberMap` agrees with the semilinear
{name}`TrivSqZeroExt` map {lean}`f.trivSqZeroExtMapAlgHom f.toRingHom.toSemilinearMap`. -/
theorem dualNumberMap_eq_trivSqZeroExtMapAlgHom {A' B' : Type*} [CommSemiring A'] [CommSemiring B']
    [Algebra R A'] [Algebra R B'] (f : A' →ₐ[R] B') :
    f.dualNumberMap = f.trivSqZeroExtMapAlgHom f.toRingHom.toSemilinearMap :=
  AlgHom.ext fun _ ↦ by
    ext
    · rw [AlgHom.trivSqZeroExtMapAlgHom_apply]; simp
    -- `simp` rewrites `f.toRingHom` before `RingHom.coe_toSemilinearMap` fires, so use `rw`.
    · rw [AlgHom.trivSqZeroExtMapAlgHom_apply, RingHom.coe_toSemilinearMap]
      simp

end AlgHom

namespace LinearMap

variable {R : Type*} [CommSemiring R]

/-- {lean}`TrivSqZeroExt.map f` multiplies $`\varepsilon` by {lean}`f 1`. -/
@[simp]
theorem trivSqZeroExtMap_eps (f : R →ₗ[R] R) : map f ε = f 1 • ε :=
  (map_inr f 1).trans (inr_eq_smul_eps _)

end LinearMap
