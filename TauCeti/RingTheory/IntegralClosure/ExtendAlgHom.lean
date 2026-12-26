/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending homomorphisms along integral maps

Let $`\varphi \colon A \to C` be an integral ring homomorphism and $`\psi \colon A \to L` a ring
homomorphism into an algebraically closed field $`L` whose kernel contains $`\ker \varphi`. Then
$`\psi` extends along $`\varphi` to a ring homomorphism $`\chi \colon C \to L` satisfying
$`\chi \circ \varphi = \psi`. The same holds for $`k`-algebra homomorphisms over any commutative
semiring $`k`, generalizing the $`L = k` case of rational points.

The proof combines lying over ({name}`Ideal.exists_ideal_over_prime_of_isIntegral`) for the prime
ideal $`\ker \psi` with {name}`IsAlgClosed.lift` on the resulting algebraic extension $`C / q` of
the domain $`A / \ker \psi`.

## Main results

* {forward}`RingHom.exists_ringHom_comp_eq_of_isIntegral`: extends $`\psi \colon A \to L` along an
  integral $`\varphi \colon A \to C` with $`\ker \varphi \le \ker \psi`.
* {forward}`AlgHom.exists_algHom_comp_eq_of_isIntegral`: the $`k`-algebra version of
  {forward}`RingHom.exists_ringHom_comp_eq_of_isIntegral`.

## References

* M. F. Atiyah and I. G. Macdonald, _Introduction to Commutative Algebra_, Chapter 5,
  Theorem 5.10 (lying over).

## Provenance

The general {name}`RingHom` and {name}`AlgHom` statements are adapted from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
src/Lib/Cohomology/PointClass/NoetherNormalization.lean
(the source's lemma on extending algebra homomorphisms along integral maps).
-/

public section

namespace RingHom

/-- *Extending a ring homomorphism along an integral map.* Let {lean}`φ : A →+* C` be an integral
ring homomorphism and {lean}`ψ : A →+* L` a ring homomorphism into an algebraically closed field
{lean}`L` with {lean}`ker φ ≤ ker ψ`. Then {lean}`ψ` extends along {lean}`φ` to a ring homomorphism
$`\chi \colon C \to L` satisfying $`\chi \circ \varphi = \psi`. -/
theorem exists_ringHom_comp_eq_of_isIntegral {A C L : Type*} [CommRing A] [CommRing C] [Field L]
    [IsAlgClosed L] (φ : A →+* C) (ψ : A →+* L) (hφ : φ.IsIntegral)
    (hker : RingHom.ker φ ≤ RingHom.ker ψ) :
    ∃ χ : C →+* L, χ.comp φ = ψ := by
  algebraize [φ, RingHom.kerLift ψ]
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨q, -, hq_prime, hq⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := C) (RingHom.ker ψ) ⊥ hker
  have : q.LiesOver (RingHom.ker ψ) := ⟨hq.symm⟩
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker ψ) (C ⧸ q) :=
    (Algebra.IsIntegral.tower_top A).isAlgebraic
  have : Module.IsTorsionFree (A ⧸ RingHom.ker ψ) L :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.kerLift_injective ψ)
  have : Module.IsTorsionFree (A ⧸ RingHom.ker ψ) (C ⧸ q) :=
    FaithfulSMul.to_isTorsionFree (A ⧸ RingHom.ker ψ) (C ⧸ q)
  let χ : C ⧸ q →ₐ[A ⧸ RingHom.ker ψ] L := IsAlgClosed.lift
  refine ⟨χ.toRingHom.comp (Ideal.Quotient.mk q), RingHom.ext fun a ↦ ?_⟩
  have hcomm := χ.commutes (Ideal.Quotient.mk (RingHom.ker ψ) a)
  rw [RingHom.algebraMap_toAlgebra, RingHom.kerLift_mk] at hcomm
  simpa [Ideal.Quotient.algebraMap_quotient_map_quotient,
    IsScalarTower.algebraMap_apply A C (C ⧸ q), Ideal.Quotient.algebraMap_eq,
    RingHom.algebraMap_toAlgebra] using hcomm

end RingHom

namespace AlgHom

/-- *Extending an algebra homomorphism along an integral map.* Let {lean}`φ : A →ₐ[k] C` be an
integral {lean}`k`-algebra homomorphism and {lean}`ψ : A →ₐ[k] L` a {lean}`k`-algebra homomorphism
into an algebraically closed field {lean}`L` with $`\ker \varphi \le \ker \psi`. Then {lean}`ψ`
extends along {lean}`φ` to a {lean}`k`-algebra homomorphism $`\chi \colon C \to L` satisfying
$`\chi \circ \varphi = \psi`. -/
theorem exists_algHom_comp_eq_of_isIntegral {k A C L : Type*} [CommSemiring k] [CommRing A]
    [Algebra k A] [CommRing C] [Algebra k C] [Field L] [IsAlgClosed L] [Algebra k L]
    (φ : A →ₐ[k] C) (ψ : A →ₐ[k] L) (hφ : φ.toRingHom.IsIntegral)
    (hker : RingHom.ker (φ : A →+* C) ≤ RingHom.ker (ψ : A →+* L)) :
    ∃ χ : C →ₐ[k] L, χ.comp φ = ψ := by
  obtain ⟨χ, hχ⟩ := φ.toRingHom.exists_ringHom_comp_eq_of_isIntegral ψ.toRingHom hφ hker
  refine ⟨{ χ with commutes' := fun r ↦ ?_ }, AlgHom.ext fun a ↦ RingHom.congr_fun hχ a⟩
  calc χ (algebraMap k C r) = χ (φ (algebraMap k A r)) := congrArg χ (φ.commutes r).symm
    _ = ψ (algebraMap k A r) := RingHom.congr_fun hχ (algebraMap k A r)
    _ = algebraMap k L r := ψ.commutes r

end AlgHom
