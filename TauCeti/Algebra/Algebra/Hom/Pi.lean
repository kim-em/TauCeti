/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
import TauCeti.Algebra.Algebra.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting families of algebra homomorphisms along jointly injective projections

Let $`\pi i` from $`B` to $`C i` over $`R` be algebra homomorphisms that are jointly injective, so
that an element of $`B` is determined by its images in the $`C i`. A family of algebra homomorphisms
$`\varphi i` from $`A` to $`C i` over $`R` comes from an algebra homomorphism from $`A` to $`B` over
$`R` as soon as it does so pointwise: for every $`a`, the elements $`\varphi i a` are the images of
some element of $`B` ({forward}`AlgHom.exists_forall_comp_eq_of_injective_pi`). This gives the
algebra homomorphisms into a ring described as a limit, such as a ring of power series, from the
gluing of its elements.
-/

public section

namespace AlgHom

variable {R A B ι : Type*} {C : ι → Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [Semiring B] [Algebra R B] [∀ i, Semiring (C i)] [∀ i, Algebra R (C i)]

/-- *Lifting along jointly injective projections*: if the algebra homomorphisms $`\pi i` from $`B`
to $`C i` over $`R` are jointly injective and, for every $`a : A`, the elements $`\varphi i a` are
the images under the $`\pi i` of a single element of {lean}`B`, then the algebra homomorphisms
$`\varphi i` from $`A` to $`C i` over $`R` are the composites with the $`\pi i` of a single algebra
homomorphism {lean}`A →ₐ[R] B`. -/
theorem exists_forall_comp_eq_of_injective_pi {π : ∀ i, B →ₐ[R] C i}
    (hπ : Function.Injective (AlgHom.pi π)) {φ : ∀ i, A →ₐ[R] C i}
    (h : ∀ a, ∃ b, ∀ i, π i b = φ i a) : ∃ ψ : A →ₐ[R] B, ∀ i, (π i).comp ψ = φ i := by
  obtain ⟨ψ, hψ⟩ : AlgHom.pi φ ∈ Set.range fun ψ : A →ₐ[R] B => (AlgHom.pi π).comp ψ :=
    (range_comp_left_of_injective _ hπ).ge fun a => (h a).imp fun b hb => funext hb
  exact ⟨ψ, fun i => AlgHom.ext fun a => congrFun (DFunLike.congr_fun hψ a) i⟩

end AlgHom
