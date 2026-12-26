/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective representations implementing a group of automorphisms

Let $`\rho` be a representation of a monoid $`H` on a vector space $`E` over a field $`k` whose
equivariant endomorphisms are scalars, and let a monoid $`G` act on $`H` through $`a`, a monoid
homomorphism from $`G` to {name}`MulAut` $`H`. A linear automorphism $`A` of $`E` _implements_
$`g : G` when $`A(\rho(h)(x)) = \rho(a(g)(h))(A(x))` for all $`h` and $`x`, that is, when it is an
equivalence from $`\rho` to its twist $`\rho \circ a(g)`. By the scalar hypothesis an operator
implementing $`g` is unique up to a nonzero scalar, when it exists.

Consequently a family $`A(g)` of implementing operators with $`A(1) = 1` is a projective
representation of $`G` ({forward}`TauCeti.exists_isProjectiveRep_of_apply_apply_mulAut`):
$`A g_1 \circ A g_2` and $`A(g_1 \cdot g_2)` both implement $`g_1 \cdot g_2`, so they differ by a
scalar $`\alpha g_1 g_2`. Such a family exists as soon as every twist of $`\rho` is isomorphic to
$`\rho` ({forward}`TauCeti.exists_isProjectiveRep_of_nonempty_equiv`). When $`E` is nonzero, two
such families differ by scalars $`b : G \to k^x` with $`b(1) = 1`, and their factor sets by the
coboundary of $`b` ({forward}`TauCeti.IsProjectiveRep.exists_factorSet_eq_of_apply_apply_mulAut`),
so the class of the factor set depends only on $`\rho` and $`a`.

This is the mechanism by which the Stone–von Neumann theorem makes the isometry group of a
symplectic form act projectively on the Schrödinger model of its Heisenberg group. The special case
of an inertia group acting by conjugation on a finite-dimensional representation of a normal
subgroup is
{name (scope := "TauCeti.RepresentationTheory.Induction.Clifford.ProjectiveExtension")}`TauCeti.exists_isProjectiveRep_of_apply_apply_conjNormal`.

## References

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), I.§10.
* S. Kudla, _Notes on the local theta correspondence_ (1996), I.1.
-/

public section

namespace TauCeti

open Representation

variable {k H G E : Type*} [Field k] [Monoid H] [Monoid G] [AddCommGroup E] [Module k E]
  {ρ : Representation k H E} {a : G →* MulAut H}

/-- *Implementing operators form a projective representation.* Let the equivariant endomorphisms of
the representation {lean}`ρ` be scalars, and let $`A(g)` implement the automorphism $`a(g)` of
{lean}`H`, in the sense that $`A(g)(\rho(h)(x)) = \rho(a(g)(h))(A(g)(x))`. If {lean}`A 1 = 1`, then
{lean}`A` is a projective representation of {lean}`G`. -/
theorem exists_isProjectiveRep_of_apply_apply_mulAut
    (hscalar : ∀ f : Module.End k E, (∀ h, Commute f (ρ h)) →
      ∃ c : k, f = algebraMap k (Module.End k E) c)
    {A : G → E ≃ₗ[k] E} (hone : A 1 = 1)
    (hA : ∀ (g : G) (h : H) (x : E), A g (ρ h x) = ρ (a g h) (A g x)) :
    ∃ α : G → G → kˣ, IsProjectiveRep A α := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨1, inferInstance, hone, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  -- `A g₁ ∘ A g₂` and `A (g₁ * g₂)` are two equivalences from `ρ` to its twist by `a (g₁ * g₂)`.
  have hmul (g₁ g₂ : G) : ∃ c : kˣ, ∀ x, A g₁ (A g₂ x) = (c : k) • A (g₁ * g₂) x :=
    exists_unit_smul_of_intertwines (σ := ρ.comp (a (g₁ * g₂)).toMonoidHom) hscalar
      ((A g₂).trans (A g₁)) (A (g₁ * g₂)) (fun h x ↦ by simp [hA])
      (fun h x ↦ by simpa using hA (g₁ * g₂) h x)
  choose α hα using hmul
  exact ⟨α, IsProjectiveRep.of_map_one_mul_apply hone hα⟩

/-- *Existence of a projective representation implementing {lean}`a`.* If the equivariant
endomorphisms of the representation {lean}`ρ` are scalars and every twist $`\rho \circ a(g)` is
isomorphic to {lean}`ρ`, then some projective representation $`A` of {lean}`G` on {lean}`E`
implements {lean}`a`: $`A(g)(\rho(h)(x)) = \rho(a(g)(h))(A(g)(x))`. -/
theorem exists_isProjectiveRep_of_nonempty_equiv
    (hscalar : ∀ f : Module.End k E, (∀ h, Commute f (ρ h)) →
      ∃ c : k, f = algebraMap k (Module.End k E) c)
    (he : ∀ g, Nonempty (ρ.Equiv (ρ.comp (a g).toMonoidHom))) :
    ∃ (A : G → E ≃ₗ[k] E) (α : G → G → kˣ), IsProjectiveRep A α ∧
      ∀ (g : G) (h : H) (x : E), A g (ρ h x) = ρ (a g h) (A g x) := by
  classical
  let e (g : G) := (he g).some
  let A (g : G) : E ≃ₗ[k] E := if g = 1 then 1 else (e g).toLinearEquiv
  have hA (g : G) (h : H) (x : E) : A g (ρ h x) = ρ (a g h) (A g x) := by
    by_cases hg : g = 1
    · simp [A, hg]
    · simp only [A, hg, ite_false, Equiv.toLinearEquiv_apply]
      exact IntertwiningMap.isIntertwining _ _ _ h x
  obtain ⟨α, hα⟩ := exists_isProjectiveRep_of_apply_apply_mulAut hscalar (by simp [A]) hA
  exact ⟨A, α, hα, hA⟩

/-- *Uniqueness of the projective representation implementing {lean}`a`.* If the equivariant
endomorphisms of the nonzero representation {lean}`ρ` are scalars, two projective representations
{lean}`A` and {lean}`A'` of {lean}`G` that implement {lean}`a` differ by scalars $`b : G \to k^x`
with $`b(1) = 1`, and their factor sets differ by the coboundary of $`b`. -/
theorem IsProjectiveRep.exists_factorSet_eq_of_apply_apply_mulAut [Nontrivial E]
    (hscalar : ∀ f : Module.End k E, (∀ h, Commute f (ρ h)) →
      ∃ c : k, f = algebraMap k (Module.End k E) c)
    {A A' : G → E ≃ₗ[k] E} {α α' : G → G → kˣ} (h : IsProjectiveRep A α)
    (h' : IsProjectiveRep A' α')
    (hA : ∀ (g : G) (h : H) (x : E), A g (ρ h x) = ρ (a g h) (A g x))
    (hA' : ∀ (g : G) (h : H) (x : E), A' g (ρ h x) = ρ (a g h) (A' g x)) :
    ∃ b : G → kˣ, b 1 = 1 ∧ (∀ g, A' g = (A g).trans (LinearEquiv.smulOfUnit (b g))) ∧
      α' = fun g₁ g₂ ↦ b g₁ * b g₂ * (b (g₁ * g₂))⁻¹ * α g₁ g₂ := by
  have hex (g : G) : ∃ c : kˣ, ∀ x, A' g x = (c : k) • A g x :=
    exists_unit_smul_of_intertwines (σ := ρ.comp (a g).toMonoidHom) hscalar (A' g) (A g)
      (fun h x ↦ by simpa using hA' g h x) (fun h x ↦ by simpa using hA g h x)
  choose b hb using hex
  have hb' (g : G) : A' g = (A g).trans (LinearEquiv.smulOfUnit (b g)) :=
    LinearEquiv.ext fun x ↦ by simp [hb]
  have hb1 : b 1 = 1 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have h1 := hb 1 x
    rw [h.map_one, h'.map_one] at h1
    exact Units.val_eq_one.1 ((smul_left_injective k hx).eq_iff.1 (by simpa using h1.symm))
  refine ⟨b, hb1, hb', ?_⟩
  obtain rfl : A' = fun g ↦ (A g).trans (LinearEquiv.smulOfUnit (b g)) := funext hb'
  exact h'.factorSet_eq (h.rescale b hb1)

end TauCeti
