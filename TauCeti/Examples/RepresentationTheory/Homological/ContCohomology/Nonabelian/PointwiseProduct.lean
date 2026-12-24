/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Data.ZMod.MonoidHomEquiv

set_option doc.verso true

/-!
# Pointwise products of homomorphisms to $`S_3`

For a group $`G` acting trivially on a nonabelian group $`A`, the first cohomology $`H^1(G, A)` is
the set of continuous homomorphisms $`G \to A` modulo conjugation
({name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Trivial")}`TauCeti.NonabelianH1.equivOfTrivial`).
It is only a pointed set: pointwise multiplication need not preserve homomorphisms. For
$`A = S_3 = \operatorname{Perm}(\operatorname{Fin}(3))` and two homomorphisms from a quadratic
quotient $`G \to \mathbb{Z}/2` sending its generator to the distinct transpositions $`(0\ 1)` and
$`(1\ 2)`, the pointwise product sends the generator to a 3-cycle, which cannot be the image of an
element of order two. The homomorphisms $`\mathbb{Z}/2 \to S_3` are those of
{name}`TauCeti.zmodMonoidHomEquiv`.
-/

public section

open Equiv

namespace TauCeti.NonabelianPointwiseExample

/-- *Pointwise products of homomorphisms to $`S_3` need not be homomorphisms.* If {lean}`φ₁ g` and
{lean}`φ₂ g` are the transpositions $`(0\ 1)` and $`(1\ 2)`, no homomorphism agrees with
{lean}`fun x => φ₁ x * φ₂ x`: it would send $`g^2` to the square of the 3-cycle $`(0\ 1)(1\ 2)`,
which is not $`1`, while $`\varphi_1(g^2) \cdot \varphi_2(g^2) = 1`. -/
theorem not_exists_monoidHom_eq_mul {Γ : Type*} [Group Γ] (φ₁ φ₂ : Γ →* Perm (Fin 3)) (g : Γ)
    (h₁ : φ₁ g = swap 0 1) (h₂ : φ₂ g = swap 1 2) :
    ¬ ∃ ψ : Γ →* Perm (Fin 3), ∀ x, ψ x = φ₁ x * φ₂ x := by
  rintro ⟨ψ, hψ⟩
  have h := hψ (g * g)
  rw [map_mul, map_mul, map_mul, hψ, h₁, h₂] at h
  exact absurd h (by decide)

/-- The two homomorphisms from a quadratic quotient {lean}`χ : Γ →* ℤ/2` to $`S_3` sending the
generator to $`(0\ 1)` and to $`(1\ 2)` have a pointwise product that is not a homomorphism. -/
theorem not_exists_monoidHom_eq_mul_quadratic {Γ : Type*} [Group Γ]
    (χ : Γ →* Multiplicative (ZMod 2)) (hχ : Function.Surjective χ) :
    ¬ ∃ ψ : Γ →* Perm (Fin 3), ∀ x,
      ψ x = (zmodMonoidHomEquiv 2 _).symm ⟨swap 0 1, by rw [sq, swap_mul_self]⟩ (χ x) *
        (zmodMonoidHomEquiv 2 _).symm ⟨swap 1 2, by rw [sq, swap_mul_self]⟩ (χ x) := by
  obtain ⟨g, hg⟩ := hχ (.ofAdd 1)
  exact not_exists_monoidHom_eq_mul (((zmodMonoidHomEquiv 2 _).symm _).comp χ)
    (((zmodMonoidHomEquiv 2 _).symm _).comp χ) g
    (by rw [MonoidHom.comp_apply, hg, zmodMonoidHomEquiv_symm_apply_ofAdd_one])
    (by rw [MonoidHom.comp_apply, hg, zmodMonoidHomEquiv_symm_apply_ofAdd_one])

end TauCeti.NonabelianPointwiseExample
