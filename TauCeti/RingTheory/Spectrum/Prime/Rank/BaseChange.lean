/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

import Mathlib.RingTheory.Flat.LocallyFree
import TauCeti.Algebra.Module.LinearMap.CompHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of finite flat modules detected by stalk ranks

Let $`R \to S` be a homomorphism of commutative rings, $`P` a finite flat $`R`-module and $`P'` a
finite flat $`S`-module. An $`R`-linear map $`\psi : P \to P'` exhibits $`P'` as the base change
$`S \otimes_{R} P` exactly when the image of $`\psi` spans $`P'` over $`S` and, at every maximal
ideal $`\mathfrak{m}` of $`S`, the rank of $`P'` at $`\mathfrak{m}` is the rank of $`P` at the prime
of $`R` below $`\mathfrak{m}`. Indeed the induced map $`S \otimes_{R} P \to P'` is then a surjection
between finite flat $`S`-modules of the same rank at every maximal ideal, hence bijective
({name}`Module.bijective_of_surjective_of_rankAtStalk_eq`).

The same criterion applies to a semilinear map $`\Psi \colon P \to P'` over a ring homomorphism
$`f \colon R \to S`: every $`f`-semilinear map out of $`P` then factors uniquely through $`\Psi` by
an $`S`-linear map out of $`P'`. This is the form used for Frobenius-semilinear maps
$`f = \sigma \colon S \to S` of a ring to itself, such as the normal-coordinate Frobenius $`\Psi` of
a window over a frame (the divided Frobenius $`F_1` on $`L` and the Frobenius $`F` on $`T`), where
no $`S`-algebra structure on $`S` other than the identity is available without a diamond. For such a
$`\sigma` the rank condition holds as soon as $`\sigma` fixes every maximal ideal,
$`\sigma^{-1}(\mathfrak{m}) = \mathfrak{m}`.

## Main results

* {forward}`IsBaseChange.iff_span_range_eq_top_and_rankAtStalk_eq`: base change of finite flat
  modules is detected by spanning image and equal stalk ranks at maximal ideals.
* {forward}`LinearMap.existsUnique_comp_eq_of_rankAtStalk_eq`: the semilinear form, as a unique
  factorization of semilinear maps.
-/

public section

open Module

section IsBaseChange

variable {R S P P' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Flat R P]
  [AddCommGroup P'] [Module R P'] [Module S P'] [IsScalarTower R S P'] [Module.Finite S P']
  [Module.Flat S P']

/-- An {lean}`R`-linear map $`\psi : P \to P'` from a finite flat {lean}`R`-module to a finite flat
{lean}`S`-module whose image spans {lean}`P'`, and such that {lean}`P'` has at every maximal ideal
$`\mathfrak{m}` of {lean}`S` the rank of {lean}`P` at the prime below $`\mathfrak{m}`, exhibits
{lean}`P'` as the base change of {lean}`P` to {lean}`S`. -/
theorem IsBaseChange.of_span_range_eq_top_of_rankAtStalk_eq {ψ : P →ₗ[R] P'}
    (hψ : Submodule.span S (Set.range ψ) = ⊤)
    (hrank : ∀ (m : Ideal S) [m.IsMaximal], rankAtStalk P' ⟨m, inferInstance⟩ =
      rankAtStalk P (PrimeSpectrum.comap (algebraMap R S) ⟨m, inferInstance⟩)) :
    IsBaseChange S ψ := by
  refine IsBaseChange.iff_liftBaseChange_bijective.2 <|
    Module.bijective_of_surjective_of_rankAtStalk_eq ?_ fun m _ ↦ ?_
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hψ, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ x, by simp⟩
  · rw [rankAtStalk_baseChange, hrank]

/-- *Base change detected by stalk ranks.* For a finite flat {lean}`R`-module {lean}`P` and a finite
flat {lean}`S`-module {lean}`P'`, an {lean}`R`-linear map $`\psi : P \to P'` exhibits {lean}`P'` as
the base change of {lean}`P` to {lean}`S` exactly when its image spans {lean}`P'` and {lean}`P'` has
at every maximal ideal $`\mathfrak{m}` of {lean}`S` the rank of {lean}`P` at the prime below
$`\mathfrak{m}`. -/
theorem IsBaseChange.iff_span_range_eq_top_and_rankAtStalk_eq {ψ : P →ₗ[R] P'} :
    IsBaseChange S ψ ↔ Submodule.span S (Set.range ψ) = ⊤ ∧
      ∀ (m : Ideal S) [m.IsMaximal], rankAtStalk P' ⟨m, inferInstance⟩ =
        rankAtStalk P (PrimeSpectrum.comap (algebraMap R S) ⟨m, inferInstance⟩) :=
  ⟨fun h ↦ ⟨h.span_range_eq_top, fun _ _ ↦ rankAtStalk_isBaseChange h _⟩,
    fun h ↦ .of_span_range_eq_top_of_rankAtStalk_eq h.1 h.2⟩

end IsBaseChange

namespace LinearMap

variable {R S P P' M : Type*} [CommRing R] [CommRing S] {f : R →+* S}
  [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Flat R P]
  [AddCommGroup P'] [Module S P'] [Module.Finite S P'] [Module.Flat S P']
  [AddCommMonoid M] [Module S M]

/-- *Semilinear base change detected by stalk ranks.* Let {lean}`f : R →+* S` be a ring
homomorphism, {lean}`P` a finite flat {lean}`R`-module, {lean}`P'` a finite flat {lean}`S`-module
and {lean}`Ψ : P →ₛₗ[f] P'` an {lean}`f`-semilinear map whose image spans {lean}`P'`, such that
{lean}`P'` has at every maximal ideal $`\mathfrak{m}` of {lean}`S` the rank of {lean}`P` at
$`f^{-1}(\mathfrak{m})`. Then every {lean}`f`-semilinear map {lean}`g` out of {lean}`P` factors
uniquely as $`h \circ \Psi` with $`h` an {lean}`S`-linear map out of {lean}`P'`. -/
theorem existsUnique_comp_eq_of_rankAtStalk_eq (Ψ : P →ₛₗ[f] P')
    (hΨ : Submodule.span S (Set.range Ψ) = ⊤)
    (hrank : ∀ (m : Ideal S) [m.IsMaximal], rankAtStalk P' ⟨m, inferInstance⟩ =
      rankAtStalk P (PrimeSpectrum.comap f ⟨m, inferInstance⟩))
    (g : P →ₛₗ[f] M) : ∃! h : P' →ₗ[S] M, h ∘ₛₗ Ψ = g := by
  let : Algebra R S := f.toAlgebra
  let : Module R P' := Module.compHom P' f
  have : IsScalarTower R S P' := IsScalarTower.of_compHom R S P'
  have hbc : IsBaseChange S (Ψ.toLinearMapOfCompHom fun _ _ ↦ rfl) :=
    .of_span_range_eq_top_of_rankAtStalk_eq (by simpa using hΨ) hrank
  have : RingHomCompTriple (algebraMap R S) (RingHom.id S) f := ⟨rfl⟩
  refine ⟨hbc.liftₛₗ (RingHom.id S) g, LinearMap.ext fun x ↦ ?_, fun h hh ↦ ?_⟩
  · simpa using hbc.liftₛₗ_apply (RingHom.id S) g x
  · exact (hbc.eq_liftₛₗ_iff (RingHom.id S) g h).2 fun x ↦ by simpa using LinearMap.congr_fun hh x

end LinearMap
