/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Localization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Unramifiedness transports along isomorphisms of algebras and rings

{name}`Algebra.IsUnramifiedAt` applied to $`R` and $`q` says that the localization of the ambient
algebra at $`q` is formally unramified over $`R`. An isomorphism $`\psi` from $`A` to $`B` of
$`R`-algebras matches the prime complement of $`q` with that of $`\operatorname{comap}_{\psi}(q)`,
so it induces an isomorphism of the two localizations over $`R` and unramifiedness at $`q` is
equivalent to unramifiedness at $`\operatorname{comap}_{\psi}(q)`. Since $`\psi` also matches the
primes of $`A` and $`B` above a given ideal of $`R`, an ideal of $`R` is unramified in $`A` exactly
when it is unramified in $`B`.

More generally, a commuting square of ring equivalences
$`(e_1 : R_1 \simeq_{+*} R_2,\ e_2 : A_1 \simeq_{+*} A_2)` transports formal unramifiedness
({forward}`Algebra.FormallyUnramified.of_equiv_equiv`) and hence unramifiedness at corresponding
primes ({forward}`RingEquiv.isUnramifiedAt_iff_of_eq_comap`) and across the height-one spectra
({forward}`RingEquiv.forall_heightOneSpectrum_isUnramifiedAt_iff`), allowing the base ring to vary
by an isomorphism as well.

## Main results

* {forward}`AlgEquiv.isUnramifiedAt_iff_of_eq_comap`: $`A` is unramified over $`R` at a prime equal
  to $`\operatorname{comap}_{\psi}(q)` if and only if $`B` is unramified over $`R` at $`q`.
* {forward}`AlgEquiv.isUnramifiedIn_iff`: an ideal of $`R` is unramified in $`A` if and only if it
  is unramified in $`B`.
* {forward}`Algebra.FormallyUnramified.of_equiv_equiv`,
  {forward}`Algebra.FormallyUnramified.iff_of_equiv_equiv`: formal unramifiedness transports across
  a commuting square of ring equivalences.
* {forward}`RingEquiv.isUnramifiedAt_iff_of_eq_comap`: $`A_1` is unramified over $`R_1` at a prime
  equal to $`\operatorname{comap}_{e_2}(q)` if and only if $`A_2` is unramified over $`R_2` at $`q`.
* {forward}`RingEquiv.forall_heightOneSpectrum_isUnramifiedAt_iff`: unramifiedness at every
  height-one prime is invariant under a commuting square of ring equivalences.
-/

public section

namespace AlgEquiv

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- *Unramifiedness transports along an isomorphism of {lean}`R`-algebras.* For a prime {lean}`q` of
{lean}`B`, {lean}`A` is unramified over {lean}`R` at the corresponding prime
$`\operatorname{comap}_{\psi}(q)` if and only if {lean}`B` is unramified over {lean}`R` at
{lean}`q`, stated for any prime {lean}`p` of {lean}`A` equal to $`\operatorname{comap}_{\psi}(q)`.
-/
theorem isUnramifiedAt_iff_of_eq_comap (ψ : A ≃ₐ[R] B) {q : Ideal B} [q.IsPrime]
    {p : Ideal A} [p.IsPrime] (hp : p = q.comap (ψ : A →+* B)) :
    Algebra.IsUnramifiedAt R p ↔ Algebra.IsUnramifiedAt R q := by
  -- The transported prime is the parameter `p` with the equation `hp`, not the term `q.comap ψ`
  -- itself: `Algebra.IsUnramifiedAt` takes the primality of its ideal as an instance argument, so
  -- `rw` cannot turn a statement about `q.comap ψ` into one about `p`, while `subst` can.
  subst hp
  exact Algebra.FormallyUnramified.iff_of_equiv (IsLocalization.algEquivOfAlgEquiv
    (Localization.AtPrime (q.comap (ψ : A →+* B))) (Localization.AtPrime q) ψ
      (Ideal.map_primeCompl_comap_of_surjective (ψ : A →+* B) ψ.surjective q))

/-- One direction of {forward}`AlgEquiv.isUnramifiedIn_iff`: the primes of {lean}`B` above {lean}`p`
are the images of the primes of {lean}`A` above {lean}`p`. -/
private theorem isUnramifiedIn_of_isUnramifiedIn (ψ : A ≃ₐ[R] B) {p : Ideal R}
    (h : Algebra.IsUnramifiedIn A p) : Algebra.IsUnramifiedIn B p := fun Q _ _ ↦ by
  have : (Q.map (ψ.symm : B →+* A)).IsPrime := Ideal.map_isPrime_of_equiv ψ.symm.toRingEquiv
  exact (ψ.isUnramifiedAt_iff_of_eq_comap (Ideal.map_symm ψ.toRingEquiv)).1
    (h (Q.map (ψ.symm : B →+* A)) inferInstance inferInstance)

/-- *Unramifiedness in an algebra transports along an isomorphism of {lean}`R`-algebras.* An ideal
{lean}`p` of {lean}`R` is unramified in {lean}`A` if and only if it is unramified in {lean}`B`. -/
theorem isUnramifiedIn_iff (ψ : A ≃ₐ[R] B) (p : Ideal R) :
    Algebra.IsUnramifiedIn A p ↔ Algebra.IsUnramifiedIn B p :=
  ⟨isUnramifiedIn_of_isUnramifiedIn ψ, isUnramifiedIn_of_isUnramifiedIn ψ.symm⟩

end AlgEquiv

namespace Algebra.FormallyUnramified

variable {R₁ A₁ R₂ A₂ : Type*} [CommRing R₁] [CommRing A₁] [Algebra R₁ A₁]
  [CommRing R₂] [CommRing A₂] [Algebra R₂ A₂]

/-- *Formal unramifiedness transports across compatible ring equivalences.* -/
theorem of_equiv_equiv [Algebra.FormallyUnramified R₁ A₁] (e₁ : R₁ ≃+* R₂) (e₂ : A₁ ≃+* A₂)
    (he : (algebraMap R₂ A₂).comp (e₁ : R₁ →+* R₂) = (e₂ : A₁ →+* A₂).comp (algebraMap R₁ A₁)) :
    Algebra.FormallyUnramified R₂ A₂ := by
  let _ : Algebra R₁ R₂ := (e₁ : R₁ →+* R₂).toAlgebra
  let _ : Algebra R₁ A₂ := ((algebraMap R₂ A₂).comp (e₁ : R₁ →+* R₂)).toAlgebra
  have : IsScalarTower R₁ R₂ A₂ := IsScalarTower.of_algebraMap_eq' rfl
  let φ : A₁ →ₐ[R₁] A₂ :=
    { (e₂ : A₁ →+* A₂) with commutes' r := (RingHom.congr_fun he r).symm }
  have : Algebra.FormallyUnramified R₁ A₂ := .of_surjective φ e₂.surjective
  exact .of_restrictScalars R₁ R₂ A₂

/-- *Formal unramifiedness is invariant under compatible ring equivalences.* -/
theorem iff_of_equiv_equiv (e₁ : R₁ ≃+* R₂) (e₂ : A₁ ≃+* A₂)
    (he : (algebraMap R₂ A₂).comp (e₁ : R₁ →+* R₂) = (e₂ : A₁ →+* A₂).comp (algebraMap R₁ A₁)) :
    Algebra.FormallyUnramified R₁ A₁ ↔ Algebra.FormallyUnramified R₂ A₂ :=
  ⟨fun _ ↦ of_equiv_equiv e₁ e₂ he,
    fun _ ↦ of_equiv_equiv e₁.symm e₂.symm <| RingHom.ext fun x ↦
      e₂.eq_symm_apply.mpr <| by simpa using (RingHom.congr_fun he (e₁.symm x)).symm⟩

end Algebra.FormallyUnramified

namespace RingEquiv

open IsDedekindDomain

variable {R₁ A₁ R₂ A₂ : Type*} [CommRing R₁] [CommRing A₁] [Algebra R₁ A₁]
  [CommRing R₂] [CommRing A₂] [Algebra R₂ A₂]

/-- *Unramifiedness at a prime transports across compatible ring equivalences.* -/
theorem isUnramifiedAt_iff_of_eq_comap (e₁ : R₁ ≃+* R₂) (e₂ : A₁ ≃+* A₂)
    (he : (algebraMap R₂ A₂).comp (e₁ : R₁ →+* R₂) = (e₂ : A₁ →+* A₂).comp (algebraMap R₁ A₁))
    {q : Ideal A₂} [q.IsPrime] {p : Ideal A₁} [p.IsPrime] (hp : p = q.comap (e₂ : A₁ →+* A₂)) :
    Algebra.IsUnramifiedAt R₁ p ↔ Algebra.IsUnramifiedAt R₂ q := by
  subst hp
  let eLoc : Localization.AtPrime (q.comap (e₂ : A₁ →+* A₂)) ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (q.comap (e₂ : A₁ →+* A₂)))
      (Localization.AtPrime q) e₂ (e₂.map_primeCompl_comap_eq q)
  refine Algebra.FormallyUnramified.iff_of_equiv_equiv e₁ eLoc (RingHom.ext fun r ↦ ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply,
    IsScalarTower.algebraMap_apply R₁ A₁ (Localization.AtPrime (q.comap (e₂ : A₁ →+* A₂))),
    IsScalarTower.algebraMap_apply R₂ A₂ (Localization.AtPrime q)]
  exact (congrArg (algebraMap A₂ (Localization.AtPrime q)) (RingHom.congr_fun he r)).trans
    (IsLocalization.ringEquivOfRingEquiv_eq _ (algebraMap R₁ A₁ r)).symm

/-- *Unramifiedness at every height-one prime transports across compatible ring equivalences.* -/
theorem forall_heightOneSpectrum_isUnramifiedAt_iff (e₁ : R₁ ≃+* R₂) (e₂ : A₁ ≃+* A₂)
    (he : (algebraMap R₂ A₂).comp (e₁ : R₁ →+* R₂) = (e₂ : A₁ →+* A₂).comp (algebraMap R₁ A₁)) :
    (∀ w : HeightOneSpectrum A₁, Algebra.IsUnramifiedAt R₁ w.asIdeal) ↔
      ∀ w : HeightOneSpectrum A₂, Algebra.IsUnramifiedAt R₂ w.asIdeal :=
  (HeightOneSpectrum.equivOfRingEquiv e₂).forall_congr' fun _ ↦
    isUnramifiedAt_iff_of_eq_comap e₁ e₂ he rfl

end RingEquiv
