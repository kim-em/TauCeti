/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.Localization.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Normal rings under isomorphisms and localization

A ring $`R` is _normal_ when its localization at every prime is an integrally closed domain (Stacks,
Definition 10.37.11 (00GV)); this is the condition
{lean}`∀ {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime], IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)`,
which
{name (scope := "TauCeti.AlgebraicGeometry.Scheme.Normal")}`TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff_forall_localization`
identifies with the normality of $`\operatorname{Spec} R`. This file shows that integrally closed
domains are normal and that normality is preserved by localization and by ring isomorphisms, and by
localizing the first factor of a tensor product. No Noetherian hypothesis is made.

## Main results

* {forward}`Localization.AtPrime.isIntegrallyClosed`: the localization of an integrally closed
  domain at a prime is integrally closed.
* {forward}`IsLocalization.forall_isDomain_and_isIntegrallyClosed`: a localization of a normal ring
  is normal (Stacks, Lemma 10.37.13 (030B)).
* {forward}`RingEquiv.forall_isDomain_and_isIntegrallyClosed`: normality is invariant under ring
  isomorphisms.
* {forward}`TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed`: an integrally
  closed domain is a normal ring.
* {forward}`TauCeti.forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isLocalization`: if $`C`
  is a localization of the $`k`-algebra $`A` and $`A \otimes_{k} B` is a normal ring, then so is
  $`C \otimes_{k} B`.

## References

* [Stacks Project, Definition 10.37.11](https://stacks.math.columbia.edu/tag/00GV) and
  [Lemma 10.37.13](https://stacks.math.columbia.edu/tag/030B).
-/

public section

/-- *Localizations at primes of an integrally closed domain are integrally closed.* -/
instance Localization.AtPrime.isIntegrallyClosed {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] (p : Ideal R) [p.IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime p) :=
  isIntegrallyClosed_of_isLocalization _ _ p.primeCompl_le_nonZeroDivisors

/-- *A localization of a normal ring is normal.* If every localization of {lean}`R` at a prime is an
integrally closed domain, then so is every localization at a prime of a localization {lean}`S` of
{lean}`R`: it is a localization of {lean}`R` at a prime. Stacks, Lemma 10.37.13 (030B). -/
@[stacks 030B]
theorem IsLocalization.forall_isDomain_and_isIntegrallyClosed {R : Type*} [CommRing R]
    (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
    (Localization.AtPrime q) q
  let e : Localization.AtPrime (q.under R) ≃+* Localization.AtPrime q :=
    (IsLocalization.algEquiv (q.under R).primeCompl _ (Localization.AtPrime q)).toRingEquiv
  obtain ⟨_, _⟩ := hR (q.under R)
  exact ⟨e.symm.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e⟩

/-- *Normality is invariant under ring isomorphisms.* If every localization of {lean}`R` at a prime
is an integrally closed domain and {lean}`R ≃+* S`, then so is every localization of {lean}`S` at a
prime: along {lean}`e`, the ring {lean}`S` is a localization of {lean}`R` at the trivial submonoid.
-/
theorem RingEquiv.forall_isDomain_and_isIntegrallyClosed {R S : Type*} [CommRing R]
    [CommRing S] (e : R ≃+* S)
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal S) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let := e.toRingHom.toAlgebra
  have : IsLocalization (⊥ : Submonoid R) R := IsLocalization.self bot_le
  have : IsLocalization (⊥ : Submonoid R) S :=
    IsLocalization.isLocalization_of_algEquiv ⊥ (AlgEquiv.ofCommutes (e := e) fun _ ↦ rfl)
  exact IsLocalization.forall_isDomain_and_isIntegrallyClosed ⊥ S hR q

namespace TauCeti

open scoped TensorProduct

/-- *An integrally closed domain is normal*: every localization at a prime of an integrally
closed domain {lean}`R` is an integrally closed domain. -/
theorem forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed (R : Type*) [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] (p : Ideal R) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) :=
  ⟨inferInstance, inferInstance⟩

/-- *Localization of the first factor preserves normality of a tensor product.* Let {lean}`C` be a
localization of the {lean}`k`-algebra {lean}`A` at {lean}`M`. If the localizations at primes of
$`A \otimes_{k} B` are integrally closed domains, then so are those of $`C \otimes_{k} B`, which is
the localization of $`A \otimes_{k} B` at the image of {lean}`M`. -/
theorem forall_isDomain_and_isIntegrallyClosed_tensorProduct_of_isLocalization {k A B : Type*}
    [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (M : Submonoid A)
    (C : Type*) [CommRing C] [Algebra k C] [Algebra A C] [IsScalarTower k A C]
    [IsLocalization M C]
    (h : ∀ (p : Ideal (A ⊗[k] B)) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    (q : Ideal (C ⊗[k] B)) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let φ : A ⊗[k] B →ₐ[k] C ⊗[k] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A C) (AlgHom.id k B)
  algebraize [φ.toRingHom]
  have := IsLocalization.tensorProduct_tensorProduct_of_algebraMap_eq k B M C rfl
  exact IsLocalization.forall_isDomain_and_isIntegrallyClosed
    (Algebra.algebraMapSubmonoid (A ⊗[k] B) M) (C ⊗[k] B) h q

end TauCeti
