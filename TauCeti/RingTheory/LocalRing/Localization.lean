/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Localization at the maximal ideal of a local ring and at its preimages, and local lifts

Every element of a local ring $`S` outside its maximal ideal is a unit, so the localization of $`S`
at its maximal ideal inverts only units and is $`S` itself (Mathlib {name}`IsLocalization.atUnits`).
This file names that equivalence, as an isomorphism of $`R`-algebras for any $`R`-algebra structure
on $`S`, so that statements about {name}`Localization.AtPrime` at
{name (full := IsLocalRing.maximalIdeal)}`maximalIdeal` $`S` transfer to $`S` along a single map.

More generally, if a prime ideal $`q` of an $`R`-algebra $`S` lies over the maximal ideal of a local
ring $`R`, then the algebra map from $`R` to any localization of $`S` at $`q` is local. Likewise, a
ring homomorphism $`f \colon A \to R` to a local ring extends to a local homomorphism from any
localization of $`A` at the preimage $`f^{-1}(\mathfrak{m}_R)`. Hence an element whose image under
$`f` lies outside $`\mathfrak{m}_R^n` stays outside the $`n`-th power of the maximal ideal of that
localization. For $`f` the constant coefficient map of a polynomial ring over $`R`, this says that a
polynomial whose constant coefficient lies outside $`\mathfrak{m}_R^2` does not lie in the square of
the maximal ideal of the polynomial ring localized at $`(\mathfrak{m}_R, X_i)`.

A ring homomorphism $`\psi \colon R \to T` to a local ring which inverts the complement of a
prime $`p` and maps $`p` into the maximal ideal lifts to a local homomorphism from the localization
of $`R` at $`p`. For instance, a homomorphism to a field factors locally through the localization
at its kernel.

## Main results

* {forward}`IsLocalRing.algEquivLocalizationAtMaximalIdeal` applied to $`R` and $`S`: the
  $`R`-algebra isomorphism from a local ring $`S` to its localization at its maximal ideal.
* {forward}`IsLocalization.AtPrime.isLocalHom_lift`: the lift of a homomorphism to a local ring
  along the localization at a prime mapped into the maximal ideal is local.
* {forward}`IsLocalization.AtPrime.exists_algebra_isScalarTower_isLocalHom`: a field $`R`-algebra
  whose structure map has kernel $`p` is a local algebra over the localization of $`R` at $`p`.
* {forward}`IsLocalization.AtPrime.isLocalHom_algebraMap_of_liesOver` and
  {forward}`Localization.AtPrime.isLocalHom_algebraMap_of_liesOver`: if $`q` lies over
  $`\operatorname{maximalIdeal}(R)`, the algebra map from $`R` to a localization at $`q` is local.
* {forward}`TauCeti.algebraMap_notMem_maximalIdeal_pow`: an element whose image under $`f` (a ring
  homomorphism from $`A` to $`R`) is not in $`\mathfrak{m}_R^n` does not lie in the $`n`-th power of
  the maximal ideal of a localization of $`A` at $`f^{-1}(\mathfrak{m}_R)`.
-/

public section

namespace IsLocalRing

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] [IsLocalRing S]

/-- A local {lean}`R`-algebra {lean}`S` is isomorphic, as an {lean}`R`-algebra, to its localization
at its maximal ideal: that localization inverts only units. -/
noncomputable def algEquivLocalizationAtMaximalIdeal :
    S ≃ₐ[R] Localization.AtPrime (maximalIdeal S) :=
  (IsLocalization.atUnits S (maximalIdeal S).primeCompl
    fun _ hx ↦ notMem_maximalIdeal.mp hx).restrictScalars R

/-- The local-ring equivalence maps an element to its image in the localization. -/
@[simp]
theorem algEquivLocalizationAtMaximalIdeal_apply (s : S) :
    algEquivLocalizationAtMaximalIdeal R S s =
      algebraMap S (Localization.AtPrime (maximalIdeal S)) s := by
  simpa only [algEquivLocalizationAtMaximalIdeal, AlgEquiv.restrictScalars_apply,
    Algebra.algebraMap_self_apply] using
    (IsLocalization.atUnits S (maximalIdeal S).primeCompl
      fun _ hx ↦ notMem_maximalIdeal.mp hx).commutes s

end IsLocalRing

namespace IsLocalization.AtPrime

open IsLocalRing

variable {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T] [Algebra R S]
  [IsLocalRing T] (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime S p]

/-- Let {lean}`ψ : R →+* T` be a homomorphism to a local ring which inverts the complement of a
prime {lean}`p` and maps {lean}`p` into the maximal ideal. Its lift to the localization {lean}`S` of
{lean}`R` at {lean}`p` is a local homomorphism. For {lean}`T` a field, {lean}`p` can be the kernel
of {lean}`ψ`. -/
theorem isLocalHom_lift {ψ : R →+* T} (hψ : ∀ y : p.primeCompl, IsUnit (ψ y))
    (hp : p ≤ (maximalIdeal T).comap ψ) : IsLocalHom (IsLocalization.lift hψ : S →+* T) := by
  have := isLocalRing S p
  -- The maximal ideal of `S` is generated by `p`, which the lift sends to `ψ(p) ⊆ 𝔪_T`.
  refine ((local_hom_tfae _).out 1 3).mpr ?_
  rw [← map_eq_maximalIdeal p S, Ideal.map_map, IsLocalization.lift_comp]
  exact Ideal.map_le_iff_le_comap.mpr hp

/-- Let {lean}`F` be a field {lean}`R`-algebra whose structure map has kernel the prime {lean}`p`.
Then {lean}`F` is an algebra over the localization {lean}`S` of {lean}`R` at {lean}`p`, compatibly
with its {lean}`R`-algebra structure, and the structure map {lean}`S →+* F` is local. -/
theorem exists_algebra_isScalarTower_isLocalHom (F : Type*) [Field F] [Algebra R F]
    (hp : RingHom.ker (algebraMap R F) = p) :
    ∃ _ : Algebra S F, IsScalarTower R S F ∧ IsLocalHom (algebraMap S F) := by
  subst hp
  -- The structure map inverts the complement of its kernel, so it lifts to `S`.
  have hunit (s : (RingHom.ker (algebraMap R F)).primeCompl) : IsUnit (algebraMap R F s) :=
    isUnit_iff_ne_zero.mpr fun hs ↦ s.property (RingHom.mem_ker.mpr hs)
  let : Algebra S F := (IsLocalization.lift hunit).toAlgebra
  exact ⟨this, .of_algebraMap_eq fun r ↦ (IsLocalization.lift_eq hunit r).symm,
    isLocalHom_lift _ hunit fun r hr ↦ by simp [RingHom.mem_ker.mp hr]⟩

/-- If {lean}`q` is a prime ideal of an {lean}`R`-algebra {lean}`S` lying over the maximal ideal of
the local ring {lean}`R`, then the algebra map from {lean}`R` to any localization {lean}`T` of
{lean}`S` at {lean}`q` is local. -/
theorem isLocalHom_algebraMap_of_liesOver {R S T : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [IsLocalRing R] (q : Ideal S) [q.IsPrime] [IsLocalization.AtPrime T q]
    [q.LiesOver (maximalIdeal R)] :
    IsLocalHom (algebraMap R T) := by
  have := isLocalRing T q
  -- `𝔪_T` lies over `q`, which lies over `𝔪_R`.
  refine ((local_hom_tfae _).out 1 5).mpr ?_
  rw [← Ideal.under_def, ← Ideal.under_under (B := S), under_maximalIdeal T q,
    ← q.over_def (maximalIdeal R)]

end IsLocalization.AtPrime

namespace Localization.AtPrime

/-- If {lean}`q` is a prime ideal of an {lean}`R`-algebra {lean}`S` lying over the maximal ideal of
the local ring {lean}`R`, then {lean}`algebraMap R (Localization.AtPrime q)` is a local
homomorphism. -/
theorem isLocalHom_algebraMap_of_liesOver {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [IsLocalRing R] (q : Ideal S) [q.IsPrime]
    [q.LiesOver (IsLocalRing.maximalIdeal R)] :
    IsLocalHom (algebraMap R (Localization.AtPrime q)) :=
  IsLocalization.AtPrime.isLocalHom_algebraMap_of_liesOver q

end Localization.AtPrime

namespace TauCeti

open _root_.IsLocalRing Ideal

variable {A R : Type*} [CommSemiring A] [CommSemiring R] [IsLocalRing R]

/-- Let {lean}`f : A →+* R` be a ring homomorphism to a local ring. An element of {lean}`A` whose
image under {lean}`f` is not in $`\mathfrak{m}_R^n` does not lie in the {lean}`n`-th power of the
maximal ideal of a localization {lean}`L` of {lean}`A` at $`f^{-1}(\mathfrak{m}_R)`: {lean}`f`
extends to a local homomorphism {lean}`L →+* R`. -/
theorem algebraMap_notMem_maximalIdeal_pow {L : Type*} [CommSemiring L] [Algebra A L]
    {f : A →+* R} [IsLocalization.AtPrime L ((maximalIdeal R).comap f)] [IsLocalRing L]
    {n : ℕ} {a : A} (ha : f a ∉ maximalIdeal R ^ n) :
    algebraMap A L a ∉ maximalIdeal L ^ n := by
  have hf (s : ((maximalIdeal R).comap f).primeCompl) : IsUnit (f s) :=
    notMem_maximalIdeal.mp s.property
  -- The extension `L →+* R` of `f` is local, so it maps `𝔪_Lⁿ` into `𝔪_Rⁿ`.
  have := IsLocalization.AtPrime.isLocalHom_lift (S := L) _ hf le_rfl
  refine fun h ↦ ha ?_
  rw [← IsLocalization.lift_eq (S := L) hf a]
  exact le_comap_pow _ n (maximalIdeal_comap (IsLocalization.lift (S := L) hf) ▸ h)

end TauCeti
