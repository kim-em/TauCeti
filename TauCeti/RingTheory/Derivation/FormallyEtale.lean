/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivations along formally étale extensions

Let $`R \to S \to T` be a tower of commutative rings and $`N` a $`T`-module. If $`T` is formally
unramified over $`S`, an $`R`-derivation $`T \to N` is determined by its values on the image of
$`S`: the difference of two such derivations agreeing on $`S` is an $`S`-derivation, hence factors
through $`\Omega[T/S]`, which vanishes. If $`T` is formally étale over $`S`, every $`R`-derivation
$`S \to N` extends to an $`R`-derivation $`T \to N`: the canonical isomorphism
$`T \otimes_S \Omega[S/R] \simeq \Omega[T/R]`
({name}`KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`) turns the $`S`-linear map
$`\Omega[S/R] \to N` classifying the derivation into a $`T`-linear map $`\Omega[T/R] \to N`.

The motivating case is a finite separable field extension $`T/S`, which is formally étale by
{name (scope := "Mathlib.RingTheory.Etale.Field")}`Algebra.FormallyEtale.of_isSeparable`: every
derivation of $`S` extends uniquely to $`T`, in every characteristic. Mathlib's
{name (scope := "Mathlib.FieldTheory.Differential.Basic")}`Differential.uniqueDifferentialAlgebraFiniteDimensional`
gives this for finite extensions of differential fields of characteristic zero, by a primitive
element; here the base and extension are arbitrary commutative rings and the derivations are
module-valued.

## Main declarations

* {forward}`Derivation.eq_of_formallyUnramified`: two derivations of a formally unramified extension
  agreeing on the base are equal;
* {forward}`Derivation.apply_algHom_eq_of_formallyUnramified`: an $`S`-algebra map out of a formally
  unramified $`S`-algebra intertwines compatible derivations;
* {forward}`Derivation.extendOfFormallyEtale`: the extension of a derivation to a formally étale
  extension, with {forward}`Derivation.extendOfFormallyEtale_algebraMap` stating that it extends and
  {forward}`Derivation.extendOfFormallyEtale_algHom_apply` stating its naturality.
-/

public section

namespace Derivation

section Unramified

variable {R S T N : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R T] [Algebra S T]
  [AddCommGroup N] [Module T N] [Module R N]

/-- *Derivations of a formally unramified extension are determined on the base.* If {lean}`T` is
formally unramified over {lean}`S`, two {lean}`R`-derivations $`T \to N` that agree on the image of
{lean}`S` are equal. -/
theorem eq_of_formallyUnramified [Algebra.FormallyUnramified S T] {δ₁ δ₂ : Derivation R T N}
    (h : ∀ s : S, δ₁ (algebraMap S T s) = δ₂ (algebraMap S T s)) : δ₁ = δ₂ := by
  let : Module S N := Module.compHom N (algebraMap S T)
  have : IsScalarTower S T N := ⟨fun s t n ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have hS (s : S) (x : T) : (δ₁ - δ₂) (s • x) = s • (δ₁ - δ₂) x := by
    rw [Algebra.smul_def, leibniz, sub_apply _ _ (algebraMap S T s), h, sub_self,
      smul_zero, add_zero, algebraMap_smul]
  -- The difference vanishes on `S`, so it is an `S`-derivation, which factors through
  -- `Ω[T⁄S] = 0`.
  let δ : Derivation S T N :=
    { toFun := δ₁ - δ₂
      map_add' := map_add (δ₁ - δ₂)
      map_smul' := hS
      map_one_eq_zero' := (δ₁ - δ₂).map_one_eq_zero
      leibniz' := (δ₁ - δ₂).leibniz }
  have hδ (x : T) : δ x = 0 := by
    rw [← δ.liftKaehlerDifferential_comp_D, Subsingleton.elim (KaehlerDifferential.D S T x) 0,
      map_zero]
  ext x
  -- `δ x` is `δ₁ x - δ₂ x` by construction of `δ`.
  exact sub_eq_zero.mp (hδ x)

/-- *Algebra homomorphisms intertwine derivations of formally unramified extensions.* If {lean}`M`
is formally unramified over {lean}`S`, any {lean}`S`-algebra homomorphism {lean}`φ : M →ₐ[S] L`
intertwines {lean}`R`-derivations $`\delta_1 : M \to M` and $`\delta_2 : L \to L` that agree through
{lean}`φ` on the image of {lean}`S`. -/
theorem algHom_apply_of_formallyUnramified
    {R S M L : Type*} [CommRing R] [CommRing S] [CommRing M] [CommRing L]
    [Algebra R S] [Algebra R M] [Algebra S M] [IsScalarTower R S M]
    [Algebra R L] [Algebra S L] [IsScalarTower R S L] [Algebra.FormallyUnramified S M]
    (δ₁ : Derivation R M M) {δ₂ : Derivation R L L} (φ : M →ₐ[S] L)
    (h : ∀ s : S, φ (δ₁ (algebraMap S M s)) = δ₂ (algebraMap S L s)) (x : M) :
    φ (δ₁ x) = δ₂ (φ x) := by
  let : Algebra M L := φ.toRingHom.toAlgebra
  have : IsScalarTower S M L := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : IsScalarTower R M L := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R S M, IsScalarTower.algebraMap_apply R S L,
      ← IsScalarTower.algebraMap_apply S M L]
  have hδ : (Algebra.linearMap M L).compDer δ₁ = δ₂.compAlgebraMap M :=
    eq_of_formallyUnramified (S := S) fun s ↦ by
      simp [RingHom.algebraMap_toAlgebra, h, φ.commutes]
  exact congr($hδ x)

end Unramified

section ApplyAlgHom

variable {R R' S T T' : Type*} [CommSemiring R] [CommSemiring R'] [CommRing S] [CommRing T]
  [CommRing T'] [Algebra R T] [Algebra R' T'] [Algebra S T]
  [Algebra S T'] [Algebra.FormallyUnramified S T]

/-- An {lean}`S`-algebra homomorphism out of a formally unramified {lean}`S`-algebra intertwines
derivations that are compatible on {lean}`S`. -/
theorem apply_algHom_eq_of_formallyUnramified (φ : T →ₐ[S] T')
    {δ : Derivation R T T} {δ' : Derivation R' T' T'}
    (h : ∀ s : S, δ' (algebraMap S T' s) = φ (δ (algebraMap S T s))) (t : T) :
    δ' (φ t) = φ (δ t) := by
  let _ : Algebra T T' := φ.toRingHom.toAlgebra
  let d₁ : Derivation ℤ T T' := (δ'.restrictScalars ℤ).compAlgebraMap T
  let d₂ : Derivation ℤ T T' := (Algebra.linearMap T T').compDer (δ.restrictScalars ℤ)
  have hd : d₁ = d₂ := eq_of_formallyUnramified (S := S) fun s ↦ by
    simpa [d₁, d₂, RingHom.algebraMap_toAlgebra] using (congrArg δ' (φ.commutes s)).trans (h s)
  exact congr($hd t)

/-- In a scalar tower $`S \to T \to T'` with $`T/S` formally unramified, derivations of {lean}`T`
and {lean}`T'` that are compatible on {lean}`S` remain compatible along $`T \to T'`. -/
theorem apply_algebraMap_eq_of_formallyUnramified [Algebra T T'] [IsScalarTower S T T']
    {δ : Derivation R T T} {δ' : Derivation R' T' T'}
    (h : ∀ s : S, δ' (algebraMap S T' s) = algebraMap T T' (δ (algebraMap S T s))) (t : T) :
    δ' (algebraMap T T' t) = algebraMap T T' (δ t) :=
  apply_algHom_eq_of_formallyUnramified (IsScalarTower.toAlgHom S T T') h t

end ApplyAlgHom

section Etale

variable {R S T N : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [AddCommGroup N] [Module T N] [Module R N] [Module S N]
  [IsScalarTower S T N] [IsScalarTower R S N] [Algebra.FormallyEtale S T]

variable (T) in
/-- The extension of an {lean}`R`-derivation $`D : S \to N` to an {lean}`R`-derivation of a formally
étale {lean}`S`-algebra {lean}`T`, for {lean}`N` a {lean}`T`-module. It is the {lean}`T`-linear
extension of the map {lean}`Ω[S⁄R] → N` classifying {lean}`D` along
$`T \otimes_S \Omega[S/R] \simeq \Omega[T/R]`. By {name}`Derivation.eq_of_formallyUnramified` it is
the only derivation of {lean}`T` agreeing with {lean}`D` on {lean}`S`. -/
noncomputable def extendOfFormallyEtale (D : Derivation R S N) : Derivation R T N :=
  haveI := IsScalarTower.to₁₃₄ R S T N
  (D.liftKaehlerDifferential.liftBaseChange T ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap).compDer
    (KaehlerDifferential.D R T)

/-- The extension of {lean}`D` to the formally étale extension {lean}`T` agrees with {lean}`D` on
the image of {lean}`S`. -/
@[simp]
theorem extendOfFormallyEtale_algebraMap (D : Derivation R S N) (s : S) :
    D.extendOfFormallyEtale T (algebraMap S T s) = D s := by
  simp [extendOfFormallyEtale,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- The extension of {lean}`D` to {lean}`T` is the unique derivation of {lean}`T` agreeing with
{lean}`D` on {lean}`S`. -/
theorem eq_extendOfFormallyEtale (D : Derivation R S N) {δ : Derivation R T N}
    (h : ∀ s : S, δ (algebraMap S T s) = D s) : δ = D.extendOfFormallyEtale T :=
  eq_of_formallyUnramified fun s ↦ by rw [h, extendOfFormallyEtale_algebraMap]

/-- Extending a self-derivation of {lean}`S` along formally étale {lean}`S`-algebras is natural with
respect to {lean}`S`-algebra homomorphisms. -/
theorem extendOfFormallyEtale_algHom_apply
    {T' : Type*} [CommRing T'] [Algebra R T'] [Algebra S T'] [IsScalarTower R S T']
    [Algebra.FormallyEtale S T'] (D : Derivation R S S) (φ : T →ₐ[S] T') (t : T) :
    ((Algebra.linearMap S T').compDer D).extendOfFormallyEtale T' (φ t) =
      φ (((Algebra.linearMap S T).compDer D).extendOfFormallyEtale T t) :=
  apply_algHom_eq_of_formallyUnramified φ (fun s ↦ by simp) t

end Etale

end Derivation
