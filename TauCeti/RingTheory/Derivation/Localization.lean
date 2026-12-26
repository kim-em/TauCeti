/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Localization.Module
public import TauCeti.RingTheory.Derivation.DerivationIdeal
import TauCeti.RingTheory.Derivation.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivations of a localization

Let $`T` be a localization of a commutative ring $`A` at a submonoid $`S`, and let $`N` be a
$`T`-module. Every $`R`-derivation $`A \to N` extends uniquely to an $`R`-derivation $`T \to N`, by
the quotient rule $`D (a / s) = (s \cdot D a - a \cdot D s) / s^2`.

Uniqueness is elementary: if $`t \cdot s = a` in $`T` with $`s \in S`, the Leibniz rule gives
$`s \cdot D t = D a - t \cdot D s`, and $`s` acts invertibly on $`N`. The uniqueness statement only
needs commutative semirings, left cancellative addition in $`N`, and a multiplicative action of
$`T`. Existence goes through Kähler differentials: $`\Omega[T/R]` is the localization of
$`\Omega[A/R]` at $`S` ({name}`KaehlerDifferential.isLocalizedModule_map`), so the $`A`-linear map
$`\Omega[A/R] \to N` classifying a derivation of $`A` extends to a $`T`-linear map
$`\Omega[T/R] \to N`.

Extending global derivations unconditionally shows that the pushforward of a derivative ideal into
a localization is contained in the derivative ideal of the pushforward
({forward}`Ideal.map_derivativeIdeal_le`), with no finiteness hypothesis.

Conversely, when $`\Omega[R/k]` is finitely presented over $`R`, for any $`k`-derivation $`D` of a
localization $`A` of $`R` at $`S` there exist $`s \in S` and a global $`k`-derivation $`\delta` of
$`R` such that the extension of $`\delta` to $`A` equals
$`\operatorname{algebraMap}(R, A, s) \cdot D`: lifting the $`R`-linear map from $`\Omega[R/k]` to
$`A` via {name}`Module.FinitePresentation.exists_lift_of_isLocalizedModule` produces an $`R`-linear
map from $`\Omega[R/k]` to $`R` matching $`s \cdot D` on $`R`, and uniqueness on localizations
({forward}`IsLocalization.eq_of_leibniz`) identifies the extension of $`\delta` with
$`\operatorname{algebraMap}(R, A, s) \cdot D` on $`A`. Under the same finite-presentation hypothesis
on $`\Omega[R/k]`, taking derivative ideals therefore commutes with localization
({forward}`Ideal.map_derivativeIdeal`).

## Main declarations

* {forward}`IsLocalization.eq_of_leibniz`: two maps $`T \to N` satisfying the Leibniz rule and
  agreeing on the image of $`A` are equal;
* {forward}`Derivation.extendOfIsLocalization`: the extension of a derivation of $`A` to $`T`, with
  {forward}`Derivation.extendOfIsLocalization_algebraMap` stating that it extends and
  {forward}`Derivation.extendOfIsLocalization_smul_apply` that it commutes with multiplication by
  $`A`;
* {forward}`Derivation.exists_extendOfIsLocalization_eq_smul`: when $`\Omega[R/k]` is finitely
  presented over $`R`, for every derivation $`D` of a localization $`A` of $`R`, there exist
  $`s \in S` and a global derivation $`\delta` of $`R` whose extension to $`A` equals
  $`\operatorname{algebraMap}(R, A, s) \cdot D`;
* {forward}`Ideal.map_derivativeIdeal_le`, {forward}`Ideal.map_derivativeIdeal`: unconditional
  inclusion and (under finite presentation of $`\Omega[R/k]` over $`R`, i.e.
  {name}`Module.FinitePresentation`) equality for derivative ideals under localization;
* {forward}`Derivation.algebraMap_notMem_maximalIdeal_sq`: if $`D f \notin Q` for a prime $`Q` of
  $`A`, then the image of $`f` in $`A_Q` does not lie in the square of its maximal ideal.
-/

public section

open scoped KaehlerDifferential

/-- Two maps from a localization {lean}`T` of a commutative semiring {lean}`A` to a type with left
cancellative addition and a multiplicative {lean}`T`-action that satisfy the Leibniz rule are equal
once they agree on the image of {lean}`A`. In particular a derivation of {lean}`T` is determined by
its values on {lean}`A`. -/
theorem IsLocalization.eq_of_leibniz {A T N : Type*} [CommSemiring A] [CommSemiring T]
    [Algebra A T] [Add N] [IsLeftCancelAdd N] [MulAction T N]
    (S : Submonoid A) [IsLocalization S T]
    {δ₁ δ₂ : T → N} (h₁ : ∀ x y, δ₁ (x * y) = x • δ₁ y + y • δ₁ x)
    (h₂ : ∀ x y, δ₂ (x * y) = x • δ₂ y + y • δ₂ x)
    (h : ∀ a : A, δ₁ (algebraMap A T a) = δ₂ (algebraMap A T a)) : δ₁ = δ₂ := by
  funext t
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj S t
  apply (IsLocalization.map_units T s).smul_left_cancel.mp
  have hm : t • δ₁ (algebraMap A T s) + algebraMap A T s • δ₁ t =
      t • δ₂ (algebraMap A T s) + algebraMap A T s • δ₂ t := by
    rw [← h₁, ← h₂, hs, h]
  exact add_left_cancel (by simpa only [h] using hm)

namespace Derivation

section Extend

variable {R A T N : Type*} [CommRing R] [CommRing A] [CommRing T] [Algebra R T] [Algebra A T]
  [AddCommGroup N] [Module T N] [Module R N] [Algebra R A] [IsScalarTower R A T] [Module A N]
  [IsScalarTower A T N] [IsScalarTower R A N]

/-- The extension of an {lean}`R`-derivation $`D : A \to N` to an {lean}`R`-derivation of the
localization {lean}`T` of {lean}`A` at {lean}`S`, for {lean}`N` a {lean}`T`-module. By
{name}`IsLocalization.eq_of_leibniz` it is the only derivation of {lean}`T` agreeing with {lean}`D`
on {lean}`A`. -/
noncomputable def extendOfIsLocalization (S : Submonoid A) [IsLocalization S T]
    (D : Derivation R A N) : Derivation R T N :=
  haveI := IsScalarTower.to₁₃₄ R A T N
  letI := isLocalizedModule_id S N T
  let f := IsLocalizedModule.lift S (KaehlerDifferential.map R R A T) D.liftKaehlerDifferential
    (IsLocalizedModule.map_units (LinearMap.id : N →ₗ[A] N))
  (f.extendScalarsOfIsLocalization S T).compDer (KaehlerDifferential.D R T)

/-- The extension of {lean}`D` to the localization {lean}`T` agrees with {lean}`D` on the image of
{lean}`A`. -/
@[simp]
theorem extendOfIsLocalization_algebraMap (S : Submonoid A) [IsLocalization S T]
    (D : Derivation R A N) (a : A) :
    D.extendOfIsLocalization S (algebraMap A T a) = D a := by
  simp only [extendOfIsLocalization, coe_comp, LinearMap.comp_apply, coeFn_coe]
  rw [← KaehlerDifferential.map_D R R A T]
  -- Keep the differential in the image of `map` so the localization lift simplifies.
  simp [-KaehlerDifferential.map_D]

/-- Extension of derivations to the localization {lean}`T` commutes with multiplication by elements
of {lean}`A`. -/
@[simp]
theorem extendOfIsLocalization_smul_apply (S : Submonoid A) [IsLocalization S T] (a : A)
    (D : Derivation R A N) (t : T) :
    (a • D).extendOfIsLocalization S t = algebraMap A T a • D.extendOfIsLocalization S t :=
  congrFun (IsLocalization.eq_of_leibniz (T := T) S
    (δ₁ := ⇑((a • D).extendOfIsLocalization (T := T) S))
    (δ₂ := fun t ↦ algebraMap A T a • D.extendOfIsLocalization (T := T) S t)
    (fun x y ↦ leibniz _ x y)
    (fun x y ↦ by rw [leibniz, smul_add, smul_comm _ x, smul_comm _ y])
    fun r ↦ by simp [algebraMap_smul]) t

/-- If a derivation {lean}`D` of {lean}`A` maps {lean}`f` outside the prime ideal {lean}`Q`, then
the image of {lean}`f` in the local ring $`A_Q` does not lie in the square of its maximal ideal. -/
theorem algebraMap_notMem_maximalIdeal_sq (D : Derivation R A A) {Q : Ideal A} [Q.IsPrime]
    {f : A} (hf : D f ∉ Q) :
    algebraMap A (Localization.AtPrime Q) f ∉
      IsLocalRing.maximalIdeal (Localization.AtPrime Q) ^ 2 := by
  -- the extension of `D` to `A_Q` maps the square of the maximal ideal into the maximal ideal
  intro h
  have h' := (((Algebra.linearMap A (Localization.AtPrime Q)).compDer D).extendOfIsLocalization
    Q.primeCompl).apply_mem_smul_top_of_mem_sq h
  rw [extendOfIsLocalization_algebraMap, smul_eq_mul, Ideal.mul_top] at h'
  exact hf ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q _).mp h')

end Extend

/-- On a localization {lean}`A` of a {lean}`k`-algebra {lean}`R` with finitely presented Kähler
differentials {lean}`Ω[R⁄k]`, for every {lean}`k`-derivation {lean}`D` of {lean}`A` there exist
$`s \in S` and a global {lean}`k`-derivation $`\delta` of {lean}`R` such that the extension of
$`\delta` to {lean}`A` equals $`\operatorname{algebraMap}(R, A, s) \cdot D`. -/
theorem exists_extendOfIsLocalization_eq_smul {k R A : Type*} [CommRing k] [CommRing R]
    [CommRing A] [Algebra k R] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    [Module.FinitePresentation R Ω[R⁄k]]
    (S : Submonoid R) [IsLocalization S A] (D : Derivation k A A) :
    ∃ (s : S) (δ : Derivation k R R),
      ((Algebra.linearMap R A).compDer δ).extendOfIsLocalization S = algebraMap R A s • D := by
  let f : Ω[R⁄k] →ₗ[R] A :=
    D.liftKaehlerDifferential.restrictScalars R ∘ₗ KaehlerDifferential.map k k R A
  obtain ⟨g, s, hg⟩ :=
    Module.FinitePresentation.exists_lift_of_isLocalizedModule S (Algebra.linearMap R A) f
  let δ : Derivation k R R := g.compDer (KaehlerDifferential.D k R)
  have hf (r : R) : f (KaehlerDifferential.D k R r) = D (algebraMap R A r) := by
    simp only [f, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
      KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D]
  have hδ (r : R) :
      ((Algebra.linearMap R A).compDer δ).extendOfIsLocalization S (algebraMap R A r) =
        (Algebra.linearMap R A ∘ₗ g) (KaehlerDifferential.D k R r) := by
    simp only [extendOfIsLocalization_algebraMap, δ, coe_comp, LinearMap.comp_apply, coeFn_coe,
      LinearMap.coe_restrictScalars]
  refine ⟨s, δ, Derivation.ext fun a ↦ congrFun (IsLocalization.eq_of_leibniz S
    (δ₁ := ((Algebra.linearMap R A).compDer δ).extendOfIsLocalization S)
    (δ₂ := algebraMap R A s • D)
    (fun x y ↦ (((Algebra.linearMap R A).compDer δ).extendOfIsLocalization S).leibniz x y)
    (fun x y ↦ (algebraMap R A s • D).leibniz x y)
    fun r ↦ ?_) a⟩
  have hg_r := LinearMap.congr_fun hg (KaehlerDifferential.D k R r)
  rw [LinearMap.smul_apply, hf, Submonoid.smul_def, Algebra.smul_def] at hg_r
  exact (hδ r).trans hg_r

end Derivation

namespace Ideal

/-- Extending global derivations shows that the pushforward of a derivative ideal into a
localization is contained in the derivative ideal of the pushforward. -/
theorem map_derivativeIdeal_le (k : Type*) {R A : Type*} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    (S : Submonoid R) [IsLocalization S A] (I : Ideal R) :
    (I.derivativeIdeal k).map (algebraMap R A) ≤ (I.map (algebraMap R A)).derivativeIdeal k := by
  rw [Ideal.map_le_iff_le_comap, Ideal.derivativeIdeal_le_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mp (Ideal.le_derivativeIdeal k _), fun δ f hf ↦ ?_⟩
  rw [Ideal.mem_comap]
  have hmem := Ideal.apply_mem_derivativeIdeal k
    (((Algebra.linearMap R A).compDer δ).extendOfIsLocalization S)
    (Ideal.mem_map_of_mem (algebraMap R A) hf)
  rw [Derivation.extendOfIsLocalization_algebraMap] at hmem
  exact hmem

/-- When {lean}`Ω[R⁄k]` is finitely presented over {lean}`R`, taking derivative ideals commutes with
localization. -/
theorem map_derivativeIdeal (k : Type*) {R A : Type*} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra R A] [Algebra k A] [IsScalarTower k R A]
    [Module.FinitePresentation R Ω[R⁄k]]
    (S : Submonoid R) [IsLocalization S A] (I : Ideal R) :
    (I.derivativeIdeal k).map (algebraMap R A) = (I.map (algebraMap R A)).derivativeIdeal k := by
  refine le_antisymm (map_derivativeIdeal_le k S I) ?_
  conv_lhs => rw [← Ideal.span_eq I, Ideal.map_span, Ideal.derivativeIdeal_span]
  refine Ideal.span_le.mpr (Set.union_subset ?_ ?_)
  · exact Set.image_subset_iff.mpr fun r hr ↦
      Ideal.mem_map_of_mem _ (Ideal.le_derivativeIdeal k I hr)
  · rintro _ ⟨_, ⟨D, rfl⟩, _, ⟨r, hr, rfl⟩, rfl⟩
    obtain ⟨s, δ, hδ⟩ := Derivation.exists_extendOfIsLocalization_eq_smul S D
    have hD : algebraMap R A s * D (algebraMap R A r) = algebraMap R A (δ r) := by
      simpa [Submonoid.smul_def, Algebra.smul_def] using
        (congrArg (fun d : Derivation k A A ↦ d (algebraMap R A r)) hδ).symm
    refine (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units A s)).mp ?_
    rw [mul_comm, hD]
    exact Ideal.mem_map_of_mem _ (Ideal.apply_mem_derivativeIdeal k δ hr)

end Ideal
