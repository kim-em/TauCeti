/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Frobenius
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Friendly.Conjugation
public import TauCeti.RingTheory.Ideal.Pointwise
import scripts.DocRoles

set_option doc.verso true

/-!
# Friendly places through decomposition groups

Let $`K` be a number field with largest totally real or CM subfield $`E_K`, and let $`L` be a number
field containing $`K`, with a prime $`Q` of $`\mathcal{O} L` above the place $`v` of $`K`. An
automorphism $`\delta` of $`L` in the decomposition group of $`Q` ($`\delta \cdot Q = Q`) that acts
on $`E_K` as its complex conjugation $`c` fixes the place $`u` of $`E_K` below $`v`: the place below
$`\delta \cdot Q` is $`c \cdot u`. With
{name}`IsDedekindDomain.HeightOneSpectrum.isFriendly_iff_complexConj_smul_eq` this gives the
group-theoretic form of friendliness (Lawrence–Venkatesh, §2.4, Definition 2.7): a place $`v`
unramified over $`\mathbb{Q}` is friendly when some element of the decomposition group at $`Q` acts
on $`E_K` as complex conjugation; in particular when an arithmetic Frobenius at $`Q` does.
Conversely, for $`L` Galois over $`\mathbb{Q}`, the complex conjugation of $`E_K` extends to an
automorphism $`\sigma` of $`L`, and when it fixes the place $`u`, the primes $`\sigma \cdot Q` and
$`Q` both lie over $`u`, so some $`\tau \in \operatorname{Gal}(L/E_K)` moves $`\sigma \cdot Q` to
$`Q`, and $`\tau \sigma` lies in the decomposition group of $`Q`.

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.complexConj_smul_under_eq_of_smul_eq`: an element of
  the decomposition group at $`Q` acting on $`E_K` as complex conjugation fixes the place of $`E_K`
  below $`v`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.exists_smul_eq_of_complexConj_smul_under_eq`:
  conversely, for $`L` Galois over $`\mathbb{Q}`, if complex conjugation fixes that place, it
  extends to an element of the decomposition group at $`Q`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.isFriendly_of_exists_smul_eq`: if, when $`E_K` is CM,
  some element of the decomposition group at $`Q` acts on $`E_K` as complex conjugation, then the
  place $`v` below $`Q` is friendly when it is unramified over $`\mathbb{Q}`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.isFriendly_iff_exists_smul_eq`: for $`L` Galois over
  $`\mathbb{Q}`, $`v` is friendly if and only if it is unramified over $`\mathbb{Q}` and, when
  $`E_K` is CM, some element of the decomposition group at $`Q` acts on $`E_K` as complex
  conjugation.
* {forward}`IsDedekindDomain.HeightOneSpectrum.isFriendly_of_isArithFrobAt`: *the Frobenius
  criterion*, if an arithmetic Frobenius at $`Q` acts on $`E_K` as complex conjugation, the place
  $`v` below $`Q` is friendly when it is unramified over $`\mathbb{Q}`.

## References

* B. Lawrence and A. Venkatesh, _Diophantine problems and p-adic period mappings_, §2.4,
  Definition 2.7.
-/

public section

open NumberField TauCeti.NumberField

open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- If $`\delta \in \operatorname{Gal}(L/\mathbb{Q})` acts on $`E_K` as its complex conjugation
$`c`, the prime of $`\mathcal{O} E_K` below $`\delta \cdot Q` is $`c` applied to the prime below
{lean}`Q`. -/
private theorem under_smul_eq_complexConj_smul [IsCMField (maximalRealOrCMSubfield K)]
    (Q : Ideal (𝓞 L)) (δ : L ≃ₐ[ℚ] L)
    (hδ : ∀ x : maximalRealOrCMSubfield K, δ (algebraMap K L x) =
      algebraMap K L (IsCMField.complexConj (maximalRealOrCMSubfield K) x)) :
    (δ • Q).under (𝓞 (maximalRealOrCMSubfield K)) =
      IsCMField.complexConj (maximalRealOrCMSubfield K) •
        Q.under (𝓞 (maximalRealOrCMSubfield K)) := by
  set E := maximalRealOrCMSubfield K
  set c := IsCMField.complexConj E
  -- `δ` intertwines `c` on `𝓞 E` with its own action on `𝓞 L`, through `E ⊆ K ⊆ L`
  have hc (y : 𝓞 E) : algebraMap (𝓞 E) (𝓞 L) (c • y) = δ • algebraMap (𝓞 E) (𝓞 L) y := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    simp only [algebraMap_smul_eq_apply, ← IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 L) L,
      IsScalarTower.algebraMap_apply (𝓞 E) E L, IsScalarTower.algebraMap_apply E K L,
      Subfield.algebraMap_ofSubfield, Subfield.coe_subtype, hδ]
  exact Ideal.under_smul_eq_smul_under hc Q

/-- *The decomposition group and complex conjugation.* Let {lean}`Q` be a prime of {lean}`𝓞 L` above
the place {lean}`v` of {lean}`K`. If $`\delta \in \operatorname{Gal}(L/\mathbb{Q})` lies in the
decomposition group of {lean}`Q` and acts on $`E_K` as its complex conjugation $`c`, then $`c` fixes
the place of $`E_K` below {lean}`v`. -/
theorem complexConj_smul_under_eq_of_smul_eq [IsCMField (maximalRealOrCMSubfield K)]
    (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.LiesOver v.asIdeal]
    (δ : L ≃ₐ[ℚ] L) (hQ : δ • Q = Q)
    (hδ : ∀ x : maximalRealOrCMSubfield K, δ (algebraMap K L x) =
      algebraMap K L (IsCMField.complexConj (maximalRealOrCMSubfield K) x)) :
    IsCMField.complexConj (maximalRealOrCMSubfield K) •
        v.asIdeal.under (𝓞 (maximalRealOrCMSubfield K)) =
      v.asIdeal.under (𝓞 (maximalRealOrCMSubfield K)) := by
  rw [Ideal.over_def Q (v.asIdeal.under (𝓞 (maximalRealOrCMSubfield K))),
    ← under_smul_eq_complexConj_smul Q δ hδ, hQ]

/-- *Complex conjugation extends into the decomposition group.* Let {lean}`L` be Galois over
$`\mathbb{Q}` and {lean}`Q` a prime of {lean}`𝓞 L` above the place {lean}`v` of {lean}`K`. If the
complex conjugation $`c` of $`E_K` fixes the place of $`E_K` below {lean}`v`, then some
$`\delta \in \operatorname{Gal}(L/\mathbb{Q})` in the decomposition group of {lean}`Q` acts on
$`E_K` as $`c`. -/
theorem exists_smul_eq_of_complexConj_smul_under_eq [IsGalois ℚ L]
    [IsCMField (maximalRealOrCMSubfield K)] (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L))
    [Q.IsPrime] [Q.LiesOver v.asIdeal]
    (h : IsCMField.complexConj (maximalRealOrCMSubfield K) •
        v.asIdeal.under (𝓞 (maximalRealOrCMSubfield K)) =
      v.asIdeal.under (𝓞 (maximalRealOrCMSubfield K))) :
    ∃ δ : L ≃ₐ[ℚ] L, δ • Q = Q ∧ ∀ x : maximalRealOrCMSubfield K, δ (algebraMap K L x) =
      algebraMap K L (IsCMField.complexConj (maximalRealOrCMSubfield K) x) := by
  set E := maximalRealOrCMSubfield K
  set c := IsCMField.complexConj E
  have : IsScalarTower ℚ E L := .of_algebraMap_eq fun x ↦ by simp
  have : IsGalois E L := IsGalois.tower_top_of_isGalois ℚ E L
  -- extend `c` to an automorphism `σ` of `L`
  set σ : L ≃ₐ[ℚ] L := (c.restrictScalars ℚ).liftNormal L
  -- `E ⊆ K ⊆ L` is a tower, so `E` maps to `L` through `K`
  have hEKL (x : E) : algebraMap K L x = algebraMap E L x := by
    rw [IsScalarTower.algebraMap_apply E K L, Subfield.algebraMap_ofSubfield, Subfield.coe_subtype]
  have hσ (x : E) : σ (algebraMap K L x) = algebraMap K L (c x) := by
    rw [hEKL, hEKL]
    exact AlgEquiv.liftNormal_commutes (c.restrictScalars ℚ) L x
  -- `σ • Q` and `Q` lie over the same prime of `𝓞 E`
  have hσQ : (σ • Q).LiesOver (Q.under (𝓞 E)) :=
    ⟨by rw [under_smul_eq_complexConj_smul Q σ hσ, ← Ideal.over_def Q (v.asIdeal.under (𝓞 E)), h]⟩
  obtain ⟨τ, hτ⟩ :=
    Ideal.exists_smul_eq_of_isGaloisGroup (Q.under (𝓞 E)) (σ • Q) Q (L ≃ₐ[E] L)
  refine ⟨τ.restrictScalars ℚ * σ, ?_, fun x ↦ ?_⟩
  · rw [mul_smul, AlgEquiv.restrictScalars_smul_ideal, hτ]
  · rw [AlgEquiv.mul_apply, hσ, AlgEquiv.restrictScalars_apply, hEKL]
    exact τ.commutes (c x)

/-- *Friendly places through the decomposition group.* Let {lean}`Q` be a prime of {lean}`𝓞 L` above
the place {lean}`v` of {lean}`K`, with {lean}`v` unramified over $`\mathbb{Q}`. If, when $`E_K` is
CM, some $`\delta \in \operatorname{Gal}(L/\mathbb{Q})` in the decomposition group of {lean}`Q` acts
on $`E_K` as its complex conjugation, then {lean}`v` is friendly. -/
theorem isFriendly_of_exists_smul_eq (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L))
    [Q.LiesOver v.asIdeal] (he : v.asIdeal.ramificationIdx ℤ = 1)
    (h : ∀ [IsCMField (maximalRealOrCMSubfield K)], ∃ δ : L ≃ₐ[ℚ] L, δ • Q = Q ∧
      ∀ x : maximalRealOrCMSubfield K, δ (algebraMap K L x) =
        algebraMap K L (IsCMField.complexConj (maximalRealOrCMSubfield K) x)) :
    IsFriendly v := by
  refine (isFriendly_iff_complexConj_smul_eq v).2 ⟨he, ?_⟩
  intro hCM
  obtain ⟨δ, hQ, hδ⟩ := @h hCM
  exact complexConj_smul_under_eq_of_smul_eq v Q δ hQ hδ

/-- *Friendly places through decomposition groups* (Lawrence–Venkatesh, §2.4, Definition 2.7). Let
{lean}`L` be Galois over $`\mathbb{Q}` and {lean}`Q` a prime of {lean}`𝓞 L` above the place
{lean}`v` of {lean}`K`. Then {lean}`v` is friendly if and only if it is unramified over
$`\mathbb{Q}` and, when $`E_K` is CM, some $`\delta \in \operatorname{Gal}(L/\mathbb{Q})` in the
decomposition group of {lean}`Q` acts on $`E_K` as its complex conjugation. -/
theorem isFriendly_iff_exists_smul_eq [IsGalois ℚ L] (v : HeightOneSpectrum (𝓞 K))
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    IsFriendly v ↔ v.asIdeal.ramificationIdx ℤ = 1 ∧
      ∀ [IsCMField (maximalRealOrCMSubfield K)], ∃ δ : L ≃ₐ[ℚ] L, δ • Q = Q ∧
        ∀ x : maximalRealOrCMSubfield K, δ (algebraMap K L x) =
          algebraMap K L (IsCMField.complexConj (maximalRealOrCMSubfield K) x) := by
  refine ⟨fun h ↦ ⟨h.ramificationIdx_eq_one, ?_⟩, fun h ↦ isFriendly_of_exists_smul_eq v Q h.1 h.2⟩
  intro hCM
  exact exists_smul_eq_of_complexConj_smul_under_eq v Q
    ((isFriendly_iff_complexConj_smul_eq v).1 h).2

/-- *The Frobenius criterion for friendliness.* Let {lean}`Q` be a prime of {lean}`𝓞 L` above the
place {lean}`v` of {lean}`K`, with {lean}`v` unramified over $`\mathbb{Q}`. If, when $`E_K` is CM,
an arithmetic Frobenius {lean}`δ` at {lean}`Q` acts on $`E_K` as its complex conjugation, then
{lean}`v` is friendly. -/
theorem isFriendly_of_isArithFrobAt (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] (he : v.asIdeal.ramificationIdx ℤ = 1) (δ : L ≃ₐ[ℚ] L)
    (hF : IsArithFrobAt ℤ δ Q)
    (hδ : ∀ [IsCMField (maximalRealOrCMSubfield K)], ∀ x : maximalRealOrCMSubfield K,
      δ (algebraMap K L x) =
        algebraMap K L (IsCMField.complexConj (maximalRealOrCMSubfield K) x)) :
    IsFriendly v :=
  isFriendly_of_exists_smul_eq v Q he ⟨δ, hF.mem_stabilizer, hδ⟩

end IsDedekindDomain.HeightOneSpectrum
