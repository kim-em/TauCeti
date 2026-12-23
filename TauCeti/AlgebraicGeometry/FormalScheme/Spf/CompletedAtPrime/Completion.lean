/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.CompletedAtPrime.Stalk
public import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Stalk

import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Flat.FaithfullyFlat.Quotient
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The localisation, the stalk and the completed localisation share their completion

Let $`A` be a noetherian adic ring with ideal of definition $`I`, and $`p` a point of
$`\operatorname{Spf} A`, an open prime $`\mathfrak{p} \supseteq I`. The canonical local
homomorphisms
$`A_{\mathfrak{p}} \to \mathcal{O}_{\operatorname{Spf} A, p} \to \hat{A}_{\mathfrak{p}} = \lim_n (A / I^n)_{\mathfrak{p}}`
({name}`TauCeti.FormalScheme.Spf.localizationToStalk`,
{name}`TauCeti.FormalScheme.Spf.stalkToCompletedAtPrime`) compose to the canonical map of
$`A_{\mathfrak{p}}` into its $`I`-adic completion. This file shows that both induce isomorphisms
modulo every ideal containing a power of $`I` (EGA I, Ch. 0, 7.6.15–7.6.18 and Ch. I,
10.1.5–10.1.6). In particular, for every $`n`,
$`A_{\mathfrak{p}} / I^n A_{\mathfrak{p}} \simeq \mathcal{O}_{\operatorname{Spf} A, p} / I^n \mathcal{O}_{\operatorname{Spf} A, p} \simeq \hat{A}_{\mathfrak{p}} / I^n \hat{A}_{\mathfrak{p}}`.
Mathematically the first ring is the localisation $`(A / I^n)_{\mathfrak{p}}`; that identification
is not formalised here.

* For the composite $`A_{\mathfrak{p}} \to \hat{A}_{\mathfrak{p}}` this is a property of adic
  completions along a finitely generated ideal
  ({name}`AdicCompletion.quotientMap_algebraMap_bijective_of_pow_le`).
* The map $`\mathcal{O}_{\operatorname{Spf} A, p} \to \hat{A}_{\mathfrak{p}}` is faithfully flat
  ({name}`TauCeti.FormalScheme.Spf.faithfullyFlat_stalkToCompletedAtPrime`), so it is injective
  modulo every extended ideal; as the composite is surjective modulo $`I^n`, so is it. Then both
  factors are bijective ({name}`RingHom.FaithfullyFlat.quotientMap_bijective_of_comp`). Every ideal
  of the stalk containing a power of $`I` is extended from $`A_{\mathfrak{p}}`, because the stalk is
  $`A_{\mathfrak{p}}` modulo $`I^n`.

Since $`I \subseteq \mathfrak{p}` and the maximal ideal of each ring generates the maximal ideal of
the next, the $`k`-th powers of the maximal ideals contain $`I^k` and correspond to each other. So
the three rings agree modulo the powers of their maximal ideals, and their maximal-ideal-adic
completions are isomorphic.

The $`I`-adic completion $`\hat{A}_{\mathfrak{p}}` is not in general complete for its maximal ideal,
and the $`I`-adic and maximal-ideal-adic completions must not be confused: for $`A = k[t]` with the
discrete topology ($`I = 0`) and $`\mathfrak{p} = (t)`, all three rings are $`k[t]_t`, whose
maximal-ideal-adic completion is $`k[\![t]\!]`.

## Main results

* {forward}`TauCeti.FormalScheme.Spf.stalkToCompletedAtPrime_comp_localizationToStalk`: the
  composite $`A_{\mathfrak{p}} \to \mathcal{O}_{\operatorname{Spf} A, p} \to \hat{A}_{\mathfrak{p}}`
  is the canonical map into the completion; its pointwise form is
  {forward}`TauCeti.FormalScheme.Spf.stalkToCompletedAtPrime_localizationToStalk`.
* {forward}`TauCeti.FormalScheme.Spf.quotientMap_localizationToStalk_bijective`:
  $`A_{\mathfrak{p}} \to \mathcal{O}_{\operatorname{Spf} A, p}` is bijective modulo every ideal of
  $`A_{\mathfrak{p}}` containing a power of $`I`.
* {forward}`TauCeti.FormalScheme.Spf.quotientMap_stalkToCompletedAtPrime_bijective`:
  $`\mathcal{O}_{\operatorname{Spf} A, p} \to \hat{A}_{\mathfrak{p}}` is bijective modulo every
  ideal of the stalk containing a power of $`I`.
* {forward}`TauCeti.FormalScheme.Spf.adicCompletionLocalizationToStalkEquiv`,
  {forward}`TauCeti.FormalScheme.Spf.adicCompletionStalkToCompletedAtPrimeEquiv`: the isomorphisms
  of the maximal-ideal-adic completions of $`A_{\mathfrak{p}}`,
  $`\mathcal{O}_{\operatorname{Spf} A, p}` and $`\hat{A}_{\mathfrak{p}}`.

## References

* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique I_, Ch. 0, 7.6.15–7.6.18,
  and Ch. I, 10.1.5–10.1.6.
-/

public section

universe u

open IsLocalRing

namespace TauCeti.FormalScheme.Spf

open AdicRing

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  (p : carrier A)

/-- The composite
$`A_{\mathfrak{p}} \to \mathcal{O}_{\operatorname{Spf} A, p} \to \hat{A}_{\mathfrak{p}}` is the
canonical map of $`A_{\mathfrak{p}}` into its $`I`-adic completion $`\hat{A}_{\mathfrak{p}}`. -/
theorem stalkToCompletedAtPrime_comp_localizationToStalk :
    (stalkToCompletedAtPrime p).comp (localizationToStalk p) =
      algebraMap (Localization.AtPrime (p : PrimeSpectrum A).asIdeal) (CompletedAtPrime p) := by
  -- both are ring homomorphisms out of `A_𝔭`, so they agree once they agree on `A`
  refine IsLocalization.ringHom_ext (p : PrimeSpectrum A).asIdeal.primeCompl
    (RingHom.ext fun a ↦ ?_)
  let f : BasicNeighbourhood p := ⟨1, (p : PrimeSpectrum A).asIdeal.primeCompl.one_mem⟩
  -- even `simp only [stalkToCompletedAtPrime_germ]` does not fire on this goal, while `rw` does,
  -- so the steps up to the germ lemma stay a `rw`
  rw [RingHom.comp_apply, RingHom.comp_apply, localizationToStalk_algebraMap p f a,
    stalkToCompletedAtPrime_germ]
  simp [← IsScalarTower.algebraMap_apply]

/-- The map $`\mathcal{O}_{\operatorname{Spf} A, p} \to \hat{A}_{\mathfrak{p}}` sends the image of
$`x \in A_{\mathfrak{p}}` in the stalk to the image of {lean}`x` in the completion
$`\hat{A}_{\mathfrak{p}}`. -/
@[simp]
theorem stalkToCompletedAtPrime_localizationToStalk
    (x : Localization.AtPrime (p : PrimeSpectrum A).asIdeal) :
    stalkToCompletedAtPrime p (localizationToStalk p x) = algebraMap _ (CompletedAtPrime p) x :=
  RingHom.congr_fun (stalkToCompletedAtPrime_comp_localizationToStalk p) x

variable [IsNoetherianRing A]

/-- Both $`A_{\mathfrak{p}} \to \mathcal{O}_{\operatorname{Spf} A, p}` and
$`\mathcal{O}_{\operatorname{Spf} A, p} \to \hat{A}_{\mathfrak{p}}` are bijective modulo an ideal
{lean}`𝔞` of $`A_{\mathfrak{p}}` containing a power of $`I`, and its extensions. -/
private theorem bijective_quotientMap_localizationToStalk_and_stalkToCompletedAtPrime
    {𝔞 : Ideal (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)} {n : ℕ}
    (h : (IsAdicRing.ideal A).map
      (algebraMap A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)) ^ n ≤ 𝔞) :
    Function.Bijective (Ideal.quotientMap (𝔞.map (localizationToStalk p)) (localizationToStalk p)
        Ideal.le_comap_map) ∧
      Function.Bijective (Ideal.quotientMap ((𝔞.map (localizationToStalk p)).map
        (stalkToCompletedAtPrime p)) (stalkToCompletedAtPrime p) Ideal.le_comap_map) := by
  refine (faithfullyFlat_stalkToCompletedAtPrime p).quotientMap_bijective_of_comp ?_
  -- the composite is the canonical map of `A_𝔭` into its completion along `I A_𝔭`
  have := AdicCompletion.quotientMap_algebraMap_bijective_of_pow_le
    (IsNoetherian.noetherian _) h
  have key (φ : Localization.AtPrime (p : PrimeSpectrum A).asIdeal →+* CompletedAtPrime p)
      (hφ : φ = algebraMap _ _) :
      Function.Bijective (Ideal.quotientMap (𝔞.map φ) φ Ideal.le_comap_map) := by
    subst hφ
    exact this
  exact key _ (stalkToCompletedAtPrime_comp_localizationToStalk p)

/-- *The localisation and the stalk agree modulo $`I^n`.* For a noetherian adic ring {lean}`A` and
an ideal {lean}`𝔞` of $`A_{\mathfrak{p}}` containing a power of $`I A_{\mathfrak{p}}`, for instance
$`I^n A_{\mathfrak{p}}` or a power of the maximal ideal, the map
$`A_{\mathfrak{p}} / \mathfrak{a} \to \mathcal{O}_{\operatorname{Spf} A, p} / \mathfrak{a} \mathcal{O}_{\operatorname{Spf} A, p}`
induced by $`A_{\mathfrak{p}} \to \mathcal{O}_{\operatorname{Spf} A, p}` is bijective. -/
theorem quotientMap_localizationToStalk_bijective
    {𝔞 : Ideal (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)} {n : ℕ}
    (h : (IsAdicRing.ideal A).map
      (algebraMap A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal)) ^ n ≤ 𝔞) :
    Function.Bijective (Ideal.quotientMap (𝔞.map (localizationToStalk p)) (localizationToStalk p)
      Ideal.le_comap_map) :=
  (bijective_quotientMap_localizationToStalk_and_stalkToCompletedAtPrime p h).1

/-- *The stalk and the completed localisation agree modulo $`I^n`.* For a noetherian adic ring
{lean}`A` and an ideal {lean}`𝔟` of the stalk $`\mathcal{O}_{\operatorname{Spf} A, p}` containing a
power of $`I \mathcal{O}_{\operatorname{Spf} A, p}`, for instance
$`I^n \mathcal{O}_{\operatorname{Spf} A, p}` or a power of the maximal ideal, the map
$`\mathcal{O}_{\operatorname{Spf} A, p} / \mathfrak{b} \to \hat{A}_{\mathfrak{p}} / \mathfrak{b} \hat{A}_{\mathfrak{p}}`
induced by $`\mathcal{O}_{\operatorname{Spf} A, p} \to \hat{A}_{\mathfrak{p}}` is bijective. -/
theorem quotientMap_stalkToCompletedAtPrime_bijective {𝔟 : Ideal ((Spf A).presheaf.stalk p)}
    {n : ℕ} (h : ((IsAdicRing.ideal A).map
      (algebraMap A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal))).map
        (localizationToStalk p) ^ n ≤ 𝔟) :
    Function.Bijective (Ideal.quotientMap (𝔟.map (stalkToCompletedAtPrime p))
      (stalkToCompletedAtPrime p) Ideal.le_comap_map) := by
  set φ := localizationToStalk p
  set J := (IsAdicRing.ideal A).map
    (algebraMap A (Localization.AtPrime (p : PrimeSpectrum A).asIdeal))
  -- `𝔟` is extended from its contraction `𝔞`, which contains `Jⁿ`
  have h𝔞 : J ^ n ≤ 𝔟.comap φ := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact h
  have h𝔟 : (𝔟.comap φ).map φ = 𝔟 := Ideal.map_comap_of_quotientMap_surjective
    (quotientMap_localizationToStalk_bijective p (le_refl (J ^ n))).2 (by rwa [Ideal.map_pow])
  rw [← h𝔟]
  exact (bijective_quotientMap_localizationToStalk_and_stalkToCompletedAtPrime p h𝔞).2

/-! ### Maximal-ideal-adic completions -/

/-- The localisation $`A_{\mathfrak{p}}` and the stalk $`\mathcal{O}_{\operatorname{Spf} A, p}`
agree modulo the powers of their maximal ideals. -/
theorem quotientMap_localizationToStalk_maximalIdeal_pow_bijective (k : ℕ) :
    Function.Bijective (Ideal.quotientMap (maximalIdeal ((Spf A).presheaf.stalk p) ^ k)
      (localizationToStalk p)
      ((Ideal.pow_right_mono (maximalIdeal_comap (localizationToStalk p)).ge k).trans
        (Ideal.le_comap_pow _ k))) := by
  refine Ideal.quotientMap_bijective_of_eq ?_
    (quotientMap_localizationToStalk_bijective p (𝔞 := maximalIdeal _ ^ k)
      (Ideal.pow_right_mono (map_ideal_le_maximalIdeal p) k))
  rw [Ideal.map_pow, map_maximalIdeal_localizationToStalk]

/-- The stalk $`\mathcal{O}_{\operatorname{Spf} A, p}` and the completed localisation
$`\hat{A}_{\mathfrak{p}}` agree modulo the powers of their maximal ideals. -/
theorem quotientMap_stalkToCompletedAtPrime_maximalIdeal_pow_bijective (k : ℕ) :
    Function.Bijective (Ideal.quotientMap (maximalIdeal (CompletedAtPrime p) ^ k)
      (stalkToCompletedAtPrime p)
      ((Ideal.pow_right_mono (maximalIdeal_comap (stalkToCompletedAtPrime p)).ge k).trans
        (Ideal.le_comap_pow _ k))) := by
  refine Ideal.quotientMap_bijective_of_eq ?_
    (quotientMap_stalkToCompletedAtPrime_bijective p (𝔟 := maximalIdeal _ ^ k)
      (Ideal.pow_right_mono ((Ideal.map_mono (map_ideal_le_maximalIdeal p)).trans
        (map_maximalIdeal_localizationToStalk p).le) k))
  rw [Ideal.map_pow, map_maximalIdeal_stalkToCompletedAtPrime]

/-- *The localisation and the stalk share their completion.* The map
$`A_{\mathfrak{p}} \to \mathcal{O}_{\operatorname{Spf} A, p}` induces an isomorphism of the
maximal-ideal-adic completions of $`A_{\mathfrak{p}}` and of the stalk. -/
noncomputable def adicCompletionLocalizationToStalkEquiv :
    AdicCompletion (maximalIdeal (Localization.AtPrime (p : PrimeSpectrum A).asIdeal))
        (Localization.AtPrime (p : PrimeSpectrum A).asIdeal) ≃+*
      AdicCompletion (maximalIdeal ((Spf A).presheaf.stalk p)) ((Spf A).presheaf.stalk p) :=
  letI := (localizationToStalk p).toAlgebra
  (AdicCompletion.mapEquivOfBijective (Algebra.ofId _ ((Spf A).presheaf.stalk p))
    (maximalIdeal_comap (localizationToStalk p)).ge
    (quotientMap_localizationToStalk_maximalIdeal_pow_bijective p)).toRingEquiv

/-- The isomorphism of the completions of $`A_{\mathfrak{p}}` and of the stalk extends
$`A_{\mathfrak{p}} \to \mathcal{O}_{\operatorname{Spf} A, p}`. -/
@[simp]
theorem adicCompletionLocalizationToStalkEquiv_of
    (x : Localization.AtPrime (p : PrimeSpectrum A).asIdeal) :
    adicCompletionLocalizationToStalkEquiv p (AdicCompletion.of _ _ x) =
      AdicCompletion.of _ _ (localizationToStalk p x) :=
  letI := (localizationToStalk p).toAlgebra
  (AdicCompletion.mapEquivOfBijective_apply _ _ _ _).trans
    (AdicCompletion.mapₐ_of (Algebra.ofId _ ((Spf A).presheaf.stalk p))
      (maximalIdeal_comap (localizationToStalk p)).ge x)

/-- *The stalk and the completed localisation share their completion.* The map
$`\mathcal{O}_{\operatorname{Spf} A, p} \to \hat{A}_{\mathfrak{p}}` induces an isomorphism of the
maximal-ideal-adic completions of the stalk and of $`\hat{A}_{\mathfrak{p}}`. -/
noncomputable def adicCompletionStalkToCompletedAtPrimeEquiv :
    AdicCompletion (maximalIdeal ((Spf A).presheaf.stalk p)) ((Spf A).presheaf.stalk p) ≃+*
      AdicCompletion (maximalIdeal (CompletedAtPrime p)) (CompletedAtPrime p) :=
  letI := (stalkToCompletedAtPrime p).toAlgebra
  (AdicCompletion.mapEquivOfBijective (Algebra.ofId _ (CompletedAtPrime p))
    (maximalIdeal_comap (stalkToCompletedAtPrime p)).ge
    (quotientMap_stalkToCompletedAtPrime_maximalIdeal_pow_bijective p)).toRingEquiv

/-- The isomorphism of the completions of the stalk and of $`\hat{A}_{\mathfrak{p}}` extends
$`\mathcal{O}_{\operatorname{Spf} A, p} \to \hat{A}_{\mathfrak{p}}`. -/
@[simp]
theorem adicCompletionStalkToCompletedAtPrimeEquiv_of (x : (Spf A).presheaf.stalk p) :
    adicCompletionStalkToCompletedAtPrimeEquiv p (AdicCompletion.of _ _ x) =
      AdicCompletion.of _ _ (stalkToCompletedAtPrime p x) :=
  letI := (stalkToCompletedAtPrime p).toAlgebra
  (AdicCompletion.mapEquivOfBijective_apply _ _ _ _).trans
    (AdicCompletion.mapₐ_of (Algebra.ofId _ (CompletedAtPrime p))
      (maximalIdeal_comap (stalkToCompletedAtPrime p)).ge x)

end TauCeti.FormalScheme.Spf
