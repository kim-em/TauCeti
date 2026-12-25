/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Kummer
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.SelmerGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Kummer classes unramified outside $`S` and the Selmer group $`K(S, n)`

Let $`R` be a Dedekind domain with finite residue fields and fraction field $`K`, let $`n` be a
natural number invertible in $`K`, and let $`S` be a set of height-one primes of $`R` containing
every prime that divides $`n`. For each prime $`v` fix a $`K`-embedding $`\tau v : K^s \to K_v^s` of
separable closures, along which a class of $`H^1(G_K, \mu_n)` restricts to a class of
$`H^1(G_{K_v}, \mu_n)`. A class is *unramified outside $`S`* when, for every $`v \notin S`, its
restriction to $`K_v` vanishes on the inertia subgroup of $`K_v`
({forward}`TauCeti.unramifiedOutsideKummerCohomology`).

Under the Kummer isomorphism $`K^x / (K^x)^n \simeq H^1(G_K, \mu_n)` these are exactly the classes
of the Selmer group $`K(S, n)`, the power classes whose $`v`-adic valuation is divisible by $`n` at
every $`v \notin S` ({forward}`TauCeti.kummerMap_mem_unramifiedOutsideKummerCohomology_iff`). Indeed
restriction to $`K_v` carries the Kummer class of $`a \in K^x` to the Kummer class of its image in
$`K_v` ({name}`TauCeti.explicitMap1_kummerMap`), which is unramified exactly when $`n` divides the
normalized valuation of $`a` at $`v` ({name}`TauCeti.kummerMap_mem_unramifiedH1_iff`, using that
$`v` does not divide $`n`). In particular, under these hypotheses the condition does not depend on
the chosen embeddings $`\tau`.

Over a number field, the finiteness of $`K(S, n)` turns this into the finiteness of the classes
unramified outside a finite $`S`; see
{module -checked}`TauCeti.NumberTheory.NumberField.Kummer.SelmerGroup`.

## Main definitions

* $`\operatorname{unramifiedOutsideKummerCohomology}(\tau, S, n)`: the classes of $`H^1(G_K, \mu_n)`
  whose restriction to every $`K_v` with $`v \notin S` is unramified.

## Main results

* {forward}`TauCeti.kummerMap_mem_unramifiedOutsideKummerCohomology_iff`: the Kummer class of
  $`a \in K^x` is unramified outside $`S` exactly when the power class of $`a` lies in $`K(S, n)`.
* {forward}`TauCeti.mem_unramifiedOutsideKummerCohomology_iff_exists`: the classes unramified
  outside $`S` are exactly the Kummer classes of the elements of $`K(S, n)`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], VIII.1, Proposition
  VIII.1.6 and its proof.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (τ : ∀ v : HeightOneSpectrum R,
    SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
  (S : Set (HeightOneSpectrum R)) (n : ℕ)

/-- *The Kummer classes unramified outside {lean}`S`*: the classes of $`H^1(G_K, \mu_n)` whose
restriction to the completion $`K_v` along $`\tau v`, for every prime $`v \notin S`, lies in
{name}`unramifiedH1`. -/
def unramifiedOutsideKummerCohomology :
    AddSubgroup (H1 (AbsoluteGaloisGroup K) (KummerCoeff K n)) :=
  ⨅ (v : HeightOneSpectrum R) (_ : v ∉ S),
    (unramifiedH1 (v.adicCompletion K) (KummerCoeff (v.adicCompletion K) n)).comap
      (explicitMap1 (AbsoluteGaloisGroup K) (KummerCoeff K n)
        (AbsoluteGaloisGroup (v.adicCompletion K)) (KummerCoeff (v.adicCompletion K) n)
        (absoluteGaloisGroupMap (τ v)) (kummerCoeffBaseChange n (τ v))
        continuous_of_discreteTopology (kummerCoeffBaseChange_smul n (τ v)))

variable {τ S n}

/-- A class is unramified outside {lean}`S` exactly when, at every $`v \notin S`, its restriction to
$`K_v` is unramified. -/
theorem mem_unramifiedOutsideKummerCohomology_iff
    {c : H1 (AbsoluteGaloisGroup K) (KummerCoeff K n)} :
    c ∈ unramifiedOutsideKummerCohomology τ S n ↔ ∀ v ∉ S,
      explicitMap1 (AbsoluteGaloisGroup K) (KummerCoeff K n)
        (AbsoluteGaloisGroup (v.adicCompletion K)) (KummerCoeff (v.adicCompletion K) n)
        (absoluteGaloisGroupMap (τ v)) (kummerCoeffBaseChange n (τ v))
        continuous_of_discreteTopology (kummerCoeffBaseChange_smul n (τ v)) c ∈
        unramifiedH1 (v.adicCompletion K) (KummerCoeff (v.adicCompletion K) n) := by
  simp only [unramifiedOutsideKummerCohomology, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]

/-- *Kummer classes unramified outside {lean}`S` are the Selmer group $`K(S, n)`.* If {lean}`n` is
invertible in {lean}`K` and no prime outside {lean}`S` divides {lean}`n`, the Kummer class of
$`a \in K^x` is unramified outside {lean}`S` exactly when the power class of {lean}`a` lies in
$`K(S, n)`, that is, when {lean}`n` divides the $`v`-adic valuation of {lean}`a` at every
$`v \notin S`. -/
theorem kummerMap_mem_unramifiedOutsideKummerCohomology_iff (hn : IsUnit (n : K))
    (hS : ∀ v ∉ S, (n : R) ∉ v.asIdeal) (a : Kˣ) :
    (kummerMap K n hn a).toAdd ∈ unramifiedOutsideKummerCohomology τ S n ↔
      (QuotientGroup.mk a : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) ∈
        selmerGroup (R := R) (K := K) (S := S) (n := n) := by
  rw [mem_unramifiedOutsideKummerCohomology_iff]
  refine forall₂_congr fun v hv ↦ ?_
  -- restriction to `K_v` is the Kummer class of the image of `a`, whose normalized valuation is
  -- minus the `v`-adic valuation of `a`
  have hval : (normalizedValuation (v.adicCompletion K)
      (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a)).toAdd =
        -(v.valuationOfNeZero a).toAdd := by
    have h := v.coe_normalizedValuation_unitsMap_algebraMap (K := K) a
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, ← WithZero.coe_inv, WithZero.coe_inj] at h
    rw [h, toAdd_inv]
  rw [explicitMap1_kummerMap n (τ v) hn a,
    kummerMap_mem_unramifiedH1_iff (v.adicCompletion K) _
      (mt v.ringChar_residueField_adicCompletion_dvd_iff.1 (hS v hv)),
    hval, Int.dvd_neg, HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff,
    ← HeightOneSpectrum.toAdd_valuationOfNeZero_eq_log]

/-- *The classes unramified outside {lean}`S` are the Kummer classes of $`K(S, n)`.* If {lean}`n` is
invertible in {lean}`K` and no prime outside {lean}`S` divides {lean}`n`, a class of
$`H^1(G_K, \mu_n)` is unramified outside {lean}`S` exactly when it is the Kummer class of an element
of $`K^x` whose power class lies in $`K(S, n)`. -/
theorem mem_unramifiedOutsideKummerCohomology_iff_exists (hn : IsUnit (n : K))
    (hS : ∀ v ∉ S, (n : R) ∉ v.asIdeal) {c : H1 (AbsoluteGaloisGroup K) (KummerCoeff K n)} :
    c ∈ unramifiedOutsideKummerCohomology τ S n ↔
      ∃ a : Kˣ, (QuotientGroup.mk a : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) ∈
        selmerGroup (R := R) (K := K) (S := S) (n := n) ∧ (kummerMap K n hn a).toAdd = c := by
  obtain ⟨a, ha⟩ := kummerMap_surjective hn (Multiplicative.ofAdd c)
  obtain rfl : (kummerMap K n hn a).toAdd = c := by rw [ha, toAdd_ofAdd]
  refine ⟨fun h ↦ ⟨a, (kummerMap_mem_unramifiedOutsideKummerCohomology_iff hn hS a).1 h, rfl⟩,
    fun ⟨b, hb, hba⟩ ↦ ?_⟩
  rw [← hba]
  exact (kummerMap_mem_unramifiedOutsideKummerCohomology_iff hn hS b).2 hb

end TauCeti
