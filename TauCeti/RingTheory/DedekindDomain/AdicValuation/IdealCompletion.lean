/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.CofinalLimit
public import TauCeti.RingTheory.AdicCompletion.Coprime
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.Valuation.AdicSeparated
import scripts.DocRoles

set_option doc.verso true

/-!
# Ideal-adic completions of a Dedekind domain

Let $`R` be a Dedekind domain with fraction field $`K`. This file identifies the ideal-adic
completions $`\lim R / I^n` of the ring $`R` with products of the valuation rings $`\mathcal{O}_v`
of the completions $`K_v`.

For a height-one prime $`v`, the $`v`-adic completion of $`R` is $`\mathcal{O}_v`
({forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionAsIdealAlgEquivIntegers`). Indeed
$`R / v^n \to \mathcal{O}_v / \mathfrak{m}^n` is bijective for every $`n`
({name}`IsDedekindDomain.HeightOneSpectrum.quotientMap_maximalIdeal_pow_bijective`): both ideal
filtrations are cut out by the valuation, and $`R` is dense in $`\mathcal{O}_v`. Since
$`\mathcal{O}_v` is $`\mathfrak{m}`-adically complete, the completions agree.

For a nonzero ideal $`I`, only finitely many height-one primes contain $`I`. They are pairwise
comaximal, and their intersection, the radical of $`I`, has a power inside $`I`. So the Chinese
remainder theorem decomposes the $`I`-adic completion as an $`R`-algebra
({forward}`Ideal.adicCompletionAlgEquivPi`):

$`\lim R / I^n \simeq \prod_{v \supseteq I} \mathcal{O}_v`.

The exponents of the primes in $`I` play no role, since only cofinality of powers matters; for
instance the $`2`-adic completion of $`\mathbb{Z}[i]` is the single complete discrete valuation ring
at $`1 + i`. For $`I = (2)` in a Dedekind domain whose fraction field has characteristic different
from two, this is the decomposition of the dyadic completion of $`R` into the complete discrete
valuation rings at its dyadic primes, with residue fields $`R / v`
({name}`IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletionIntegers`). For the unit
ideal, as for $`(2)` in $`\mathbb{Z}[1/2]` or in a field, the product is empty and both sides are
zero rings. Inverting a nonzero element $`r \in v` in $`\mathcal{O}_v` gives the completed field
$`K_v` ({forward}`IsDedekindDomain.HeightOneSpectrum.isLocalization_away_adicCompletion`), so
inverting $`2` in a dyadic factor gives its fraction field.

## Main definitions

* {forward}`IsDedekindDomain.HeightOneSpectrum.adicCompletionAsIdealAlgEquivIntegers`: the
  $`R`-algebra isomorphism
  $`\operatorname{AdicCompletion}(v, R) \simeq_{R\text{-alg}} \mathcal{O}_v` (completing $`R` at the
  ideal of $`v`).
* {forward}`Ideal.adicCompletionAlgEquivPi`: for $`I \ne \bot`, the $`R`-algebra isomorphism
  $`\operatorname{AdicCompletion}(I, R) \simeq_{R\text{-alg}} \prod_{v \supseteq I} \mathcal{O}_v`.

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.mk_adicCompletionAsIdealAlgEquivIntegers`: modulo
  $`\mathfrak{m}^n`, the isomorphism
  {forward (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionAsIdealAlgEquivIntegers)}`adicCompletionAsIdealAlgEquivIntegers`
  is the projection of the completion to $`R / v^n`.
* {forward}`Ideal.adicCompletionAlgEquivPi_apply`: each coordinate of
  {forward (full := Ideal.adicCompletionAlgEquivPi)}`adicCompletionAlgEquivPi` is the canonical map
  $`\lim R / I^n \to \lim R / v^n` followed by
  {forward (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionAsIdealAlgEquivIntegers)}`adicCompletionAsIdealAlgEquivIntegers`.
  With {name}`AdicCompletion.ofPowLe_of` and
  {forward (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionAsIdealAlgEquivIntegers_of)}`adicCompletionAsIdealAlgEquivIntegers_of`,
  {tactic}`simp` reduces each coordinate on $`R` to the canonical map $`R \to \mathcal{O}_v`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.isLocalization_away_adicCompletion`:
  $`\mathcal{O}_v[1/r] = K_v` for a nonzero $`r \in v`.

## References

* N. Bourbaki, _Commutative Algebra_, Chapter III, §2, no. 13, Proposition 18.
* J. Neukirch, _Algebraic Number Theory_, Chapter II, §4.
* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, _Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of rings_,
  arXiv:2009.07225v4, proofs of Proposition 2.3.9 and Corollary 2.3.10, where the dyadic
  completion of a Dedekind domain is decomposed in this way.
-/

public section

open AdicCompletion IsLocalRing

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The {lean}`v`-adic completion $`\lim R / v^n` of a Dedekind domain is the ring of integers
$`\mathcal{O}_v` of the completion of its fraction field at {lean}`v`. -/
noncomputable def adicCompletionAsIdealAlgEquivIntegers :
    AdicCompletion v.asIdeal R ≃ₐ[R] v.adicCompletionIntegers K :=
  -- The `show` keeps the hypothesis in the `comap` form that `evalₐ_mapₐ` rewrites against.
  (AlgEquiv.ofBijective (mapₐ (Algebra.ofId R (v.adicCompletionIntegers K))
      (show v.asIdeal ≤ (maximalIdeal _).comap
          (Algebra.ofId R (v.adicCompletionIntegers K) : R →+* v.adicCompletionIntegers K) from
        (v.under_maximalIdeal_adicCompletionIntegers (K := K)).ge))
    (mapₐ_bijective _ _ fun n ↦ v.quotientMap_maximalIdeal_pow_bijective (K := K) n)).trans
    ((ofAlgEquiv (maximalIdeal (v.adicCompletionIntegers K))).symm.restrictScalars R)

/-- Modulo the {lean}`n`-th power of the maximal ideal of $`\mathcal{O}_v`,
{name}`adicCompletionAsIdealAlgEquivIntegers` is the projection of the completion to $`R / v^n`.
This characterizes {name}`adicCompletionAsIdealAlgEquivIntegers`, as $`\mathcal{O}_v` is
$`\mathfrak{m}`-adically separated. -/
@[simp]
theorem mk_adicCompletionAsIdealAlgEquivIntegers (n : ℕ) (x : AdicCompletion v.asIdeal R) :
    Ideal.Quotient.mk (maximalIdeal (v.adicCompletionIntegers K) ^ n)
        (v.adicCompletionAsIdealAlgEquivIntegers K x) =
      Ideal.quotientMap _ (algebraMap R (v.adicCompletionIntegers K))
        (v.under_maximalIdeal_pow_adicCompletionIntegers (K := K) n).ge
        (evalₐ v.asIdeal n x) := by
  rw [adicCompletionAsIdealAlgEquivIntegers, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    mk_ofAlgEquiv_symm, AlgEquiv.ofBijective_apply, evalₐ_mapₐ]
  -- `(Algebra.ofId R _).toRingHom` is `algebraMap R _` by definition.
  rfl

/-- {name}`adicCompletionAsIdealAlgEquivIntegers` extends the canonical map $`R \to \mathcal{O}_v`.
-/
@[simp]
theorem adicCompletionAsIdealAlgEquivIntegers_of (r : R) :
    v.adicCompletionAsIdealAlgEquivIntegers K (of v.asIdeal R r) =
      algebraMap R (v.adicCompletionIntegers K) r :=
  (v.adicCompletionAsIdealAlgEquivIntegers K).commutes r

/-- Inverting a nonzero element $`r \in v` of {lean}`R` in $`\mathcal{O}_v` gives the completion
$`K_v`. For instance $`\mathcal{O}_v[1/2] = K_v` at a prime {lean}`v` containing $`2`. The
hypothesis $`r \in v` is needed: an element outside {lean}`v` is already a unit of $`\mathcal{O}_v`.
-/
theorem isLocalization_away_adicCompletion {r : R} (hr0 : r ≠ 0) (hr : r ∈ v.asIdeal) :
    IsLocalization.Away (algebraMap R (v.adicCompletionIntegers K) r) (v.adicCompletion K) := by
  have : IsHausdorff (Ideal.span {algebraMap R (v.adicCompletionIntegers K) r})
      (v.adicCompletionIntegers K) :=
    .of_isLocalRing _ _ <| Ideal.span_singleton_eq_top.not.mpr <|
      (v.isUnit_algebraMap_adicCompletionIntegers_iff r).not.mpr (not_not.mpr hr)
  exact TauCeti.PreValuationRing.isLocalization_away_of_isFractionRing
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R _)).mpr hr0) _

end IsDedekindDomain.HeightOneSpectrum

open IsDedekindDomain HeightOneSpectrum

namespace Ideal

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] {I : Ideal R}

/-- *Decomposition of an ideal-adic completion of a Dedekind domain.* For a nonzero ideal {lean}`I`
of a Dedekind domain {lean}`R` with fraction field {lean}`K`, the {lean}`I`-adic completion
$`\lim R / I^n` is the product of the rings of integers $`\mathcal{O}_v` of the completions of
{lean}`K` at the finitely many height-one primes $`v \supseteq I`.

For $`I = (2)` and {lean}`K` of characteristic different from two, this is the decomposition of the
dyadic completion of {lean}`R` over its dyadic primes. -/
noncomputable def adicCompletionAlgEquivPi (hI : I ≠ ⊥) :
    AdicCompletion I R ≃ₐ[R]
      ∀ v : {v : HeightOneSpectrum R // I ≤ v.asIdeal}, v.val.adicCompletionIntegers K :=
  haveI := finite_heightOneSpectrum_le hI
  -- The `show` keeps the hypothesis in the `Pairwise` form that `coprimeEquiv_apply` rewrites
  -- against.
  (equivOfPowLe ⟨1, (pow_one I).le.trans (le_iInf fun v ↦ v.property)⟩
      (exists_iInf_heightOneSpectrum_pow_le hI)).trans <|
    (coprimeEquiv _ (show Pairwise _ from fun v w h ↦
        v.val.isCoprime_of_ne w.val (Subtype.coe_injective.ne h))).trans <|
      AlgEquiv.piCongrRight fun v ↦ v.val.adicCompletionAsIdealAlgEquivIntegers K

/-- The coordinate of {name}`adicCompletionAlgEquivPi` at $`v \supseteq I` is the canonical map
$`\lim R / I^n \to \lim R / v^n` followed by {name}`adicCompletionAsIdealAlgEquivIntegers`. -/
@[simp]
theorem adicCompletionAlgEquivPi_apply (hI : I ≠ ⊥) (x : AdicCompletion I R)
    (v : {v : HeightOneSpectrum R // I ≤ v.asIdeal}) :
    adicCompletionAlgEquivPi K hI x v =
      v.val.adicCompletionAsIdealAlgEquivIntegers K
        (ofPowLe ⟨1, (pow_one I).le.trans v.property⟩ x) := by
  rw [adicCompletionAlgEquivPi, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.piCongrRight_apply, coprimeEquiv_apply, equivOfPowLe_apply]
  congr 1
  -- The coordinate of `coprimeEquiv` is a `mapₐ` along the identity, which is an `ofPowLe`.
  have hv : ∃ k : ℕ, (⨅ w : {w : HeightOneSpectrum R // I ≤ w.asIdeal}, w.val.asIdeal) ^ k ≤
      v.val.asIdeal := ⟨1, (pow_one _).le.trans (iInf_le _ v)⟩
  generalize_proofs h₁ h₂ h₃
  rw [← ofPowLe_eq_mapₐ_id (A := R) hv h₂, AlgHom.restrictScalars_apply, ofPowLe_ofPowLe]

end Ideal
