/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.Iwasawa.Char.Ideal

import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Height
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Length
import TauCeti.RingTheory.Localization.AtPrime.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The divisorial characteristic ideal of a torsion module

Let $`M` be a finitely generated torsion module over a noetherian normal domain $`A`, with
characteristic divisor
$`\operatorname{div}_A(M) = \sum_{\mathfrak{p}} \operatorname{length}_{A_{\mathfrak{p}}}(M_{\mathfrak{p}})\,[\mathfrak{p}]`
({name}`TauCeti.Iwasawa.charDivisor`). Its _divisorial characteristic ideal_ is the ideal of $`A`
cut out by the localizations at the height-one primes:

  $`\operatorname{Ch}_A(M) = \{ a \in A \mid a \in \mathfrak{m}_{\mathfrak{p}}^{\operatorname{length}_{A_{\mathfrak{p}}}(M_{\mathfrak{p}})} \text{ in } A_{\mathfrak{p}} \text{ for every prime } \mathfrak{p} \text{ of height one} \}`,

the intersection of the symbolic powers $`\mathfrak{p}^{n_{\mathfrak{p}}}` of the primes of
$`\operatorname{div}_A(M)`. Over a unique factorization domain such as $`\mathbb{Z}_p[[T]]` it is
the principal characteristic ideal {name}`TauCeti.Iwasawa.charIdeal`, the product
$`\prod_{\mathfrak{p}} \mathfrak{p}^n_{\mathfrak{p}}`. Over a normal domain which is not factorial,
such as the normal coefficient ring of a Hida family, the height-one primes need not be principal
and the product $`\prod_{\mathfrak{p}} \mathfrak{p}^n_{\mathfrak{p}}` need not be the intersection
of its localizations at the height-one primes. There $`\operatorname{Ch}_A(M)` is the characteristic
ideal against which $`p`-adic $`L`-functions are compared: its order at every height-one prime
$`\mathfrak{p}` is the length of $`M_{\mathfrak{p}}`.

## Main definitions

* {forward}`TauCeti.Iwasawa.divisorialCharIdeal` applied to $`A` and $`M`: the divisorial
  characteristic ideal of $`M`.

## Main results

* {forward}`TauCeti.Iwasawa.mem_divisorialCharIdeal_iff`: the membership criterion at the
  localizations.
* {forward}`TauCeti.Iwasawa.map_divisorialCharIdeal_of_height_eq_one`: at a prime $`\mathfrak{p}` of
  height one,
  $`\operatorname{Ch}_A(M) A_{\mathfrak{p}} = \mathfrak{m}_{\mathfrak{p}}^{\operatorname{length}_{A_{\mathfrak{p}}}(M_{\mathfrak{p}})}`.
* {forward}`TauCeti.Iwasawa.divisorialCharIdeal_eq_iInf_comap_map`: $`\operatorname{Ch}_A(M)` is
  divisorial, the intersection of its localizations at the primes of height one.
* {forward}`TauCeti.Iwasawa.divisorialCharIdeal_eq_of_exact`: in a short exact sequence
  $`0 \to M \to N \to P \to 0`, $`\operatorname{Ch}_A(N)` is the divisorial hull of
  $`\operatorname{Ch}_A(M) \operatorname{Ch}_A(P)`.
* {forward}`TauCeti.Iwasawa.charIdeal_le_divisorialCharIdeal` and
  {forward}`TauCeti.Iwasawa.divisorialCharIdeal_eq_charIdeal`: the product ideal is contained in
  $`\operatorname{Ch}_A(M)`, with equality over a unique factorization domain.
* {forward}`TauCeti.Iwasawa.fittingIdeal_le_divisorialCharIdeal`: over a noetherian normal domain
  the zeroth Fitting ideal is contained in $`\operatorname{Ch}_A(M)`.
* {forward}`TauCeti.Iwasawa.divisorialCharIdeal_eq_iInf_comap_map_fittingIdeal`: for torsion $`M`,
  $`\operatorname{Ch}_A(M)` is the divisorial hull of $`\operatorname{Fitt}_0(M)`, so it lies in
  every divisorial ideal containing $`\operatorname{Fitt}_0(M)`
  ({forward}`TauCeti.Iwasawa.divisorialCharIdeal_le_of_fittingIdeal_le`).
* {forward}`TauCeti.Iwasawa.divisorialCharIdeal_eq_top_iff`: $`\operatorname{Ch}_A(M) = A` iff $`M`
  is pseudo-null.

## References

* N. Bourbaki, _Commutative Algebra_, Chapter VII, §4.
* C. Skinner and E. Urban, _The Iwasawa main conjectures for GL₂_, Invent. Math. 195 (2014),
  §3.1.8.
-/

public section

open IsLocalRing

namespace TauCeti.Iwasawa

variable (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M]

/-- The _divisorial characteristic ideal_ of a module {lean}`M` over a commutative ring {lean}`A`:
the elements of {lean}`A` whose image in $`A_{\mathfrak{p}}` lies in
$`\mathfrak{m}_{\mathfrak{p}}^{\operatorname{div}_A(M)(\mathfrak{p})}` for every prime
$`\mathfrak{p}`. Only the primes of height one in the support of the characteristic divisor
$`\operatorname{div}_A(M)` impose a condition. It is meant for finitely generated torsion modules
over a noetherian normal domain, and agrees with {name}`TauCeti.Iwasawa.charIdeal` over a unique
factorization domain ({forward}`divisorialCharIdeal_eq_charIdeal`). -/
noncomputable def divisorialCharIdeal : Ideal A :=
  ⨅ 𝔭 : PrimeSpectrum A, (maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭).comap
    (algebraMap A (Localization.AtPrime 𝔭.asIdeal))

variable {A M}

/-- The divisorial characteristic ideal as an intersection over all primes. -/
theorem divisorialCharIdeal_def : divisorialCharIdeal A M = ⨅ 𝔭 : PrimeSpectrum A,
    (maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭).comap
      (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) :=
  (rfl)

/-- An element lies in the divisorial characteristic ideal iff its image in each localization
$`A_{\mathfrak{p}}` lies in $`\mathfrak{m}_{\mathfrak{p}}^{\operatorname{div}_A(M)(\mathfrak{p})}`.
-/
theorem mem_divisorialCharIdeal_iff {a : A} :
    a ∈ divisorialCharIdeal A M ↔ ∀ 𝔭 : PrimeSpectrum A,
      algebraMap A (Localization.AtPrime 𝔭.asIdeal) a ∈
        maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭 := by
  simp only [divisorialCharIdeal_def, Ideal.mem_iInf, Ideal.mem_comap]

/-- A prime outside the support of the characteristic divisor imposes no condition. -/
private theorem comap_maximalIdeal_pow_charDivisor_eq_top {𝔭 : PrimeSpectrum A}
    (h : charDivisor A M 𝔭 = 0) :
    (maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭).comap
      (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) = ⊤ := by
  rw [h, pow_zero, Ideal.one_eq_top, Ideal.comap_top]

/-- The divisorial characteristic ideal as an intersection over the primes of height one. -/
theorem divisorialCharIdeal_eq_iInf_height_eq_one :
    divisorialCharIdeal A M = ⨅ (𝔭 : PrimeSpectrum A) (_ : 𝔭.asIdeal.height = 1),
      (maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭).comap
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  refine le_antisymm (le_iInf₂ fun 𝔭 _ ↦ iInf_le _ 𝔭) (le_iInf fun 𝔭 ↦ ?_)
  by_cases h : 𝔭.asIdeal.height = 1
  · exact iInf₂_le 𝔭 h
  · rw [comap_maximalIdeal_pow_charDivisor_eq_top (charDivisor_apply_of_height_ne_one h)]
    exact le_top

/-- The divisorial characteristic ideal is the finite intersection over the support of the
characteristic divisor. -/
private theorem divisorialCharIdeal_eq_finsetInf : divisorialCharIdeal A M =
    (charDivisor A M).support.inf fun 𝔭 ↦
      (maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭).comap
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  rw [Finset.inf_eq_iInf]
  refine le_antisymm (le_iInf₂ fun 𝔭 _ ↦ iInf_le _ 𝔭) (le_iInf fun 𝔭 ↦ ?_)
  by_cases h : 𝔭 ∈ (charDivisor A M).support
  · exact iInf₂_le 𝔭 h
  · rw [comap_maximalIdeal_pow_charDivisor_eq_top (Finsupp.notMem_support_iff.mp h)]
    exact le_top

/-- At a prime {lean}`𝔭` of height one, the divisorial characteristic ideal generates
$`\mathfrak{m}_{\mathfrak{p}}^{\operatorname{div}_A(M)(\mathfrak{p})}` in $`A_{\mathfrak{p}}`: its
order at {lean}`𝔭` is the multiplicity of {lean}`𝔭` in $`\operatorname{div}_A(M)`, which is the
length of $`M_{\mathfrak{p}}` when {lean}`M` is finitely generated and torsion over a noetherian
ring. -/
theorem map_divisorialCharIdeal_of_height_eq_one {𝔭 : PrimeSpectrum A}
    (h : 𝔭.asIdeal.height = 1) :
    (divisorialCharIdeal A M).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) =
      maximalIdeal (Localization.AtPrime 𝔭.asIdeal) ^ charDivisor A M 𝔭 := by
  refine le_antisymm ((Ideal.map_mono (iInf_le _ 𝔭)).trans_eq
    (IsLocalization.map_under 𝔭.asIdeal.primeCompl _ _)) ?_
  rw [divisorialCharIdeal_eq_finsetInf,
    ← IsLocalization.mapFrameHom_apply 𝔭.asIdeal.primeCompl, map_finset_inf]
  refine Finset.le_inf fun 𝔮 h𝔮 ↦ ?_
  rw [Function.comp_apply, IsLocalization.mapFrameHom_apply]
  obtain rfl | hne := eq_or_ne 𝔮 𝔭
  · exact (IsLocalization.map_under 𝔮.asIdeal.primeCompl _ _).ge
  -- A prime `𝔮 ≠ 𝔭` of height one is not contained in `𝔭`; a power of `x ∈ 𝔮 \ 𝔭` lies in the
  -- `𝔮`-term and becomes a unit in `A_𝔭`.
  have h𝔮1 := height_eq_one_of_mem_support_charDivisor h𝔮
  have : 𝔮.asIdeal.FiniteHeight := (Ideal.finiteHeight_iff _).mpr (.inr (by simp [h𝔮1]))
  obtain ⟨x, hx𝔮, hx𝔭⟩ := Set.not_subset.mp fun hle : 𝔮.asIdeal ≤ 𝔭.asIdeal ↦
    hne (PrimeSpectrum.ext (Ideal.eq_of_le_of_height_le _ hle (h.trans h𝔮1.symm).le))
  have hmem : x ^ charDivisor A M 𝔮 ∈ (maximalIdeal (Localization.AtPrime 𝔮.asIdeal) ^
      charDivisor A M 𝔮).comap (algebraMap A (Localization.AtPrime 𝔮.asIdeal)) := by
    rw [Ideal.mem_comap, map_pow]
    refine Ideal.pow_mem_pow ?_ _
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hx𝔮
  rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hmem)
    (IsLocalization.map_units _ (⟨_, fun hx ↦ hx𝔭 (𝔭.isPrime.mem_of_pow_mem _ hx)⟩ :
      𝔭.asIdeal.primeCompl))]
  exact le_top

/-- *The divisorial characteristic ideal is divisorial*: it is the intersection of its
localizations at the primes of height one. -/
theorem divisorialCharIdeal_eq_iInf_comap_map :
    divisorialCharIdeal A M = ⨅ (𝔭 : PrimeSpectrum A) (_ : 𝔭.asIdeal.height = 1),
      ((divisorialCharIdeal A M).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal))).comap
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  conv_lhs => rw [divisorialCharIdeal_eq_iInf_height_eq_one]
  exact iInf_congr fun 𝔭 ↦ iInf_congr fun h ↦ by rw [map_divisorialCharIdeal_of_height_eq_one h]

/-- The divisorial characteristic ideal is the unit ideal exactly when the characteristic divisor
vanishes. -/
theorem divisorialCharIdeal_eq_top_iff_charDivisor_eq_zero :
    divisorialCharIdeal A M = ⊤ ↔ charDivisor A M = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun 𝔭 ↦ ?_, fun h ↦ ?_⟩
  · have h1 := mem_divisorialCharIdeal_iff.mp (h ▸ Submodule.mem_top : (1 : A) ∈ _) 𝔭
    rw [map_one] at h1
    by_contra hne
    exact (maximalIdeal.isMaximal _).ne_top
      ((Ideal.eq_top_iff_one _).mpr (Ideal.pow_le_self hne h1))
  · simp [divisorialCharIdeal_def, h]

/-- The divisorial characteristic ideal of a pseudo-null module is the unit ideal. -/
@[simp]
theorem IsPseudoNull.divisorialCharIdeal_eq_top (h : IsPseudoNull A M) :
    divisorialCharIdeal A M = ⊤ :=
  divisorialCharIdeal_eq_top_iff_charDivisor_eq_zero.mpr h.charDivisor_eq_zero

/-- The divisorial characteristic ideal of the zero module is the unit ideal. -/
@[simp]
theorem divisorialCharIdeal_of_subsingleton [Subsingleton M] : divisorialCharIdeal A M = ⊤ :=
  IsPseudoNull.of_subsingleton.divisorialCharIdeal_eq_top

/-- A finitely generated torsion module over a noetherian ring has divisorial characteristic
ideal {lean}`A` iff it is pseudo-null. -/
theorem divisorialCharIdeal_eq_top_iff [IsNoetherianRing A] [Module.Finite A M]
    (hM : Module.IsTorsion A M) : divisorialCharIdeal A M = ⊤ ↔ IsPseudoNull A M := by
  rw [divisorialCharIdeal_eq_top_iff_charDivisor_eq_zero, charDivisor_eq_zero_iff hM]

variable {N P : Type*} [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]

/-- The divisorial characteristic ideal is invariant under pseudo-isomorphism. -/
theorem IsPseudoIsomorphism.divisorialCharIdeal_eq {f : M →ₗ[A] N}
    (hf : IsPseudoIsomorphism f) : divisorialCharIdeal A M = divisorialCharIdeal A N := by
  rw [divisorialCharIdeal_def, divisorialCharIdeal_def, hf.charDivisor_eq]

/-- *The divisorial characteristic ideal in a short exact sequence.* For a short exact sequence
$`0 \to M \to N \to P \to 0` of finitely generated torsion modules over a noetherian ring,
$`\operatorname{Ch}_A(N)` is the divisorial hull of the product
$`\operatorname{Ch}_A(M) \operatorname{Ch}_A(P)`: the intersection of its localizations at the
primes of height one. -/
theorem divisorialCharIdeal_eq_of_exact [IsNoetherianRing A] [Module.Finite A N]
    (hN : Module.IsTorsion A N) {f : M →ₗ[A] N} {g : N →ₗ[A] P} (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    divisorialCharIdeal A N = ⨅ (𝔭 : PrimeSpectrum A) (_ : 𝔭.asIdeal.height = 1),
      ((divisorialCharIdeal A M * divisorialCharIdeal A P).map
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal))).comap
          (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  rw [divisorialCharIdeal_eq_iInf_height_eq_one]
  refine iInf_congr fun 𝔭 ↦ iInf_congr fun h ↦ ?_
  rw [Ideal.map_mul, map_divisorialCharIdeal_of_height_eq_one h,
    map_divisorialCharIdeal_of_height_eq_one h, ← pow_add,
    charDivisor_eq_add_of_exact hN hfg hf hg, add_apply]

/-- In a short exact sequence $`0 \to M \to N \to P \to 0` of finitely generated torsion modules
over a noetherian ring, $`\operatorname{Ch}_A(M) \operatorname{Ch}_A(P) \le \operatorname{Ch}_A(N)`.
-/
theorem mul_divisorialCharIdeal_le_of_exact [IsNoetherianRing A] [Module.Finite A N]
    (hN : Module.IsTorsion A N) {f : M →ₗ[A] N} {g : N →ₗ[A] P} (hfg : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) :
    divisorialCharIdeal A M * divisorialCharIdeal A P ≤ divisorialCharIdeal A N := by
  rw [divisorialCharIdeal_eq_of_exact hN hfg hf hg]
  exact le_iInf₂ fun _ _ ↦ Ideal.le_comap_map

/-- The characteristic ideal $`\prod_{\mathfrak{p}} \mathfrak{p}^n_{\mathfrak{p}}` is contained in
the divisorial characteristic ideal. -/
theorem charIdeal_le_divisorialCharIdeal : charIdeal A M ≤ divisorialCharIdeal A M :=
  le_iInf fun 𝔭 ↦ Ideal.map_le_iff_le_comap.mp <|
    (Ideal.map_mono (charIdeal_le_pow_charDivisor 𝔭)).trans_eq
      (by rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal])

/-- For a prime {lean}`𝔭` of height one, the divisorial characteristic ideal of $`A / \mathfrak{p}`
is {lean}`𝔭`. -/
@[simp]
theorem divisorialCharIdeal_quotient_of_height_eq_one {𝔭 : Ideal A} [𝔭.IsPrime]
    (h : 𝔭.height = 1) : divisorialCharIdeal A (A ⧸ 𝔭) = 𝔭 := by
  refine le_antisymm ?_ ((charIdeal_quotient_of_height_eq_one h).symm.trans_le
    charIdeal_le_divisorialCharIdeal)
  refine (iInf_le _ ⟨𝔭, inferInstance⟩).trans_eq ?_
  rw [charDivisor_quotient_of_height_eq_one h, Finsupp.single_eq_same, pow_one]
  exact Localization.AtPrime.under_maximalIdeal

/-- *Agreement with the characteristic ideal over a unique factorization domain.* Over a unique
factorization domain every prime $`\mathfrak{p}` of height one is principal, generated by a prime
element $`\pi_{\mathfrak{p}}`, and the divisorial characteristic ideal is the principal ideal
$`\operatorname{charIdeal}(A, M) = (\prod_{\mathfrak{p}} \pi_{\mathfrak{p}}^{n_{\mathfrak{p}}})`. -/
theorem divisorialCharIdeal_eq_charIdeal [IsDomain A] [UniqueFactorizationMonoid A] :
    divisorialCharIdeal A M = charIdeal A M := by
  classical
  refine le_antisymm (fun a ha ↦ ?_) charIdeal_le_divisorialCharIdeal
  -- Choose a prime generator `π 𝔭` of every prime `𝔭` in the support of the divisor.
  obtain ⟨π, hπ, hchar⟩ := exists_prime_charIdeal_eq_span_prod (A := A) (M := M)
  rw [hchar, Finsupp.prod, Ideal.mem_span_singleton]
  refine Finset.prod_dvd_of_isRelPrime (fun 𝔭 h𝔭 𝔮 h𝔮 hne ↦ IsRelPrime.pow ?_) fun 𝔭 h𝔭 ↦ ?_
  · -- Generators of distinct primes of height one are not associated.
    refine (hπ 𝔭 h𝔭).1.irreducible.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ hne ?_
    refine PrimeSpectrum.ext ?_
    rw [(hπ 𝔭 h𝔭).2, (hπ 𝔮 h𝔮).2, Ideal.span_singleton_eq_span_singleton]
    exact (hπ 𝔭 h𝔭).1.associated_of_dvd (hπ 𝔮 h𝔮).1 hdvd
  · have h := mem_divisorialCharIdeal_iff.mp ha 𝔭
    rwa [← Ideal.mem_comap, ← Ideal.under_def,
      Localization.AtPrime.under_maximalIdeal_pow_eq_span_pow (hπ 𝔭 h𝔭).1
        (hπ 𝔭 h𝔭).2, Ideal.mem_span_singleton] at h

/-- At a prime {lean}`𝔭` of height one, the zeroth Fitting ideal and the divisorial characteristic
ideal of a finitely generated torsion module over a noetherian normal domain generate the same ideal
$`\mathfrak{m}_{\mathfrak{p}}^{\operatorname{length}_{A_{\mathfrak{p}}}(M_{\mathfrak{p}})}` of the
discrete valuation ring $`A_{\mathfrak{p}}`. -/
theorem map_fittingIdeal_eq_map_divisorialCharIdeal [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Module.Finite A M] (hM : Module.IsTorsion A M) {𝔭 : PrimeSpectrum A}
    (h : 𝔭.asIdeal.height = 1) :
    (fittingIdeal A M 0).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) =
      (divisorialCharIdeal A M).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  have : IsDiscreteValuationRing (Localization.AtPrime 𝔭.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one h _
  have hbc := IsLocalizedModule.isBaseChange 𝔭.asIdeal.primeCompl (Localization.AtPrime 𝔭.asIdeal)
    (LocalizedModule.mkLinearMap 𝔭.asIdeal.primeCompl M)
  rw [← hbc.fittingIdeal_eq_map, map_divisorialCharIdeal_of_height_eq_one h,
    fittingIdeal_zero_eq_maximalIdeal_pow_of_length_eq (coe_charDivisor_apply hM h).symm]

/-- *The zeroth Fitting ideal lies in the divisorial characteristic ideal.* For a finitely generated
module {lean}`M` over a noetherian normal domain,
$`\operatorname{Fitt}_0(M) \le \operatorname{Ch}_A(M)`. -/
theorem fittingIdeal_le_divisorialCharIdeal [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Module.Finite A M] :
    fittingIdeal A M 0 ≤ divisorialCharIdeal A M := by
  by_cases hM : Module.IsTorsion A M
  swap
  · rw [← fittingIdeal_zero_ne_bot_iff_isTorsion, not_not] at hM
    exact hM ▸ bot_le
  rw [divisorialCharIdeal_eq_iInf_comap_map]
  exact le_iInf₂ fun 𝔭 h ↦ Ideal.map_le_iff_le_comap.mp
    (map_fittingIdeal_eq_map_divisorialCharIdeal hM h).le

/-- *The divisorial characteristic ideal is the divisorial hull of the zeroth Fitting ideal.* For a
finitely generated torsion module {lean}`M` over a noetherian normal domain,
$`\operatorname{Ch}_A(M)` is the intersection of the localizations of $`\operatorname{Fitt}_0(M)` at
the primes of height one. -/
theorem divisorialCharIdeal_eq_iInf_comap_map_fittingIdeal [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Module.Finite A M] (hM : Module.IsTorsion A M) :
    divisorialCharIdeal A M = ⨅ (𝔭 : PrimeSpectrum A) (_ : 𝔭.asIdeal.height = 1),
      ((fittingIdeal A M 0).map (algebraMap A (Localization.AtPrime 𝔭.asIdeal))).comap
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) := by
  conv_lhs => rw [divisorialCharIdeal_eq_iInf_comap_map]
  exact iInf_congr fun 𝔭 ↦ iInf_congr fun h ↦ by
    rw [map_fittingIdeal_eq_map_divisorialCharIdeal hM h]

/-- *$`\operatorname{Ch}_A(M)` is the least divisorial ideal containing
$`\operatorname{Fitt}_0(M)`.* Let {lean}`M` be a finitely generated torsion module over a noetherian
normal domain and {lean}`I` an ideal containing the intersection of its localizations at the primes
of height one. If $`\operatorname{Fitt}_0(M) \le I`, then $`\operatorname{Ch}_A(M) \le I`. -/
theorem divisorialCharIdeal_le_of_fittingIdeal_le [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [Module.Finite A M] (hM : Module.IsTorsion A M) {I : Ideal A}
    (hI : ⨅ (𝔭 : PrimeSpectrum A) (_ : 𝔭.asIdeal.height = 1),
      (I.map (algebraMap A (Localization.AtPrime 𝔭.asIdeal))).comap
        (algebraMap A (Localization.AtPrime 𝔭.asIdeal)) ≤ I)
    (hFI : fittingIdeal A M 0 ≤ I) : divisorialCharIdeal A M ≤ I := by
  rw [divisorialCharIdeal_eq_iInf_comap_map_fittingIdeal hM]
  exact (iInf₂_mono fun _ _ ↦ Ideal.comap_mono (Ideal.map_mono hFI)).trans hI

end TauCeti.Iwasawa

/-- The divisorial characteristic ideal is invariant under linear equivalence. -/
theorem LinearEquiv.divisorialCharIdeal_eq {A M N : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    TauCeti.Iwasawa.divisorialCharIdeal A M = TauCeti.Iwasawa.divisorialCharIdeal A N :=
  (TauCeti.Iwasawa.IsPseudoIsomorphism.of_bijective e.bijective).divisorialCharIdeal_eq

end
