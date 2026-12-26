/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.FieldTheory.Frobenius.PBasis
public import TauCeti.RingTheory.Derivation.PMonomialOperator
public import TauCeti.RingTheory.Kaehler.PBasis
import Mathlib.RingTheory.Localization.Integer
import TauCeti.FieldTheory.Frobenius.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius pushforward of a normal domain is free on $`p`-monomials

Let $`R` be an integrally closed domain of prime characteristic $`p` with fraction field $`K`, and
let $`x_1, \ldots, x_d \in R` and derivations $`\partial_1, \ldots, \partial_d` of $`R` be dual,
$`\partial_i x_j = \delta_{ij}`. If the $`x_j` generate $`K` over its subfield $`K^p` of $`p`-th
powers, then every $`f \in R` is uniquely a sum $`f = \sum_{\alpha} r_{\alpha}^p x^{\alpha}` with
$`r_{\alpha} \in R`, over the exponents $`\alpha \in \{0, \ldots, p - 1\}^d`: the map
$`(r_{\alpha})_{\alpha} \mapsto \sum_{\alpha} r_{\alpha}^p x^{\alpha}` is bijective. Read through
the Frobenius, this says that $`R`, as a module over itself by $`r \cdot f = r^p \cdot f`, is free
on the $`p`-monomials $`x^{\alpha}`.

Injectivity holds for any reduced $`R` ({name}`TauCeti.sum_pow_mul_pMonomial_injective`). For
surjectivity, write $`f = \sum_{\alpha} c_{\alpha}^p x^{\alpha}` with $`c_{\alpha} \in K`, as the
$`p`-monomials span $`K` over $`K^p`, and clear denominators:
$`s^p f = \sum_{\alpha} a_{\alpha}^p x^{\alpha}` with $`s \ne 0` and
$`a_{\alpha} = s c_{\alpha} \in R`. The operators $`\varphi_{\gamma}` of
{name}`TauCeti.exists_pMonomialOperators` are linear over $`p`-th powers and pick out the
coefficient of $`x^{\gamma}`, so $`s^p \varphi_{\gamma}(f) = a_{\gamma}^p`, that is
$`c_{\gamma}^p = \varphi_{\gamma}(f) \in R`. Hence $`c_{\gamma}` is integral over $`R`, and lies in
$`R` as $`R` is integrally closed.

Over a perfect ring $`k` of characteristic $`p` the generation hypothesis is a statement about
differentials: the $`x_j` generate $`K` over $`K^p` iff the $`dx_j` span $`\Omega_{K/k}`
({name}`TauCeti.adjoin_fieldRange_frobenius_eq_top_iff_span_D`). This is the form in which the
result enters the theorem of Duarte and Núñez-Betancourt. For the local ring $`R` of a normal
variety of dimension $`d` over a perfect field $`k` with a surjection $`\Omega_{R/k} \to R^d`,
coordinates with dual derivations come from
{name (scope := "TauCeti.RingTheory.Kaehler.Coordinates")}`KaehlerDifferential.exists_coordinates_of_kaehler_surjection`,
and their differentials span $`\Omega_{K/k}` once the kernel of the surjection vanishes at the
generic point. Then $`R` is free over its subring of $`p`-th powers, so the Frobenius of $`R` is
flat and $`R` is regular by Kunz's theorem. Duarte and Núñez-Betancourt prove the freeness by
comparing ranks at the primes of height one and using depth at the others; the integrality argument
above needs neither a Noetherian hypothesis nor any finiteness of the Frobenius.

Each hypothesis is needed. Over a perfect field $`k` of characteristic $`3`, take the cusp
$`R = k[t^2, t^3]` with $`x = t^2` and $`\partial = d/dx`, well defined since
$`\partial(y^2 - x^3) = 0` for $`y = t^3`. Then $`t^2` generates $`k(t)` over $`k(t^3)`, but $`R` is
not integrally closed, and $`t^3` is not of the form $`r^3 + s^3 x + u^3 x^2` with $`r, s, u \in R`.
Over the imperfect field $`k = \mathbb{F}_p(u)`, take $`R = k[s]` with $`x = s` and
$`\partial = d/ds`. The field $`k(s)` has degree $`p^2` over its $`p`-th powers, so $`s` does not
generate it, and $`u` is not of the form $`\sum_{\alpha < p} r_{\alpha}^p s^{\alpha}`. Over a
perfect field $`k` of characteristic $`p`, the element $`x = s^{p + 1}` of $`R = k[s]` generates
$`k(s)` over $`k(s^p)`, but has no dual derivation ($`\partial x = s^p \partial s` is never $`1`),
and $`s` is not of the form $`\sum_{\alpha < p} r_{\alpha}^p x^{\alpha}`.

## Main results

* {forward}`TauCeti.sum_pow_mul_pMonomial_surjective`: in an integrally closed domain whose fraction
  field is generated over its $`p`-th powers by coordinates with dual derivations, every element is
  $`\sum_{\alpha} r_{\alpha}^p x^{\alpha}`.
* {forward}`TauCeti.sum_pow_mul_pMonomial_bijective`: under the same hypotheses this representation
  is unique.
* {forward}`TauCeti.sum_pow_mul_pMonomial_bijective_of_span_D`: the same conclusion when the
  differentials of the coordinates span the differentials of the fraction field over a perfect ring.

## References

* D. Duarte, L. Núñez-Betancourt, _Nash blowups in prime characteristic_, Rev. Mat. Iberoam.
  38 (2022), proof of Theorem 3.10.
* A. Nobile, _Notes on Nash modification_, arXiv:2404.09102, Section 5.
-/

public section

open KaehlerDifferential

namespace TauCeti

/-- A ring with a fraction field {lean}`K` of prime exponential characteristic {lean}`p` is a domain
of characteristic {lean}`p`. -/
private theorem isDomain_and_charP_of_isFractionRing (p : ℕ) [Fact p.Prime] (R K : Type*)
    [CommRing R] [Field K] [ExpChar K p] [Algebra R K] [IsFractionRing R K] :
    IsDomain R ∧ CharP R p :=
  have : CharP K p := (expChar_prime_iff (R := K) Fact.out).mp ‹_›
  ⟨(IsFractionRing.isDomain_iff_isField (R := R) (K := K)).mpr (Field.toIsField K),
    (algebraMap R K).charP (IsFractionRing.injective R K) p⟩

variable {p : ℕ} [Fact p.Prime] {k R K : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [IsIntegrallyClosed R] [Field K] [ExpChar K p] [Algebra R K] [IsFractionRing R K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → R} {δ : ι → Derivation k R R}

/-- *Every element of a normal domain is a sum of {lean}`p`-th powers times {lean}`p`-monomials.*
Let {lean}`R` be an integrally closed domain with fraction field {lean}`K` of prime characteristic
{lean}`p`, and let $`x : \iota \to R` and {lean}`k`-derivations {lean}`δ : ι → Derivation k R R`,
indexed by a finite type, be dual: $`\delta(i)(x(j))` is $`1` for $`i = j` and $`0` otherwise. If
the $`x(j)` generate {lean}`K` over its subfield of {lean}`p`-th powers, then every $`f \in R` is
$`\sum_{\alpha} r_{\alpha}^p x^{\alpha}` for some $`r_{\alpha} \in R`, the sum running over the
exponents $`\alpha` in {lean}`ι →₀ Fin p`. -/
theorem sum_pow_mul_pMonomial_surjective (hδ : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (hx : IntermediateField.adjoin (frobenius K p).fieldRange
      (Set.range (algebraMap R K ∘ x)) = ⊤) :
    Function.Surjective fun r : (ι →₀ Fin p) → R ↦ ∑ α, r α ^ p * pMonomial p x α := by
  have hinj := IsFractionRing.injective R K
  obtain ⟨_, _⟩ := isDomain_and_charP_of_isFractionRing p R K
  obtain ⟨φ, hφ, hpow⟩ := exists_pMonomialOperators (p := p) hδ
  intro f
  -- Write `f = ∑_α b_α ^ p x^α` with `b_α ∈ K`, as the `p`-monomials span `K` over `K ^ p`.
  have hf : algebraMap R K f ∈ Submodule.span (frobenius K p).fieldRange
      (Set.range (pMonomial p (algebraMap R K ∘ x))) := by
    rw [(span_range_pMonomial_eq_top_iff _).mpr hx]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hf
  choose b hb using fun α ↦ (c α).property
  replace hc : ∑ α, b α ^ p * algebraMap R K (pMonomial p x α) = algebraMap R K f := by
    rw [← hc]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [Subfield.smul_def, ← hb, frobenius_def]
  -- Clear denominators: `s b_α = a_α` with `s` a nonzero divisor and `a_α ∈ R`, so
  -- `s ^ p f = ∑_α a_α ^ p x^α`.
  obtain ⟨s, hsb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ b
  choose a ha using fun α ↦ hsb α (Finset.mem_univ α)
  have hsum : (s : R) ^ p * f = ∑ α, a α ^ p * pMonomial p x α := by
    apply hinj
    simp only [map_mul, map_pow, map_sum, ha, Algebra.smul_def, mul_pow, ← hc, Finset.mul_sum,
      mul_assoc]
  have hs0 : algebraMap R K s ^ p ≠ 0 :=
    pow_ne_zero p (IsLocalization.to_map_ne_zero_of_mem_nonZeroDivisors K le_rfl s.property)
  -- The operator `φ_γ` picks out the coefficient of `x^γ`: `s ^ p φ_γ f = a_γ ^ p`, so
  -- `b_γ ^ p = φ_γ f` lies in `R`.
  have hpow_mem (γ : ι →₀ Fin p) : b γ ^ p = algebraMap R K (φ γ f) := by
    have hφf : (s : R) ^ p * φ γ f = a γ ^ p := by
      rw [← hpow, hsum]
      simp [map_sum, hpow, hφ]
    simpa [ha, Algebra.smul_def, mul_pow, hs0] using congrArg (algebraMap R K) hφf.symm
  -- So each `b_γ` is integral over `R`, hence in `R`.
  have hint (α : ι →₀ Fin p) : ∃ r : R, algebraMap R K r = b α :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (expChar_pos K p)
      (hpow_mem α ▸ isIntegral_algebraMap)
  choose r hr using hint
  refine ⟨r, hinj ?_⟩
  simp [map_sum, hr, ← hc]

/-- *The Frobenius pushforward of a normal domain is free on {lean}`p`-monomials.* Under the
hypotheses of {name}`TauCeti.sum_pow_mul_pMonomial_surjective`, every $`f \in R` is uniquely
$`\sum_{\alpha} r_{\alpha}^p x^{\alpha}` with $`r_{\alpha} \in R`: the map
$`(r_{\alpha})_{\alpha} \mapsto \sum_{\alpha} r_{\alpha}^p x^{\alpha}` is bijective. -/
theorem sum_pow_mul_pMonomial_bijective (hδ : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (hx : IntermediateField.adjoin (frobenius K p).fieldRange
      (Set.range (algebraMap R K ∘ x)) = ⊤) :
    Function.Bijective fun r : (ι →₀ Fin p) → R ↦ ∑ α, r α ^ p * pMonomial p x α := by
  obtain ⟨_, _⟩ := isDomain_and_charP_of_isFractionRing p R K
  exact ⟨sum_pow_mul_pMonomial_injective hδ, sum_pow_mul_pMonomial_surjective hδ hx⟩

/-- *Freeness of the Frobenius pushforward from differentials.* Let {lean}`R` be an integrally
closed domain with fraction field {lean}`K` of prime characteristic {lean}`p`, let {lean}`k` be a
perfect ring with {lean}`[Algebra k K]`, and let $`x : \iota \to R` and derivations
{lean}`δ : ι → Derivation k R R` be dual: $`\delta(i)(x(j))` is $`1` for $`i = j` and $`0`
otherwise. If the differentials of the $`x(j)` span {lean}`Ω[K⁄k]`, then every $`f \in R` is
uniquely $`\sum_{\alpha} r_{\alpha}^p x^{\alpha}` with $`r_{\alpha} \in R`. -/
theorem sum_pow_mul_pMonomial_bijective_of_span_D [Algebra k K] [PerfectRing k p]
    (hδ : ∀ i j, δ i (x j) = if i = j then 1 else 0)
    (hx : Submodule.span K (Set.range fun j ↦ D k K (algebraMap R K (x j))) = ⊤) :
    Function.Bijective fun r : (ι →₀ Fin p) → R ↦ ∑ α, r α ^ p * pMonomial p x α :=
  sum_pow_mul_pMonomial_bijective hδ <|
    (adjoin_fieldRange_frobenius_eq_top_iff_span_D
      (algebraMap_mem_fieldRange_frobenius_of_perfectRing p) _).mpr hx

end TauCeti
