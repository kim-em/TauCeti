/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm
import TauCeti.Analysis.Polynomial.PairedInterpolation
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.NormalForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral coefficients of theta functions with integral torsion values

Let $`(\Lambda, t, a_1)` be a normalised pointed lattice ({name}`PeriodPair.IsNormalizedPointed`)
and $`\iota : \mathbb{C} \to K` a ring homomorphism into an ultrametric normed field with
$`\|\iota a_1^4 - 64\| = 1`. Let $`f = \theta^m (P_0(x) + y P_1(x))` off $`t + \Lambda`, where
$`\theta` is the translated theta function and $`x`, $`y` are the translated coordinates. If every
torsion value of $`f` in degree $`m` is integral at $`\iota`, then so is every coefficient of $`P_0`
and $`P_1`. Hence, if $`f` lies in the theta space of degree $`m` of $`\theta`, it is a combination,
with coefficients integral at $`\iota`, of the monomial sections $`\theta^a (\sigma^2)^b G^c` with
$`c \le 1` and $`a + 2b + 3c = m`.

## Main results

* {forward}`PeriodPair.IsNormalizedPointed.norm_coeff_le_one_of_eq_translatedTheta_pow_mul`: the
  coefficients of $`P_0` and $`P_1` are integral.
* {forward}`PeriodPair.IsNormalizedPointed.mem_span_monomialSection_of_norm_torsionValue_le_one`:
  for $`f` in the theta space of degree $`m` with integral torsion values, $`f` lies in the span of
  the monomial sections over the preimage under $`\iota` ({name}`Subring.comap`) of
  {name}`Subring.unitClosedBall` $`K`. It combines the normal form
  ({name}`PeriodPair.IsNormalizedPointed.exists_eq_translatedTheta_pow_mul_eval`), the integrality
  of its coefficients, and the expansion over a subring
  ({name}`PeriodPair.IsNormalizedPointed.mem_span_monomialSection_of_coeff_mem`).
* {forward}`PeriodPair.IsNormalizedPointed.exists_integral_expansion_of_even`: for even $`f` the
  expansion is $`f = \sum_i P_i \theta^{m - 2i} (\sigma^2)^i` with $`P` integral at $`\iota`, and
  the Taylor series of $`f` at $`0` is $`\theta^m P(x)`.
* {forward}`PeriodPair.IsNormalizedPointed.exists_map_taylorSeries_eq_translatedTheta_pow_mul`: the
  mapped Taylor series of $`f` at $`0` equals $`\theta^m \cdot u` for some
  $`u \in \mathcal{O}[\![y]\!]`.

## Implementation notes

At the halving points $`v_i = t / 2^{i + 1}` the theta torsion values are units, so the values of
$`F = P_0(x) + y P_1(x)` at $`\pm v_i` are integral. As $`x` is even, these are the paired samples
$`P_0(x(v_i)) + y(\pm v_i) P_1(x(v_i))`. The nodes $`x(v_i)` are integral with pairwise differences
of norm $`1`, $`y(v_i)` is integral and $`y(v_i) - y(-v_i) = x'(v_i)` is a unit
({module}`TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm`), so paired
interpolation ({name}`Polynomial.forall_norm_coeff_le_iff_norm_paired_eval_le`) makes the
coefficients integral.

## References

* K. Bannai and S. Kobayashi, *Algebraic theta functions and the p-adic interpolation of
  Eisenstein–Kronecker numbers*, Duke Math. J. *153* (2010), 229–295: the informal origin of the
  integrality principle. They expand theta functions of CM elliptic curves integrally at ordinary
  primes $`p \ge 5`; here the principle holds for any normalised pointed lattice and any ultrametric
  place $`\iota` with $`\|\iota a_1^4 - 64\| = 1`, ordinary or not.
* The statements and proofs are adapted from
  [New.CMLattice.norm\_coeff\_le\_one\_of\_hasIntegralValues][IntegralSections-395],
  [New.CMLattice.mem\_span\_monomialSection][IntegralSections-435],
  [New.CMLattice.exists\_polynomial\_of\_even][IntegralSections-471] (the source of
  {forward}`PeriodPair.IsNormalizedPointed.exists_integral_expansion_of_even`), and
  the source's lemma expressing the Taylor series as a power of theta times a series in
  [grh/src/Lib/CM/Integrality/IntegralSections.lean][IntegralSections] of
  [grh-lean](https://github.com/lsernau/grh-lean) (commit [72fead1][grhlean-72fead1], Apache 2.0,
  Copyright 2026 Anthropic, PBC), generalized from CM lattices and $`\mathbb{C}_p` to normalised
  pointed lattices with $`\|\iota a_1^4 - 64\| = 1` and any ultrametric normed field.

[IntegralSections]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/IntegralSections.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[IntegralSections-395]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/IntegralSections.lean#L395
[IntegralSections-435]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/IntegralSections.lean#L435
[IntegralSections-471]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/IntegralSections.lean#L471
-/

public section

open scoped Polynomial
open TauCeti

namespace PeriodPair.IsNormalizedPointed

variable {L : PeriodPair} {t a₁ : ℂ} {K : Type*} [NormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
/-- Let $`f = \theta^m (P_0(x) + y P_1(x))` off $`t + \Lambda` have integral torsion values in
degree {lean}`m`. At a torsion point {lean}`u` where the theta torsion value is a unit, the factor
$`P_0(x) + y P_1(x)` has an integral value at {lean}`u`. -/
private theorem norm_eval_add_mul_eval_le_one (ι : ℂ →+* K) {f : ℂ → ℂ}
    {m : ℕ} {P₀ P₁ : ℂ[X]}
    (h_eq : ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m *
      (P₀.eval (L.translatedX t z) + L.translatedY t a₁ z * P₁.eval (L.translatedX t z)))
    (h_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L.lattice →
      ‖ι ((m • ZLattice.sigmaSignData L.lattice).torsionValue f u)‖ ≤ 1)
    {u : ℂ} {k : ℕ} (hk : k ≠ 0) (hku : (k : ℂ) * u ∈ L.lattice)
    (hθu : ‖ι ((ZLattice.sigmaSignData L.lattice).twistedTranslate u
      (L.translatedTheta t) 0)‖ = 1) :
    ‖ι (P₀.eval (L.translatedX t u) + L.translatedY t a₁ u * P₁.eval (L.translatedX t u))‖ ≤ 1 := by
  have hθu' : ‖ι ((ZLattice.sigmaSignData L.lattice).torsionValue 1 u)‖ *
      ‖ι (L.translatedTheta t u)‖ = 1 := by
    simpa [AppellHumbertData.torsionValue_eq] using hθu
  have hval := h_int u k hk hku
  rw [AppellHumbertData.torsionValue_nsmul,
    h_eq u (L.add_notMem_of_twistedTranslate_translatedTheta_ne_zero fun h0 ↦ by
      simp [h0] at hθu)] at hval
  simpa [← mul_assoc, ← mul_pow, hθu'] using hval

/-- *Integral coefficients.* If {lean}`‖ι a₁ ^ 4 - 64‖ = 1`, $`f = \theta^m (P_0(x) + y P_1(x))` off
$`t + \Lambda`, and every torsion value $`f[u]` of {lean}`f` in degree {lean}`m` has
$`\|\iota f[u]\| \le 1`, then every coefficient of {lean}`P₀` and {lean}`P₁` is integral at
{lean}`ι`. -/
theorem norm_coeff_le_one_of_eq_translatedTheta_pow_mul (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {f : ℂ → ℂ} {m : ℕ} {P₀ P₁ : ℂ[X]}
    (h_eq : ∀ z, z + t ∉ L.lattice → f z = L.translatedTheta t z ^ m *
      (P₀.eval (L.translatedX t z) + L.translatedY t a₁ z * P₁.eval (L.translatedX t z)))
    (h_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L.lattice →
      ‖ι ((m • ZLattice.sigmaSignData L.lattice).torsionValue f u)‖ ≤ 1) (n : ℕ) :
    ‖ι (P₀.coeff n)‖ ≤ 1 ∧ ‖ι (P₁.coeff n)‖ ≤ 1 := by
  set D := ZLattice.sigmaSignData L.lattice
  set θ := L.translatedTheta t
  set x := L.translatedX t
  set y := L.translatedY t a₁
  set N := max P₀.natDegree P₁.natDegree + 1
  set v : Fin N → ℂ := fun i ↦ t / 2 ^ ((i : ℕ) + 1)
  have hθ (i : Fin N) : ‖ι (D.twistedTranslate (v i) θ 0)‖ = 1 :=
    h.norm_twistedTranslate_translatedTheta_div_two_pow_succ ι hdisc i
  -- `θ` is even, so its torsion values at `v` and `-v` agree.
  have hθneg (i : Fin N) : ‖ι (D.twistedTranslate (-v i) θ 0)‖ = 1 := by
    have he : (fun w ↦ θ (-w)) = θ := funext (L.translatedTheta_even h.two_mul_mem)
    have h2 := D.twistedTranslate_neg_comp_neg (v i) θ 0
    rw [he, neg_zero] at h2
    rw [h2, hθ]
  have htor (i : Fin N) := L.two_pow_succ_mul_div_two_pow_mem h.two_mul_mem ((i : ℕ) + 1)
  have hpos : ∀ i : Fin N, 2 ^ ((i : ℕ) + 1 + 1) ≠ 0 := fun _ ↦ by positivity
  have hdeg (P : ℂ[X]) (hP : P.natDegree < N) : (P.map ι).degree < Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact (Polynomial.degree_map_le).trans_lt
      ((Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast hP))
  have key := (Polynomial.forall_norm_coeff_le_iff_norm_paired_eval_le (P₀.map ι) (P₁.map ι)
    (x := fun i ↦ ι (x (v i))) (y := fun i ↦ ι (y (v i))) (z := fun i ↦ ι (y (-v i)))
    (hdeg _ (by omega)) (hdeg _ (by omega))
    (fun i ↦ h.norm_translatedX_le_one ι hdisc (hpos i) (htor i) (hθ i))
    (fun i ↦ h.norm_translatedY_le_one ι hdisc (hpos i) (htor i) (hθ i))
    (fun i j hij ↦ (h.norm_translatedX_div_two_pow_succ_sub ι hdisc
      (Fin.val_injective.ne hij)).ge)
    (fun i ↦ by
      rw [← map_sub, L.translatedY_sub_translatedY_neg a₁ h.two_mul_mem
        (L.add_notMem_of_twistedTranslate_translatedTheta_ne_zero <| (map_ne_zero ι).mp <|
          norm_ne_zero_iff.mp <| ne_of_eq_of_ne (hθ i) one_ne_zero)]
      exact h.norm_deriv_translatedX_div_two_pow_succ ι hdisc i) 1).mpr (fun i ↦ ?_) n
  · simpa only [Polynomial.coeff_map, NNReal.coe_one] using key
  simp only [Polynomial.eval_map, Polynomial.eval₂_hom, ← map_mul, ← map_add, NNReal.coe_one]
  refine ⟨norm_eval_add_mul_eval_le_one ι h_eq h_int (hpos i) (htor i) (hθ i), ?_⟩
  have h2 := norm_eval_add_mul_eval_le_one ι h_eq h_int (hpos i)
    (by simpa using neg_mem (htor i)) (hθneg i)
  -- `x` is even, so the sample at `-vᵢ` uses the same node `x(vᵢ)`.
  rwa [L.translatedX_neg h.two_mul_mem (v i)] at h2

/-- *Integral expansion in monomial sections.* Let $`(\Lambda, t, a_1)` be normalised pointed and
{lean}`ι : ℂ →+* K` an ultrametric place with {lean}`‖ι a₁ ^ 4 - 64‖ = 1`. If {lean}`f` is a theta
function of degree {lean}`m` of $`\theta = \operatorname{translatedTheta}(L, t)` and every torsion
value $`f[u]` of {lean}`f` in degree {lean}`m` has $`\|\iota f[u]\| \le 1`, then {lean}`f` is a
combination, with coefficients $`c` such that $`\|\iota c\| \le 1`, of the monomial sections
$`\theta^a (\sigma^2)^b G^c` with $`c \le 1` and $`a + 2b + 3c = m`. -/
theorem mem_span_monomialSection_of_norm_torsionValue_le_one (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {f : ℂ → ℂ} {m : ℕ}
    (hf : f ∈ (m • (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace)
    (h_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L.lattice →
      ‖ι ((m • ZLattice.sigmaSignData L.lattice).torsionValue f u)‖ ≤ 1) :
    f ∈ Submodule.span ((Subring.unitClosedBall K).comap ι) {g | ∃ a b c : ℕ, c ≤ 1 ∧
      a + 2 * b + 3 * c = m ∧ L.monomialSection t a₁ a b c = g} := by
  obtain ⟨P₀, P₁, hP₀, hP₁, h_eq⟩ := h.exists_eq_translatedTheta_pow_mul_eval hf
  have hc := h.norm_coeff_le_one_of_eq_translatedTheta_pow_mul ι hdisc h_eq h_int
  exact h.mem_span_monomialSection_of_coeff_mem
    (AppellHumbertData.differentiable_of_mem_thetaSpace hf).continuous hP₀ hP₁
    (fun i ↦ Subring.mem_comap.mpr (Subring.mem_unitClosedBall.mpr (hc i).1))
    (fun i ↦ Subring.mem_comap.mpr (Subring.mem_unitClosedBall.mpr (hc i).2)) h_eq

/-- *Integral expansion of even theta functions.* Let $`(\Lambda, t, a_1)` be normalised pointed and
{lean}`ι : ℂ →+* K` an ultrametric place with {lean}`‖ι a₁ ^ 4 - 64‖ = 1`. If {lean}`f` is an even
theta function of degree {lean}`m` of $`\theta` = {lean}`L.translatedTheta t` whose torsion values
$`f[u]` all have $`\|\iota f[u]\| \le 1`, then there is a polynomial $`P` with coefficients integral
at {lean}`ι` and $`2 i \le m` for every term $`x^i`, such that
$`f = \sum_i P_i \theta^{m - 2i} (\sigma^2)^i` and the Taylor series of {lean}`f` at $`0` is
$`\theta^m P(x)`. -/
theorem exists_integral_expansion_of_even (h : L.IsNormalizedPointed t a₁) (ι : ℂ →+* K)
    (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {f : ℂ → ℂ} {m : ℕ}
    (hf : f ∈ (m • (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace) (hfe : f.Even)
    (h_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L.lattice →
      ‖ι ((m • ZLattice.sigmaSignData L.lattice).torsionValue f u)‖ ≤ 1) :
    ∃ P : ℂ[X], (∀ i, ‖ι (P.coeff i)‖ ≤ 1) ∧ (∀ i, P.coeff i ≠ 0 → 2 * i ≤ m) ∧
      f = ∑ i ∈ Finset.range (m / 2 + 1), P.coeff i • L.monomialSection t a₁ (m - 2 * i) i 0 ∧
      taylorSeries f 0 = taylorSeries (L.translatedTheta t) 0 ^ m *
        Polynomial.aeval (taylorSeries (L.translatedX t) 0) P := by
  obtain ⟨P, hP, h_eq⟩ := h.exists_eq_translatedTheta_pow_mul_eval_of_even hf hfe
  -- The normal form with `P₁ = 0`.
  have h_eq' (z : ℂ) (hz : z + t ∉ L.lattice) : f z = L.translatedTheta t z ^ m *
      (P.eval (L.translatedX t z) +
        L.translatedY t a₁ z * (0 : ℂ[X]).eval (L.translatedX t z)) := by
    simpa using h_eq z hz
  refine ⟨P, fun i ↦ (h.norm_coeff_le_one_of_eq_translatedTheta_pow_mul ι hdisc h_eq' h_int i).1,
    hP, h.eq_sum_monomialSection_of_eq_translatedTheta_pow_mul_eval
      (AppellHumbertData.differentiable_of_mem_thetaSpace hf).continuous hP h_eq, ?_⟩
  simpa using L.taylorSeries_eq_translatedTheta_pow_mul_aeval_add a₁ h.notMem h_eq'

/-- *Integral series expansion of theta functions.* For a normalised pointed lattice $`(L, t, a_1)`
and {lean}`ι : ℂ →+* K` into an ultrametric normed field with {lean}`‖ι a₁ ^ 4 - 64‖ = 1`, if
{lean}`f` is a theta function of degree {lean}`m` of $`\theta` = {lean}`L.translatedTheta t` whose
torsion values in degree {lean}`m` are all integral at {lean}`ι`, then
{lean}`(taylorSeries f 0).map ι` equals
$`\operatorname{map}_\iota(\operatorname{taylorSeries}(\theta, 0))^m \cdot u` for some
$`u \in \mathcal{O}[\![y]\!]`. -/
theorem exists_map_taylorSeries_eq_translatedTheta_pow_mul (h : L.IsNormalizedPointed t a₁)
    (ι : ℂ →+* K) (hdisc : ‖ι a₁ ^ 4 - 64‖ = 1) {f : ℂ → ℂ} {m : ℕ}
    (hf : f ∈ (m • (ZLattice.sigmaSignData L.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L.lattice).riemannChar t))).thetaSpace)
    (h_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L.lattice →
      ‖ι ((m • ZLattice.sigmaSignData L.lattice).torsionValue f u)‖ ≤ 1) :
    ∃ u ∈ PowerSeries.substSubring (Subring.unitClosedBall K)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y,
      (taylorSeries f 0).map ι = ((taylorSeries (L.translatedTheta t) 0).map ι) ^ m * u := by
  obtain ⟨P₀, P₁, -, -, h_eq⟩ := h.exists_eq_translatedTheta_pow_mul_eval hf
  have hc := h.norm_coeff_le_one_of_eq_translatedTheta_pow_mul ι hdisc h_eq h_int
  have ha₁ : ι a₁ ∈ Subring.unitClosedBall K := Subring.mem_unitClosedBall.mpr <|
    IsUltrametricDist.norm_le_one_of_norm_pow_sub_le_one four_ne_zero hdisc.le
      (by exact_mod_cast IsUltrametricDist.norm_natCast_le_one K 64)
  have hx := h.taylorSeries_translatedX_mem_substSubring ι ha₁
  have hy := PowerSeries.self_mem_substSubring (Subring.unitClosedBall K)
    (h.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y
  refine ⟨Polynomial.aeval ((taylorSeries (L.translatedX t) 0).map ι) (P₀.map ι) +
      (taylorSeries (L.translatedY t a₁) 0).map ι *
        Polynomial.aeval ((taylorSeries (L.translatedX t) 0).map ι) (P₁.map ι),
    add_mem
      (PowerSeries.aeval_mem_substSubring hx fun i ↦ by
        simpa only [Polynomial.coeff_map] using Subring.mem_unitClosedBall.mpr (hc i).1)
      (mul_mem hy (PowerSeries.aeval_mem_substSubring hx fun i ↦ by
        simpa only [Polynomial.coeff_map] using Subring.mem_unitClosedBall.mpr (hc i).2)),
    ?_⟩
  have hcomm : (algebraMap K (PowerSeries K)).comp ι =
      (PowerSeries.map ι).comp (algebraMap ℂ (PowerSeries ℂ)) := RingHom.ext fun _ ↦ by
    simp [PowerSeries.algebraMap_eq]
  have htay := congrArg (PowerSeries.map ι)
    (L.taylorSeries_eq_translatedTheta_pow_mul_aeval_add a₁ h.notMem h_eq)
  simpa only [map_mul, map_pow, map_add,
    Polynomial.map_aeval_eq_aeval_map (φ := ι) (ψ := PowerSeries.map ι) hcomm] using htay

end PeriodPair.IsNormalizedPointed
