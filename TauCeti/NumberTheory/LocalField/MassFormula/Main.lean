/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.MassFormula.Finite
public import TauCeti.NumberTheory.LocalField.MassFormula.Representative
public import TauCeti.NumberTheory.LocalField.MassFormula.Weight
import TauCeti.NumberTheory.LocalField.MassFormula.Integral
import TauCeti.NumberTheory.LocalField.MassFormula.Total
import scripts.DocRoles

set_option doc.verso true

/-!
# Serre's mass formulas

Let $`K` be a nonarchimedean local field whose residue field has $`q` elements, and let
$`\sigma_K(n)` be the set of totally ramified subextensions of degree $`n` of a separable closure of
$`K`. For $`L \in \sigma_K(n)` with discriminant exponent $`d(L)`, the wild exponent is
$`c(L) = d(L) - n + 1`. Serre's first mass formula states that
$`\sum_{L \in \sigma_K(n)} q^{-c(L)} = n`. The sum is taken in $`\mathbb{R}\ge0\infty`, so the
equation also asserts that it is finite. For $`n = 0` both sides vanish, since $`\sigma_K(0)` is
empty.

The proof integrates root counts over the Eisenstein region of coefficient space against Haar
measure normalized on the integer box. Almost every Eisenstein polynomial is separable and
irreducible of degree $`n`, and each of its roots generates exactly one member of $`\sigma_K(n)`, so
its numbers of roots in the members of $`\sigma_K(n)` add up to $`n`. Hence the root-count integrals
add up to $`n` times the volume of the region. The root count of $`L` integrates to
$`q^{-(d(L) + 1)} (1 - q^{-1})`, which is $`q^{-c(L)}` times that volume.

The remaining statements of Serre's note follow from the first formula and the reductions
already proved for the weighted count:

* for $`0 < n`, regrouping along isomorphism classes gives the second mass formula
  $`\sum_{M \in R} \frac{1}{\#\operatorname{Aut}_K(M) \cdot q^{c(M)}} = 1` for every set of
  representatives $`R`;
* for $`0 < n`, $`\sigma_K(n)` is infinite exactly when $`K` has equal characteristic $`p` and
  $`p \mid n`;
* the real series $`\sum_{L \in \sigma_K(n)} q^{-c(L)}` converges to $`n`, also when $`\sigma_K(n)`
  is infinite;
* if the residue characteristic does not divide $`n`, then $`\sigma_K(n)` has exactly $`n` elements.

## Main results

* {forward}`TauCeti.tsum_one_div_natCard_residueField_pow_wildExponent`: the first mass formula.
* {forward (full := TauCeti.IsRepresentativeSet.tsum_one_div_natCard_algEquiv_mul_natCard_residueField_pow_wildExponent)}`IsRepresentativeSet.tsum_one_div_natCard_algEquiv_mul_natCard_residueField_pow_wildExponent`:
  the second mass formula.
* {forward}`TauCeti.infinite_totallyRamifiedOfDegree_iff`: the finiteness dichotomy.
* {forward}`TauCeti.hasSum_one_div_natCard_residueField_pow_wildExponent` and
  {forward}`TauCeti.summable_one_div_natCard_residueField_pow_wildExponent`: convergence of the real
  series.
* {forward}`TauCeti.encard_totallyRamifiedOfDegree_of_not_dvd`: the tame count.

## References

* J.-P. Serre, *Une « formule de masse » pour les extensions totalement ramifiées de degré donné
  d'un corps local*, C. R. Acad. Sci. Paris Sér. A *286* (1978), 1031–1036, Théorèmes 1 and 2,
  Remarques 1° and 3°.
-/

public section

open MeasureTheory ValuativeRel
open scoped ENNReal

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}

/-- *Serre's first mass formula*: the totally ramified degree-{lean}`n` subextensions $`L` of a
separable closure of {lean}`K` satisfy $`\sum_L q^{-c(L)} = n`, where $`q` is the residue
cardinality of {lean}`K` and $`c(L)` is the wild exponent. -/
theorem tsum_one_div_natCard_residueField_pow_wildExponent :
    ∑' L : totallyRamifiedOfDegree K n, 1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.val.wildExponent = n := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp [totallyRamifiedOfDegree_zero]
  -- Integrate against Haar measure on `Fin n → K` normalized on the integer box.
  let : MeasurableSpace (Fin n → K) := borel _
  have : BorelSpace (Fin n → K) := ⟨rfl⟩
  obtain ⟨μ, _, hμ⟩ := exists_addHaarMeasure_integerBox_eq_one K (Fin n)
  exact tsum_one_div_natCard_residueField_pow_wildExponent_eq_of_lintegral_rootCount_eq μ hμ
    fun L hL ↦ L.lintegral_rootCount hL μ hμ

/-- *Serre's second mass formula*: for $`0 < n` and every set {lean}`R` of representatives of the
{lean}`K`-isomorphism classes in $`\sigma_K(n)`,
$`\sum_{M \in R} \frac{1}{\#\operatorname{Aut}_K(M) \cdot q^{c(M)}} = 1`. -/
theorem IsRepresentativeSet.tsum_one_div_natCard_algEquiv_mul_natCard_residueField_pow_wildExponent
    {R : Set (IntermediateField K (SeparableClosure K))} (hR : IsRepresentativeSet n R)
    (hn : 0 < n) :
    ∑' M : R, 1 / ((Nat.card (M ≃ₐ[K] M) : ℝ≥0∞) *
      (Nat.card 𝓀[K] : ℝ≥0∞) ^ M.val.wildExponent) = 1 :=
  (tsum_one_div_natCard_algEquiv_mul_natCard_residueField_pow_wildExponent_eq_one_iff hR
    hn).2 tsum_one_div_natCard_residueField_pow_wildExponent

/-- *Serre's finiteness dichotomy*: for $`0 < n`, there are infinitely many totally ramified
degree-{lean}`n` subextensions of a separable closure of {lean}`K` exactly when {lean}`K` has equal
characteristic $`p`, the residue characteristic, and $`p \mid n`. -/
theorem infinite_totallyRamifiedOfDegree_iff (hn : 0 < n) :
    (totallyRamifiedOfDegree K n).Infinite ↔
      ringChar K = ringChar 𝓀[K] ∧ ringChar 𝓀[K] ∣ n := by
  rw [infinite_totallyRamifiedOfDegree_iff_or_tsum_eq_top hn,
    tsum_one_div_natCard_residueField_pow_wildExponent]
  simp

/-- *The real form of the first mass formula*: the real series $`\sum_{L \in \sigma_K(n)} q^{-c(L)}`
converges to {lean}`n`, also when $`\sigma_K(n)` is infinite. -/
theorem hasSum_one_div_natCard_residueField_pow_wildExponent :
    HasSum (fun L : totallyRamifiedOfDegree K n ↦
      1 / (Nat.card 𝓀[K] : ℝ) ^ L.val.wildExponent) n := by
  have h := tsum_one_div_natCard_residueField_pow_wildExponent (K := K) (n := n)
  rw [← ENNReal.coe_natCast] at h
  simpa using (hasSum_one_div_natCard_residueField_pow_wildExponent_iff (s := n)).2 h

/-- *Convergence of the weighted count*: the real series
$`\sum_{L \in \sigma_K(n)} q^{-c(L)}` converges, also when $`\sigma_K(n)` is infinite. -/
theorem summable_one_div_natCard_residueField_pow_wildExponent :
    Summable fun L : totallyRamifiedOfDegree K n ↦
      1 / (Nat.card 𝓀[K] : ℝ) ^ L.val.wildExponent :=
  hasSum_one_div_natCard_residueField_pow_wildExponent.summable

/-- *The tame count*: if the residue characteristic of {lean}`K` does not divide {lean}`n`, then a
separable closure of {lean}`K` has exactly {lean}`n` totally ramified subextensions of degree
{lean}`n`. -/
theorem encard_totallyRamifiedOfDegree_of_not_dvd (hp : ¬ ringChar 𝓀[K] ∣ n) :
    (totallyRamifiedOfDegree K n).encard = n := by
  have h := tsum_one_div_natCard_residueField_pow_wildExponent_eq_encard (K := K) hp
  rw [tsum_one_div_natCard_residueField_pow_wildExponent] at h
  exact_mod_cast h.symm

end TauCeti
