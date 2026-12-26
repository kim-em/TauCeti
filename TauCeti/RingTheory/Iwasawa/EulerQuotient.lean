/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Iwasawa.Elementary
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.Iwasawa.MuInvariant
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.QuotSMulTop

import Mathlib.Algebra.Regular.Pi
import Mathlib.Algebra.Regular.Prod
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Iwasawa.VerticalBlock
import TauCeti.RingTheory.Norm.Cokernel
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler quotient of an Iwasawa module at finite level

Let $`O` be a discrete valuation ring, complete for its maximal ideal, with finite residue field of
cardinality $`q`, let $`\Lambda = O[\![X]\!]`, and let $`M` be a finitely generated
$`\Lambda`-module with $`\mu`-invariant $`\mu = \mu(M)` and characteristic polynomial $`F_M`
({name}`TauCeti.Iwasawa.muInvariant`, {name}`TauCeti.Iwasawa.charPoly`). For a polynomial $`G`
distinguished at the maximal ideal of $`O`, write $`M[G]` and $`M / GM` for the kernel and the
cokernel of multiplication by $`G` on $`M`. This file proves that if $`M / GM` is finite, then
$`M[G]` is finite, the resultant $`\operatorname{Res}(F_M, G)` is nonzero, and the Euler quotient is

$`\#(M / GM) / \#M[G] = q^{\mu \deg G} \cdot \#(O / \operatorname{Res}(F_M, G))`.

For $`G = \omega_n = (1 + X)^{p^n} - 1`, where $`p` is the residue characteristic, $`M / \omega_n M`
and $`M[\omega_n]` are the coinvariants and the invariants of the subgroup of index $`p^n` of
$`\Gamma \cong \mathbb{Z}_p` acting on $`M`, and the formula reads
$`\#M_{\Gamma_n} / \#M^{\Gamma_n} = q^{\mu p^n} \cdot \#(O / \operatorname{Res}(F_M, \omega_n))`. It
is an identity at each finite level and depends on $`F_M`, not only on $`\mu` and the
$`\lambda`-invariant. No assumption on the characteristic of $`O` is needed.

The proof passes through a pseudo-isomorphism onto an elementary module
$`\Lambda^r \times \prod_i \Lambda / (\varpi^{m_i}) \times \prod_j \Lambda / (F_j^{n_j})`
({name}`TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary`), which preserves the Euler quotient
and the finiteness of $`M / GM` and of $`M[G]`
({name}`TauCeti.Iwasawa.IsPseudoIsomorphism.natCard_quotSMulTop_div_natCard_torsionBy_eq`), and
computes the Euler quotient block by block:

* $`G` acts injectively on a vertical block $`\Lambda / (\varpi^m)`, with cokernel of order
  $`q^{m \deg G}` ({name}`TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow`);
* on a horizontal block $`\Lambda / (F_j^{n_j})`, free of rank $`n_j \deg F_j` over $`O`, the
  determinant of multiplication by $`G` is the resultant $`\operatorname{Res}(F_j^{n_j}, G)`; the
  cokernel is finite exactly when this resultant is nonzero, and then $`G` acts injectively with
  cokernel of order $`\#(O / \operatorname{Res}(F_j^{n_j}, G))`;
* the free part $`\Lambda^r` has infinite cokernel unless $`r = 0` or $`G = 1`.

The resultant is multiplicative in its monic first argument
({name}`Polynomial.resultant_prod_left_of_monic`) and the order of a quotient of the Dedekind domain
$`O` is multiplicative in the ideal, so the horizontal blocks together contribute
$`\#(O / \operatorname{Res}(\prod_j F_j^{n_j}, G)) = \#(O / \operatorname{Res}(F_M, G))`.

## Main results

* {forward}`TauCeti.Iwasawa.torsionBy_elementary_eq_bot`,
  {forward}`TauCeti.Iwasawa.eq_zero_of_finite_quotSMulTop_elementary`,
  {forward}`TauCeti.Iwasawa.resultant_ne_zero_of_finite_quotSMulTop_elementary` and
  {forward}`TauCeti.Iwasawa.natCard_quotSMulTop_elementary`: the kernel, free-rank vanishing, and
  cokernel of multiplication by $`G` on an elementary module.
* {forward}`TauCeti.Iwasawa.resultant_charPoly_ne_zero_of_finite_quotSMulTop` and
  {forward}`TauCeti.Iwasawa.finite_quotSMulTop_iff_resultant_charPoly_ne_zero`: $`M / GM` finite
  implies $`\operatorname{Res}(F_M, G) \ne 0`, and for torsion $`M` and distinguished $`G` the
  converse holds as well.
* {forward}`TauCeti.Iwasawa.finite_torsionBy_of_finite_quotSMulTop`: if $`M / GM` is finite, then so
  is $`M[G]`.
* {forward}`TauCeti.Iwasawa.natCard_quotSMulTop_div_natCard_torsionBy`: the Euler quotient
  $`\#(M / GM) / \#M[G] = q^{\mu \deg G} \cdot \#(O / \operatorname{Res}(F_M, G))`.
* {forward}`TauCeti.Iwasawa.natCard_quotSMulTop_one_add_X_pow_sub_one_div_natCard_torsionBy`: the
  case $`G = \omega_n`,
  $`\#(M / \omega_n M) / \#M[\omega_n] = q^{\mu p^n} \cdot \#(O / \operatorname{Res}(F_M, \omega_n))`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, second edition,
  Grundlehren 323, (5.3.11)–(5.3.16).
* L. Washington, _Introduction to Cyclotomic Fields_, second edition, GTM 83, §13.3.
-/

public section

open IsLocalRing PowerSeries Submodule
open scoped Pointwise Polynomial PowerSeries

namespace TauCeti.Iwasawa

/-- Over an infinite {lean}`I`-adically complete coefficient ring {lean}`O`, if a polynomial
{lean}`G` distinguished at {lean}`I` has positive degree and finite cokernel on
{lean}`Elementary O ϖ r m F n`, then the free rank {lean}`r` is zero. -/
theorem eq_zero_of_finite_quotSMulTop_elementary {O : Type*} [CommRing O] [Infinite O]
    {I : Ideal O} [IsAdicComplete I O] {ϖ : O} {r a b : ℕ} {m : Fin a → ℕ} {F : Fin b → O[X]}
    {n : Fin b → ℕ} {G : O[X]} (hG : G.IsDistinguishedAt I) (hd : 0 < G.natDegree)
    (hfin : Finite (QuotSMulTop (G : O⟦X⟧) (Elementary O ϖ r m F n))) : r = 0 := by
  by_contra hr
  let i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
  let π : Elementary O ϖ r m F n →ₗ[O⟦X⟧] O⟦X⟧ :=
    (LinearMap.proj i₀).comp (LinearMap.fst O⟦X⟧ _ _)
  have hsurj : Function.Surjective π := fun y ↦ ⟨(Pi.single i₀ y, 0), by simp [π]⟩
  have hspan : (G : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ O⟦X⟧) = Ideal.span {(G : O⟦X⟧)} := by
    rw [← ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  have hinf := hG.isWeierstrassFactorizationAt.infinite_quotient hd
  rw [← hspan] at hinf
  exact not_finite_iff_infinite.mpr hinf
    (Finite.of_surjective _ (QuotSMulTop.map_surjective _ hsurj))

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {G : O[X]}

section Elementary

/-- *The kernel of a monic polynomial on an elementary module.* Let {lean}`G` be a monic polynomial,
and let the $`F_j` be distinguished with $`\operatorname{Res}(\prod_j F_j^{n_j}, G) \ne 0`. Then
{lean}`G` acts injectively on the elementary module
$`O[\![X]\!]^r \times \prod_i O[\![X]\!] / (\varpi^{m_i}) \times \prod_j O[\![X]\!] / (F_j^{n_j})`.
-/
theorem torsionBy_elementary_eq_bot {ϖ : O} (hϖ : Irreducible ϖ) (r : ℕ) {a b : ℕ} (m : Fin a → ℕ)
    {F : Fin b → O[X]} (hF : ∀ j, (F j).IsDistinguishedAt (maximalIdeal O)) (n : Fin b → ℕ)
    (hG : G.Monic) (hres : (∏ j, F j ^ n j).resultant G ≠ 0) :
    torsionBy O⟦X⟧ (Elementary O ϖ r m F n) (G : O⟦X⟧) = ⊥ := by
  rw [Polynomial.resultant_prod_left_of_monic _ fun j _ ↦ (hF j).monic.pow _,
    Finset.prod_ne_zero_iff] at hres
  rw [← isSMulRegular_iff_torsionBy_eq_bot, Prod.isSMulRegular_iff, Prod.isSMulRegular_iff,
    Pi.isSMulRegular_iff, Pi.isSMulRegular_iff, Pi.isSMulRegular_iff]
  refine ⟨fun _ ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · -- The free part: `O⟦X⟧` is a domain and `G ≠ 0`.
    refine (isRegular_iff_ne_zero.2 ?_).left.isSMulRegular
    exact (Polynomial.coe_eq_zero_iff).not.2 hG.ne_zero
  · rw [isSMulRegular_iff_torsionBy_eq_bot]
    refine torsionBy_quotient_span_C_pow_eq_bot hϖ.prime ?_ (m i)
    -- The reduction of the monic polynomial `G` to the residue field is nonzero.
    rw [← Polynomial.polynomial_map_coe, Ne, Polynomial.coe_eq_zero_iff]
    exact (hG.map _).ne_zero
  · have H := ((hF j).pow (n j)).isWeierstrassFactorizationAt
    rw [isSMulRegular_iff_torsionBy_eq_bot, H.torsionBy_eq_bot_iff, H.norm_mk_coe_eq_resultant]
    exact hres j (Finset.mem_univ j)

/-- *A finite cokernel on an elementary module has nonzero resultant.* Let the $`F_j` be
distinguished. If {lean}`G` has finite cokernel on the elementary module
$`O[\![X]\!]^r \times \prod_i O[\![X]\!] / (\varpi^{m_i}) \times \prod_j O[\![X]\!] / (F_j^{n_j})`,
then $`\operatorname{Res}(\prod_j F_j^{n_j}, G) \ne 0`. -/
theorem resultant_ne_zero_of_finite_quotSMulTop_elementary {ϖ : O}
    (r : ℕ) {a b : ℕ} (m : Fin a → ℕ) {F : Fin b → O[X]}
    (hF : ∀ j, (F j).IsDistinguishedAt (maximalIdeal O)) (n : Fin b → ℕ)
    (hfin : Finite (QuotSMulTop (G : O⟦X⟧) (Elementary O ϖ r m F n))) :
    (∏ j, F j ^ n j).resultant G ≠ 0 := by
  rw [Polynomial.resultant_prod_left_of_monic _ fun j _ ↦ (hF j).monic.pow _,
    Finset.prod_ne_zero_iff]
  intro j _ hzero
  have H := ((hF j).pow (n j)).isWeierstrassFactorizationAt
  rw [← H.norm_mk_coe_eq_resultant] at hzero
  refine not_finite_iff_infinite.2
    (TauCeti.Algebra.infinite_quotSMulTop_of_norm_eq_zero (A := O) (R := O⟦X⟧)
      (S := O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)}) (r := (G : O⟦X⟧))
      (by rwa [Ideal.Quotient.algebraMap_eq])) ?_
  -- The cokernel on the horizontal block `j` is a quotient of the cokernel on the whole module.
  let π : Elementary O ϖ r m F n →ₗ[O⟦X⟧] O⟦X⟧ ⧸ Ideal.span {((F j ^ n j : O[X]) : O⟦X⟧)} :=
    (LinearMap.proj j).comp ((LinearMap.snd O⟦X⟧ _ _).comp (LinearMap.snd O⟦X⟧ _ _))
  have hsurj : Function.Surjective π := fun y ↦ ⟨(0, 0, Pi.single j y), by simp [π]⟩
  exact Finite.of_surjective _ (QuotSMulTop.map_surjective _ hsurj)

/-- *The cokernel of a distinguished polynomial on a torsion elementary module.* Let {lean}`G` be a
polynomial distinguished at the maximal ideal, and let the $`F_j` be distinguished with
$`\operatorname{Res}(\prod_j F_j^{n_j}, G) \ne 0`. Then the cokernel of {lean}`G` on
$`\prod_i O[\![X]\!] / (\varpi^{m_i}) \times \prod_j O[\![X]\!] / (F_j^{n_j})` has
$`q^{(\sum_i m_i) \deg G} \cdot \#(O / \operatorname{Res}(\prod_j F_j^{n_j}, G))` elements, where
$`q` is the cardinality of the residue field. -/
theorem natCard_quotSMulTop_elementary {ϖ : O} (hϖ : Irreducible ϖ) {a b : ℕ} (m : Fin a → ℕ)
    {F : Fin b → O[X]} (hF : ∀ j, (F j).IsDistinguishedAt (maximalIdeal O)) (n : Fin b → ℕ)
    (hG : G.IsDistinguishedAt (maximalIdeal O)) (hres : (∏ j, F j ^ n j).resultant G ≠ 0) :
    Nat.card (QuotSMulTop (G : O⟦X⟧) (Elementary O ϖ 0 m F n)) =
      Nat.card (ResidueField O) ^ ((∑ i, m i) * G.natDegree) *
        Nat.card (O ⧸ Ideal.span {(∏ j, F j ^ n j).resultant G}) := by
  rw [Polynomial.resultant_prod_left_of_monic _ fun j _ ↦ (hF j).monic.pow _] at hres ⊢
  rw [Finset.prod_ne_zero_iff] at hres
  rw [natCard_quotSMulTop_prod, natCard_quotSMulTop_prod, natCard_quotSMulTop_pi,
    natCard_quotSMulTop_pi, natCard_quotSMulTop_pi, Finset.univ_eq_empty, Finset.prod_empty,
    one_mul]
  congr 1
  · rw [Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ ↦
      natCard_quotSMulTop_quotient_span_C_pow hϖ hG.isWeierstrassFactorizationAt (m i)
  · -- The order of a quotient of the Dedekind domain `O` is multiplicative in the ideal.
    rw [← Ideal.prod_span_singleton, ← Ideal.absNorm_eq_natCard, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have H := ((hF j).pow (n j)).isWeierstrassFactorizationAt
    have hnorm := H.norm_mk_coe_eq_resultant G
    rw [H.natCard_quotSMulTop (hnorm ▸ hres j (Finset.mem_univ j)), hnorm,
      Ideal.absNorm_eq_natCard]

end Elementary

section Module

variable [Finite (ResidueField O)] {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
  [Module.Finite O⟦X⟧ M]

/-- *The resultant of the characteristic polynomial.* If $`M / GM` is finite for a polynomial
{lean}`G`, then the resultant $`\operatorname{Res}(F_M, G)` of the characteristic polynomial of
{lean}`M` and {lean}`G` is nonzero. -/
theorem resultant_charPoly_ne_zero_of_finite_quotSMulTop
    (hfin : Finite (QuotSMulTop (G : O⟦X⟧) M)) : (charPoly O M).resultant G ≠ 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨r, a, b, m, F, n, -, hFn, f, hf⟩ := exists_isPseudoIsomorphism_elementary (M := M) hϖ
  rw [hf.charPoly_eq_prod hϖ (fun j ↦ (hFn j).1) fun j ↦ (hFn j).2.1]
  exact resultant_ne_zero_of_finite_quotSMulTop_elementary r m (fun j ↦ (hFn j).1) n
    ((hf.finite_quotSMulTop_iff TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing _).1
      hfin)

/-- For a finitely generated torsion {lean}`O⟦X⟧`-module {lean}`M` and a polynomial {lean}`G`
distinguished at {lean}`maximalIdeal O`, the cokernel $`M / GM` is finite if and only if
$`\operatorname{Res}(F_M, G) \ne 0`. -/
theorem finite_quotSMulTop_iff_resultant_charPoly_ne_zero (hM : Module.IsTorsion O⟦X⟧ M)
    (hG : G.IsDistinguishedAt (maximalIdeal O)) :
    Finite (QuotSMulTop (G : O⟦X⟧) M) ↔ (charPoly O M).resultant G ≠ 0 := by
  refine ⟨resultant_charPoly_ne_zero_of_finite_quotSMulTop, fun hres ↦ ?_⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨r, a, b, m, F, n, -, hFn, f, hf⟩ := exists_isPseudoIsomorphism_elementary (M := M) hϖ
  obtain rfl : r = 0 := eq_zero_of_isTorsion_elementary (hf.isTorsion_iff.mp hM)
  have hF (j : Fin b) := (hFn j).1
  rw [hf.charPoly_eq_prod hϖ hF fun j ↦ (hFn j).2.1] at hres
  have hdim := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O)
  rw [hf.finite_quotSMulTop_iff hdim]
  refine Nat.finite_of_card_ne_zero ?_
  rw [natCard_quotSMulTop_elementary hϖ m hF n hG hres]
  have hq : Finite (O ⧸ Ideal.span {(∏ j, F j ^ n j).resultant G}) :=
    Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp hres)
  exact mul_ne_zero (pow_ne_zero _ Nat.card_pos.ne') Nat.card_pos.ne'

/-- *Finite invariants.* Let {lean}`G` be a monic polynomial. If $`M / GM` is finite, then so is
$`M[G]`. -/
theorem finite_torsionBy_of_finite_quotSMulTop (hG : G.Monic)
    (hfin : Finite (QuotSMulTop (G : O⟦X⟧) M)) : Finite (torsionBy O⟦X⟧ M (G : O⟦X⟧)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨r, a, b, m, F, n, -, hFn, f, hf⟩ := exists_isPseudoIsomorphism_elementary (M := M) hϖ
  have hdim := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O)
  have hE := (hf.finite_quotSMulTop_iff hdim _).1 hfin
  rw [hf.finite_torsionBy_iff hdim, torsionBy_elementary_eq_bot hϖ r m (fun j ↦ (hFn j).1) n hG
    (resultant_ne_zero_of_finite_quotSMulTop_elementary r m (fun j ↦ (hFn j).1) n hE)]
  infer_instance

/-- *The Euler quotient of an Iwasawa module.* Let {lean}`O` be a discrete valuation ring, complete
for its maximal ideal, with finite residue field of cardinality $`q`, let {lean}`M` be a finitely
generated {lean}`O⟦X⟧`-module, and let {lean}`G` be a polynomial distinguished at the maximal ideal.
If $`M / GM` is finite, then
$`\#(M / GM) / \#M[G] = q^{\mu(M) \deg G} \cdot \#(O / \operatorname{Res}(F_M, G))`, where $`F_M` is
the characteristic polynomial of {lean}`M`. -/
theorem natCard_quotSMulTop_div_natCard_torsionBy (hG : G.IsDistinguishedAt (maximalIdeal O))
    (hfin : Finite (QuotSMulTop (G : O⟦X⟧) M)) :
    (Nat.card (QuotSMulTop (G : O⟦X⟧) M) : ℚ) / Nat.card (torsionBy O⟦X⟧ M (G : O⟦X⟧)) =
      Nat.card (ResidueField O) ^ (muInvariant O M * G.natDegree) *
        Nat.card (O ⧸ Ideal.span {(charPoly O M).resultant G}) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨r, a, b, m, F, n, -, hFn, f, hf⟩ := exists_isPseudoIsomorphism_elementary (M := M) hϖ
  have hF (j : Fin b) := (hFn j).1
  have hdim := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := O)
  have hE := (hf.finite_quotSMulTop_iff hdim _).1 hfin
  have hres := resultant_ne_zero_of_finite_quotSMulTop_elementary r m hF n hE
  rw [hf.natCard_quotSMulTop_div_natCard_torsionBy_eq hdim,
    torsionBy_elementary_eq_bot hϖ r m hF n hG.monic hres,
    hf.muInvariant_eq_sum hϖ fun j ↦ (hF j).monic, hf.charPoly_eq_prod hϖ hF fun j ↦ (hFn j).2.1]
  rcases Nat.eq_zero_or_pos G.natDegree with hd | hd
  · -- If `deg G = 0` then `G = 1`, which acts bijectively, and both sides are `1`.
    obtain rfl := Polynomial.eq_one_of_monic_natDegree_zero hG.monic hd
    have : Subsingleton (QuotSMulTop ((1 : O[X]) : O⟦X⟧) (Elementary O ϖ r m F n)) := by
      rw [Polynomial.coe_one, QuotSMulTop, one_smul, Submodule.Quotient.subsingleton_iff]
    simp
  · -- If `deg G > 0` then the free part `O⟦X⟧ʳ` has infinite cokernel, so `r = 0`.
    obtain rfl := eq_zero_of_finite_quotSMulTop_elementary hG hd hE
    rw [natCard_quotSMulTop_elementary hϖ m hF n hG hres]
    simp

/-- *The Euler quotient at finite level.* Let {lean}`O` be a discrete valuation ring, complete for
its maximal ideal, whose residue field is finite of cardinality $`q` and characteristic {lean}`p`,
and let {lean}`M` be a finitely generated {lean}`O⟦X⟧`-module. Write
$`\omega_k = (1 + X)^{p^k} - 1`. If the coinvariants $`M / \omega_k M` are finite, then
$`\#(M / \omega_k M) / \#M[\omega_k] = q^{\mu(M) p^k} \cdot \#(O / \operatorname{Res}(F_M, \omega_k))`,
where $`F_M` is the characteristic polynomial of {lean}`M`. -/
theorem natCard_quotSMulTop_one_add_X_pow_sub_one_div_natCard_torsionBy {p : ℕ} (hp : p.Prime)
    (hpO : (p : O) ∈ maximalIdeal O) (k : ℕ)
    (hfin : Finite (QuotSMulTop ((1 + X) ^ p ^ k - 1 : O⟦X⟧) M)) :
    (Nat.card (QuotSMulTop ((1 + X) ^ p ^ k - 1 : O⟦X⟧) M) : ℚ) /
        Nat.card (torsionBy O⟦X⟧ M ((1 + X) ^ p ^ k - 1 : O⟦X⟧)) =
      Nat.card (ResidueField O) ^ (muInvariant O M * p ^ k) *
        Nat.card (O ⧸ Ideal.span {(charPoly O M).resultant ((1 + Polynomial.X) ^ p ^ k - 1)}) := by
  have hcoe : (((1 + Polynomial.X) ^ p ^ k - 1 : O[X]) : O⟦X⟧) = (1 + X) ^ p ^ k - 1 := by
    simp
  rw [← hcoe] at hfin ⊢
  rw [natCard_quotSMulTop_div_natCard_torsionBy
      (TauCeti.Polynomial.isDistinguishedAt_one_add_X_pow_sub_one hp hpO k) hfin,
    TauCeti.Polynomial.natDegree_one_add_X_pow_sub_one]

end Module

end TauCeti.Iwasawa
