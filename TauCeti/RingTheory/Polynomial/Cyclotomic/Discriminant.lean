/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Analysis.Complex.ConjugatePairs
import TauCeti.Analysis.RCLike.Polynomial
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.RingTheory.RootsOfUnity.Complex.Im
import scripts.DocRoles

set_option doc.verso true

/-!
# Discriminants of cyclotomic polynomials and the sign of their resultants

For the integer cyclotomic polynomials {forward_lean}`Φₙ = Polynomial.cyclotomic n ℤ` this file
computes the discriminant and shows that resultants with $`\Phi_n` are nonnegative for $`n \ge 3`.
The conventions are Mathlib's: for monic $`f` with roots $`\alpha_1, \ldots, \alpha_n`,
$`\operatorname{discr}(f) = \prod_{i<j} (\alpha_i - \alpha_j)^2` and
$`\operatorname{resultant}(f, g) = \prod_i g(\alpha_i)`.

## Main results

* {forward}`Polynomial.discr_cyclotomic_eq_numberField_discr`: for every $`n`, the discriminant of
  $`\Phi_n` is the absolute discriminant of the $`n`-th cyclotomic field.
* {forward}`Polynomial.discr_cyclotomic`: for every $`n`,
  $`\operatorname{Disc}(\Phi_n) = (-1)^{\varphi(n)/2} \left(n^{\varphi(n)} / \prod_{p \mid n} p^{\varphi(n)/(p-1)}\right)`,
  an exact quotient.
* {forward}`Polynomial.discr_cyclotomic_mul_prod_primeFactors`: for every $`n`,
  $`\operatorname{Disc}(\Phi_n) \cdot \prod_{p \mid n} p^{\varphi(n)/(p-1)} = (-1)^{\varphi(n)/2} n^{\varphi(n)}`.
* {forward}`Polynomial.intCast_resultant_cyclotomic`: in a domain containing a primitive $`n`-th
  root of unity, $`\operatorname{Res}(\Phi_n, g)` is the product of the values of $`g` at the
  primitive $`n`-th roots of unity, for every $`n`.
* {forward}`Polynomial.resultant_cyclotomic_nonneg`: $`\operatorname{Res}(\Phi_n, g) \ge 0` for
  $`n \ge 3` and $`g \in \mathbb{Z}[X]`.

The discriminant is reduced to Mathlib's discriminant of the cyclotomic field,
{name}`IsCyclotomicExtension.Rat.discr`: the ring of integers of $`\mathbb{Q}(\zeta_n)` is
$`\mathbb{Z}[\zeta_n]` ({name}`IsCyclotomicExtension.Rat.adjoin_singleton_eq_top`), so the index
formula {name}`TauCeti.NumberField.IntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr`
with index $`1` identifies the field discriminant with the discriminant of the minimal polynomial
$`\Phi_n` of $`\zeta_n`. For the resultant, the primitive $`n`-th roots of unity, $`n \ge 3`, are
not real and come in complex-conjugate pairs, so $`\operatorname{Res}(\Phi_n, g)` is a product of
squared absolute values ({name}`Complex.prod_eq_ofReal_prod_normSq`).

## References

* V. V. Prasolov, _Polynomials_, Springer, 2004, §3.3.5, p. 94 (discriminant), and §3.3.6, p. 95
  (resultants).

The proofs are adapted from B. Braams, lean-POLY ({url}`https://github.com/bjbraams/lean-POLY`),
file POLY/Cyclotomic/Discriminant.lean.
-/

public section

open NumberField

open scoped nonZeroDivisors

namespace Polynomial

/-! ### The discriminant -/

/-- *Polynomial and field discriminant*: the discriminant of $`\Phi_n` over $`\mathbb{Z}` is the
absolute discriminant of the {lean}`n`-th cyclotomic field {lean}`K`. For $`n = 0`, $`\Phi_0 = 1`
and {lean}`K` is $`\mathbb{Q}`. -/
theorem discr_cyclotomic_eq_numberField_discr (n : ℕ) (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {n} ℚ K] :
    (cyclotomic n ℤ).discr = NumberField.discr K := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hs := IsCyclotomicExtension.isCyclotomicExtension_zero_iff.mp
      ‹IsCyclotomicExtension {0} ℚ K›
    rw [← discr_eq_discr_of_algEquiv ℚ (AlgEquiv.ofBijective (Algebra.ofId ℚ K)
      ⟨(algebraMap ℚ K).injective, hs⟩), Rat.numberField_discr, cyclotomic_zero, ← C_1, discr_C]
  have : NeZero n := ⟨hn⟩
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ K
  -- `ℤ[ζₙ]` is the ring of integers, so `ζₙ` is an integral primitive element of index `1`.
  have h := (TauCeti.NumberField.IntegralPrimitiveElement.ofAdjoinEqTop
    (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ)).discr_minpoly_eq_index_sq_mul_discr
  rw [TauCeti.NumberField.IntegralPrimitiveElement.index_ofAdjoinEqTop,
    TauCeti.NumberField.IntegralPrimitiveElement.coe_ofAdjoinEqTop, hζ.minpoly_toInteger] at h
  simpa using h

/-- *Discriminant of $`\Phi_n`* (Prasolov, §3.3.5): for every {lean}`n`,
$`\operatorname{Disc}(\Phi_n) = (-1)^{\varphi(n)/2} \left(n^{\varphi(n)} / \prod_{p \mid n} p^{\varphi(n)/(p-1)}\right)`,
the quotient being exact in $`\mathbb{N}`. For $`n = 0`, $`\Phi_0 = 1` and both sides are $`1`. -/
theorem discr_cyclotomic (n : ℕ) :
    (cyclotomic n ℤ).discr = (-1) ^ (n.totient / 2) *
      ((n ^ n.totient / ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1)) : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cyclotomic_zero, ← C_1, discr_C]
    simp
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero ((n : ℕ) : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  -- `CyclotomicField n ℚ` carries two `ℚ`-algebra structures: its own, for which Mathlib proves
  -- `CyclotomicField.isCyclotomicExtension`, and `DivisionRing.toRatAlgebra`, which
  -- `NumberField.discr` uses. Any two `ℚ`-algebra structures agree (`Subsingleton (Algebra ℚ _)`).
  have : @IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) _ _ DivisionRing.toRatAlgebra := by
    convert CyclotomicField.isCyclotomicExtension n ℚ
    exact Subsingleton.elim _ _
  rw [discr_cyclotomic_eq_numberField_discr n (CyclotomicField n ℚ),
    IsCyclotomicExtension.Rat.discr n]
  push_cast
  ring

/-- *Discriminant of $`\Phi_n`, cleared form* (Prasolov, §3.3.5): for every {lean}`n`,
$`\operatorname{Disc}(\Phi_n) \cdot \prod_{p \mid n} p^{\varphi(n)/(p-1)} = (-1)^{\varphi(n)/2} n^{\varphi(n)}`.
-/
theorem discr_cyclotomic_mul_prod_primeFactors (n : ℕ) :
    (cyclotomic n ℤ).discr * ∏ p ∈ n.primeFactors, (p : ℤ) ^ (n.totient / (p - 1)) =
      (-1) ^ (n.totient / 2) * (n : ℤ) ^ n.totient := by
  have hd : ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1)) ∣ n ^ n.totient := by
    calc ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1))
        ∣ ∏ p ∈ n.primeFactors, p ^ n.totient :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow p (Nat.div_le_self _ _)
      _ = (∏ p ∈ n.primeFactors, p) ^ n.totient := Finset.prod_pow _ _ _
      _ ∣ n ^ n.totient := pow_dvd_pow_of_dvd (Nat.prod_primeFactors_dvd n) _
  rw [discr_cyclotomic, mul_assoc]
  congr 1
  exact_mod_cast Nat.div_mul_cancel hd

/-! ### The sign of resultants -/

/-- In a domain {lean}`K` containing a primitive {lean}`n`-th root of unity {lean}`ζ`,
$`\operatorname{Res}(\Phi_n, g)` is the product of the values of {lean}`g` at the primitive
{lean}`n`-th roots of unity. For $`n = 0` both sides are $`1`. -/
theorem intCast_resultant_cyclotomic {K : Type*} [CommRing K] [IsDomain K] {ζ : K} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (g : ℤ[X]) :
    ((resultant (cyclotomic n ℤ) g : ℤ) : K) = ∏ μ ∈ primitiveRoots n K, aeval μ g := by
  have hdeg : (cyclotomic n ℤ).natDegree = (cyclotomic n K).natDegree := by
    rw [natDegree_cyclotomic, natDegree_cyclotomic]
  have hsplit : (cyclotomic n K).Splits := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ]
    exact Splits.prod fun μ _ ↦ Splits.X_sub_C μ
  -- Map the resultant to `K`, where `Φₙ` stays monic and splits with the primitive roots as roots.
  have hres : ((resultant (cyclotomic n ℤ) g : ℤ) : K) =
      resultant (cyclotomic n K) (g.map (algebraMap ℤ K)) (cyclotomic n K).natDegree
        g.natDegree := by
    rw [← eq_intCast (algebraMap ℤ K), ← resultant_map_map, map_cyclotomic, hdeg]
  have hroots : (cyclotomic n K).roots = (primitiveRoots n K).val := by
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, roots_prod_X_sub_C]
  rw [hres, resultant_eq_prod_eval _ _ _ natDegree_map_le hsplit, hroots]
  simp [(cyclotomic.monic n K).leadingCoeff, aeval_def, eval₂_eq_eval_map]

/-- *Sign of resultants with $`\Phi_n`* (Prasolov, §3.3.6, for $`g = \Phi_m`): for $`n \ge 3` and
every $`g \in \mathbb{Z}[X]`, $`\operatorname{Res}(\Phi_n, g) \ge 0`. The primitive {lean}`n`-th
roots of unity are not real and come in pairs of complex conjugates, so the product of the values of
{lean}`g` at them is a product of squared absolute values. -/
theorem resultant_cyclotomic_nonneg {n : ℕ} (hn : 2 < n) (g : ℤ[X]) :
    0 ≤ resultant (cyclotomic n ℤ) g := by
  have h := intCast_resultant_cyclotomic (Complex.isPrimitiveRoot_exp n (by omega)) g
  rw [Complex.prod_eq_ofReal_prod_normSq (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (fun z _ ↦ aeval_conj_int g z)] at h
  · have h' : ((resultant (cyclotomic n ℤ) g : ℤ) : ℝ) =
        ∏ z ∈ primitiveRoots n ℂ with 0 < z.im, Complex.normSq (aeval z g) :=
      Complex.ofReal_injective (by rw [Complex.ofReal_intCast]; exact h)
    exact_mod_cast h' ▸ Finset.prod_nonneg fun z _ ↦ Complex.normSq_nonneg (aeval z g)
  · rw [mem_primitiveRoots (by omega)] at hz ⊢
    exact hz.map_of_injective (starRingEnd ℂ).injective
  · exact ((mem_primitiveRoots (by omega)).1 hz).im_ne_zero hn

end Polynomial
