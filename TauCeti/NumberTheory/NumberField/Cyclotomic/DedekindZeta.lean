/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.DirichletCharacter.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Algebra.GroupWithZero.Divisibility
import TauCeti.Data.ZMod.OrderOf
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BellSeries
import TauCeti.NumberTheory.DirichletCharacter.ArithmeticFunction
import TauCeti.NumberTheory.DirichletCharacter.BellSeries
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive
import TauCeti.NumberTheory.LSeries.Convolution
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.RingTheory.Ideal.Span.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Dedekind zeta function of a cyclotomic field

Let $`K` be an $`n`-th cyclotomic field over $`\mathbb{Q}` ($`n \ne 0`). This file proves the
Dirichlet-coefficient, local Euler-factor, convergent $`\operatorname{Re} s > 1`, and
residue-at-$`1` identities factoring the Dedekind zeta function $`\zeta_K` into Dirichlet
$`L`-functions attached to the primitive characters
$`\chi`.{name}`DirichletCharacter.primitiveCharacter` of the characters $`\chi` in
{forward_lean}`DirichletCharacter ℂ n`:

* *Local Euler factors*
  ({forward (full := TauCeti.NumberField.prod_primesOverFinset_one_sub_absNorm_cpow_neg)}`prod_primesOverFinset_one_sub_absNorm_cpow_neg`):
  at every rational prime $`p` (including ramified primes dividing $`n`),
  $`\prod_{P \mid p} (1 - N(P)^{-s}) = \prod_{\chi} (1 - \operatorname{primitiveCharacter}(\chi)(p) \cdot p^{-s})`.
* *Dirichlet coefficients*
  ({forward (full := TauCeti.NumberField.normCoeff_one_eq_prod_primitiveCharacter)}`normCoeff_one_eq_prod_primitiveCharacter`,
  {forward (full := TauCeti.NumberField.dedekindZetaCoeff_eq_prod_primitiveCharacter)}`dedekindZetaCoeff_eq_prod_primitiveCharacter`):
  the ideal-counting arithmetic function $`\operatorname{normCoeff}(K, 1)` is the Dirichlet
  convolution
  {forward_lean}`∏ χ : DirichletCharacter ℂ n, toArithmeticFunction (χ.primitiveCharacter ·)`.
* *Convergent factorization*
  ({forward (full := TauCeti.NumberField.dedekindZeta_eq_prod_LFunction_primitiveCharacter)}`dedekindZeta_eq_prod_LFunction_primitiveCharacter`,
  {forward (full := TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_prod_LFunction_primitiveCharacter)}`dedekindZeta_eq_riemannZeta_mul_prod_LFunction_primitiveCharacter`):
  on $`\operatorname{Re} s > 1`,
  $`\zeta_K(s) = \prod_{\chi} L(s, \operatorname{primitiveCharacter}(\chi)) = \zeta(s) \prod_{\chi \ne 1} L(s, \operatorname{primitiveCharacter}(\chi))`.
* *Level-$`n` imprimitive comparison*
  ({forward (full := TauCeti.NumberField.dedekindZeta_mul_prod_eq_prod_LFunction)}`dedekindZeta_mul_prod_eq_prod_LFunction`):
  multiplying $`\zeta_K(s)` by
  $`\prod_{\chi} \prod_{p \in \operatorname{primeFactors}(n)} (1 - \operatorname{primitiveCharacter}(\chi)(p) \cdot p^{-s})`
  recovers the product $`\prod_{\chi : \operatorname{DirichletCharacter}(\mathbb{C}, n)} L(s, \chi)`
  of level-$`n` $`L`-functions.
* *Residue at $`s = 1`*
  ({forward (full := TauCeti.NumberField.dedekindZeta_residue_eq_prod_LFunction_one)}`dedekindZeta_residue_eq_prod_LFunction_one`):
  the residue of $`\zeta_K` at $`1` is
  $`\prod_{\chi \ne 1} L(1, \operatorname{primitiveCharacter}(\chi))`.

## Main results

* {forward}`TauCeti.NumberField.card_primesOverFinset_eq_totient_div_orderOf`: there are
  $`\operatorname{totient}(m) / \operatorname{orderOf}(p : \operatorname{ZMod}(m))` primes of
  $`\mathcal{O} K` above $`p`.
* {forward}`TauCeti.NumberField.prod_primesOverFinset_one_sub_absNorm_cpow_neg`,
  {forward}`TauCeti.NumberField.prod_primesOverFinset_inv_one_sub_absNorm_cpow_neg`: local
  Euler-factor identity at every rational prime $`p`.
* {forward}`TauCeti.NumberField.normCoeff_one_eq_prod_primitiveCharacter`,
  {forward}`TauCeti.NumberField.dedekindZetaCoeff_eq_prod_primitiveCharacter`: Dirichlet-coefficient
  factorization of $`\zeta_K`.
* {forward}`TauCeti.NumberField.dedekindZeta_eq_prod_LFunction_primitiveCharacter`,
  {forward}`TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_prod_LFunction_primitiveCharacter`,
  {forward}`TauCeti.NumberField.dedekindZeta_mul_prod_eq_prod_LFunction`: factorization of
  $`\operatorname{dedekindZeta}(K, s)` for $`1 < \operatorname{Re} s`.
* {forward}`TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction_primitiveCharacter`: when
  $`\psi` is the only nonprincipal character modulo $`n`,
  $`\zeta_K(s) = \zeta(s) L(s, \operatorname{primitiveCharacter}(\psi))` for
  $`1 < \operatorname{Re} s`.
* {forward}`TauCeti.NumberField.dedekindZeta_residue_eq_prod_LFunction_one`: residue of $`\zeta_K`
  at $`s = 1`.

## References

* L. C. Washington, _Introduction to Cyclotomic Fields_, Theorem 4.3.
* J. Neukirch, _Algebraic Number Theory_, Chapter VII, Corollary 5.11.
-/

public section

open Filter Ideal IsDedekindDomain NumberField
open TauCeti.IdealArithmeticFunction
open scoped NumberField Topology

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

/-! ### Prime-ideal norms and local Euler factors -/

section Local

variable {n p k m : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {n} ℚ K]

/-- *Cardinality of {name}`primesOverFinset` in a cyclotomic field.* If $`n = p^k \cdot m` with
$`\neg p \mid m`, the number of primes of {lean}`𝓞 K` above {lean}`p` is
{lean}`m.totient / orderOf (p : ZMod m)`. -/
theorem card_primesOverFinset_eq_totient_div_orderOf (hn : n = p ^ k * m) (hm : ¬ p ∣ m) :
    (primesOverFinset (span {(p : ℤ)}) (𝓞 K)).card = m.totient / orderOf (p : ZMod m) := by
  rw [← Set.ncard_coe_finset, coe_primesOverFinset (span_singleton_natCast_ne_bot hp.out.ne_zero),
    ← ncard_primesOver_mul_orderOf_eq_totient_of_eq_pow_mul (K := K) hn hm,
    Nat.mul_div_cancel _ (ZMod.orderOf_natCast_pos_of_not_dvd hp.out hm)]

/-- *Local polynomial Euler-factor identity at a rational prime.* In an {lean}`n`-th cyclotomic
field over $`\mathbb{Q}` ($`n \ne 0`), at any rational prime {lean}`p` and any $`s : \mathbb{C}`,
the product of $`1 - N(P)^{-s}` over the primes $`P` of {lean}`𝓞 K` above {lean}`p` equals the
product of $`1 - \operatorname{primitiveCharacter}(\chi)(p) \cdot p^{-s}` over all Dirichlet
characters $`\chi` modulo {lean}`n`. -/
theorem prod_primesOverFinset_one_sub_absNorm_cpow_neg [NeZero n] (s : ℂ) :
    ∏ P ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K), (1 - (absNorm P : ℂ) ^ (-s)) =
      ∏ χ : DirichletCharacter ℂ n, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  obtain ⟨k, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne n) p hp.out.ne_one
  have := NeZero.of_not_dvd_right hm
  have : NeZero (Monoid.exponent (ZMod m)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  rw [DirichletCharacter.prod_one_sub_primitiveCharacter_prime_mul hp.out hn hm ((p : ℂ) ^ (-s)),
    ← card_primesOverFinset_eq_totient_div_orderOf (K := K) hn hm, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  obtain ⟨_, _⟩ :=
    (mem_primesOverFinset_iff (span_singleton_natCast_ne_bot hp.out.ne_zero) (𝓞 K)).mp hP
  rw [absNorm_eq_pow_orderOf hn hm P, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul p (orderOf (p : ZMod m)) (-s),
    Complex.cpow_nat_mul (p : ℂ) (orderOf (p : ZMod m)) (-s)]

/-- *Local Euler-factor identity at a rational prime.* Inverted form of
{name}`prod_primesOverFinset_one_sub_absNorm_cpow_neg`. -/
theorem prod_primesOverFinset_inv_one_sub_absNorm_cpow_neg [NeZero n] (s : ℂ) :
    ∏ P ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K), (1 - (absNorm P : ℂ) ^ (-s))⁻¹ =
      ∏ χ : DirichletCharacter ℂ n, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))⁻¹ := by
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib,
    prod_primesOverFinset_one_sub_absNorm_cpow_neg (n := n)]

end Local

/-! ### Global Dirichlet-coefficient, $`L`-series, and residue factorizations -/

section Global

variable {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ K]

/-- *Dirichlet-coefficient factorization of $`\zeta_K` for a cyclotomic field.* In an {lean}`n`-th
cyclotomic field over $`\mathbb{Q}` ($`n \ne 0`), the ideal-counting arithmetic function
{lean}`normCoeff K 1` equals the Dirichlet convolution of
$`\operatorname{toArithmeticFunction}(\operatorname{primitiveCharacter}(\chi))` over all characters
$`\chi` in {forward_lean}`DirichletCharacter ℂ n`. -/
theorem normCoeff_one_eq_prod_primitiveCharacter :
    normCoeff K 1 =
      ∏ χ : DirichletCharacter ℂ n, toArithmeticFunction (χ.primitiveCharacter ·) := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_forall_bellSeries_eq
    isMultiplicative_one.normCoeff
    (ArithmeticFunction.isMultiplicative_finsetProd _ _ fun χ _ ↦
      χ.primitiveCharacter.isMultiplicative_toArithmeticFunction)).mpr fun p hp ↦ ?_
  have := Fact.mk hp
  set m := ordCompl[p] n
  have hn : n = p ^ n.factorization p * m := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (NeZero.ne n)
  have := NeZero.of_not_dvd_right hm
  have : NeZero (Monoid.exponent (ZMod m)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hp0 : (span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := span_singleton_natCast_ne_bot hp.ne_zero
  have h1 : ArithmeticFunction.bellSeries p hp (normCoeff K 1) *
      (1 - PowerSeries.X ^ orderOf (p : ZMod m)) ^ (m.totient / orderOf (p : ZMod m)) = 1 := by
    have hbell :=
      TauCeti.IdealArithmeticFunction.bellSeries_normCoeff_one_mul_prod_one_sub_X_pow K hp
    have hinert : ∀ 𝔭 ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K),
        𝔭.inertiaDeg ℤ = orderOf (p : ZMod m) := fun 𝔭 h𝔭 ↦ by
      obtain ⟨_, _⟩ := (mem_primesOverFinset_iff hp0 (𝓞 K)).mp h𝔭
      exact inertiaDeg_eq_orderOf hn hm 𝔭
    rwa [Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ by rw [hinert 𝔭 h𝔭], Finset.prod_const,
      card_primesOverFinset_eq_totient_div_orderOf (K := K) hn hm] at hbell
  have h2 :=
    DirichletCharacter.bellSeries_prod_toArithmeticFunction_primitiveCharacter_mul_pow_one_sub
      (R := ℂ) (N := n) hp
  exact inv_unique ((mul_comm _ _).trans h1) ((mul_comm _ _).trans h2)

/-- *Ideal-counting coefficients of $`\zeta_K` for a cyclotomic field.* For every $`k \ne 0`, the
number {lean}`dedekindZetaCoeff K k` of integral ideals of {lean}`𝓞 K` of norm {lean}`k` equals the
{lean}`k`-th coefficient of
{lean}`∏ χ : DirichletCharacter ℂ n, toArithmeticFunction (χ.primitiveCharacter ·)`. -/
theorem dedekindZetaCoeff_eq_prod_primitiveCharacter {k : ℕ} (hk : k ≠ 0) :
    (dedekindZetaCoeff K k : ℂ) =
      (∏ χ : DirichletCharacter ℂ n, toArithmeticFunction (χ.primitiveCharacter ·)) k := by
  have h := congr($(normCoeff_one_eq_prod_primitiveCharacter (K := K) (n := n)) k)
  simpa [normCoeff_one_apply, hk] using h

/-- *Factorization of $`\zeta_K` on $`\operatorname{Re} s > 1` into primitive Dirichlet
$`L`-functions.* For an {lean}`n`-th cyclotomic field {lean}`K` over $`\mathbb{Q}` ($`n \ne 0`) and
{lean}`1 < s.re`,
{lean}`dedekindZeta K s = ∏ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction s`. -/
theorem dedekindZeta_eq_prod_LFunction_primitiveCharacter {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      ∏ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction s := by
  rw [dedekindZeta_eq_LSeries_normCoeff_one, normCoeff_one_eq_prod_primitiveCharacter (n := n)]
  exact (ArithmeticFunction.LSeriesHasSum_prod
    (fun χ _ ↦ χ.primitiveCharacter.LSeriesHasSum_toArithmeticFunction hs)).LSeries_eq

open scoped Classical in
/-- *Factorization of $`\zeta_K` on $`\operatorname{Re} s > 1` with {name}`riemannZeta` separated.*
For an {lean}`n`-th cyclotomic field {lean}`K` over $`\mathbb{Q}` ($`n \ne 0`) and {lean}`1 < s.re`,
{lean}`dedekindZeta K s = riemannZeta s * ∏ χ : DirichletCharacter ℂ n with χ ≠ 1, χ.primitiveCharacter.LFunction s`.
-/
theorem dedekindZeta_eq_riemannZeta_mul_prod_LFunction_primitiveCharacter {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      riemannZeta s *
        ∏ χ : DirichletCharacter ℂ n with χ ≠ 1, χ.primitiveCharacter.LFunction s := by
  rw [dedekindZeta_eq_prod_LFunction_primitiveCharacter (n := n) hs,
    DirichletCharacter.prod_LFunction_primitiveCharacter_eq_riemannZeta_mul]

/-- *Factorization of $`\zeta_K` when there is a single nonprincipal character.* If {lean}`ψ` is the
only nonprincipal Dirichlet character modulo {lean}`n` (as for $`n = 3, 4, 6`, where
$`\varphi(n) = 2` and {lean}`K` is an imaginary quadratic field), then on
$`\operatorname{Re} s > 1`,
{lean}`dedekindZeta K s = riemannZeta s * ψ.primitiveCharacter.LFunction s`. -/
theorem dedekindZeta_eq_riemannZeta_mul_LFunction_primitiveCharacter
    {ψ : DirichletCharacter ℂ n} (hψ : ψ ≠ 1) (h : ∀ χ : DirichletCharacter ℂ n, χ ≠ 1 → χ = ψ)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * ψ.primitiveCharacter.LFunction s := by
  classical
  rw [dedekindZeta_eq_riemannZeta_mul_prod_LFunction_primitiveCharacter (n := n) hs,
    Finset.prod_filter, Finset.prod_eq_single ψ (fun χ _ hχ ↦ ite_eq_right fun h1 ↦ hχ (h χ h1))
      (by simp), ite_eq_left hψ]

/-- *Imprimitive level-{lean}`n` comparison for $`\zeta_K` on $`\operatorname{Re} s > 1`.*
Multiplying {lean}`dedekindZeta K s` by the Euler factors missing at primes dividing {lean}`n` gives
the product of the level-{lean}`n` Dirichlet $`L`-functions $`\operatorname{LFunction}(\chi, s)`. -/
theorem dedekindZeta_mul_prod_eq_prod_LFunction {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s *
        (∏ χ : DirichletCharacter ℂ n,
          ∏ p ∈ n.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))) =
      ∏ χ : DirichletCharacter ℂ n, χ.LFunction s := by
  rw [dedekindZeta_eq_prod_LFunction_primitiveCharacter (n := n) hs,
    DirichletCharacter.prod_LFunction_primitiveCharacter_mul_prod_eq_prod_LFunction n
      (fun h ↦ by simp [h] at hs)]

open scoped Classical in
/-- *Residue of $`\zeta_K` at $`s = 1` for a cyclotomic field.* The residue
{lean}`dedekindZeta_residue K` of the Dedekind zeta function of an {lean}`n`-th cyclotomic field
over $`\mathbb{Q}` ($`n \ne 0`) equals the product of
$`\operatorname{LFunction}(\operatorname{primitiveCharacter}(\chi), 1)` over all nonprincipal
characters $`\chi` modulo {lean}`n`. -/
theorem dedekindZeta_residue_eq_prod_LFunction_one :
    (dedekindZeta_residue K : ℂ) =
      ∏ χ : DirichletCharacter ℂ n with χ ≠ 1, χ.primitiveCharacter.LFunction 1 := by
  have hζ : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * riemannZeta s) (𝓝[>] 1) (𝓝 1) :=
    riemannZeta_residue_one.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs ↦ by simpa using (Set.mem_Ioi.mp hs).ne')
  have hcont := (DirichletCharacter.differentiable_prod_LFunction_primitiveCharacter_ne_one
    n).continuous
  have hL : Tendsto
      (fun s : ℝ ↦ ∏ χ : DirichletCharacter ℂ n with χ ≠ 1, χ.primitiveCharacter.LFunction s)
      (𝓝[>] 1)
      (𝓝 (∏ χ : DirichletCharacter ℂ n with χ ≠ 1, χ.primitiveCharacter.LFunction 1)) :=
    ((hcont.comp Complex.continuous_ofReal).tendsto' 1 _ (by simp)).mono_left nhdsWithin_le_nhds
  have hF : Tendsto (fun s : ℝ ↦ ((s : ℂ) - 1) * dedekindZeta K s) (𝓝[>] 1)
      (𝓝 (∏ χ : DirichletCharacter ℂ n with χ ≠ 1, χ.primitiveCharacter.LFunction 1)) := by
    refine (one_mul
      (∏ χ : DirichletCharacter ℂ n with χ ≠ 1, χ.primitiveCharacter.LFunction 1) ▸
      hζ.mul hL).congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    dsimp only
    rw [dedekindZeta_eq_riemannZeta_mul_prod_LFunction_primitiveCharacter (n := n) (s := s)
      (by simpa using hs), mul_assoc]
  exact tendsto_nhds_unique (tendsto_sub_one_mul_dedekindZeta_nhdsGT K) hF

end Global

end TauCeti.NumberField
