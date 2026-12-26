/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.Iwasawa.MuInvariant

import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Iwasawa.Cyclotomic.Growth
import TauCeti.RingTheory.Iwasawa.EulerQuotient
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# Iwasawa's growth formula

Let $`p` be a prime and $`O` a complete discrete valuation ring of characteristic zero with finite
residue field of cardinality $`q` and absolute ramification index $`e`, so that
$`(p) = \mathfrak{m}^e`. Let $`\Lambda = O[[X]]`, where $`1 + X` plays the role of a topological
generator $`\gamma` of $`\Gamma \cong \mathbb{Z}_p`, and write

```
ξ_j = Φ_{p ^ j}(1 + X),    ω_n = (1 + X) ^ pⁿ - 1 = ξ_0 ξ_1 ⋯ ξ_n,
```

so that $`\xi_0 = X`. The _transition polynomial_
$`\nu_{n_0,n} = \xi_{n_0} \xi_{n_0+1} \cdots \xi_n` ({forward}`TauCeti.Iwasawa.growthTransition`) is
$`\omega_n / \omega_{n_0-1}`; for $`n_0 = 0` it is $`\omega_n` itself, and for $`n_0 \ge 1` its
constant coefficient is a power of $`p`.

The main theorem is Iwasawa's formula for the orders of the quotients of a finitely generated
$`\Lambda`-module $`M` by the transitions: if $`M / \nu_{n_0,n} M` is finite for all large $`n`,
then there is an integer $`\nu` with

$`\#(M / \nu_{n_0,n} M) = q^{\mu p^n + e \lambda n + \nu}`

for all large $`n`, where $`\mu = \mu(M)` and $`\lambda = \lambda(M)` are the Iwasawa invariants of
$`M` ({name}`TauCeti.Iwasawa.muInvariant`, {name}`TauCeti.Iwasawa.lambdaInvariant`). For $`n_0 = 0`
these quotients are the coinvariants $`M_{\Gamma_n} = M / \omega_n M` of the subgroup
$`\Gamma_n = \Gamma^{p^n}`. Allowing $`n_0 > 0` is what makes the formula apply when $`F_M` shares a
factor with some $`\xi_j`, $`j < n_0`: then $`M / \omega_n M` is infinite, while the quotients by
the transitions stay finite. Over $`\mathbb{Z}_p`, where $`q = p` and $`e = 1`, the formula reads
$`\#(M / \nu_{n_0,n} M) = p^{\mu p^n + \lambda n + \nu}`
({forward}`TauCeti.Iwasawa.exists_eventually_natCard_quotSMulTop_growthTransition_eq_padicInt`).

The proof combines three inputs. The Euler quotient at finite level
({name}`TauCeti.Iwasawa.natCard_quotSMulTop_div_natCard_torsionBy`) gives, whenever $`M / \nu M` is
finite,

$`\#(M / \nu M) = \#M[\nu] \cdot q^{\mu \deg \nu} \cdot \#(O / \operatorname{Res}(F_M, \nu))`,

with $`F_M` the characteristic polynomial of $`M`. The kernels $`M[\nu_{n_0,n}]` increase with $`n`,
so they stabilize since $`M` is noetherian; they are finite, so their orders are a constant power of
$`q` ({name}`TauCeti.natCard_eq_pow_of_length_eq`). Finally, once $`n > \lambda e`, each further
cyclotomic factor $`\xi_{n+1}` acts on $`O[[X]] / (F_M)` as $`p` times an automorphism
({name}`Polynomial.IsDistinguishedAt.associated_norm_mk_prod_cyclotomic_prime_pow_comp_X_add_one`),
so the resultant $`\operatorname{Res}(F_M, \nu_{n_0,n})` gains a factor associated to
$`p^{\lambda}`, of index $`q^{e \lambda}`, at each step. The degree
$`\deg \nu_{n_0,n} = p^n - \deg \omega_{n_0-1}` contributes $`\mu p^n` up to a constant.

In characteristic $`p` the formula is false: then $`\xi_j = X^{\varphi}(p^j)`, and for
$`O = \mathbb{F}_p[[\varpi]]` the module $`\Lambda / (X - \varpi)` has $`\mu = 0` and
$`\lambda = 1`, but $`\#(M / \omega_n M) = p^{p^n}`. The hypothesis $`(p) = \mathfrak{m}^e` with
$`e > 0` excludes this case, as it forces $`p \ne 0`.

## Main definitions

* {forward}`TauCeti.Iwasawa.growthTransition` applied to $`p`, $`O`, $`n_0` and $`n`:
  the transition polynomial $`\xi_{n_0} \cdots \xi_n`.

## Main results

* {forward}`TauCeti.Iwasawa.growthTransition_self`, {forward}`TauCeti.Iwasawa.growthTransition_succ`
  and {forward}`TauCeti.Iwasawa.monic_growthTransition`: $`\nu_{j,j} = \xi_j`,
  $`\nu_{n_0,n+1} = \nu_{n_0,n} \xi_{n+1}`, and $`\nu_{n_0,n}` is monic.
* {forward}`TauCeti.Iwasawa.prod_range_mul_growthTransition`:
  $`\omega_{n_0-1} \cdot \nu_{n_0,n} = \omega_n`, and
  {forward}`TauCeti.Iwasawa.natDegree_prod_range_add_natDegree_growthTransition`: the degrees add up
  to $`p^n`.
* {forward}`TauCeti.Iwasawa.isDistinguishedAt_growthTransition`: $`\nu_{n_0,n}` is distinguished at
  every ideal containing $`p`.
* {forward}`TauCeti.Iwasawa.coeff_zero_growthTransition`: for $`n_0 \ge 1` the constant coefficient
  of $`\nu_{n_0,n}` is $`p^{n + 1 - n_0}`.
* {forward}`TauCeti.Iwasawa.exists_eventually_natCard_quotSMulTop_growthTransition_eq`: Iwasawa's
  growth formula $`\#(M / \nu_{n_0,n} M) = q^{\mu p^n + e \lambda n + \nu}` for all large $`n`.
* {forward}`TauCeti.Iwasawa.exists_eventually_natCard_quotSMulTop_growthTransition_eq_padicInt`: the
  case $`O = \mathbb{Z}_p`.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, second edition,
  Grundlehren 323, Proposition 5.3.17 and (5.3.17)–(5.3.18).
* L. Washington, _Introduction to Cyclotomic Fields_, second edition, GTM 83, Theorem 13.13.
-/

public section

open IsLocalRing PowerSeries Filter
open scoped Polynomial PowerSeries

namespace TauCeti.Iwasawa

section Transition

variable (p : ℕ) (O : Type*) [CommRing O]

/-- The _transition polynomial_ $`\nu_{n_0,n} = \xi_{n_0} \xi_{n_0+1} \cdots \xi_n`, where
$`\xi_j = \Phi_{p^j}(1 + X)` is the $`j`-th cyclotomic factor of
$`\omega_n = (1 + X)^{p^n} - 1 = \xi_0 \cdots \xi_n`. It is the quotient
$`\omega_n / \omega_{n_0-1}` ({forward}`prod_range_mul_growthTransition`), equal to $`\omega_n` for
$`n_0 = 0`, and to $`1` for $`n < n_0`. -/
noncomputable def growthTransition (n₀ n : ℕ) : O[X] :=
  ∏ j ∈ Finset.Icc n₀ n, (Polynomial.cyclotomic (p ^ j) O).comp (Polynomial.X + 1)

theorem growthTransition_def (n₀ n : ℕ) :
    growthTransition p O n₀ n =
      ∏ j ∈ Finset.Icc n₀ n, (Polynomial.cyclotomic (p ^ j) O).comp (Polynomial.X + 1) :=
  (rfl)

variable {p O}

/-- Below the bottom level the transition is the empty product $`1`. -/
@[simp]
theorem growthTransition_of_lt {n₀ n : ℕ} (h : n < n₀) : growthTransition p O n₀ n = 1 := by
  rw [growthTransition_def, Finset.Icc_eq_empty_of_lt h, Finset.prod_empty]

/-- The transition from level {lean}`j` to itself is the single cyclotomic factor $`\xi_j`. -/
theorem growthTransition_self (j : ℕ) :
    growthTransition p O j j = (Polynomial.cyclotomic (p ^ j) O).comp (Polynomial.X + 1) := by
  rw [growthTransition_def, Finset.Icc_self, Finset.prod_singleton]

/-- Raising the top level by one multiplies the transition by the next cyclotomic factor. -/
theorem growthTransition_succ {n₀ n : ℕ} (h : n₀ ≤ n + 1) :
    growthTransition p O n₀ (n + 1) =
      growthTransition p O n₀ n * (Polynomial.cyclotomic (p ^ (n + 1)) O).comp (Polynomial.X + 1) :=
  Finset.prod_Icc_succ_top h _

/-- The transition polynomial is monic. -/
theorem monic_growthTransition (n₀ n : ℕ) : (growthTransition p O n₀ n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_cyclotomic_comp_X_add_one _

/-- Raising the top level from {lean}`a` to {lean}`k` multiplies the transition by
$`\xi_{a+1} \cdots \xi_k`. -/
theorem growthTransition_mul_prod_Ico {n₀ a k : ℕ} (h₀ : n₀ ≤ a + 1) (hak : a ≤ k) :
    growthTransition p O n₀ a *
        ∏ j ∈ Finset.Ico a k, (Polynomial.cyclotomic (p ^ (j + 1)) O).comp (Polynomial.X + 1) =
      growthTransition p O n₀ k := by
  rw [growthTransition_def, growthTransition_def, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.Ico_add_one_right_eq_Icc,
    Finset.prod_Ico_add' (fun j ↦ (Polynomial.cyclotomic (p ^ j) O).comp (Polynomial.X + 1)) a k 1,
    Finset.prod_Ico_consecutive _ h₀ (by omega)]

/-- The transitions divide each other as the top level increases. -/
theorem growthTransition_dvd_growthTransition (n₀ : ℕ) {n k : ℕ} (h : n ≤ k) :
    growthTransition p O n₀ n ∣ growthTransition p O n₀ k :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right h)

variable [Fact p.Prime]

/-- $`\omega_{n_0-1} \cdot \nu_{n_0,n} = \omega_n`: the transition $`\nu_{n_0,n}` is the quotient of
$`\omega_n = (1 + X)^{p^n} - 1` by the product $`\omega_{n_0-1} = \xi_0 \cdots \xi_{n_0-1}` of the
lower cyclotomic factors, for $`n_0 \le n + 1`. -/
theorem prod_range_mul_growthTransition {n₀ n : ℕ} (h : n₀ ≤ n + 1) :
    (∏ j ∈ Finset.range n₀, growthTransition p O j j) * growthTransition p O n₀ n =
      (1 + Polynomial.X) ^ p ^ n - 1 := by
  simp only [growthTransition_self]
  rw [growthTransition_def, ← Finset.Ico_add_one_right_eq_Icc, Finset.range_eq_Ico,
    Finset.prod_Ico_consecutive _ (Nat.zero_le n₀) h, ← Finset.range_eq_Ico,
    Polynomial.prod_range_cyclotomic_prime_pow_comp_X_add_one]

/-- For $`n_0 = 0` the transition is $`\omega_n = (1 + X)^{p^n} - 1`. -/
@[simp]
theorem growthTransition_zero_left (n : ℕ) :
    growthTransition p O 0 n = (1 + Polynomial.X) ^ p ^ n - 1 := by
  simpa using prod_range_mul_growthTransition (p := p) (O := O) (Nat.zero_le (n + 1))

/-- The transition polynomial is distinguished at every ideal containing {lean}`p`. -/
theorem isDistinguishedAt_growthTransition {I : Ideal O} (hI : (p : O) ∈ I) (n₀ n : ℕ) :
    (growthTransition p O n₀ n).IsDistinguishedAt I :=
  Polynomial.isDistinguishedAt_prod fun j _ ↦
    Polynomial.cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p hI j

/-- For $`n_0 \ge 1` the constant coefficient of $`\nu_{n_0,n}` is $`p^{n + 1 - n_0}`: each factor
$`\xi_j` with $`j \ge 1` has constant coefficient {lean}`p`. By contrast $`\omega_n` has constant
coefficient $`0`. -/
theorem coeff_zero_growthTransition {n₀ : ℕ} (h₀ : 0 < n₀) (n : ℕ) :
    (growthTransition p O n₀ n).coeff 0 = (p : O) ^ (n + 1 - n₀) := by
  rw [growthTransition_def, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod,
    ← Nat.card_Icc, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := Nat.exists_eq_add_one_of_ne_zero (by grind)
  rw [← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_zero_cyclotomic_prime_pow_comp_X_add_one]

/-- The degrees of $`\omega_{n_0-1}` and of $`\nu_{n_0,n}` add up to $`\deg \omega_n = p^n`, for
$`n_0 \le n + 1`. -/
theorem natDegree_prod_range_add_natDegree_growthTransition [Nontrivial O] {n₀ n : ℕ}
    (h : n₀ ≤ n + 1) :
    (∏ j ∈ Finset.range n₀, growthTransition p O j j).natDegree +
        (growthTransition p O n₀ n).natDegree =
      p ^ n := by
  rw [← Polynomial.Monic.natDegree_mul
    (Polynomial.monic_prod_of_monic _ _ fun j _ ↦ monic_growthTransition j j)
    (monic_growthTransition n₀ n), prod_range_mul_growthTransition h,
    TauCeti.Polynomial.natDegree_one_add_X_pow_sub_one]

end Transition

section Growth

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
  {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
  {p : ℕ} [Fact p.Prime]

omit [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [Module.Finite O⟦X⟧ M]
  [Fact p.Prime] in
/-- If $`(p) = \mathfrak{m}^e` with $`e > 0`, then {lean}`p` lies in the maximal ideal. -/
private theorem natCast_mem_maximalIdeal {e : ℕ} (he : 0 < e)
    (hpe : Ideal.span {(p : O)} = maximalIdeal O ^ e) : (p : O) ∈ maximalIdeal O :=
  Ideal.pow_le_self he.ne' (hpe ▸ Ideal.mem_span_singleton_self _)

omit [Finite (ResidueField O)] [Module.Finite O⟦X⟧ M] in
/-- *The resultant along the transitions.* If $`(p) = \mathfrak{m}^e` and $`a > \lambda(M) e`, then
for $`k \ge a` the quotient of {lean}`O` by $`\operatorname{Res}(F_M, \nu_{n_0,k})` has
$`\#(O / \operatorname{Res}(F_M, \nu_{n_0,a})) \cdot q^{e \lambda(M) (k - a)}` elements: each
cyclotomic factor $`\xi_{j+1}`, $`a \le j < k`, contributes a factor associated to
$`p^{\lambda(M)}`. -/
private theorem natCard_quotient_resultant_growthTransition {e : ℕ}
    (hpe : Ideal.span {(p : O)} = maximalIdeal O ^ e) {n₀ a k : ℕ} (h₀ : n₀ ≤ a + 1)
    (ha : lambdaInvariant O M * e < a) (hak : a ≤ k) :
    Nat.card (O ⧸ Ideal.span {(charPoly O M).resultant (growthTransition p O n₀ k)}) =
      Nat.card (O ⧸ Ideal.span {(charPoly O M).resultant (growthTransition p O n₀ a)}) *
        Nat.card (ResidueField O) ^ (e * lambdaInvariant O M * (k - a)) := by
  have hF := isDistinguishedAt_charPoly (O := O) (M := M)
  have H := hF.isWeierstrassFactorizationAt
  -- The norm of `ξ_{a+1} ⋯ ξ_k` on `O⟦X⟧ ⧸ (F_M)` is associated to `p ^ (λ (k - a))`.
  rw [lambdaInvariant_def] at ha
  have hassoc := hF.associated_norm_mk_prod_cyclotomic_prime_pow_comp_X_add_one hpe.ge ha k
  have hcoe : ((∏ j ∈ Finset.Ico a k,
      (Polynomial.cyclotomic (p ^ (j + 1)) O).comp (Polynomial.X + 1) : O[X]) : O⟦X⟧) =
      ∏ j ∈ Finset.Ico a k, ((Polynomial.cyclotomic (p ^ (j + 1)) O).comp (Polynomial.X + 1) :
        O⟦X⟧) :=
    map_prod Polynomial.coeToPowerSeries.ringHom _ _
  -- The resultant is multiplicative along `ν_{n₀,k} = ν_{n₀,a} · ξ_{a+1} ⋯ ξ_k`.
  have hres : Ideal.span {(charPoly O M).resultant (growthTransition p O n₀ k)} =
      Ideal.span {(charPoly O M).resultant (growthTransition p O n₀ a)} *
        Ideal.span {(p : O) ^ ((charPoly O M).natDegree * (k - a))} := by
    rw [← growthTransition_mul_prod_Ico (p := p) (O := O) h₀ hak, ← H.norm_mk_coe_eq_resultant,
      Polynomial.coe_mul, map_mul, map_mul, H.norm_mk_coe_eq_resultant, hcoe,
      ← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_span_singleton.mpr hassoc]
  -- The ideal `(p ^ (λ (k - a))) = 𝔪 ^ (e λ (k - a))` has index `q ^ (e λ (k - a))`.
  have hidx : Nat.card (O ⧸ Ideal.span {(p : O) ^ ((charPoly O M).natDegree * (k - a))}) =
      Nat.card (ResidueField O) ^ (e * lambdaInvariant O M * (k - a)) := by
    rw [← Ideal.span_singleton_pow, hpe, ← pow_mul,
      TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow, lambdaInvariant_def]
    ring_nf
  -- Conclude by multiplicativity of the ideal norm.
  rw [hres, ← Ideal.absNorm_eq_natCard, map_mul, Ideal.absNorm_eq_natCard,
    Ideal.absNorm_eq_natCard, hidx]

/-- *The order of a quotient by a transition, at a deep level.* Let $`(p) = \mathfrak{m}^e` with
$`e > 0`, let $`a \ge n_0 - 1` with $`a > \lambda(M) e`, and let $`k \ge a` be a level at which
$`M / \nu_{n_0,k} M` is finite and the kernel $`M[\nu_{n_0,k}]` equals $`M[\nu_{n_0,a}]`. Then
$`\#(M / \nu_{n_0,k} M)` is
$`\#M[\nu_{n_0,a}] \cdot q^{\mu \deg \nu_{n_0,k}} \cdot \#(O / \operatorname{Res}(F_M, \nu_{n_0,a})) \cdot q^{e \lambda (k - a)}`.
-/
private theorem natCard_quotSMulTop_growthTransition_eq_mul {e : ℕ} (he : 0 < e)
    (hpe : Ideal.span {(p : O)} = maximalIdeal O ^ e) {n₀ a k : ℕ} (h₀ : n₀ ≤ a + 1)
    (ha : lambdaInvariant O M * e < a) (hak : a ≤ k)
    (hfin : Finite (QuotSMulTop (growthTransition p O n₀ k : O⟦X⟧) M))
    (hker : Submodule.torsionBy O⟦X⟧ M (growthTransition p O n₀ k : O⟦X⟧) =
      Submodule.torsionBy O⟦X⟧ M (growthTransition p O n₀ a : O⟦X⟧)) :
    Nat.card (QuotSMulTop (growthTransition p O n₀ k : O⟦X⟧) M) =
      Nat.card (Submodule.torsionBy O⟦X⟧ M (growthTransition p O n₀ a : O⟦X⟧)) *
        Nat.card (ResidueField O) ^ (muInvariant O M * (growthTransition p O n₀ k).natDegree) *
        Nat.card (O ⧸ Ideal.span {(charPoly O M).resultant (growthTransition p O n₀ a)}) *
        Nat.card (ResidueField O) ^ (e * lambdaInvariant O M * (k - a)) := by
  have hD := isDistinguishedAt_growthTransition (p := p) (natCast_mem_maximalIdeal he hpe) n₀ k
  have := finite_torsionBy_of_finite_quotSMulTop hD.monic hfin
  have hE := natCard_quotSMulTop_div_natCard_torsionBy hD hfin
  rw [natCard_quotient_resultant_growthTransition hpe h₀ ha hak,
    div_eq_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), hker] at hE
  apply Nat.cast_injective (R := ℚ)
  rw [hE]
  push_cast
  ring

/-- *Iwasawa's growth formula.* Let {lean}`O` be a complete discrete valuation ring with finite
residue field of cardinality $`q`, in which $`(p) = \mathfrak{m}^e` for a prime {lean}`p` and some
$`e > 0`, and let {lean}`M` be a finitely generated {lean}`O⟦X⟧`-module with Iwasawa invariants
$`\mu = \mu(M)` and $`\lambda = \lambda(M)`. If the quotients $`M / \nu_{n_0,n} M` by the transition
polynomials $`\nu_{n_0,n} = \omega_n / \omega_{n_0-1}` are finite for all large $`n`, then there is
an integer $`\nu` such that $`\#(M / \nu_{n_0,n} M) = q^{\mu p^n + e \lambda n + \nu}` for all large
$`n`. -/
theorem exists_eventually_natCard_quotSMulTop_growthTransition_eq {e : ℕ} (he : 0 < e)
    (hpe : Ideal.span {(p : O)} = maximalIdeal O ^ e) (n₀ : ℕ)
    (hfin : ∀ᶠ k in atTop, Finite (QuotSMulTop (growthTransition p O n₀ k : O⟦X⟧) M)) :
    ∃ ν : ℤ, ∀ᶠ k in atTop,
      (Nat.card (QuotSMulTop (growthTransition p O n₀ k : O⟦X⟧) M) : ℚ) =
        (Nat.card (ResidueField O) : ℚ) ^
          (((muInvariant O M * p ^ k + e * lambdaInvariant O M * k : ℕ) : ℤ) + ν) := by
  -- The kernels `M[ν_{n₀,k}]` increase with `k`, so they stabilize from some level `K` on.
  obtain ⟨K, hK⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance
    ⟨fun k ↦ Submodule.torsionBy O⟦X⟧ M (growthTransition p O n₀ k : O⟦X⟧), fun _ _ hkl ↦
      Submodule.torsionBy_le_torsionBy_of_dvd _ _ (map_dvd Polynomial.coeToPowerSeries.ringHom
        (growthTransition_dvd_growthTransition n₀ hkl))⟩
  replace hK : ∀ k, K ≤ k → Submodule.torsionBy O⟦X⟧ M (growthTransition p O n₀ k : O⟦X⟧) =
      Submodule.torsionBy O⟦X⟧ M (growthTransition p O n₀ K : O⟦X⟧) := fun k hk ↦ (hK k hk).symm
  obtain ⟨K', hK'⟩ := eventually_atTop.mp hfin
  -- Fix a base level `a` past `K`, `K'`, `n₀` and `λ e`.
  set a := max (max K K') (max n₀ (lambdaInvariant O M * e + 1))
  have hfa := hK' a (by omega)
  -- `M[ν_{n₀,a}]` and `O ⧸ Res(F_M, ν_{n₀,a})` are finite, of orders powers `q ^ t` and `q ^ v`;
  -- the residue field of `O⟦X⟧` is that of `O`.
  have := finite_torsionBy_of_finite_quotSMulTop (monic_growthTransition n₀ a) hfa
  have ht := natCard_eq_pow_length_toNat (A := O⟦X⟧)
    (M := Submodule.torsionBy O⟦X⟧ M (growthTransition p O n₀ a : O⟦X⟧))
  rw [Nat.card_congr TauCeti.PowerSeries.residueFieldEquiv.toEquiv] at ht
  have := Ring.HasFiniteQuotients.finiteQuotient
    (Ideal.span_singleton_eq_bot.not.mpr (resultant_charPoly_ne_zero_of_finite_quotSMulTop hfa))
  have hv := natCard_eq_pow_length_toNat (A := O)
    (M := O ⧸ Ideal.span {(charPoly O M).resultant (growthTransition p O n₀ a)})
  set t := (Module.length O⟦X⟧
    (Submodule.torsionBy O⟦X⟧ M (growthTransition p O n₀ a : O⟦X⟧))).toNat
  set v := (Module.length O
    (O ⧸ Ideal.span {(charPoly O M).resultant (growthTransition p O n₀ a)})).toNat
  set c := (∏ j ∈ Finset.range n₀, growthTransition p O j j).natDegree
  refine ⟨t + v - muInvariant O M * c - e * lambdaInvariant O M * a, ?_⟩
  filter_upwards [eventually_ge_atTop a] with k hk
  -- Compare the exponent of `q` at level `k` with `μ pᵏ + e λ k`, using `deg ν_{n₀,k} = pᵏ - c`.
  have hdeg' : ((growthTransition p O n₀ k).natDegree : ℤ) = (p : ℤ) ^ k - c := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast natDegree_prod_range_add_natDegree_growthTransition (by omega)
  have hexp : ((t + muInvariant O M * (growthTransition p O n₀ k).natDegree + v +
      e * lambdaInvariant O M * (k - a) : ℕ) : ℤ) =
      ((muInvariant O M * p ^ k + e * lambdaInvariant O M * k : ℕ) : ℤ) +
        (t + v - muInvariant O M * c - e * lambdaInvariant O M * a) := by
    push_cast [hk, hdeg']
    ring
  rw [natCard_quotSMulTop_growthTransition_eq_mul he hpe (by omega) (by omega) hk (hK' k (by omega))
    ((hK k (by omega)).trans (hK a (by omega)).symm), ht, hv, ← hexp, zpow_natCast]
  push_cast
  ring

end Growth

/-- *Iwasawa's growth formula over $`\mathbb{Z}_p`.* Let {lean}`M` be a finitely generated
$`\mathbb{Z}_p[[X]]`-module with Iwasawa invariants $`\mu = \mu(M)` and $`\lambda = \lambda(M)`. If
the quotients $`M / \nu_{n_0,n} M` by the transition polynomials are finite for all large $`n`, then
there is an integer $`\nu` such that $`\#(M / \nu_{n_0,n} M) = p^{\mu p^n + \lambda n + \nu}` for
all large $`n`. -/
theorem exists_eventually_natCard_quotSMulTop_growthTransition_eq_padicInt (p : ℕ)
    [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (n₀ : ℕ)
    (hfin : ∀ᶠ k in atTop, Finite (QuotSMulTop (growthTransition p ℤ_[p] n₀ k : ℤ_[p]⟦X⟧) M)) :
    ∃ ν : ℤ, ∀ᶠ k in atTop,
      (Nat.card (QuotSMulTop (growthTransition p ℤ_[p] n₀ k : ℤ_[p]⟦X⟧) M) : ℚ) =
        (p : ℚ) ^ (((muInvariant ℤ_[p] M * p ^ k + lambdaInvariant ℤ_[p] M * k : ℕ) : ℤ) + ν) := by
  simpa [PadicInt.card_residueField p] using
    exists_eventually_natCard_quotSMulTop_growthTransition_eq (M := M) one_pos
      (by rw [pow_one, PadicInt.maximalIdeal_eq_span_p]) n₀ hfin

end TauCeti.Iwasawa
