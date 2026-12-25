/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.NumberField.Cyclotomic.DedekindZeta
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive
import TauCeti.NumberTheory.DirichletCharacter.Primitive
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclotomic factorizations of the continued Dedekind zeta function

Let $`K` be an $`n`-th cyclotomic field over $`\mathbb{Q}` ($`n \ne 0`). On the half-plane
$`\operatorname{Re} s > 1`, the Dedekind zeta function factors into the Dirichlet $`L`-functions of
the primitive characters attached to the characters modulo $`n`
({name}`TauCeti.NumberField.dedekindZeta_eq_prod_LFunction_primitiveCharacter`):

$`\zeta_K(s) = \prod_{\chi : \operatorname{DirichletCharacter}(\mathbb{C}, n)} L(s, \chi^*) = \zeta(s) \prod_{\chi \ne 1} L(s, \chi^*)`,
where $`\chi^*` is {name}`DirichletCharacter.primitiveCharacter` of $`\chi`.

Each nonprincipal factor $`L(s, \chi^*)` is entire, while $`\zeta(s)` is meromorphic on
$`\mathbb{C}` and holomorphic off $`s = 1`. Consequently, the product furnishes the meromorphic
continuation of $`\zeta_K` to the whole complex plane, and the factorization lifts to
{name}`TauCeti.LFunctions.dedekindZetaC` $`K` both as an equality of punctured germs at every
$`s : \mathbb{C}` (including the pole $`s = 1`) and as a pointwise identity for every $`s \ne 1`.

When one instead works with the ambient level-$`n` characters
$`\chi : \operatorname{DirichletCharacter}(\mathbb{C}, n)`, each imprimitive character deletes the
Euler factors at primes dividing $`n` via
$`L(s, \chi) = L(s, \chi^*) \prod_{p \mid n} (1 - \chi^*(p) p^{-s})`, where $`\chi^*` is
{name}`DirichletCharacter.primitiveCharacter` of $`\chi`
({name}`DirichletCharacter.LFunction_changeLevel`). Multiplying
$`\operatorname{dedekindZetaC}(K, s)` by those missing Euler factors therefore recovers
$`\prod_{\chi : \operatorname{DirichletCharacter}(\mathbb{C}, n)} L(s, \chi)`. Both the canonical
{name}`DirichletCharacter.primitiveCharacter` formulation and the indexed primitive-lift
formulation $`(m \chi, \chi' \chi)` are provided, together with the specializations to prime and
prime-power levels:

* At prime level $`p`, every nonprincipal character modulo $`p` is already primitive, so
  $`\operatorname{dedekindZetaC}(K, s) = \zeta(s) \prod_{\chi \ne 1} L(s, \chi)` with no level
  adjustment.
* At prime-power level $`p^k` ($`k \ne 0`), every nonprincipal character has conductor divisible by
  $`p`, so only the principal character misses an Euler factor at $`p`, yielding
  $`\operatorname{dedekindZetaC}(K, s) (1 - p^{-s}) = \prod_{\chi : \operatorname{DirichletCharacter}(\mathbb{C}, p^k)} L(s, \chi)`.

## Main results

* {forward}`TauCeti.LFunctions.dedekindZetaC_eventuallyEq_prod_LFunction_primitiveCharacter`,
  {forward}`TauCeti.LFunctions.dedekindZetaC_eq_prod_LFunction_primitiveCharacter`:
  primitive-character factorization of $`\operatorname{dedekindZetaC}(K)` as punctured germs on
  $`\mathbb{C}` and pointwise for $`s \ne 1`.
* {forward}`TauCeti.LFunctions.dedekindZetaC_eventuallyEq_riemannZeta_mul_prod_LFunction_primitiveCharacter`,
  {forward}`TauCeti.LFunctions.dedekindZetaC_eq_riemannZeta_mul_prod_LFunction_primitiveCharacter`:
  factorization with {name}`riemannZeta` separated from $`\chi \ne 1`.
* {forward}`TauCeti.LFunctions.dedekindZetaC_eventuallyEq_prod_LFunction_of_isPrimitive`,
  {forward}`TauCeti.LFunctions.dedekindZetaC_eq_prod_LFunction_of_isPrimitive`: factorization for
  any indexed family $`(m \chi, \chi' \chi)` of primitive lifts inducing the characters modulo $`n`.
* {forward}`TauCeti.LFunctions.dedekindZetaC_mul_prod_eq_prod_LFunction`,
  {forward}`TauCeti.LFunctions.dedekindZetaC_mul_prod_eventuallyEq_prod_LFunction`,
  {forward}`TauCeti.LFunctions.dedekindZetaC_mul_prod_ite_eq_prod_LFunction_of_isPrimitive`,
  {forward}`TauCeti.LFunctions.dedekindZetaC_mul_prod_ite_eventuallyEq_prod_LFunction_of_isPrimitive`:
  level-$`n` imprimitive factorizations with the explicit Euler-factor correction.
* {forward}`TauCeti.LFunctions.dedekindZetaC_eq_riemannZeta_mul_prod_LFunction_of_prime`,
  {forward}`TauCeti.LFunctions.dedekindZetaC_eventuallyEq_riemannZeta_mul_prod_LFunction_of_prime`,
  {forward}`TauCeti.LFunctions.dedekindZetaC_mul_one_sub_cpow_eq_prod_LFunction_of_prime_pow`,
  {forward}`TauCeti.LFunctions.dedekindZetaC_mul_one_sub_cpow_eventuallyEq_prod_LFunction_of_prime_pow`:
  prime and prime-power cyclotomic specializations.

## References

* L. C. Washington, _Introduction to Cyclotomic Fields_, Theorem 4.3.
* J. Neukirch, _Algebraic Number Theory_, Chapter VII, Corollary 5.11.
-/

public section

open Filter
open scoped Topology

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### Canonical primitive-character factorizations -/

section Primitive

variable {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ K]

/-- *Cyclotomic factorization of {name}`dedekindZetaC`, as punctured germs.* In an {lean}`n`-th
cyclotomic field {lean}`K` over $`\mathbb{Q}` ($`n \ne 0`), at every $`s : \mathbb{C}` (including
$`s = 1`), {lean}`dedekindZetaC K` has the punctured germ of
{lean}`∏ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction`. -/
theorem dedekindZetaC_eventuallyEq_prod_LFunction_primitiveCharacter (s : ℂ) :
    dedekindZetaC K =ᶠ[𝓝[≠] s]
      fun z ↦ ∏ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction z := by
  rw [dedekindZetaC_def]
  exact meromorphicContinuation_eventuallyEq
    (DirichletCharacter.meromorphic_prod_LFunction_primitiveCharacter n)
    (fun _ hs ↦ DirichletCharacter.analyticAt_prod_LFunction_primitiveCharacter n
      fun h ↦ by simp [h] at hs)
    (fun _ hs ↦ (NumberField.dedekindZeta_eq_prod_LFunction_primitiveCharacter (n := n) hs).symm) s

/-- *Cyclotomic factorization of {name}`dedekindZetaC` away from $`s = 1`.* In an {lean}`n`-th
cyclotomic field {lean}`K` over $`\mathbb{Q}` ($`n \ne 0`), {lean}`dedekindZetaC K s` equals the
product of {lean}`fun χ : DirichletCharacter ℂ n => χ.primitiveCharacter.LFunction s` over all
$`\chi : \operatorname{DirichletCharacter}(\mathbb{C}, n)` for every $`s \ne 1`. -/
theorem dedekindZetaC_eq_prod_LFunction_primitiveCharacter {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s =
      ∏ χ : DirichletCharacter ℂ n, χ.primitiveCharacter.LFunction s := by
  rw [dedekindZetaC_def]
  exact meromorphicContinuation_apply
    (DirichletCharacter.meromorphic_prod_LFunction_primitiveCharacter n)
    (fun _ ht ↦ DirichletCharacter.analyticAt_prod_LFunction_primitiveCharacter n
      fun h ↦ by simp [h] at ht)
    (fun _ ht ↦ (NumberField.dedekindZeta_eq_prod_LFunction_primitiveCharacter (n := n) ht).symm)
    (DirichletCharacter.analyticAt_prod_LFunction_primitiveCharacter n hs)

open scoped Classical in
/-- *Cyclotomic factorization of {name}`dedekindZetaC` with {name}`riemannZeta` separated, as
germs.* -/
theorem dedekindZetaC_eventuallyEq_riemannZeta_mul_prod_LFunction_primitiveCharacter (s : ℂ) :
    dedekindZetaC K =ᶠ[𝓝[≠] s] fun z ↦
      riemannZeta z *
        ∏ χ : DirichletCharacter ℂ n with χ ≠ 1, χ.primitiveCharacter.LFunction z := by
  simpa only [← funext (DirichletCharacter.prod_LFunction_primitiveCharacter_eq_riemannZeta_mul n)]
    using dedekindZetaC_eventuallyEq_prod_LFunction_primitiveCharacter (K := K) (n := n) s

open scoped Classical in
/-- *Cyclotomic factorization of {name}`dedekindZetaC` with {name}`riemannZeta` separated.* For
$`s \ne 1`,
$`\operatorname{dedekindZetaC}(K, s) = \operatorname{riemannZeta}(s) \prod_{\chi \ne 1} L(s, \chi^*)`,
where $`\chi^*` is {name}`DirichletCharacter.primitiveCharacter` of $`\chi`. -/
theorem dedekindZetaC_eq_riemannZeta_mul_prod_LFunction_primitiveCharacter {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s =
      riemannZeta s *
        ∏ χ : DirichletCharacter ℂ n with χ ≠ 1, χ.primitiveCharacter.LFunction s := by
  rw [dedekindZetaC_eq_prod_LFunction_primitiveCharacter (n := n) hs,
    DirichletCharacter.prod_LFunction_primitiveCharacter_eq_riemannZeta_mul]

/-- *Cyclotomic factorization for an indexed family of primitive lifts, as germs.* If for each
$`\chi : \operatorname{DirichletCharacter}(\mathbb{C}, n)`, $`\chi' \chi` is a primitive character
modulo $`m \chi \mid n` whose lift to level {lean}`n` is $`\chi`, then {lean}`dedekindZetaC K` has
the punctured germ of {lean}`∏ χ, (χ' χ).LFunction` at every $`s : \mathbb{C}`. -/
theorem dedekindZetaC_eventuallyEq_prod_LFunction_of_isPrimitive
    (m : DirichletCharacter ℂ n → ℕ) [∀ χ, NeZero (m χ)] (hdvd : ∀ χ, m χ ∣ n)
    (χ' : ∀ χ : DirichletCharacter ℂ n, DirichletCharacter ℂ (m χ))
    (hprim : ∀ χ, (χ' χ).IsPrimitive)
    (hind : ∀ χ, DirichletCharacter.changeLevel (hdvd χ) (χ' χ) = χ) (s : ℂ) :
    dedekindZetaC K =ᶠ[𝓝[≠] s]
      fun z ↦ ∏ χ : DirichletCharacter ℂ n, (χ' χ).LFunction z := by
  refine (dedekindZetaC_eventuallyEq_prod_LFunction_primitiveCharacter (K := K) (n := n) s).trans
    (Eventually.of_forall fun z ↦ Finset.prod_congr rfl fun χ _ ↦ ?_)
  rw [(hprim χ).LFunction_eq_primitiveCharacter_of_changeLevel_eq (hdvd χ) (hind χ)]

/-- *Cyclotomic factorization for an indexed family of primitive lifts.* Pointwise form of
{name}`dedekindZetaC_eventuallyEq_prod_LFunction_of_isPrimitive` away from $`s = 1`. -/
theorem dedekindZetaC_eq_prod_LFunction_of_isPrimitive
    (m : DirichletCharacter ℂ n → ℕ) [∀ χ, NeZero (m χ)] (hdvd : ∀ χ, m χ ∣ n)
    (χ' : ∀ χ : DirichletCharacter ℂ n, DirichletCharacter ℂ (m χ))
    (hprim : ∀ χ, (χ' χ).IsPrimitive)
    (hind : ∀ χ, DirichletCharacter.changeLevel (hdvd χ) (χ' χ) = χ) {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s = ∏ χ : DirichletCharacter ℂ n, (χ' χ).LFunction s := by
  rw [dedekindZetaC_eq_prod_LFunction_primitiveCharacter (n := n) hs]
  refine Finset.prod_congr rfl fun χ _ ↦ ?_
  rw [(hprim χ).LFunction_eq_primitiveCharacter_of_changeLevel_eq (hdvd χ) (hind χ)]

end Primitive

/-! ### Imprimitive level-$`n` factorizations with Euler-factor correction -/

section Imprimitive

variable {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ K]

/-- *Imprimitive level-{lean}`n` factorization of {name}`dedekindZetaC` away from $`s = 1`.*
Multiplying {lean}`dedekindZetaC K s` by the Euler factors $`1 - \chi^*(p) p^{-s}`, where $`\chi^*`
is {name}`DirichletCharacter.primitiveCharacter` of $`\chi`, at primes dividing {lean}`n` yields the
product of the ambient level-{lean}`n` Dirichlet $`L`-functions
{lean}`fun χ : DirichletCharacter ℂ n => χ.LFunction s`. -/
theorem dedekindZetaC_mul_prod_eq_prod_LFunction {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s *
        (∏ χ : DirichletCharacter ℂ n,
          ∏ p ∈ n.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))) =
      ∏ χ : DirichletCharacter ℂ n, χ.LFunction s := by
  rw [dedekindZetaC_eq_prod_LFunction_primitiveCharacter (n := n) hs,
    DirichletCharacter.prod_LFunction_primitiveCharacter_mul_prod_eq_prod_LFunction n hs]

/-- *Imprimitive level-{lean}`n` factorization of {name}`dedekindZetaC`, as punctured germs.* Holds
at every $`s : \mathbb{C}`, including the pole $`s = 1`. -/
theorem dedekindZetaC_mul_prod_eventuallyEq_prod_LFunction (s : ℂ) :
    (fun z ↦ dedekindZetaC K z *
        ∏ χ : DirichletCharacter ℂ n,
          ∏ p ∈ n.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-z))) =ᶠ[𝓝[≠] s]
      fun z ↦ ∏ χ : DirichletCharacter ℂ n, χ.LFunction z :=
  ((eventually_cofinite_ne 1).filter_mono (nhdsNE_le_cofinite s)).mono fun _ hz ↦
    dedekindZetaC_mul_prod_eq_prod_LFunction (n := n) hz

/-- *Imprimitive level-{lean}`n` factorization for an indexed family of primitive lifts.* Away from
$`s = 1`, multiplying {lean}`dedekindZetaC K s` by
{lean}`∏ χ, ∏ p ∈ n.primeFactors, (if p ∣ m χ then 1 else 1 - χ' χ p * p ^ (-s))` recovers
{lean}`∏ χ : DirichletCharacter ℂ n, χ.LFunction s`. -/
theorem dedekindZetaC_mul_prod_ite_eq_prod_LFunction_of_isPrimitive
    (m : DirichletCharacter ℂ n → ℕ) (hdvd : ∀ χ, m χ ∣ n)
    (χ' : ∀ χ : DirichletCharacter ℂ n, DirichletCharacter ℂ (m χ))
    (hprim : ∀ χ, (χ' χ).IsPrimitive)
    (hind : ∀ χ, DirichletCharacter.changeLevel (hdvd χ) (χ' χ) = χ) {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s *
        (∏ χ : DirichletCharacter ℂ n, ∏ p ∈ n.primeFactors,
          (if p ∣ m χ then (1 : ℂ) else 1 - χ' χ p * (p : ℂ) ^ (-s))) =
      ∏ χ : DirichletCharacter ℂ n, χ.LFunction s := by
  have hcorr : (∏ χ : DirichletCharacter ℂ n, ∏ p ∈ n.primeFactors,
        (if p ∣ m χ then (1 : ℂ) else 1 - χ' χ p * (p : ℂ) ^ (-s))) =
      ∏ χ : DirichletCharacter ℂ n,
        ∏ p ∈ n.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
    refine Finset.prod_congr rfl fun χ _ ↦ Finset.prod_congr rfl fun p hp ↦ ?_
    split_ifs with hpc
    · rw [(hprim χ).level_eq_conductor_of_changeLevel_eq (hdvd χ) (hind χ)] at hpc
      simp [χ.primitiveCharacter_apply_prime_eq_zero (Nat.prime_of_mem_primeFactors hp) hpc]
    · have hp_eq : (χ' χ) p = χ.primitiveCharacter p := by
        simpa only [Int.cast_natCast] using
          (hprim χ).apply_intCast_eq_primitiveCharacter_of_changeLevel_eq (hdvd χ) (hind χ) p
      rw [hp_eq]
  rw [hcorr]
  exact dedekindZetaC_mul_prod_eq_prod_LFunction (n := n) hs

/-- *Imprimitive level-{lean}`n` factorization for an indexed family of primitive lifts, as germs.*
-/
theorem dedekindZetaC_mul_prod_ite_eventuallyEq_prod_LFunction_of_isPrimitive
    (m : DirichletCharacter ℂ n → ℕ) (hdvd : ∀ χ, m χ ∣ n)
    (χ' : ∀ χ : DirichletCharacter ℂ n, DirichletCharacter ℂ (m χ))
    (hprim : ∀ χ, (χ' χ).IsPrimitive)
    (hind : ∀ χ, DirichletCharacter.changeLevel (hdvd χ) (χ' χ) = χ) (s : ℂ) :
    (fun z ↦ dedekindZetaC K z *
        ∏ χ : DirichletCharacter ℂ n, ∏ p ∈ n.primeFactors,
          (if p ∣ m χ then (1 : ℂ) else 1 - χ' χ p * (p : ℂ) ^ (-z))) =ᶠ[𝓝[≠] s]
      fun z ↦ ∏ χ : DirichletCharacter ℂ n, χ.LFunction z :=
  ((eventually_cofinite_ne 1).filter_mono (nhdsNE_le_cofinite s)).mono fun _ hz ↦
    dedekindZetaC_mul_prod_ite_eq_prod_LFunction_of_isPrimitive m hdvd χ' hprim hind hz

end Imprimitive

/-! ### Specializations to prime and prime-power cyclotomic fields -/

section PrimeAndPrimePow

open scoped Classical in
/-- *Factorization of {name}`dedekindZetaC` for a prime cyclotomic field.* At prime level {lean}`p`,
every nonprincipal character modulo {lean}`p` is primitive, so {lean}`dedekindZetaC K s` equals
$`\operatorname{riemannZeta}(s) \prod_{\chi \ne 1} L(s, \chi)` directly for every $`s \ne 1`. -/
theorem dedekindZetaC_eq_riemannZeta_mul_prod_LFunction_of_prime {p : ℕ} [hp : Fact p.Prime]
    [IsCyclotomicExtension {p} ℚ K] {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s =
      riemannZeta s * ∏ χ : DirichletCharacter ℂ p with χ ≠ 1, χ.LFunction s := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [dedekindZetaC_eq_riemannZeta_mul_prod_LFunction_primitiveCharacter (n := p) hs]
  congr 1
  refine Finset.prod_congr rfl fun χ hχ ↦ ?_
  rw [(DirichletCharacter.isPrimitive_of_ne_one_of_prime hp.out
    (Finset.mem_filter.mp hχ).2).LFunction_primitiveCharacter]

open scoped Classical in
/-- *Factorization of {name}`dedekindZetaC` for a prime cyclotomic field, as punctured germs.* -/
theorem dedekindZetaC_eventuallyEq_riemannZeta_mul_prod_LFunction_of_prime {p : ℕ}
    [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] (s : ℂ) :
    dedekindZetaC K =ᶠ[𝓝[≠] s] fun z ↦
      riemannZeta z * ∏ χ : DirichletCharacter ℂ p with χ ≠ 1, χ.LFunction z :=
  ((eventually_cofinite_ne 1).filter_mono (nhdsNE_le_cofinite s)).mono fun _ hz ↦
    dedekindZetaC_eq_riemannZeta_mul_prod_LFunction_of_prime hz

/-- *Level-$`p^k` factorization of {name}`dedekindZetaC` for a prime-power cyclotomic field.* For
$`k \ne 0`, every nonprincipal character modulo $`p^k` has conductor divisible by {lean}`p`, so only
the principal character misses an Euler factor at {lean}`p`, giving
{lean}`dedekindZetaC K s * (1 - p ^ (-s)) = ∏ χ : DirichletCharacter ℂ (p ^ k), χ.LFunction s` for
$`s \ne 1`. -/
theorem dedekindZetaC_mul_one_sub_cpow_eq_prod_LFunction_of_prime_pow {p k : ℕ}
    [hp : Fact p.Prime] (hk : k ≠ 0) [IsCyclotomicExtension {p ^ k} ℚ K] {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC K s * (1 - (p : ℂ) ^ (-s)) =
      ∏ χ : DirichletCharacter ℂ (p ^ k), χ.LFunction s := by
  classical
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  rw [← dedekindZetaC_mul_prod_eq_prod_LFunction (K := K) (n := p ^ k) hs]
  congr 1
  simp_rw [Nat.primeFactors_prime_pow hk hp.out, Finset.prod_singleton]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun χ : DirichletCharacter ℂ (p ^ k) ↦ 1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))
    (Finset.mem_univ 1)]
  have hc1 : (1 : DirichletCharacter ℂ (p ^ k)).conductor = 1 := DirichletCharacter.conductor_one
  have : Subsingleton (ZMod (1 : DirichletCharacter ℂ (p ^ k)).conductor) := hc1 ▸ inferInstance
  have h1 : (1 : DirichletCharacter ℂ (p ^ k)).primitiveCharacter p = 1 := by
    rw [DirichletCharacter.primitiveCharacter_one, MulChar.one_apply (isUnit_of_subsingleton _)]
  have hne : (∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (p ^ k)),
      (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))) = 1 :=
    Finset.prod_eq_one fun χ hχ ↦ by
      simp [χ.primitiveCharacter_apply_prime_eq_zero hp.out
        ((DirichletCharacter.dvd_conductor_iff_ne_one_of_prime_pow hp.out χ).mpr
          (Finset.ne_of_mem_erase hχ))]
  rw [hne, mul_one, h1, one_mul]

/-- *Level-$`p^k` factorization of {name}`dedekindZetaC` for a prime-power cyclotomic field, as
germs.* -/
theorem dedekindZetaC_mul_one_sub_cpow_eventuallyEq_prod_LFunction_of_prime_pow {p k : ℕ}
    [Fact p.Prime] (hk : k ≠ 0) [IsCyclotomicExtension {p ^ k} ℚ K] (s : ℂ) :
    (fun z ↦ dedekindZetaC K z * (1 - (p : ℂ) ^ (-z))) =ᶠ[𝓝[≠] s]
      fun z ↦ ∏ χ : DirichletCharacter ℂ (p ^ k), χ.LFunction z :=
  ((eventually_cofinite_ne 1).filter_mono (nhdsNE_le_cofinite s)).mono fun _ hz ↦
    dedekindZetaC_mul_one_sub_cpow_eq_prod_LFunction_of_prime_pow hk hz

end PrimeAndPrimePow

end TauCeti.LFunctions
