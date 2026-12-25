/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
public import TauCeti.NumberTheory.ArithmeticFunction.BellSeries
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import scripts.DocRoles

set_option doc.verso true

/-!
# Bell series of norm coefficients and local Euler factors of Dedekind zeta functions

For a multiplicative ideal arithmetic function $`f` on a number field $`K` and a rational prime
$`p`, the Bell series of $`\operatorname{normCoeff}(K, f)` at $`p` factors as the product of the
Bell series of the canonical local factors $`\operatorname{localArithmeticFactor}(f, P)` over any
finite set of height-one primes covering all primes of $`\mathcal{O} K` above $`p`.

For the trivial ideal function $`1` (whose norm coefficients are the Dirichlet coefficients of the
Dedekind zeta function $`\zeta_K`), each prime $`\mathfrak{p}` above $`p` has absolute norm
$`p^f(\mathfrak{p} / p)`, so its local Bell series is the formal reciprocal of
$`1 - X^f(\mathfrak{p} / p)`. Multiplying over all primes above $`p` yields the local Euler-factor
identity
$`\operatorname{bellSeries}(p, hp, \operatorname{normCoeff}(K, 1)) \cdot \prod_{\mathfrak{p} \mid p} \left(1 - X^{\operatorname{inertiaDeg}_{\mathbb{Z}}(\mathfrak{p})}\right) = 1`.

## Main results

* {forward}`TauCeti.IdealArithmeticFunction.bellSeries_normCoeff_eq_prod_bellSeries_localArithmeticFactor`:
  the Bell series of $`\operatorname{normCoeff}(K, f)` at $`p` equals the product of the Bell series
  of $`\operatorname{localArithmeticFactor}(f, P)` over any finite set of height-one primes covering
  all primes above $`p`.
* {forward}`TauCeti.IdealArithmeticFunction.bellSeries_normCoeff_one_mul_prod_one_sub_X_pow`:
  $`\operatorname{bellSeries}(p, hp, \operatorname{normCoeff}(K, 1)) \cdot \prod_{\mathfrak{p}} \left(1 - X^{\operatorname{inertiaDeg}_{\mathbb{Z}}(\mathfrak{p})}\right) = 1`,
  the product running over $`\operatorname{primesOverFinset}(p\mathbb{Z}, \mathcal{O} K)`, the
  primes of $`\mathcal{O} K` above $`p`.
-/

public section

open Ideal IsDedekindDomain
open scoped NumberField

namespace TauCeti.IdealArithmeticFunction

/-- *The Bell series of norm coefficients factors over the primes above {lean}`p`.* For a
multiplicative ideal arithmetic function {lean}`f` and a finite set {lean}`S` of height-one primes
containing every prime above {lean}`p`, the Bell series of {lean}`normCoeff K f` at {lean}`p` equals
the product of the Bell series of the local factors at $`P \in S`. -/
theorem bellSeries_normCoeff_eq_prod_bellSeries_localArithmeticFactor
    {K : Type*} [Field K] [NumberField K]
    {f : IdealArithmeticFunction K} (hf : f.IsMultiplicative) {p : ℕ} (hp : p.Prime)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ P : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ P.asIdeal → P ∈ S) :
    ArithmeticFunction.bellSeries p hp (normCoeff K f) =
      ∏ P ∈ S, ArithmeticFunction.bellSeries p hp (localArithmeticFactor f P) := by
  rw [← map_prod]
  exact PowerSeries.ext fun j ↦ by
    rw [ArithmeticFunction.coeff_bellSeries, ArithmeticFunction.coeff_bellSeries,
      normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor hf hp S hS j]

/-- *Local Euler-factor Bell-series identity for $`\zeta_K`.* For every number field {lean}`K` and
rational prime {lean}`p`, the Bell series of {lean}`normCoeff K 1` at {lean}`p` is the formal
inverse of
{lean}`∏ 𝔭 ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K), (1 - (PowerSeries.X : PowerSeries ℤ) ^ 𝔭.inertiaDeg ℤ)`.
-/
theorem bellSeries_normCoeff_one_mul_prod_one_sub_X_pow (K : Type*) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.bellSeries p hp (normCoeff K 1) *
      ∏ 𝔭 ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K),
        (1 - PowerSeries.X ^ 𝔭.inertiaDeg ℤ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [bellSeries_normCoeff_eq_prod_bellSeries_localArithmeticFactor isMultiplicative_one hp
      (TauCeti.NumberField.heightOneSpectrumPrimesOverFinset K p)
      (fun _ ↦ TauCeti.NumberField.mem_heightOneSpectrumPrimesOverFinset_iff.mpr),
    TauCeti.NumberField.prod_primesOverFinset_eq_prod_heightOneSpectrumPrimesOverFinset,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun P hP ↦ ?_
  have := TauCeti.NumberField.liesOver_of_mem_heightOneSpectrumPrimesOverFinset hP
  rw [localArithmeticFactor_def, localPowerSeries_one, ← pow_inertiaDeg p P.asIdeal]
  exact ArithmeticFunction.bellSeries_ofPowerSeries_mk_one_mul_one_sub_X_pow hp
    (Ideal.inertiaDeg_pos P.asIdeal ℤ).ne'

end TauCeti.IdealArithmeticFunction
