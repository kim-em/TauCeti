/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.VonMangoldt
import scripts.DocRoles

set_option doc.verso true

/-!
# The Frobenius $`\psi` fibres partition Chebyshev's $`\psi`

Let $`L / K` be a finite Galois extension of number fields with group $`G`. A prime power
$`\mathfrak{p}^j` with $`\mathfrak{p}` unramified in $`L` lies in the powered Frobenius fibre of
exactly one conjugacy class of $`G`, namely $`\operatorname{artinSymbol}(\mathfrak{p})^j`, and a
prime power based at a ramified prime lies in none. So the Frobenius $`\psi` functions of all
conjugacy classes add up to Chebyshev's $`\psi` of $`K` with the ramified primes removed:

```
∑_C ψ_C(x) + ψ_{ramifiedPrimes K L}(x) = ψ_K(x),
```

and the correction is $`O(\log x)` because the ramified set is finite.

These identities supply the partition input for the weighted crossing. The later squeeze also
requires the cyclotomic weighted theorem and its consequence $`\psi_K(x) / x \to 1`.

## Main results

* {forward}`NumberField.Chebotarev.sum_frobeniusPrimePowerWeight`: at a single prime power, the
  Frobenius weights of all classes add up to the von Mangoldt weight if the base is unramified, and
  to $`0` otherwise.
* {forward}`NumberField.Chebotarev.sum_frobeniusPsi_add_primePsi_ramifiedPrimes`: the Frobenius
  $`\psi` functions and $`\psi` of the ramified primes add up to $`\psi_K`.
* {forward}`NumberField.Chebotarev.primePsi_univ_sub_sum_frobeniusPsi_isBigO_log`: the Frobenius
  $`\psi` functions account for $`\psi_K` up to $`O(\log x)`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter VII, §13.
* S. Lang, _Algebraic Number Theory_, Chapter XV.
-/

public section

namespace NumberField.Chebotarev

open Filter TauCeti
open scoped Asymptotics NumberField
open IsDedekindDomain (HeightOneSpectrum)

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

open scoped Classical in
variable (K L) in
/-- *The Frobenius weights partition the von Mangoldt weight.* At a prime power $`\mathfrak{p}^j`,
the powered Frobenius weights of all conjugacy classes add up to $`\log N\mathfrak{p}` when
$`\mathfrak{p}` is unramified in {lean}`L`, the only nonzero term being that of
$`\operatorname{artinSymbol}(\mathfrak{p})^j`, and to $`0` when $`\mathfrak{p}` ramifies. -/
theorem sum_frobeniusPrimePowerWeight (A : IdealPrimePower K) :
    ∑ C : ConjClasses (L ≃ₐ[K] L), frobeniusPrimePowerWeight K L C A =
      {B : IdealPrimePower K | primePowerBase B ∉ ramifiedPrimes K L}.indicator
        primePowerWeight A := by
  by_cases hA : primePowerBase A ∈ ramifiedPrimes K L
  · rw [Set.indicator_of_notMem (by simpa using hA)]
    refine Finset.sum_eq_zero fun C _ ↦ frobeniusPrimePowerWeight_of_notMem ?_
    intro h
    obtain ⟨hur, -⟩ := mem_frobeniusPrimePowerSet_iff.mp h
    exact (mem_ramifiedPrimes_iff _).mp hA hur
  · rw [Set.indicator_of_mem (by simpa using hA)]
    have hur := not_not.mp ((mem_ramifiedPrimes_iff _).not.mp hA)
    rw [Finset.sum_eq_single (artinSymbol (primePowerBase A).asIdeal hur ^ primePowerExponent A)
      (fun C _ hC ↦ frobeniusPrimePowerWeight_of_notMem
        fun h ↦ hC ((mem_frobeniusPrimePowerSet_iff_artinSymbol_pow_eq hur C).mp h).symm)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    exact frobeniusPrimePowerWeight_of_artinSymbol_pow_eq hur rfl

open scoped Classical in
variable (K L) in
/-- *The Frobenius $`\psi` fibres partition Chebyshev's $`\psi`.* Summed over all conjugacy classes
of $`\operatorname{Gal}(L/K)`, the Frobenius $`\psi` functions count every prime power based at a
prime unramified in {lean}`L` exactly once; adding $`\psi` of the finite set
{lean}`ramifiedPrimes K L` gives $`\psi_K`. -/
theorem sum_frobeniusPsi_add_primePsi_ramifiedPrimes (x : ℝ) :
    ∑ C : ConjClasses (L ≃ₐ[K] L), frobeniusPsi K L C x +
        primePsi K (ramifiedPrimes K L : Set (HeightOneSpectrum (𝓞 K))) x =
      primePsi K Set.univ x := by
  simp only [frobeniusPsi_apply, primePsi_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [sum_frobeniusPrimePowerWeight]
  by_cases hA : primePowerBase A ∈ ramifiedPrimes K L <;>
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_univ, hA,
      not_true_eq_false, not_false_eq_true, ite_true, ite_false, zero_add, add_zero]

open scoped Classical in
variable (K L) in
/-- *The Frobenius $`\psi` fibres account for $`\psi_K` up to $`O(\log x)`.* The only prime powers
missed by all Frobenius fibres are those based at the finitely many primes of
{lean}`ramifiedPrimes K L`. -/
theorem primePsi_univ_sub_sum_frobeniusPsi_isBigO_log :
    (fun x : ℝ ↦ primePsi K Set.univ x - ∑ C : ConjClasses (L ≃ₐ[K] L), frobeniusPsi K L C x)
      =O[atTop] Real.log := by
  refine (primePsi_isBigO_log_of_finite (ramifiedPrimes K L).finite_toSet).congr_left fun x ↦ ?_
  rw [← sum_frobeniusPsi_add_primePsi_ramifiedPrimes K L x, add_sub_cancel_left]

end NumberField.Chebotarev
