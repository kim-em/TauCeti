/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Regular.SMul
public import TauCeti.GroupTheory.Divisible.MaxDivisible

import TauCeti.GroupTheory.Divisible.RatModule
import TauCeti.RingTheory.Regular.IsSMulRegular
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility of modules over $`\mathbb{Z}_p`

Let $`p` be a prime and $`R` a $`\mathbb{Z}_p`-algebra, that is a ring in which the integers prime
to $`p` are units. Every $`R`-module on which $`p` acts bijectively is uniquely divisible, i.e. a
$`\mathbb{Q}`-vector space ({forward}`TauCeti.bijective_nsmul_of_bijective_smul_prime`). If $`p` is
regular on an $`R`-module $`M`, the maximal divisible subgroup $`\operatorname{Div}(M)` of $`M` is
$`\bigcap_n p^n M`
({forward}`TauCeti.AddCommGroup.maxDivisible_eq_toAddSubgroup_iInf_pow_smul_top`), the kernel of the
map to the $`(p)`-adic completion
({name (scope := "TauCeti.RingTheory.AdicCompletion.Basic")}`AdicCompletion.ker_of_span_singleton`).

## Main results

* {forward}`TauCeti.bijective_nsmul_of_bijective_smul_prime`: over a $`\mathbb{Z}_p`-algebra, a
  module on which $`p` acts bijectively is uniquely divisible.
* {forward}`TauCeti.AddCommGroup.maxDivisible_eq_toAddSubgroup_iInf_pow_smul_top`: over a
  $`\mathbb{Z}_p`-algebra, $`\operatorname{Div}(M) = \bigcap_n p^n M` for $`p`-torsion-free $`M`.

## References

* C. Weibel, _The K-book: an introduction to algebraic K-theory_, proof of Proposition VI.7.3 and
  Warning VI.7.5.
* C. Weibel, _Algebraic K-theory of rings of integers in local and global fields_, Handbook of
  K-theory, Corollary 63.
-/

public section

open Function Submodule Pointwise

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {p : ℕ}

namespace TauCeti

/-- *Unique divisibility over $`\mathbb{Z}_p`.* Let {lean}`R` be a ring in which the integers prime
to the prime {lean}`p` are units, and {lean}`Q` an {lean}`R`-module on which multiplication by
{lean}`p` is bijective. Then multiplication by every nonzero integer is bijective on {lean}`Q`:
{lean}`Q` is uniquely divisible, i.e. a $`\mathbb{Q}`-vector space. -/
theorem bijective_nsmul_of_bijective_smul_prime (hp : p.Prime)
    (hR : ∀ n : ℕ, n.Coprime p → IsUnit (n : R)) {Q : Type*} [AddCommGroup Q] [Module R Q]
    (hQ : Bijective fun x : Q ↦ (p : R) • x) {n : ℕ} (hn : n ≠ 0) :
    Bijective fun x : Q ↦ n • x := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hu : IsUnit (m : R) := hR m ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).symm
  have hpa : Bijective fun x : Q ↦ (p : R) ^ a • x := by
    simpa only [smul_iterate] using hQ.iterate a
  convert hpa.comp hu.smul_bijective using 1
  ext x
  simp [← Nat.cast_smul_eq_nsmul R, mul_smul]

/-- For a module over a $`\mathbb{Z}_p`-algebra, bijectivity of multiplication by {lean}`p` gives a
rational vector-space structure. -/
theorem nonempty_ratModule_of_bijective_smul_prime (hp : p.Prime)
    (hR : ∀ n : ℕ, n.Coprime p → IsUnit (n : R))
    (hM : Bijective fun x : M ↦ (p : R) • x) :
    Nonempty (Module ℚ M) := by
  have h := fun {n : ℕ} (hn : n ≠ 0) ↦ bijective_nsmul_of_bijective_smul_prime hp hR hM hn
  have : IsDivisibleBy M ℕ := (isDivisibleBy_iff_smul_surjective M ℕ).mpr fun hn ↦ (h hn).surjective
  have : HasUniqueDiv M := hasUniqueDiv_iff_isSMulRegular.mpr fun _ hn ↦ (h hn).injective
  exact nonempty_ratModule M

end TauCeti

namespace TauCeti.AddCommGroup

/-- *The maximal divisible subgroup over $`\mathbb{Z}_p`.* Let {lean}`R` be a ring in which the
integers prime to the prime {lean}`p` are units, and {lean}`M` an {lean}`R`-module on which
{lean}`p` is regular. Then the maximal divisible subgroup of {lean}`M` is $`\bigcap_n p^n M`, the
kernel of the map to the $`(p)`-adic completion. -/
theorem maxDivisible_eq_toAddSubgroup_iInf_pow_smul_top (hp : p.Prime)
    (hR : ∀ n : ℕ, n.Coprime p → IsUnit (n : R)) (hM : IsSMulRegular M (p : R)) :
    maxDivisible M = (⨅ n : ℕ, ((p : R) ^ n • ⊤ : Submodule R M)).toAddSubgroup := by
  set D := ⨅ n : ℕ, ((p : R) ^ n • ⊤ : Submodule R M)
  refine le_antisymm (fun x hx ↦ ?_)
    (AddSubgroup.IsDivisible.le_maxDivisible <| AddSubgroup.isDivisible_def.mpr fun n hn x hx ↦ ?_)
  · -- `x ∈ Div(M)` is a `pⁿ`-fold multiple for every `n`.
    refine (mem_iInf _).mpr fun n ↦ ?_
    obtain ⟨y, -, hy⟩ := exists_mem_maxDivisible_nsmul_eq hx (pow_ne_zero n hp.ne_zero)
    exact (mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨y, trivial, by rw [← hy, ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]⟩
  · -- `p` acts bijectively on `D`, so `D` is uniquely divisible.
    have hD : Bijective fun y : D ↦ (p : R) • y := by
      refine ⟨fun y z h ↦ Subtype.ext <| hM <| congrArg Subtype.val h, fun y ↦ ?_⟩
      obtain ⟨z, hz, hzy⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp
        (hM.smul_iInf_pow_smul_top.ge y.property)
      exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩
    obtain ⟨y, hy⟩ := (TauCeti.bijective_nsmul_of_bijective_smul_prime hp hR hD hn).2 ⟨x, hx⟩
    exact ⟨y, y.property, congrArg Subtype.val hy⟩

end TauCeti.AddCommGroup
