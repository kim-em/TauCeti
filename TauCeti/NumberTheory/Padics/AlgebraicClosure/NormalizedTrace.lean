/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.Cyclotomic.Tower

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Padics.NormedAlgebra
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.RingTheory.RootsOfUnity.Ultrametric
import scripts.DocRoles

set_option doc.verso true

/-!
# Tate's bound for the normalized trace on $`\mathbb{Q}_p(\mu_{p^{\infty}})`

Let $`T` be the normalized trace {name}`Algebra.normalizedTrace` from the algebraic closure
{name}`PadicAlgCl` $`p` of $`\mathbb{Q}_p` to $`\mathbb{Q}_p`: on a finite extension $`L` of
$`\mathbb{Q}_p` it is $`[L : \mathbb{Q}_p]^{-1} \operatorname{Tr}_{L/\mathbb{Q}_p}`. On the full
cyclotomic extension $`\mathbb{Q}_p(\mu_{p^\infty})` = {name}`TauCeti.cyclotomicTower` of
$`p`, $`\mathbb{Q}_p` and
{name}`PadicAlgCl` $`p` it is bounded: $`\|T z\| \le p \|z\|`. This is the first case of Tate's
normalized traces $`R_n`, the retraction $`R_0` of the cyclotomic tower of $`\mathbb{Q}_p` onto its
base. It is the analytic input of Tate's theorem that $`\mathbb{C}_p` has no nonzero invariants in a
nonzero Tate twist.

The proof is elementary. The normalized trace of a root of unity of $`p`-power order has norm at
most one: it is $`1` for $`\zeta = 1`, $`-(p - 1)^{-1}` in order $`p`, and $`0` in higher order,
read off from the cyclotomic polynomial, which is the minimal polynomial over $`\mathbb{Q}_p`. An
element $`z` of $`\mathbb{Q}_p(\mu_{p^{n+1}})` is a $`\mathbb{Q}_p`-combination $`\sum a_i \pi^i` of
the powers below $`e = \varphi(p^{n+1})` of the uniformizer $`\pi = \zeta - 1`. Since
$`\|\pi\|^e = \|p\|`, the nonzero terms have distinct norms, so each is at most $`\|z\|`, and
$`\|a_i\| \le p \|a_i \pi^i\| \le p \|z\|`. Expanding $`\pi^i` binomially, $`\|T \pi^i\| \le 1`.

## Main results

* {forward}`PadicAlgCl.norm_normalizedTrace_le_one_of_pow_eq_one`: the normalized trace of a root of
  unity of $`p`-power order has norm at most one.
* {forward}`PadicAlgCl.norm_normalizedTrace_le`: Tate's bound $`\|T z\| \le p \|z\|` on
  $`\mathbb{Q}_p(\mu_{p^{\infty}})`.

## References

* J. Tate, _p-divisible groups_, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.1.
* O. Brinon and B. Conrad, _CMI summer school notes on p-adic Hodge theory_ (2009), §14.1.
* J.-M. Fontaine and Y. Ouyang, _Theory of p-adic Galois representations_, §1.4 and §4.3.

The bound and its proof through the expansion in powers of $`\zeta - 1` are adapted from the
source's lemma bounding the norm of the normalized trace in the file src/Lib/PadicHodge/TateSen.lean
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), which
proves the bound with an inexplicit constant.
-/

public section

open Polynomial Algebra IntermediateField

namespace PadicAlgCl

variable {p : ℕ} [hp : Fact p.Prime]

/-- The normalized trace to $`\mathbb{Q}_p` of a root of unity of {lean}`p`-power order has norm at
most one: it is $`1` at $`1`, $`-(p - 1)^{-1}` on a root of order {lean}`p`, and $`0` on a root of
higher order. -/
theorem norm_normalizedTrace_le_one_of_pow_eq_one {ζ : PadicAlgCl p} {n : ℕ}
    (hζ : ζ ^ p ^ n = 1) : ‖normalizedTrace ℚ_[p] (PadicAlgCl p) ζ‖ ≤ 1 := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hζ)
  have hprim : IsPrimitiveRoot ζ (p ^ k) := hk ▸ IsPrimitiveRoot.orderOf ζ
  rcases k with _ | m
  · rw [pow_zero, IsPrimitiveRoot.one_right_iff] at hprim
    subst hprim
    have h1 : normalizedTrace ℚ_[p] (PadicAlgCl p) 1 = 1 := by
      simpa using normalizedTrace_algebraMap_apply ℚ_[p] ℚ_[p] (PadicAlgCl p) 1
    simp [h1]
  rw [normalizedTrace_minpoly, ← hprim.minpoly_eq_cyclotomic_of_irreducible
    (TauCeti.irreducible_cyclotomic_prime_pow_ratPadic p _), nextCoeff_cyclotomic_prime_pow p,
    natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out]
  split_ifs with hm
  · subst hm
    have hcop : p.Coprime (p - 1) :=
      (Nat.coprime_self_sub_right hp.out.one_le).mpr (Nat.coprime_one_right _)
    simp [Padic.norm_natCast_eq_one_iff.mpr hcop]
  · simp

/-- The normalized traces of the powers of $`\zeta - 1`, for a root of unity {lean}`ζ` of
{lean}`p`-power order, have norm at most one: by the binomial theorem, $`(\zeta - 1)^i` is an
integral combination of powers of {lean}`ζ`. -/
theorem norm_normalizedTrace_sub_one_pow_le_one {ζ : PadicAlgCl p} {n : ℕ} (hζ : ζ ^ p ^ n = 1)
    (i : ℕ) : ‖normalizedTrace ℚ_[p] (PadicAlgCl p) ((ζ - 1) ^ i)‖ ≤ 1 := by
  rw [sub_pow, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
  have hj : (ζ ^ j) ^ p ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have h_eq : (-1) ^ (j + i) * ζ ^ j * 1 ^ (i - j) * (i.choose j : PadicAlgCl p) =
      ((((-1) ^ (j + i) * i.choose j : ℤ) : ℚ_[p]) • ζ ^ j) := by
    rw [Algebra.smul_def]; push_cast; ring
  rw [h_eq, map_smul, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans
    (norm_normalizedTrace_le_one_of_pow_eq_one hj)

/-- An element of $`\mathbb{Q}_p(\mu_{p^{n+1}})` is a $`\mathbb{Q}_p`-combination of the powers
$`(\zeta - 1)^i` with $`i` below $`\varphi(p^{n + 1})`, for a primitive root {lean}`ζ` of order
$`p^{n + 1}`: the monic polynomial $`\Phi(X + 1)` of that degree kills $`\zeta - 1`, and
$`\zeta - 1` generates the field. -/
private theorem exists_sum_smul_sub_one_pow_eq {n : ℕ} {ζ z : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (hz : z ∈ IntermediateField.adjoin ℚ_[p] {y : PadicAlgCl p | y ^ p ^ (n + 1) = 1}) :
    ∃ a : ℕ → ℚ_[p], ∑ i ∈ Finset.range (p ^ (n + 1)).totient, a i • (ζ - 1) ^ i = z := by
  classical
  have hζmem : ζ ∈ ℚ_[p]⟮ζ - 1⟯ := by
    simpa using add_mem (mem_adjoin_simple_self ℚ_[p] (ζ - 1)) (one_mem ℚ_[p]⟮ζ - 1⟯)
  have h_mem : z ∈ ℚ_[p]⟮ζ - 1⟯ := by
    refine (IntermediateField.adjoin_le_iff.mpr ?_) hz
    intro y (hy : y ^ p ^ (n + 1) = 1)
    obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
    exact pow_mem hζmem k
  have hf : ((cyclotomic (p ^ (n + 1)) ℚ_[p]).comp (X + C 1)).Monic :=
    (cyclotomic.monic _ ℚ_[p]).comp_X_add_C 1
  have hroot : aeval (ζ - 1) ((cyclotomic (p ^ (n + 1)) ℚ_[p]).comp (X + C 1)) = 0 := by
    rw [aeval_comp, hζ.minpoly_eq_cyclotomic_of_irreducible
      (TauCeti.irreducible_cyclotomic_prime_pow_ratPadic p _)]
    simp
  have h_span := Submodule.span_range_natDegree_eq_adjoin hf hroot
  rw [natDegree_comp, natDegree_X_add_C, mul_one, natDegree_cyclotomic] at h_span
  rw [← Submodule.mem_span_image_finset_iff_exists_fun', ← Finset.coe_image, h_span,
    Subalgebra.mem_toSubmodule, ← adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic _)]
  exact h_mem

/-- *Tate's bound for the normalized trace.* On the full cyclotomic extension
$`\mathbb{Q}_p(\mu_{p^{\infty}})`, the normalized trace to $`\mathbb{Q}_p` satisfies
$`\|T z\| \le p \|z\|`. -/
theorem norm_normalizedTrace_le {z : PadicAlgCl p}
    (hz : z ∈ TauCeti.cyclotomicTower p ℚ_[p] (PadicAlgCl p)) :
    ‖normalizedTrace ℚ_[p] (PadicAlgCl p) z‖ ≤ p * ‖z‖ := by
  classical
  obtain ⟨n, hn⟩ := TauCeti.mem_cyclotomicTower_iff.mp hz
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl p) (p ^ (n + 1))
  obtain ⟨a, rfl⟩ := exists_sum_smul_sub_one_pow_eq hζ
    (TauCeti.monotone_adjoin_pow_eq_one p ℚ_[p] (PadicAlgCl p) n.le_succ hn)
  set e := (p ^ (n + 1)).totient
  -- `π = ζ - 1` has `‖π‖ ^ e = p⁻¹`.
  have hπe : ‖ζ - 1‖ ^ e = (p : ℝ)⁻¹ := by
    rw [hζ.norm'_sub_one_pow_totient_prime_pow, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      PadicAlgCl.norm_extends, Padic.norm_p]
  have hπ1 : ‖ζ - 1‖ < 1 := by
    by_contra! h
    have := one_le_pow₀ (n := e) h
    rw [hπe] at this
    exact absurd this (not_le.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)))
  rw [← Finset.sum_filter_ne_zero, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
  have hie : i ≤ e := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
  calc ‖normalizedTrace ℚ_[p] (PadicAlgCl p) (a i • (ζ - 1) ^ i)‖ ≤ ‖a i‖ := by
        rw [map_smul, norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_normalizedTrace_sub_one_pow_le_one hζ.pow_eq_one i)
    _ = p * (‖a i‖ * ‖ζ - 1‖ ^ e) := by
        rw [hπe, mul_left_comm, mul_inv_cancel₀ (by exact_mod_cast hp.out.ne_zero), mul_one]
    _ ≤ p * ‖a i • (ζ - 1) ^ i‖ := by
        rw [norm_smul, norm_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg _) hπ1.le hie) (norm_nonneg _)) (by positivity)
    _ ≤ p * ‖∑ j ∈ Finset.range e with a j • (ζ - 1) ^ j ≠ 0, a j • (ζ - 1) ^ j‖ := by
        gcongr
        rw [IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i, hi⟩
          (TauCeti.pairwise_norm_smul_pow_ne hπe fun j hj ↦ ?_)]
        · exact Finset.le_sup' (fun j ↦ ‖a j • (ζ - 1) ^ j‖) hi
        obtain ⟨hj, hj0⟩ := Finset.mem_filter.mp hj
        exact ⟨Finset.mem_range.mp hj, fun h0 ↦ hj0 (by simp [h0])⟩

end PadicAlgCl

namespace TauCeti

/-- Tate's normalized-trace bound, stated intrinsically on the algebraic cyclotomic tower. -/
theorem norm_normalizedTrace_cyclotomicTower_le (p : ℕ) [Fact p.Prime]
    (x : cyclotomicTower p ℚ_[p] (PadicAlgCl p)) :
    ‖Algebra.normalizedTrace ℚ_[p] (cyclotomicTower p ℚ_[p] (PadicAlgCl p)) x‖ ≤ p * ‖x‖ := by
  simpa [← Algebra.normalizedTrace_intermediateField ℚ_[p] (PadicAlgCl p) x] using
    PadicAlgCl.norm_normalizedTrace_le x.property

end TauCeti
