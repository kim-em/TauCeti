/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Recurrence
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.NumberTheory.ModularForms.HeckeSlash.LevelSupported
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier coefficients of the Hecke operators at a prime power on $`M_k(N, \chi)`

The $`\Gamma_0(N)` Hecke ring acts on $`M_k(N, \chi)` through
{forward_lean (ns := HeckeRing.GL2)}`heckeRingHomCharSpace`; at a prime $`p` the generator acts as
the classical $`T_p`
({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic`), whose Fourier
coefficients are $`a_m(T_p F) = a_{pm}(F) + \chi(p) p^{k-1} a_{m/p}(F)`
({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence`). Along the powers of a good
prime $`p \nmid N` the ring elements $`T_{p^r}` are the recurrence family
{forward_lean (ns := HeckeRing.GL2)}`heckeTGeneratorRecGamma0`, with
$`T_{p^{r+2}} = T_p T_{p^{r+1}} - p S_p T_{p^r}`, which on the character space reads
$`T_{p^{r+2}} = T_p \circ T_{p^{r+1}} - \chi(p) p^{k-1} \bullet T_{p^r}`
({module}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Recurrence`). Unwinding that
recurrence on coefficients gives the classical formula: writing $`c = \chi(p) p^{k-1}`, for every
index $`m` prime to $`p`,

$`a_{p^j m}(T_{p^r} F) = \sum_{i \le \min(j, r)} c^i \cdot a_{p^{j+r-2i} m}(F)`,

the two-step recurrence between such sums being {name}`TauCeti.sum_range_min_add_two` and its base
case {name}`TauCeti.sum_range_min_zero` ({module}`TauCeti.Algebra.BigOperators.Finset.Range`),

the prime-power case of Diamond–Shurman Proposition 5.3.1, and in particular
$`a_m(T_{p^r} F) = a_{p^r m}(F)`. At a prime $`p \mid N` dividing the level the block degenerates to
the $`r`-th power of $`T_p`, and that same shift holds at every index $`m`. The composite operators
are ordered products of these blocks ({forward}`HeckeRing.GL2.heckeTCompositeGamma0`), so the two
statements together are the input for the coefficient formula of $`T_n` read at a Fourier index $`m`
coprime to $`n`.

## Main results

* {forward}`HeckeRing.GL2.qExpansion_coeff_prime_pow_mul_heckeRingHomCharSpace_heckeTGeneratorRecGamma0`:
  the formula above.
* {forward}`HeckeRing.GL2.qExpansion_coeff_heckeRingHomCharSpace_heckeTGeneratorRecGamma0_of_not_dvd`:
  $`a_m(T_{p^r} F) = a_{p^r m}(F)` at an index $`m` prime to $`p`.
* {forward}`HeckeRing.GL2.qExpansion_coeff_heckeRingHomCharSpace_heckeTGeneratorRecGamma0_of_dvd_level`:
  the same shift $`a_m(T_{p^r} F) = a_{p^r m}(F)` at a prime $`p \mid N` dividing the level, now at
  every index $`m`.
* {forward (full := HeckeRing.GL2.qExpansion_coeff_prime_pow_succ_mul_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0)}`qExpansion_coeff_prime_pow_succ_mul_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0`:
  the divisible-index $`T_p` recurrence on $`S_k(N, \chi)`, with no hypothesis on the index.
* their cusp-form specialisations, named after the modular statements with
  {forward_lean (ns := HeckeRing.GL2)}`heckeRingHomCharSpace` replaced by
  {forward_lean (ns := HeckeRing.GL2)}`heckeRingHomCuspCharSpace`, transported along the inclusion
  of character spaces {name}`TauCeti.cuspToModFormCharSpace`.

## Provenance

Adapted from the AINTLIB LeanModularForms project (Chris Birkbeck, Apache-2.0,
{url}`https://github.com/CBirkbeck/AINTLIB` @
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f]),
[projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/FourierHecke.lean][FourierHecke] — the
source's prime-power Fourier-coefficient lemma and the source's prime Fourier-coefficient lemma,
which state the divisor-sum form
$`a_m(T_{p^v} f) = \sum_{d \mid \gcd(m, p^v)} d^{k-1} \chi(d) a_{m p^v / d^2}(f)` for the source's
concretely-defined prime-power Hecke operator. Here the operator is the Hecke ring's own recurrence
family acting through {forward_lean (ns := HeckeRing.GL2)}`heckeRingHomCharSpace`, so the formula is
proved from the ring recurrence and the prime case rather than from coset representatives, and it is
stated at the indices $`p^j m` with $`m` prime to $`p`, where the divisor sum is the {name}`min` sum
above.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Proposition 5.3.1.
* {cite "miyake1989"}[T. Miyake, _Modular forms_], §4.5.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[FourierHecke]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/FourierHecke.lean
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti

open scoped MatrixGroups

namespace HeckeRing.GL2

variable {N p : ℕ} [NeZero N] {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}

/-- *$`T_p` at an index prime to {lean}`p`* reads the coefficient at {lean}`p * m`: the $`p \mid m`
term of the recurrence is absent. -/
theorem qExpansion_coeff_heckeRingHomCharSpace_heckeTGeneratorGamma0_of_not_dvd (hp : p.Prime)
    (hpN : Nat.Coprime p N) (G : modFormCharSpace k χ) {m : ℕ} (hpm : ¬ p ∣ m) :
    (qExpansion 1 (heckeRingHomCharSpace k χ (heckeTGeneratorGamma0 N p) G :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff m =
      (qExpansion 1 (G : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p * m) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [coe_heckeRingHomCharSpace_heckeTGeneratorGamma0 k χ hp G, heckeTNat_def,
    qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace k hp
      hpN χ G.property, ite_eq_right hpm, add_zero]

/-- *$`T_p` at an index divisible by {lean}`p`*:
$`a_{p^{j+1} m}(T_p G) = a_{p^{j+2} m}(G) + \chi(p) p^{k-1} a_{p^j m}(G)`, the recurrence with both
terms present. -/
theorem qExpansion_coeff_prime_pow_succ_mul_heckeRingHomCharSpace_heckeTGeneratorGamma0
    (hp : p.Prime) (hpN : Nat.Coprime p N) (G : modFormCharSpace k χ) (m j : ℕ) :
    (qExpansion 1 (heckeRingHomCharSpace k χ (heckeTGeneratorGamma0 N p) G :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ (j + 1) * m) =
      (qExpansion 1 (G : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ (j + 2) * m) +
        (χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ (k - 1) *
          (qExpansion 1 (G : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ j * m) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdvd : p ∣ p ^ (j + 1) * m := dvd_mul_of_dvd_left (dvd_pow_self p j.succ_ne_zero) m
  have hdiv : p ^ (j + 1) * m / p = p ^ j * m := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  rw [coe_heckeRingHomCharSpace_heckeTGeneratorGamma0 k χ hp G, heckeTNat_def,
    qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace k hp
      hpN χ G.property, ite_eq_left hdvd, hdiv, ← mul_assoc, ← pow_succ']

/-- The formula at $`r = 1`, where the ring element is the generator $`T_p` itself: one term at an
index prime to {lean}`p`, two at a multiple of {lean}`p`. -/
private theorem qExpansion_coeff_prime_pow_mul_heckeRingHomCharSpace_heckeTGeneratorGamma0
    (hp : p.Prime) (hpN : Nat.Coprime p N)
    (F : modFormCharSpace k χ) {m : ℕ} (hpm : ¬ p ∣ m) (j : ℕ) :
    (qExpansion 1 (heckeRingHomCharSpace k χ (heckeTGeneratorGamma0 N p) F :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ j * m) =
      ∑ i ∈ Finset.range (min j 1 + 1),
        ((χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ (k - 1)) ^ i *
          (qExpansion 1 (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff
            (p ^ (j + 1 - 2 * i) * m) := by
  rcases j with _ | j
  · -- `p ∤ m`: one term, at the index `p m`
    have hidx : p * m = p ^ (0 + 1 - 2 * 0) * m := by simp
    rw [pow_zero, one_mul,
      qExpansion_coeff_heckeRingHomCharSpace_heckeTGeneratorGamma0_of_not_dvd hp hpN F hpm, hidx]
    simp
  · -- `p ∣ p^{j+1} m`: two terms, at `p^{j+2} m` and `p^j m`
    have hmin : min (j + 1) 1 + 1 = 2 := by omega
    have hidx₁ : j + 1 + 1 - 2 * 0 = j + 2 := by omega
    have hidx₂ : j + 1 + 1 - 2 * 1 = j := by omega
    rw [qExpansion_coeff_prime_pow_succ_mul_heckeRingHomCharSpace_heckeTGeneratorGamma0 hp hpN F
        m j, hmin,
      Finset.sum_range_succ, Finset.sum_range_one, hidx₁, hidx₂]
    simp

/-- *The prime-power coefficient formula on $`M_k(N, \chi)`.* For a good prime $`p \nmid N`, an
index {lean}`m` prime to {lean}`p` and all {lean}`j`, {lean}`r`, writing $`c = \chi(p) p^{k-1}`,
$`a_{p^j m}(T_{p^r} F) = \sum_{i \le \min(j, r)} c^i \cdot a_{p^{j+r-2i} m}(F)` (Diamond–Shurman
Proposition 5.3.1 at a prime power). -/
theorem qExpansion_coeff_prime_pow_mul_heckeRingHomCharSpace_heckeTGeneratorRecGamma0 (hp : p.Prime)
    (hpN : Nat.Coprime p N) (F : modFormCharSpace k χ) {m : ℕ} (hpm : ¬ p ∣ m) (r j : ℕ) :
    (qExpansion 1 (heckeRingHomCharSpace k χ (heckeTGeneratorRecGamma0 N p r) F :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ j * m) =
      ∑ i ∈ Finset.range (min j r + 1),
        ((χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ (k - 1)) ^ i *
          (qExpansion 1 (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff
            (p ^ (j + r - 2 * i) * m) := by
  induction r using Nat.twoStepInduction generalizing j with
  | zero =>
    rw [heckeTGeneratorRecGamma0_zero, map_one, one_apply_eq_self]
    simp
  | one =>
    rw [heckeTGeneratorRecGamma0_one]
    exact qExpansion_coeff_prime_pow_mul_heckeRingHomCharSpace_heckeTGeneratorGamma0 hp hpN F hpm j
  | more r ih1 ih2 =>
    rw [heckeRingHomCharSpace_heckeTGeneratorRecGamma0_succ_succ_apply k χ hpN F r,
      Submodule.coe_sub, Submodule.coe_smul,
      ← TauCeti.ModularForm.qExpansionLinearMap_apply one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map _), map_sub, map_smul,
      TauCeti.ModularForm.qExpansionLinearMap_apply,
      TauCeti.ModularForm.qExpansionLinearMap_apply]
    simp only [map_sub, map_smul, smul_eq_mul]
    rcases j with _ | j
    · -- `p ∤ m`: the recurrence reads the coefficient at `p m`, which is the `j = 1` instance
      have h1 := ih1 0
      have h2 := ih2 1
      rw [pow_zero, one_mul] at h1
      rw [pow_one] at h2
      rw [pow_zero, one_mul,
        qExpansion_coeff_heckeRingHomCharSpace_heckeTGeneratorGamma0_of_not_dvd hp hpN _ hpm, h2,
        h1]
      -- at `j = 0` the sums recombine by `TauCeti.sum_range_min_zero`
      have h := TauCeti.sum_range_min_zero
        (fun t ↦ (qExpansion 1 (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ t * m))
        ((χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ (k - 1)) r
      linear_combination -h
    · -- both terms of the recurrence are present, and the four sums recombine by
      -- `TauCeti.sum_range_min_add_two`
      rw [qExpansion_coeff_prime_pow_succ_mul_heckeRingHomCharSpace_heckeTGeneratorGamma0 hp hpN _
          m j, ih2 (j + 2),
        ih2 j, ih1 (j + 1)]
      have h := TauCeti.sum_range_min_add_two
        (fun t ↦ (qExpansion 1 (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ t * m))
        ((χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ (k - 1)) j r
      linear_combination h

/-- *At an index prime to {lean}`p`, $`T_{p^r}` reads the coefficient at $`p^r m`*:
$`a_m(T_{p^r} F) = a_{p^r m}(F)`, the $`j = 0` case of the prime-power formula. -/
theorem qExpansion_coeff_heckeRingHomCharSpace_heckeTGeneratorRecGamma0_of_not_dvd (hp : p.Prime)
    (hpN : Nat.Coprime p N) (F : modFormCharSpace k χ) {m : ℕ} (hpm : ¬ p ∣ m) (r : ℕ) :
    (qExpansion 1 (heckeRingHomCharSpace k χ (heckeTGeneratorRecGamma0 N p r) F :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff m =
      (qExpansion 1 (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ r * m) := by
  have h :=
    qExpansion_coeff_prime_pow_mul_heckeRingHomCharSpace_heckeTGeneratorRecGamma0 hp hpN F hpm r 0
  simpa using h


/-- *At a prime dividing the level, $`T_{p^r}` shifts every Fourier coefficient by $`p^r`*:
$`a_m(T_{p^r} F) = a_{p^r m}(F)`, with no hypothesis on {lean}`m`. This is the bad-prime counterpart
of {name}`qExpansion_coeff_heckeRingHomCharSpace_heckeTGeneratorRecGamma0_of_not_dvd`. -/
theorem qExpansion_coeff_heckeRingHomCharSpace_heckeTGeneratorRecGamma0_of_dvd_level (hp : p.Prime)
    (hpN : p ∣ N) (F : modFormCharSpace k χ) (m r : ℕ) :
    (qExpansion 1 (heckeRingHomCharSpace k χ (heckeTGeneratorRecGamma0 N p r) F :
        ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff m =
      (qExpansion 1 (F : ModularForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ r * m) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hpc : ¬ Nat.Coprime p N := fun h ↦ (hp.coprime_iff_not_dvd.mp h) hpN
  -- At `p ∣ N`, the recurrence block degenerates to a power of `Tₚ` because `χ(p) = 0`.
  rw [heckeTGeneratorRecGamma0_eq_generator_pow_of_not_coprime N hpc, map_pow]
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp,
        coe_heckeRingHomCharSpace_heckeTGeneratorGamma0 k χ hp]
      have hs := qExpansion_coeff_heckeTNat_of_primeFactors_subset (N := N) k p
        (Nat.primeFactors_mono hpN (NeZero.ne N))
        (((heckeRingHomCharSpace k χ (heckeTGeneratorGamma0 N p)) ^ r) F :
          ModularForm ((Gamma1 N).map (mapGL ℝ)) k) m
      rw [hs, ih]
      congr 1
      simp [pow_succ', mul_assoc, mul_left_comm]

/-! ### The cusp-form specialisations -/

/-- *The prime-power coefficient formula on $`S_k(N, \chi)`*: the case of
{name}`qExpansion_coeff_prime_pow_mul_heckeRingHomCharSpace_heckeTGeneratorRecGamma0` at a cusp
form, whose $`q`-expansion is that of the modular form underlying it. -/
theorem qExpansion_coeff_prime_pow_mul_heckeRingHomCuspCharSpace_heckeTGeneratorRecGamma0
    (hp : p.Prime) (hpN : Nat.Coprime p N) (F : cuspFormCharSpace k χ) {m : ℕ} (hpm : ¬ p ∣ m)
    (r j : ℕ) :
    (qExpansion 1 (heckeRingHomCuspCharSpace k χ (heckeTGeneratorRecGamma0 N p r) F :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ j * m) =
      ∑ i ∈ Finset.range (min j r + 1),
        ((χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ (k - 1)) ^ i *
          (qExpansion 1 (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff
            (p ^ (j + r - 2 * i) * m) := by
  have h := qExpansion_coeff_prime_pow_mul_heckeRingHomCharSpace_heckeTGeneratorRecGamma0 hp hpN
    (cuspToModFormCharSpace k χ F) hpm r j
  rw [heckeRingHomCharSpace_apply, ← cuspToModFormCharSpace_twistedHeckeSlashCuspFormCharLinearMap,
    ← heckeRingHomCuspCharSpace_apply] at h
  simp only [coe_cuspToModFormCharSpace, ModularFormClass.coe_modularForm] at h
  exact h

/-- *The divisible-index recurrence for $`T_p` on $`S_k(N, \chi)`*: the cusp-form counterpart of
{name}`qExpansion_coeff_prime_pow_succ_mul_heckeRingHomCharSpace_heckeTGeneratorGamma0`, with no
hypothesis on {lean}`m`. Stated so that consumers on {name}`cuspFormCharSpace` need neither a
coercion nor the full prime-power theorem's $`\neg p \mid m`. -/
theorem qExpansion_coeff_prime_pow_succ_mul_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0
    (hp : p.Prime) (hpN : Nat.Coprime p N) (F : cuspFormCharSpace k χ) (m j : ℕ) :
    (qExpansion 1 (heckeRingHomCuspCharSpace k χ (heckeTGeneratorGamma0 N p) F :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ (j + 1) * m) =
      (qExpansion 1 (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ (j + 2) * m) +
        (χ (ZMod.unitOfCoprime p hpN) : ℂ) * (p : ℂ) ^ (k - 1) *
          (qExpansion 1 (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ j * m) := by
  have h := qExpansion_coeff_prime_pow_succ_mul_heckeRingHomCharSpace_heckeTGeneratorGamma0 hp hpN
    (cuspToModFormCharSpace k χ F) m j
  rw [heckeRingHomCharSpace_apply, ← cuspToModFormCharSpace_twistedHeckeSlashCuspFormCharLinearMap,
    ← heckeRingHomCuspCharSpace_apply] at h
  simp only [coe_cuspToModFormCharSpace, ModularFormClass.coe_modularForm] at h
  exact h

/-- *At an index prime to {lean}`p`, $`T_{p^r}` reads the coefficient at $`p^r m`*, on
$`S_k(N, \chi)`. -/
theorem qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTGeneratorRecGamma0_of_not_dvd
    (hp : p.Prime) (hpN : Nat.Coprime p N) (F : cuspFormCharSpace k χ) {m : ℕ} (hpm : ¬ p ∣ m)
    (r : ℕ) :
    (qExpansion 1 (heckeRingHomCuspCharSpace k χ (heckeTGeneratorRecGamma0 N p r) F :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff m =
      (qExpansion 1 (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ r * m) := by
  have h :=
    qExpansion_coeff_prime_pow_mul_heckeRingHomCuspCharSpace_heckeTGeneratorRecGamma0 hp hpN F hpm
      r 0
  simpa only [heckeRingHomCuspCharSpace_apply, coe_twistedHeckeSlashCuspFormCharLinearMap,
    pow_zero, one_mul, zero_le, inf_of_le_left, zero_add, Finset.range_one, Finset.sum_singleton,
    mul_zero, tsub_zero] using h

/-- *At a prime dividing the level, $`T_{p^r}` shifts every Fourier coefficient by $`p^r`*, on
$`S_k(N, \chi)`. -/
theorem qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTGeneratorRecGamma0_of_dvd_level
    (hp : p.Prime) (hpN : p ∣ N) (F : cuspFormCharSpace k χ) (m r : ℕ) :
    (qExpansion 1 (heckeRingHomCuspCharSpace k χ (heckeTGeneratorRecGamma0 N p r) F :
        CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff m =
      (qExpansion 1 (F : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)).coeff (p ^ r * m) := by
  have h := qExpansion_coeff_heckeRingHomCharSpace_heckeTGeneratorRecGamma0_of_dvd_level hp hpN
    (cuspToModFormCharSpace k χ F) m r
  rw [heckeRingHomCharSpace_apply, ← cuspToModFormCharSpace_twistedHeckeSlashCuspFormCharLinearMap,
    ← heckeRingHomCuspCharSpace_apply] at h
  simp only [coe_cuspToModFormCharSpace, ModularFormClass.coe_modularForm] at h
  exact h

end HeckeRing.GL2
