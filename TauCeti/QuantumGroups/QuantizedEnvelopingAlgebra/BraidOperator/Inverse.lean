/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Image
import scripts.DocRoles

set_option doc.verso true

/-!
# Strings in the braid images of the root generators

For $`j \ne i` and $`n = -a_{ij}`, Lusztig's inverse braid operator sends $`E_j` and $`F_j` to
$`q_i^{-1}`-strings of $`E_i` with $`E_j` and of $`F_i` with $`F_j`. This file evaluates the braid
images of these strings: the string of $`T_i(F_i) = -K_i^{-1}E_i` with $`T_i(F_j)` is $`F_j`, and
the string of $`T_i(E_i) = -F_iK_i` with $`T_i(E_j)` is $`(-q_i)^n E_j`. These identities say that
$`T_i` undoes its candidate inverse on the generators.

## Main results

* {forward (full := TauCeti.QuantizedEnvelopingAlgebra.qCommString_normalizedE_adStringF)}`qCommString_normalizedE_adStringF`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.qCommString_normalizedF_adStringE)}`qCommString_normalizedF_adStringE`:
  the strings of $`K_i^{-1}E_i` with the top lowering string, and of $`F_iK_i` with the top raising
  string.
* {forward (full := TauCeti.QuantizedEnvelopingAlgebra.qCommString_braidImage_f)}`qCommString_braidImage_f`,
  {forward (full := TauCeti.QuantizedEnvelopingAlgebra.qCommString_braidImage_e)}`qCommString_braidImage_e`:
  the braid images of the strings.

## References

* G. Lusztig, _Introduction to Quantum Groups_, Progress in Mathematics 110, Birkhäuser, 1993,
  §37.1.
* J. C. Jantzen, _Lectures on Quantum Groups_, Graduate Studies in Mathematics 6, AMS, 1996,
  Chapter 8.
-/

public section

open Finset

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

/-- The $`K_i^{-1}E_i`-string in the parameter $`q_i^{-1}` lowers the top lowering string $`y_n`,
$`n = -a_{ij}`: its {lean}`r`-th term is $`q_i^{r(n - r - 1)} y_{n-r}`. -/
theorem qCommString_normalizedE_adStringF {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) {r : ℕ}
    (hr : r ≤ (-D.cartan i j).toNat) :
    qCommString (q ^ D.symmetrizer i)⁻¹ (D.cartan i j) (normalizedE D q i)
        (adStringF D q i j (-D.cartan i j).toNat) r =
      (q ^ D.symmetrizer i) ^ ((r : ℤ) * ((-D.cartan i j).toNat - r - 1)) •
        adStringF D q i j ((-D.cartan i j).toNat - r) := by
  set n := (-D.cartan i j).toNat with hn_def
  have hn : (n : ℤ) = -D.cartan i j := D.natCast_toNat_neg_cartan hij
  rw [D.serreLength_eq_toNat_add_one hij] at hfac
  have hq : q ^ D.symmetrizer i ≠ 0 :=
    ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero _) hfac
  induction r with
  | zero => simp
  | succ r ih =>
    have hrn : r < n := hr
    have hfr : quantumFactorial (q ^ D.symmetrizer i) (r + 1) ≠ 0 :=
      quantumFactorial_ne_zero_of_le (by omega) hfac
    obtain ⟨s, hs⟩ : ∃ s, n - r = s + 1 := ⟨n - r - 1, by omega⟩
    have hfs : quantumFactorial (q ^ D.symmetrizer i) (s + 1) ≠ 0 :=
      quantumFactorial_ne_zero_of_le (by omega) hfac
    have hstep := mul_qCommString_sub (q := (q ^ D.symmetrizer i)⁻¹) (a := D.cartan i j)
      (normalizedE D q i) (adStringF D q i j n) (r := r) (by rwa [quantumFactorial_inv])
    rw [ih hrn.le, hs, mul_smul_comm, smul_mul_assoc, normalizedE_mul_adStringF_succ hij s hfs,
      quantumInteger_inv] at hstep
    have hr1 : quantumInteger (q ^ D.symmetrizer i) ((r : ℤ) + 1) ≠ 0 :=
      quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hfr
    have hsr : n - (r + 1) = s := by omega
    rw [hsr]
    refine smul_right_injective _ hr1 ?_
    simp only
    rw [← hstep]
    have hs' : (s : ℤ) = n - r - 1 := by omega
    have e1 : (q ^ D.symmetrizer i)⁻¹ ^ (D.cartan i j + 2 * r) =
        (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * ((s : ℤ) + 1)) := by
      rw [inv_zpow', hs']; congr 1; omega
    have e2 : -D.cartan i j - s = (r : ℤ) + 1 := by omega
    have e3 : (q ^ D.symmetrizer i) ^ ((r : ℤ) * (n - r - 1)) *
        (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * s) =
          (q ^ D.symmetrizer i) ^ (((r + 1 : ℕ) : ℤ) * (n - (r + 1 : ℕ) - 1)) := by
      rw [← zpow_add₀ hq]; congr 1; push_cast; rw [hs']; linear_combination hn
    have e4 : (q ^ D.symmetrizer i) ^ ((r : ℤ) * (n - r - 1)) *
        (quantumInteger (q ^ D.symmetrizer i) ((r : ℤ) + 1) *
          (q ^ D.symmetrizer i) ^ (D.cartan i j + 2 * s)) =
        quantumInteger (q ^ D.symmetrizer i) ((r : ℤ) + 1) *
          (q ^ D.symmetrizer i) ^ (((r + 1 : ℕ) : ℤ) * (n - (r + 1 : ℕ) - 1)) := by
      rw [← e3]; ring
    rw [e1, e2]
    linear_combination (norm := module) e4 • adStringF D q i j s

/-- The $`F_iK_i`-string in the parameter $`q_i^{-1}` lowers the top raising string $`x_n`,
$`n = -a_{ij}`, to $`q_i^n E_j`. -/
theorem qCommString_normalizedF_adStringE {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    qCommString (q ^ D.symmetrizer i)⁻¹ (D.cartan i j) (normalizedF D q i)
        (adStringE D q i j (-D.cartan i j).toNat) (-D.cartan i j).toNat =
      (q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat • e D q j := by
  have hq : q ^ D.symmetrizer i ≠ 0 :=
    ne_zero_of_quantumFactorial_ne_zero (D.serreLength_ne_zero hij) hfac
  have h := congrArg (chevalleyInvolution D q) (qCommString_normalizedE_adStringF hij hfac le_rfl)
  have hN : chevalleyInvolution D q (normalizedE D q i) =
      (q ^ D.symmetrizer i) ^ (-2 : ℤ) • normalizedF D q i := by
    rw [normalizedE_def, map_mul, simpleKInv_def, chevalleyInvolution_k, chevalleyInvolution_e,
      neg_neg, ← simpleK_def, simpleK_mul_f, D.cartan_apply_self, normalizedF_def]
  rw [map_qCommString, hN, chevalleyInvolution_adStringF, ← one_smul K (adStringE D q i j _),
    qCommString_smul, Nat.sub_self, map_smul, chevalleyInvolution_adStringF, adStringE_zero,
    mul_one] at h
  have hc : ((q ^ D.symmetrizer i) ^ (-2 : ℤ)) ^ (-D.cartan i j).toNat ≠ 0 := by
    simp [hq]
  -- the scalar: `((qᵢ⁻²)ⁿ)⁻¹ qᵢ^(n(n - n - 1)) = qᵢ^(2n - n) = qᵢⁿ`
  have hs : (((q ^ D.symmetrizer i) ^ (-2 : ℤ)) ^ (-D.cartan i j).toNat)⁻¹ *
      (q ^ D.symmetrizer i) ^ (((-D.cartan i j).toNat : ℤ) *
        ((-D.cartan i j).toNat - (-D.cartan i j).toNat - 1)) =
      (q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat := by
    rw [← zpow_natCast ((q ^ D.symmetrizer i) ^ (-2 : ℤ)), ← zpow_mul, ← zpow_neg,
      ← zpow_natCast (q ^ D.symmetrizer i) (-D.cartan i j).toNat, ← zpow_add₀ hq]
    congr 1; ring
  rw [← inv_smul_smul₀ hc (qCommString _ _ _ _ _), h, smul_smul, hs]

/-- $`T_i` sends the string of $`F_i` with $`F_j` defining $`T_i^{-1}(F_j)` back to $`F_j`:
$`\sum_{r \le n} (-1)^r q_i^r T_i(F_i)^{n-r} T_i(F_j) T_i(F_i)^r = F_j` with $`n = -a_{ij}`. -/
theorem qCommString_braidImage_f {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    qCommString (q ^ D.symmetrizer i)⁻¹ (D.cartan i j) (braidImage D q i (.f i))
        (braidImage D q i (.f j)) (-D.cartan i j).toNat = f D q j := by
  have hq : q ^ D.symmetrizer i ≠ 0 :=
    ne_zero_of_quantumFactorial_ne_zero (D.serreLength_ne_zero hij) hfac
  rw [braidImage_f_self, braidImage_f_of_ne D q hij, ← normalizedE_def, ← neg_one_smul K,
    qCommString_smul, qCommString_normalizedE_adStringF hij hfac le_rfl, Nat.sub_self,
    adStringF_zero, smul_smul]
  set qi := q ^ D.symmetrizer i
  set n := (-D.cartan i j).toNat
  have e : (n : ℤ) * (n - n - 1) = -(n : ℤ) := by ring
  rw [e, zpow_neg, zpow_natCast qi n, ← mul_pow, neg_one_mul, neg_neg,
    mul_inv_cancel₀ (pow_ne_zero _ hq), one_smul]

/-- $`T_i` sends the string of $`E_i` with $`E_j` defining $`T_i^{-1}(E_j)` to $`(-q_i)^n E_j`,
$`n = -a_{ij}`. -/
theorem qCommString_braidImage_e {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    qCommString (q ^ D.symmetrizer i)⁻¹ (D.cartan i j) (braidImage D q i (.e i))
        (braidImage D q i (.e j)) (-D.cartan i j).toNat =
      (-q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat • e D q j := by
  rw [braidImage_e_self, braidImage_e_of_ne D q hij, ← normalizedF_def, ← neg_one_smul K,
    ← one_smul K (adStringE D q i j _), qCommString_smul, mul_one,
    qCommString_normalizedF_adStringE hij hfac, smul_smul, neg_pow (q ^ D.symmetrizer i)]

end TauCeti.QuantizedEnvelopingAlgebra
