/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Fourier.ZMod.Matrix
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Data.ZMod.AddMulEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cooley–Tukey splitting of the discrete Fourier transform

For a composite length $`N = N_1 N_2`, write a sample position as $`j = j_1 + N_1 j_2` and a
frequency as $`k = N_2 k_1 + k_2`, with $`j_1, k_1 < N_1` and $`j_2, k_2 < N_2`. Both index maps are
bijections from {forward_lean}`ZMod N₂ × ZMod N₁` onto {forward_lean}`ZMod (N₁ * N₂)`, and in these
coordinates the kernel of the transform factors as

$`w_N^{jk} = w_{N_1}^{j_1 k_1} \cdot w_N^{j_1 k_2} \cdot w_{N_2}^{j_2 k_2}`,

because the cross term $`N j_2 k_1` is a multiple of $`N`. The middle factor, the twiddle factor
$`w_N^{j_1 k_2}`, couples the two coordinates. Hence a transform of length $`N` is computed by
$`N_1` transforms of length $`N_2`, a pointwise multiplication by the twiddle factors, and $`N_2`
transforms of length $`N_1`. In matrix form, with pairs of indices ordered (major, minor),

$`F(N) = (\operatorname{Id}(N_2) \otimes F(N_1)) \cdot D \cdot (F(N_2) \otimes \operatorname{Id}(N_1))`

after reindexing rows by the output map and columns by the input map, where $`D` is the diagonal
matrix of twiddle factors. At $`N_2 = 2` this is one radix-2 step: the input is split into its two
halves, and the output is sorted into its even and odd frequencies. Iterating it factors the
Fourier matrix of length $`2^t` into sparse butterfly and twiddle matrices.

## Main definitions

* {forward_lean}`TauCeti.cooleyTukeyInputIndex N₁ N₂`: the input map
  $`(j_2, j_1) \mapsto j_1 + N_1 j_2`.
* {forward_lean}`TauCeti.cooleyTukeyOutputIndex N₁ N₂`: the output map
  $`(k_2, k_1) \mapsto N_2 k_1 + k_2`.
* {forward}`TauCeti.cooleyTukeyTwiddle`: the twiddle factors $`(k_2, j_1) \mapsto w_N^{j_1 k_2}`.
* {forward}`TauCeti.cooleyTukeyInputEquiv`, {forward}`TauCeti.cooleyTukeyOutputEquiv`: the index
  maps as equivalences, built from {name}`TauCeti.zmodAddMulEquiv`.

## Main results

* {forward}`TauCeti.cooleyTukeyTwiddle_eq_exp`: the twiddle factor is $`\exp(-2\pi i j_1 k_2 / N)`.
* {forward}`TauCeti.cooleyTukeyInputEquiv_symm_apply`,
  {forward}`TauCeti.cooleyTukeyOutputEquiv_symm_apply`: the inverse index maps read off the digits
  $`(\lfloor j / N_1 \rfloor, j \bmod N_1)` (with $`j` read as its canonical representative) and
  $`(k \bmod N_2, \lfloor k / N_2 \rfloor)` (with $`k` read as its canonical representative).
* {forward}`TauCeti.cooleyTukeyInputIndex_bijective`,
  {forward}`TauCeti.cooleyTukeyOutputIndex_bijective`: the index maps are bijections.
* {forward}`TauCeti.dftMatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex`: the factorization of an
  entry of the Fourier matrix.
* {forward}`TauCeti.dftMatrix_submatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex`: the matrix
  identity
  $`F(N_1 N_2) = (\operatorname{Id}(N_2) \otimes F(N_1)) D (F(N_2) \otimes \operatorname{Id}(N_1))`
  after reindexing, and {forward}`TauCeti.reindex_dftMatrix_cooleyTukey`, the same identity with
  {name}`Matrix.reindex`.
* {forward}`TauCeti.dft_cooleyTukeyOutputIndex`: the transform of length $`N_1 N_2` as transforms of
  length $`N_1` of twiddled transforms of length $`N_2`.
* {forward}`TauCeti.dftMatrix_submatrix_cooleyTukey`: *the Cooley–Tukey splitting*, the bijectivity
  of both index maps together with the matrix identity.

## References

* J. W. Cooley and J. W. Tukey, *An algorithm for the machine calculation of complex Fourier
  series*, Mathematics of Computation 19 (1965), 297–301.
* G. Plonka, D. Potts, G. Steidl, M. Tasche, _Numerical Fourier Analysis_, Birkhäuser, 2018,
  §5.3.2, (5.24)–(5.27) and Algorithm 5.16, pp. 256–259, and (5.30), p. 261.
* J. Stoer, R. Bulirsch, _Introduction to Numerical Analysis_, 3rd ed., Springer, 2002, §2.3.2.
-/

public section

noncomputable section

open Function Matrix
open scoped Kronecker

namespace TauCeti

/-- The Cooley–Tukey input map $`(j_2, j_1) \mapsto j_1 + N_1 j_2` from {lean}`ZMod N₂ × ZMod N₁` to
{lean}`ZMod (N₁ * N₂)`, read through the canonical representatives $`j_1 < N_1` and $`j_2 < N_2`.
The pair is listed as (major, minor): $`j_2` selects one of {lean}`N₂` blocks of {lean}`N₁`
consecutive positions. -/
def cooleyTukeyInputIndex (N₁ N₂ : ℕ) (j : ZMod N₂ × ZMod N₁) : ZMod (N₁ * N₂) :=
  ((j.2.val + N₁ * j.1.val : ℕ) : ZMod (N₁ * N₂))

/-- The Cooley–Tukey output map $`(k_2, k_1) \mapsto N_2 k_1 + k_2` from {lean}`ZMod N₂ × ZMod N₁`
to {lean}`ZMod (N₁ * N₂)`, read through the canonical representatives $`k_1 < N_1` and $`k_2 < N_2`.
The pair is listed as (major, minor): $`k_2` is the residue of the frequency modulo {lean}`N₂`. -/
def cooleyTukeyOutputIndex (N₁ N₂ : ℕ) (k : ZMod N₂ × ZMod N₁) : ZMod (N₁ * N₂) :=
  ((N₂ * k.2.val + k.1.val : ℕ) : ZMod (N₁ * N₂))

/-- The Cooley–Tukey twiddle factor $`w_N^{j_1 k_2} = \exp(-2\pi i j_1 k_2 / N)` at $`(k_2, j_1)`,
where $`N = N_1 N_2`, $`k_2 < N_2` and $`j_1 < N_1` ({forward}`TauCeti.cooleyTukeyTwiddle_eq_exp`).
-/
def cooleyTukeyTwiddle (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] (p : ZMod N₂ × ZMod N₁) : ℂ :=
  ZMod.stdAddChar (-((p.2.val * p.1.val : ℕ) : ZMod (N₁ * N₂)))

variable {N₁ N₂ : ℕ}

/-- The input map sends $`(j_2, j_1)` to $`j_1 + N_1 j_2`. -/
theorem cooleyTukeyInputIndex_apply (j₂ : ZMod N₂) (j₁ : ZMod N₁) :
    cooleyTukeyInputIndex N₁ N₂ (j₂, j₁) = ((j₁.val + N₁ * j₂.val : ℕ) : ZMod (N₁ * N₂)) := by
  rw [cooleyTukeyInputIndex]

/-- The output map sends $`(k_2, k_1)` to $`N_2 k_1 + k_2`. -/
theorem cooleyTukeyOutputIndex_apply (k₂ : ZMod N₂) (k₁ : ZMod N₁) :
    cooleyTukeyOutputIndex N₁ N₂ (k₂, k₁) = ((N₂ * k₁.val + k₂.val : ℕ) : ZMod (N₁ * N₂)) := by
  rw [cooleyTukeyOutputIndex]

variable [NeZero N₁] [NeZero N₂]

/-- The twiddle factor at $`(k_2, j_1)` is the standard character modulo $`N_1 N_2` at $`-j_1 k_2`.
-/
@[simp]
theorem cooleyTukeyTwiddle_apply (k₂ : ZMod N₂) (j₁ : ZMod N₁) :
    cooleyTukeyTwiddle N₁ N₂ (k₂, j₁) =
      ZMod.stdAddChar (-((j₁.val * k₂.val : ℕ) : ZMod (N₁ * N₂))) := by
  rw [cooleyTukeyTwiddle]

/-- The twiddle factor at $`(k_2, j_1)` is $`\exp(-2\pi i j_1 k_2 / (N_1 N_2))`. -/
theorem cooleyTukeyTwiddle_eq_exp (k₂ : ZMod N₂) (j₁ : ZMod N₁) :
    cooleyTukeyTwiddle N₁ N₂ (k₂, j₁) =
      Complex.exp (-(2 * Real.pi * Complex.I * (j₁.val * k₂.val : ℕ) / (N₁ * N₂ : ℕ))) := by
  rw [cooleyTukeyTwiddle_apply, ← Int.cast_natCast, ← Int.cast_neg, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

variable (N₁ N₂) in
/-- The Cooley–Tukey input map $`(j_2, j_1) \mapsto j_1 + N_1 j_2` as an equivalence
{lean}`ZMod N₂ × ZMod N₁ ≃ ZMod (N₁ * N₂)` ({forward}`TauCeti.coe_cooleyTukeyInputEquiv`). -/
def cooleyTukeyInputEquiv : ZMod N₂ × ZMod N₁ ≃ ZMod (N₁ * N₂) :=
  (Equiv.prodComm _ _).trans (zmodAddMulEquiv N₁ N₂)

variable (N₁ N₂) in
/-- The Cooley–Tukey output map $`(k_2, k_1) \mapsto N_2 k_1 + k_2` as an equivalence
{lean}`ZMod N₂ × ZMod N₁ ≃ ZMod (N₁ * N₂)` ({forward}`TauCeti.coe_cooleyTukeyOutputEquiv`). -/
def cooleyTukeyOutputEquiv : ZMod N₂ × ZMod N₁ ≃ ZMod (N₁ * N₂) :=
  (zmodAddMulEquiv N₂ N₁).trans (ZMod.ringEquivCongr (mul_comm N₂ N₁)).toEquiv

/-- The equivalence {name}`TauCeti.cooleyTukeyInputEquiv` is the input map. -/
@[simp]
theorem coe_cooleyTukeyInputEquiv :
    ⇑(cooleyTukeyInputEquiv N₁ N₂) = cooleyTukeyInputIndex N₁ N₂ := by
  ext j
  rw [cooleyTukeyInputEquiv, Equiv.trans_apply, Equiv.prodComm_apply, zmodAddMulEquiv_apply,
    Prod.fst_swap, Prod.snd_swap, cooleyTukeyInputIndex]

/-- The equivalence {name}`TauCeti.cooleyTukeyOutputEquiv` is the output map. -/
@[simp]
theorem coe_cooleyTukeyOutputEquiv :
    ⇑(cooleyTukeyOutputEquiv N₁ N₂) = cooleyTukeyOutputIndex N₁ N₂ := by
  ext k
  rw [cooleyTukeyOutputEquiv, Equiv.trans_apply, zmodAddMulEquiv_apply, RingEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe, map_natCast, cooleyTukeyOutputIndex, add_comm]

/-- The inverse of the input equivalence undoes the input map. -/
@[simp]
theorem cooleyTukeyInputEquiv_symm_cooleyTukeyInputIndex (j : ZMod N₂ × ZMod N₁) :
    (cooleyTukeyInputEquiv N₁ N₂).symm (cooleyTukeyInputIndex N₁ N₂ j) = j := by
  rw [← coe_cooleyTukeyInputEquiv, Equiv.symm_apply_apply]

/-- The input map undoes the inverse of the input equivalence. -/
@[simp]
theorem cooleyTukeyInputIndex_cooleyTukeyInputEquiv_symm (j : ZMod (N₁ * N₂)) :
    cooleyTukeyInputIndex N₁ N₂ ((cooleyTukeyInputEquiv N₁ N₂).symm j) = j := by
  rw [← coe_cooleyTukeyInputEquiv, Equiv.apply_symm_apply]

/-- The inverse of the output equivalence undoes the output map. -/
@[simp]
theorem cooleyTukeyOutputEquiv_symm_cooleyTukeyOutputIndex (k : ZMod N₂ × ZMod N₁) :
    (cooleyTukeyOutputEquiv N₁ N₂).symm (cooleyTukeyOutputIndex N₁ N₂ k) = k := by
  rw [← coe_cooleyTukeyOutputEquiv, Equiv.symm_apply_apply]

/-- The output map undoes the inverse of the output equivalence. -/
@[simp]
theorem cooleyTukeyOutputIndex_cooleyTukeyOutputEquiv_symm (k : ZMod (N₁ * N₂)) :
    cooleyTukeyOutputIndex N₁ N₂ ((cooleyTukeyOutputEquiv N₁ N₂).symm k) = k := by
  rw [← coe_cooleyTukeyOutputEquiv, Equiv.apply_symm_apply]

/-- The canonical representative of the input index of $`(j_2, j_1)` is
$`\operatorname{val}(j_1) + N_1 \cdot \operatorname{val}(j_2)`. -/
@[simp]
theorem val_cooleyTukeyInputIndex (j : ZMod N₂ × ZMod N₁) :
    (cooleyTukeyInputIndex N₁ N₂ j).val = j.2.val + N₁ * j.1.val := by
  rw [← coe_cooleyTukeyInputEquiv, cooleyTukeyInputEquiv, Equiv.trans_apply,
    val_zmodAddMulEquiv, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]

/-- The canonical representative of the output index of $`(k_2, k_1)` is
$`N_2 \cdot \operatorname{val}(k_1) + \operatorname{val}(k_2)`. -/
@[simp]
theorem val_cooleyTukeyOutputIndex (k : ZMod N₂ × ZMod N₁) :
    (cooleyTukeyOutputIndex N₁ N₂ k).val = N₂ * k.2.val + k.1.val := by
  rw [← coe_cooleyTukeyOutputEquiv, cooleyTukeyOutputEquiv, Equiv.trans_apply,
    RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ZMod.ringEquivCongr_val, val_zmodAddMulEquiv,
    add_comm]

/-- The inverse of the input map reads off the digits {lean}`(j.val / N₁, j.val % N₁)` of the
canonical representative. -/
theorem cooleyTukeyInputEquiv_symm_apply (j : ZMod (N₁ * N₂)) :
    (cooleyTukeyInputEquiv N₁ N₂).symm j =
      (((j.val / N₁ : ℕ) : ZMod N₂), ((j.val % N₁ : ℕ) : ZMod N₁)) := by
  rw [cooleyTukeyInputEquiv, Equiv.symm_trans_apply, zmodAddMulEquiv_symm_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]

/-- The inverse of the output map reads off the digits {lean}`(k.val % N₂, k.val / N₂)` of the
canonical representative. -/
theorem cooleyTukeyOutputEquiv_symm_apply (k : ZMod (N₁ * N₂)) :
    (cooleyTukeyOutputEquiv N₁ N₂).symm k =
      (((k.val % N₂ : ℕ) : ZMod N₂), ((k.val / N₂ : ℕ) : ZMod N₁)) := by
  rw [cooleyTukeyOutputEquiv, Equiv.symm_trans_apply, zmodAddMulEquiv_symm_apply,
    RingEquiv.toEquiv_eq_coe, RingEquiv.coe_coe_toEquiv_symm, ZMod.ringEquivCongr_symm,
    ZMod.ringEquivCongr_val]

/-- The input map $`(j_2, j_1) \mapsto j_1 + N_1 j_2` is a bijection onto {lean}`ZMod (N₁ * N₂)`. -/
theorem cooleyTukeyInputIndex_bijective : Bijective (cooleyTukeyInputIndex N₁ N₂) :=
  coe_cooleyTukeyInputEquiv (N₁ := N₁) (N₂ := N₂) ▸ (cooleyTukeyInputEquiv N₁ N₂).bijective

/-- The output map $`(k_2, k_1) \mapsto N_2 k_1 + k_2` is a bijection onto {lean}`ZMod (N₁ * N₂)`.
-/
theorem cooleyTukeyOutputIndex_bijective : Bijective (cooleyTukeyOutputIndex N₁ N₂) :=
  coe_cooleyTukeyOutputEquiv (N₁ := N₁) (N₂ := N₂) ▸ (cooleyTukeyOutputEquiv N₁ N₂).bijective

/-- *The Cooley–Tukey factorization of the kernel.* At the output index of $`(k_2, k_1)` and the
input index of $`(j_2, j_1)`, the entry of the Fourier matrix of length $`N_1 N_2` is
$`w_{N_1}^{j_1 k_1} \cdot w_N^{j_1 k_2} \cdot w_{N_2}^{j_2 k_2}`: the cross term $`N j_2 k_1` drops
out. -/
theorem dftMatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex (k₂ j₂ : ZMod N₂)
    (k₁ j₁ : ZMod N₁) :
    dftMatrix (N₁ * N₂) (cooleyTukeyOutputIndex N₁ N₂ (k₂, k₁))
        (cooleyTukeyInputIndex N₁ N₂ (j₂, j₁)) =
      dftMatrix N₁ k₁ j₁ * cooleyTukeyTwiddle N₁ N₂ (k₂, j₁) * dftMatrix N₂ k₂ j₂ := by
  have h₁ : ZMod.stdAddChar (-(j₁ * k₁)) =
      ZMod.stdAddChar (((N₂ * (-(j₁.val * k₁.val : ℕ) : ℤ) : ℤ)) : ZMod (N₁ * N₂)) := by
    rw [ZMod.stdAddChar_intCast_natCast_mul rfl]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  have h₂ : ZMod.stdAddChar (-(j₂ * k₂)) =
      ZMod.stdAddChar (((N₁ * (-(j₂.val * k₂.val : ℕ) : ℤ) : ℤ)) : ZMod (N₁ * N₂)) := by
    rw [ZMod.stdAddChar_intCast_natCast_mul (mul_comm N₁ N₂)]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [dftMatrix_apply, dftMatrix_apply, dftMatrix_apply, cooleyTukeyTwiddle_apply, h₁, h₂,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, cooleyTukeyOutputIndex_apply,
    cooleyTukeyInputIndex_apply]
  congr 1
  -- The cross term `N₁ N₂ j₂ k₁` vanishes modulo `N₁ N₂`.
  have hN : ((N₁ * N₂ : ℕ) : ZMod (N₁ * N₂)) = 0 := ZMod.natCast_self _
  push_cast at hN ⊢
  linear_combination (-((j₂.val : ZMod (N₁ * N₂)) * k₁.val)) * hN

/-- *The Cooley–Tukey algorithm.* The transform of length $`N_1 N_2` at the output index of
$`(k_2, k_1)` is the transform of length {lean}`N₁`, at {lean}`k₁`, of
$`j_1 \mapsto w_N^{j_1 k_2} b_{j_1}(k_2)`, where $`b_{j_1}` is the transform of length {lean}`N₂` of
the subsequence $`j_2 \mapsto a(j_1 + N_1 j_2)`. -/
theorem dft_cooleyTukeyOutputIndex {E : Type*} [AddCommGroup E] [Module ℂ E]
    (a : ZMod (N₁ * N₂) → E) (k₂ : ZMod N₂) (k₁ : ZMod N₁) :
    ZMod.dft a (cooleyTukeyOutputIndex N₁ N₂ (k₂, k₁)) =
      ZMod.dft (fun j₁ ↦ cooleyTukeyTwiddle N₁ N₂ (k₂, j₁) •
        ZMod.dft (fun j₂ ↦ a (cooleyTukeyInputIndex N₁ N₂ (j₂, j₁))) k₂) k₁ := by
  simp only [ZMod.dft_apply, Finset.smul_sum, smul_smul]
  rw [← cooleyTukeyInputIndex_bijective.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have h := dftMatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex k₂ j₂ k₁ j₁
  simp only [dftMatrix_apply] at h
  rw [h, mul_assoc]

/-- *The Cooley–Tukey factorization.* After reindexing the rows by the output map and the columns by
the input map, the Fourier matrix of length $`N_1 N_2` is
$`(\operatorname{Id}(N_2) \otimes F(N_1)) D (F(N_2) \otimes \operatorname{Id}(N_1))`, with $`D` the
diagonal matrix of twiddle factors. -/
theorem dftMatrix_submatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex :
    (dftMatrix (N₁ * N₂)).submatrix (cooleyTukeyOutputIndex N₁ N₂)
        (cooleyTukeyInputIndex N₁ N₂) =
      ((1 : Matrix (ZMod N₂) (ZMod N₂) ℂ) ⊗ₖ dftMatrix N₁) *
          diagonal (cooleyTukeyTwiddle N₁ N₂) *
        (dftMatrix N₂ ⊗ₖ (1 : Matrix (ZMod N₁) (ZMod N₁) ℂ)) := by
  ext ⟨k₂, k₁⟩ ⟨j₂, j₁⟩
  rw [submatrix_apply, dftMatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex, Matrix.mul_apply,
    Fintype.sum_eq_single (k₂, j₁)]
  · simp [mul_diagonal, kroneckerMap_apply]
  · rintro ⟨a, b⟩ hab
    simp only [mul_diagonal, kroneckerMap_apply]
    by_cases ha : k₂ = a
    · subst ha
      simp [show b ≠ j₁ from fun hb ↦ hab (by rw [hb])]
    · simp [ha]

/-- *The Cooley–Tukey splitting* of the Fourier matrix of length $`N_1 N_2`: the input map
$`(j_2, j_1) \mapsto j_1 + N_1 j_2` and the output map $`(k_2, k_1) \mapsto N_2 k_1 + k_2` are
bijections, and after these reindexings
$`F(N_1 N_2) = (\operatorname{Id}(N_2) \otimes F(N_1)) D (F(N_2) \otimes \operatorname{Id}(N_1))`
with the diagonal $`D` of twiddle factors $`w_N^{j_1 k_2}` (Plonka et al., (5.27) and (5.30)). -/
theorem dftMatrix_submatrix_cooleyTukey :
    Bijective (cooleyTukeyInputIndex N₁ N₂) ∧ Bijective (cooleyTukeyOutputIndex N₁ N₂) ∧
      (dftMatrix (N₁ * N₂)).submatrix (cooleyTukeyOutputIndex N₁ N₂)
          (cooleyTukeyInputIndex N₁ N₂) =
        ((1 : Matrix (ZMod N₂) (ZMod N₂) ℂ) ⊗ₖ dftMatrix N₁) *
            diagonal (cooleyTukeyTwiddle N₁ N₂) *
          (dftMatrix N₂ ⊗ₖ (1 : Matrix (ZMod N₁) (ZMod N₁) ℂ)) :=
  ⟨cooleyTukeyInputIndex_bijective, cooleyTukeyOutputIndex_bijective,
    dftMatrix_submatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex⟩

/-- *The Cooley–Tukey factorization* with {name}`Matrix.reindex`: reindexing the Fourier matrix of
length $`N_1 N_2` along the inverses of the output and input equivalences gives
$`(\operatorname{Id}(N_2) \otimes F(N_1)) D (F(N_2) \otimes \operatorname{Id}(N_1))`. -/
theorem reindex_dftMatrix_cooleyTukey :
    reindex (cooleyTukeyOutputEquiv N₁ N₂).symm (cooleyTukeyInputEquiv N₁ N₂).symm
        (dftMatrix (N₁ * N₂)) =
      ((1 : Matrix (ZMod N₂) (ZMod N₂) ℂ) ⊗ₖ dftMatrix N₁) *
          diagonal (cooleyTukeyTwiddle N₁ N₂) *
        (dftMatrix N₂ ⊗ₖ (1 : Matrix (ZMod N₁) (ZMod N₁) ℂ)) := by
  rw [reindex_apply, Equiv.symm_symm, Equiv.symm_symm, coe_cooleyTukeyOutputEquiv,
    coe_cooleyTukeyInputEquiv, dftMatrix_submatrix_cooleyTukeyOutputIndex_cooleyTukeyInputIndex]

end TauCeti
