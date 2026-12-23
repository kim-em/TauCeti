/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.AsymptoticDomain
public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
public import TauCeti.Analysis.Fourier.FourierEmbedding

import TauCeti.Analysis.Fourier.Monomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Compressions of $`C(\mathbb{T})` to polynomials in $`z` of degree $`< n`

Let $`\mathbb{T} =` {lean}`AddCircle (1 : ℝ)` with normalized Haar measure, and let
$`V_n : \mathbb{C}^n \to L^2(\mathbb{T})` be the isometry onto
$`\operatorname{span}\{z^0, \ldots, z^{n-1}\}` sending the $`j`-th basis vector to the Fourier
monomial $`z^j` ({name}`TauCeti.fourierEmbedding`). Compressing the multiplication representation
$`f \mapsto M_f` of $`C(\mathbb{T})` on $`L^2(\mathbb{T})`
({name}`TauCeti.continuousMapMultiplication`) by $`V_n` gives completely positive contractions

```
φₙ : C(𝕋) → Mₙ,   φₙ(f) = Vₙ† M_f Vₙ
```

({forward}`TauCeti.circleCompression`). Their multiplicativity defects at $`z^{-1}` separate the
2-norm and the norm: $`d_2(\varphi_n, z^{-1}) = d_2(\varphi_n, z) = 1/n`, while
$`d_{\infty}(\varphi_n, z^{-1}) = 1` for $`n \ne 0`. So $`z` lies in the asymptotic 2-norm
multiplicative domain $`D_2` of the sequence $`(\varphi_n)` but not in its asymptotic norm
multiplicative domain $`D_{\infty}`. Since $`z` generates $`C(\mathbb{T})` as a C⋆-algebra,
$`D_2 = C(\mathbb{T})`, while $`D_{\infty} \ne C(\mathbb{T})`.

## Main declarations

* {forward_lean}`TauCeti.circleCompression n`: the compression $`\varphi_n` as a completely positive
  map, {forward}`TauCeti.circleCompression_apply`: its entries are $`\langle z^i, M_f z^j \rangle`,
  {forward}`TauCeti.circleCompression_one`: it is unital, and
  {forward}`TauCeti.norm_circleCompression_le`: it is contractive.
* {forward}`TauCeti.twoNormDefect_circleCompression_fourier_neg_one`,
  {forward}`TauCeti.twoNormDefect_circleCompression_fourier_one`:
  $`d_2(\varphi_n, z^{-1}) = d_2(\varphi_n, z) = 1/n`.
* {forward}`TauCeti.normDefect_circleCompression_fourier_neg_one`:
  $`d_{\infty}(\varphi_n, z^{-1}) = 1`.
* {forward}`TauCeti.asymptoticTwoNormDomain_circleCompression_eq_top`: $`D_2 = C(\mathbb{T})`.
* {forward}`TauCeti.asymptoticNormDomain_circleCompression_ne_top`: $`D_{\infty} \ne C(\mathbb{T})`.

## References

* N. P. Brown, _Invariant means and finite representation theory of C⋆-algebras_, Mem. Amer.
  Math. Soc. 184 (2006), proof of Theorem 3.1.6, for the asymptotic multiplicative domains.
-/

public section

open MeasureTheory AddCircle Filter Topology
open scoped ENNReal InnerProductSpace ComplexOrder CStarAlgebra

namespace TauCeti

section Circle

open CompletelyPositiveMap CStarMatrix

/-- *The compression of $`C(\mathbb{T})` to $`\operatorname{span}\{z^0, \ldots, z^{n-1}\}`*: the
completely positive map $`\varphi_n : C(\mathbb{T}) \to M_n`, $`\varphi_n(f) = V^\dagger M_f V`,
where $`M_f` is multiplication by $`f` on $`L^2(\mathbb{T})` and
$`V = \operatorname{fourierEmbedding}(n)`. -/
noncomputable def circleCompression (n : ℕ) :
    C(AddCircle (1 : ℝ), ℂ) →CP CStarMatrix (Fin n) (Fin n) ℂ :=
  (CompletelyPositiveMap.ofClass
      (toEuclideanCLM (n := Fin n)).symm).comp
    ((fourierEmbedding (T := 1) n).conjAdjoint.comp
      (CompletelyPositiveMap.ofClass
        (continuousMapMultiplication (haarAddCircle (T := 1)))))

/-- The operator of $`\varphi_n(f)` on $`\mathbb{C}^n` is $`V^\dagger M_f V`. -/
@[simp]
theorem toEuclideanCLM_circleCompression (n : ℕ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    toEuclideanCLM (circleCompression n f) =
      (fourierEmbedding (T := 1) n).adjoint ∘L
        (continuousMapMultiplication haarAddCircle f ∘L fourierEmbedding n) := by
  simp [circleCompression]

/-- The entries of $`\varphi_n(f)` are the matrix coefficients $`\langle z^i, M_f z^j \rangle` of
the multiplication operator $`M_f` on the Fourier monomials. -/
theorem circleCompression_apply (n : ℕ) (f : C(AddCircle (1 : ℝ), ℂ)) (i j : Fin n) :
    circleCompression n f i j =
      ⟪AddCircle.fourierLp (T := 1) 2 (i : ℤ),
        continuousMapMultiplication haarAddCircle f (AddCircle.fourierLp (T := 1) 2 (j : ℤ))⟫_ℂ :=
            by
  rw [← inner_single_toEuclideanCLM_single (circleCompression n f) i j]
  simp [ContinuousLinearMap.adjoint_inner_right]

/-- The compressions $`\varphi_n` are unital: $`\varphi_n(1) = 1`, since $`V^\dagger V = 1`. -/
@[simp]
theorem circleCompression_one (n : ℕ) : circleCompression n 1 = 1 := by
  rw [← (EquivLike.injective toEuclideanCLM).eq_iff]
  simp [ContinuousLinearMap.one_def, LinearIsometry.adjoint_comp_self]

/-- The compressions $`\varphi_n` are contractions. -/
theorem norm_circleCompression_le (n : ℕ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    ‖circleCompression n f‖ ≤ ‖f‖ := by
  refine (CompletelyPositiveMapClass.norm_apply_le _ f).trans
    (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [← norm_toEuclideanCLM, circleCompression_one, map_one]
  exact ContinuousLinearMap.norm_id_le

/-- The operator of the multiplicativity defect
$`\varphi_n(f^\star f) - \varphi_n(f)^\star \varphi_n(f)` on $`\mathbb{C}^n` is
$`V^\dagger M_{f^\star f} V - (V^\dagger M_f V)^\dagger (V^\dagger M_f V)`. -/
private theorem toEuclideanCLM_circleCompression_defect (n : ℕ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    toEuclideanCLM (circleCompression n (star f * f) -
        star (circleCompression n f) * circleCompression n f) =
      (fourierEmbedding (T := 1) n).adjoint ∘L
          (continuousMapMultiplication haarAddCircle (star f * f) ∘L fourierEmbedding n) -
        ((fourierEmbedding (T := 1) n).adjoint ∘L
            (continuousMapMultiplication haarAddCircle f ∘L fourierEmbedding n)).adjoint ∘L
          ((fourierEmbedding (T := 1) n).adjoint ∘L
            (continuousMapMultiplication haarAddCircle f ∘L fourierEmbedding n)) := by
  simp [map_star toEuclideanCLM, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.mul_def]

/-- The diagonal entries of the defect matrix
$`\varphi_n((z^m)^\star z^m) - \varphi_n(z^m)^\star \varphi_n(z^m)`: the {lean}`i`-th one is $`1`
when $`z^{m+i}` leaves $`\operatorname{span}\{z^0, \ldots, z^{n-1}\}`, and $`0` otherwise. -/
theorem circleCompression_defect_fourier_apply_self (n : ℕ) (m : ℤ) (i : Fin n) :
    (circleCompression n (star (AddCircle.fourier m) * AddCircle.fourier m) -
        star (circleCompression n (AddCircle.fourier m)) * circleCompression n (AddCircle.fourier
            m)) i i =
      ((1 - if 0 ≤ m + i ∧ m + i < n then 1 else 0 : ℝ) : ℂ) := by
  have h : ‖(fourierEmbedding (T := 1) n).adjoint (AddCircle.fourierLp (T := 1) 2 (m + i))‖ ^ 2 =
      if 0 ≤ m + i ∧ m + i < n then 1 else 0 := by
    rw [adjoint_fourierEmbedding_fourierLp]
    split_ifs <;> simp
  have hV : fourierEmbedding (T := 1) n (EuclideanSpace.single i 1) = AddCircle.fourierLp 2 (i : ℤ)
      := by
    simp
  refine (inner_single_toEuclideanCLM_single _ i i).symm.trans ?_
  rw [toEuclideanCLM_circleCompression_defect, star_fourier_mul_fourier, map_one, ← h]
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self, hV,
    continuousMapMultiplication_fourier_fourierLp, inner_self_eq_norm_sq_to_K]
  simp [AddCircle.orthonormal_fourier.1]

private theorem twoNormDefect_circleCompression_fourier (n : ℕ) (m : ℤ) :
    (circleCompression n).twoNormDefect (AddCircle.fourier m) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (1 - if 0 ≤ m + i ∧ m + i < n then 1 else 0 : ℝ) := by
  rw [twoNormDefect_def, normalizedTrace_eq_sum]
  simp_rw [circleCompression_defect_fourier_apply_self]
  simp

/-- $`d_2(\varphi_n, z^m) = 1/n` when $`z^{m+i}` leaves
$`\operatorname{span}\{z^0, \ldots, z^{n-1}\}` for exactly one index $`i = i_0`. -/
private theorem twoNormDefect_circleCompression_fourier_eq_inv {n : ℕ} (m : ℤ) (i₀ : Fin n)
    (h : ∀ i : Fin n, (0 ≤ m + i ∧ m + i < n) ↔ i ≠ i₀) :
    (circleCompression n).twoNormDefect (AddCircle.fourier m) = (n : ℝ)⁻¹ := by
  rw [twoNormDefect_circleCompression_fourier, Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)
    fun i _ hi ↦ by simp [(h i).2 hi]]
  simp [h]

/-- *The 2-norm defect of $`\varphi_n` at $`z^{-1}` is $`1/n`*: $`d_2(\varphi_n, z^{-1}) = 1/n`. -/
theorem twoNormDefect_circleCompression_fourier_neg_one (n : ℕ) :
    (circleCompression n).twoNormDefect (AddCircle.fourier (-1)) = (n : ℝ)⁻¹ := by
  rcases n with _ | n
  · simp [twoNormDefect_circleCompression_fourier]
  · refine twoNormDefect_circleCompression_fourier_eq_inv (-1) 0 fun i ↦ ?_
    have := i.isLt
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
    omega

/-- *The 2-norm defect of $`\varphi_n` at $`z` is $`1/n`*: $`d_2(\varphi_n, z) = 1/n`. -/
theorem twoNormDefect_circleCompression_fourier_one (n : ℕ) :
    (circleCompression n).twoNormDefect (AddCircle.fourier 1) = (n : ℝ)⁻¹ := by
  rcases n with _ | n
  · simp [twoNormDefect_circleCompression_fourier]
  · refine twoNormDefect_circleCompression_fourier_eq_inv 1 (Fin.last n) fun i ↦ ?_
    have := i.isLt
    simp only [ne_eq, Fin.ext_iff, Fin.val_last]
    omega

/-- *The norm defect of $`\varphi_n` at $`z^{-1}` is $`1`* for $`n \ne 0`:
$`d_{\infty}(\varphi_n, z^{-1}) = 1`. -/
theorem normDefect_circleCompression_fourier_neg_one {n : ℕ} (hn : n ≠ 0) :
    (circleCompression n).normDefect (AddCircle.fourier (-1)) = 1 := by
  refine le_antisymm ?_ ?_
  · have h := sqrt_normDefect_le (norm_circleCompression_le n) (AddCircle.fourier (-1))
    rw [AddCircle.fourier_norm, Real.sqrt_le_one] at h
    exact h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [normDefect_def]
    refine le_trans (le_of_eq ?_) (CStarMatrix.norm_entry_le_norm (i := 0) (j := 0))
    rw [circleCompression_defect_fourier_apply_self]
    simp

/-- Every Fourier monomial $`z^m` lies in the asymptotic 2-norm multiplicative domain of the
compressions $`\varphi_n`. -/
theorem fourier_mem_asymptoticTwoNormDomain_circleCompression (m : ℤ) :
    AddCircle.fourier m ∈ asymptoticTwoNormDomain atTop circleCompression norm_circleCompression_le
        := by
  set D := asymptoticTwoNormDomain atTop circleCompression norm_circleCompression_le
  have hneg : AddCircle.fourier (T := 1) (-1) ∈ D := by
    rw [mem_asymptoticTwoNormDomain_iff, star_fourier, neg_neg]
    simp only [twoNormDefect_circleCompression_fourier_neg_one,
      twoNormDefect_circleCompression_fourier_one]
    exact ⟨tendsto_inv_atTop_nhds_zero_nat, tendsto_inv_atTop_nhds_zero_nat⟩
  have hone : AddCircle.fourier (T := 1) 1 ∈ D := by
    simpa [star_fourier] using star_mem hneg
  induction m using Int.induction_on with
  | zero => rw [← neg_add_cancel (1 : ℤ), fourier_add_eq_mul]; exact mul_mem hneg hone
  | succ k hk => rw [fourier_add_eq_mul]; exact mul_mem hk hone
  | pred k hk => rw [sub_eq_add_neg, fourier_add_eq_mul]; exact mul_mem hk hneg

/-- *The asymptotic 2-norm multiplicative domain of the compressions $`\varphi_n` is all of
$`C(\mathbb{T})`*: $`z` lies in it, and $`z` generates $`C(\mathbb{T})` as a C⋆-algebra. -/
theorem asymptoticTwoNormDomain_circleCompression_eq_top :
    asymptoticTwoNormDomain atTop circleCompression norm_circleCompression_le = ⊤ := by
  set D := asymptoticTwoNormDomain atTop circleCompression norm_circleCompression_le
  have hspan : Submodule.span ℂ (Set.range (AddCircle.fourier (T := 1))) ≤
      D.toNonUnitalSubalgebra.toSubmodule :=
    Submodule.span_le.mpr (by
      rintro _ ⟨m, rfl⟩
      exact fourier_mem_asymptoticTwoNormDomain_circleCompression m)
  have hcl := Submodule.topologicalClosure_minimal _ hspan
    (isClosed_asymptoticTwoNormDomain norm_circleCompression_le)
  rw [AddCircle.span_fourier_closure_eq_top] at hcl
  exact NonUnitalStarAlgebra.eq_top_iff.mpr fun f ↦ hcl Submodule.mem_top

/-- $`z^{-1}` does not lie in the asymptotic norm multiplicative domain of the compressions
$`\varphi_n`. -/
theorem fourier_neg_one_notMem_asymptoticNormDomain_circleCompression :
    AddCircle.fourier (-1) ∉ asymptoticNormDomain atTop circleCompression norm_circleCompression_le
        := by
  rw [mem_asymptoticNormDomain_iff]
  rintro ⟨h, -⟩
  have h1 : Tendsto (fun n ↦ (circleCompression n).normDefect (AddCircle.fourier (-1))) atTop (𝓝 1)
      :=
    tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦
      (normDefect_circleCompression_fourier_neg_one hn).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 h)

/-- *The asymptotic norm multiplicative domain of the compressions $`\varphi_n` is not all of
$`C(\mathbb{T})`*, although their asymptotic 2-norm multiplicative domain is
({name}`TauCeti.asymptoticTwoNormDomain_circleCompression_eq_top`). -/
theorem asymptoticNormDomain_circleCompression_ne_top :
    asymptoticNormDomain atTop circleCompression norm_circleCompression_le ≠ ⊤ := fun h ↦
  fourier_neg_one_notMem_asymptoticNormDomain_circleCompression
    (h ▸ NonUnitalStarAlgebra.mem_top)

end Circle

end TauCeti
