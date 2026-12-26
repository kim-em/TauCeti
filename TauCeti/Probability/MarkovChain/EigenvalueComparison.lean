/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Matrix.Eigenvalues
public import TauCeti.Probability.MarkovChain.DirichletForm
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Measure.SqrtWeight
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison of the eigenvalues of two reversible chains

Let $`\kappa` be a Markov kernel on a finite state space, reversible for a finite measure $`\pi`
that charges every state, with eigenvalues $`\lambda_0 \ge \lambda_1 \ge \cdots`
({name (full := ProbabilityTheory.Kernel.transitionEigenvalues)}`Kernel.transitionEigenvalues`, one
per state). By the min–max theorem of Courant and Fischer, $`1 - \lambda_k` is the least, over the
subspaces $`V` of functions of dimension $`k + 1`, of the largest Rayleigh quotient
$`E(f) / \|f\|^2_\pi` over the nonzero $`f \in V`, where $`E` is the Dirichlet form of
$`(\kappa, \pi)` and $`\|f\|^2_\pi = \sum_x f(x)^2 \pi(x)`. The two halves of this description are
{forward (full := ProbabilityTheory.Kernel.IsReversible.exists_submodule_forall_dirichletForm_le)}`Kernel.IsReversible.exists_submodule_forall_dirichletForm_le`,
a subspace of dimension $`k + 1` on which $`E(f) \le (1 - \lambda_k) \|f\|^2_\pi`, and
{forward (full := ProbabilityTheory.Kernel.IsReversible.exists_ne_zero_mul_le_dirichletForm)}`Kernel.IsReversible.exists_ne_zero_mul_le_dirichletForm`,
which finds in every subspace of dimension at least $`k + 1` a nonzero $`f` with
$`(1 - \lambda_k) \|f\|^2_\pi \le E(f)`.

Since the subspaces do not depend on the chain, a comparison $`E' \le a E` of the Dirichlet forms of
two such chains compares their eigenvalues one by one
({forward (full := ProbabilityTheory.Kernel.one_sub_transitionEigenvalues_le)}`Kernel.one_sub_transitionEigenvalues_le`):

  $`1 - \lambda'_k \le (\max_x \pi(x) / \pi'(x)) \cdot a \cdot (1 - \lambda_k)` for every $`k`.

At $`k = 1`, $`1 - \lambda_1` and $`1 - \lambda'_1` are the spectral gaps of the two chains; the
bounds for the other $`k` feed estimates that use the whole spectrum.

## References

* D. Aldous and J. A. Fill, _Reversible Markov Chains and Random Walks on Graphs_, 2002,
  Chapter 8, (8.18), (8.22) and Corollary 8.4.
* P. Diaconis and L. Saloff-Coste, _Comparison theorems for reversible Markov chains_,
  Ann. Appl. Probab. 3 (1993), 696–730.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped Matrix InnerProductSpace

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} {π : Measure S}

variable [Fintype S] [MeasurableSingletonClass S] [IsFiniteMeasure π] [DecidableEq S]

/-- The quadratic form of the symmetrized transition matrix at $`\sqrt{\pi} \cdot f` is
$`\|f\|^2_\pi - E(f)`. -/
private theorem inner_toEuclideanLin_sqrtWeight [IsMarkovKernel κ] (hrev : κ.IsReversible π)
    (hpos : ∀ x, 0 < π.real {x}) (f : S → ℝ) :
    ⟪Matrix.toEuclideanLin (κ.symmetrizedTransitionMatrix π) (π.sqrtWeight hpos f),
        π.sqrtWeight hpos f⟫_ℝ =
      ∑ x, f x ^ 2 * π.real {x} - κ.dirichletForm π f := by
  rw [Measure.sqrtWeight_apply, Matrix.inner_toEuclideanLin_toLp_eq_dotProduct_mulVec,
    hrev.symmetrizedTransitionMatrix_mulVec_sqrt_mul,
    hrev.invariant.dirichletForm_eq_sum_sub_sum_mulVec]
  simp only [dotProduct, sq, sub_sub_cancel]
  refine Finset.sum_congr rfl fun x _ => ?_
  linear_combination (f x * (κ.transitionMatrix *ᵥ f) x) * Real.mul_self_sqrt (hpos x).le

/-- The {lean}`k`-th eigenvalue of a reversible chain is the {lean}`k`-th sorted eigenvalue of its
symmetrized transition matrix, as the eigenvalue of the associated Euclidean operator. -/
private theorem getElem_transitionEigenvalues (hrev : κ.IsReversible π) (hpos : ∀ x, 0 < π {x})
    {k : ℕ} (hk : k < κ.transitionEigenvalues.length) :
    κ.transitionEigenvalues[k] =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        hrev.isHermitian_symmetrizedTransitionMatrix).eigenvalues finrank_euclideanSpace
        ⟨k, hrev.length_transitionEigenvalues hpos ▸ hk⟩ := by
  simp only [List.getElem_of_eq (hrev.transitionEigenvalues_eq_ofFn hpos), List.getElem_ofFn,
    Matrix.IsHermitian.eigenvalues₀_eq_eigenvalues]

/-- *Courant–Fischer for a reversible chain, lower half.* For a Markov kernel reversible for a
finite measure {lean}`π` charging every state, there is a subspace of functions of dimension
$`k + 1` on which $`E(f) \le (1 - \lambda_k) \|f\|^2_\pi`, where $`\lambda_k` is the {lean}`k`-th
largest eigenvalue: the span of the eigenfunctions of $`\lambda_0, \ldots, \lambda_k`. -/
theorem IsReversible.exists_submodule_forall_dirichletForm_le [IsMarkovKernel κ]
    (hrev : κ.IsReversible π) (hpos : ∀ x, 0 < π {x}) {k : ℕ}
    (hk : k < κ.transitionEigenvalues.length) :
    ∃ V : Submodule ℝ (S → ℝ), finrank ℝ V = k + 1 ∧
      ∀ f ∈ V, κ.dirichletForm π f ≤
        (1 - κ.transitionEigenvalues[k]) * ∑ x, f x ^ 2 * π.real {x} := by
  have hp (x : S) : 0 < π.real {x} := (measureReal_pos_iff).2 (hpos x)
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hrev.isHermitian_symmetrizedTransitionMatrix
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set i : Fin (Fintype.card S) := ⟨k, hrev.length_transitionEigenvalues hpos ▸ hk⟩
  refine ⟨(b.spanIndices ↑(Finset.Iic i)).map
    ((π.sqrtWeight hp).symm : EuclideanSpace ℝ S →ₗ[ℝ] S → ℝ), ?_, fun f hf => ?_⟩
  · rw [LinearEquiv.finrank_map_eq, b.finrank_spanIndices, Fin.card_Iic]
  · rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm] at hf
    -- On the span of the eigenvectors of `λ_0, …, λ_k` the form of `A` is at least `λ_k ‖·‖²`.
    have h := hT.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
      (fun _ hj => hT.eigenvalues_antitone _ (by simpa using hj)) hf
    rw [RCLike.re_to_real, inner_toEuclideanLin_sqrtWeight hrev, Measure.norm_sqrtWeight_sq] at h
    rw [getElem_transitionEigenvalues hrev hpos]
    linarith

/-- *Courant–Fischer for a reversible chain, upper half.* For a Markov kernel reversible for a
finite measure {lean}`π` charging every state, every subspace of functions of dimension at least
$`k + 1` contains a nonzero $`f` with $`(1 - \lambda_k) \|f\|^2_\pi \le E(f)`, where $`\lambda_k` is
the {lean}`k`-th largest eigenvalue. -/
theorem IsReversible.exists_ne_zero_mul_le_dirichletForm [IsMarkovKernel κ]
    (hrev : κ.IsReversible π) (hpos : ∀ x, 0 < π {x}) {k : ℕ}
    (hk : k < κ.transitionEigenvalues.length) (V : Submodule ℝ (S → ℝ))
    (hV : k + 1 ≤ finrank ℝ V) :
    ∃ f ∈ V, f ≠ 0 ∧
      (1 - κ.transitionEigenvalues[k]) * ∑ x, f x ^ 2 * π.real {x} ≤ κ.dirichletForm π f := by
  have hp (x : S) : 0 < π.real {x} := (measureReal_pos_iff).2 (hpos x)
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hrev.isHermitian_symmetrizedTransitionMatrix
  obtain ⟨g, hgV, hg1, hg⟩ := hT.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank
    finrank_euclideanSpace ⟨k, hrev.length_transitionEigenvalues hpos ▸ hk⟩
    (V.map (π.sqrtWeight hp : (S → ℝ) →ₗ[ℝ] EuclideanSpace ℝ S))
    (by rwa [LinearEquiv.finrank_map_eq])
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hgV
  simp only [LinearEquiv.coe_toLinearMap] at hg1 hg
  have hn := π.norm_sqrtWeight_sq hp f
  rw [hg1, one_pow] at hn
  refine ⟨f, hf, fun hf0 => by simp [hf0] at hn, ?_⟩
  rw [RCLike.re_to_real, inner_toEuclideanLin_sqrtWeight hrev, ← hn] at hg
  rw [getElem_transitionEigenvalues hrev hpos, ← hn]
  linarith

/-- *Comparison of eigenvalues.* Let {lean}`κ` and {lean}`κ'` be Markov kernels reversible for
finite measures {lean}`π` and {lean}`π'` that charge every state, with eigenvalues
$`\lambda_0 \ge \lambda_1 \ge \cdots` and $`\lambda'_0 \ge \lambda'_1 \ge \cdots`, one per state
({name}`Kernel.IsReversible.length_transitionEigenvalues`). If the Dirichlet forms satisfy
$`E'(f) \le a E(f)` for every $`f`, then for every {lean}`k`,
$`1 - \lambda'_k \le (\max_x \pi(x) / \pi'(x)) \cdot a \cdot (1 - \lambda_k)`. -/
theorem one_sub_transitionEigenvalues_le [IsMarkovKernel κ] (hrev : κ.IsReversible π)
    (hpos : ∀ x, 0 < π {x}) {κ' : Kernel S S} [IsMarkovKernel κ'] {π' : Measure S}
    [IsFiniteMeasure π'] (hrev' : κ'.IsReversible π') (hpos' : ∀ x, 0 < π' {x}) {a : ℝ}
    (hE : ∀ f, κ'.dirichletForm π' f ≤ a * κ.dirichletForm π f) {k : ℕ}
    (hk : k < Fintype.card S) :
    1 - κ'.transitionEigenvalues[k]'(by rwa [hrev'.length_transitionEigenvalues hpos']) ≤
      (⨆ x, π.real {x} / π'.real {x}) * a *
        (1 - κ.transitionEigenvalues[k]'(by rwa [hrev.length_transitionEigenvalues hpos])) := by
  have hkκ : k < κ.transitionEigenvalues.length := by
    rwa [hrev.length_transitionEigenvalues hpos]
  have hkκ' : k < κ'.transitionEigenvalues.length := by
    rwa [hrev'.length_transitionEigenvalues hpos']
  set c := ⨆ x, π.real {x} / π'.real {x}
  set μ := 1 - κ.transitionEigenvalues[k]
  -- Test the eigenvalue `λ'_k` on the subspace where `E ≤ (1 - λ_k) ‖·‖²_π`.
  obtain ⟨V, hVdim, hV⟩ := hrev.exists_submodule_forall_dirichletForm_le hpos hkκ
  obtain ⟨f, hfV, hf0, hf⟩ := hrev'.exists_ne_zero_mul_le_dirichletForm hpos' hkκ' V hVdim.ge
  have hN := sum_sq_mul_measureReal_singleton_pos hpos hf0
  have hN' := sum_sq_mul_measureReal_singleton_pos hpos' hf0
  have hμ : 0 ≤ μ := by nlinarith [hV f hfV, κ.dirichletForm_nonneg π f]
  rw [← mul_le_mul_iff_of_pos_right hN']
  rcases le_or_gt 0 a with ha | ha
  · -- `‖f‖²_π ≤ c ‖f‖²_π'`, since every mass ratio is at most `c`.
    have hNc : ∑ x, f x ^ 2 * π.real {x} ≤ c * ∑ x, f x ^ 2 * π'.real {x} := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hx := π.measureReal_singleton_le_iSup_div_mul π'
        (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun y => (hpos' y).ne') x
      nlinarith [sq_nonneg (f x)]
    calc (1 - κ'.transitionEigenvalues[k]) * ∑ x, f x ^ 2 * π'.real {x}
        ≤ a * κ.dirichletForm π f := hf.trans (hE f)
      _ ≤ a * (μ * (c * ∑ x, f x ^ 2 * π'.real {x})) :=
          mul_le_mul_of_nonneg_left ((hV f hfV).trans (mul_le_mul_of_nonneg_left hNc hμ)) ha
      _ = c * a * μ * ∑ x, f x ^ 2 * π'.real {x} := by ring
  · -- For `a < 0` both Dirichlet forms vanish, and then `λ_k = 1` and `λ'_k ≥ 1`.
    obtain ⟨hE₀, hE₀'⟩ := dirichletForms_eq_zero_of_neg ha hE
    obtain ⟨g, -, hg0, hg⟩ := hrev.exists_ne_zero_mul_le_dirichletForm hpos hkκ V hVdim.ge
    have hμ0 : μ = 0 := le_antisymm (by
      rw [hE₀] at hg
      nlinarith [sum_sq_mul_measureReal_singleton_pos hpos hg0]) hμ
    rw [hE₀'] at hf
    rw [hμ0, mul_zero, zero_mul]
    exact hf

end ProbabilityTheory.Kernel
