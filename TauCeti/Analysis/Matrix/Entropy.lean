/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.EReal.Basic
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import Mathlib.Data.EReal.BigOperators
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.InformationTheory.KullbackLeibler.KLFun
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import scripts.DocRoles

set_option doc.verso true

/-!
# Entropy and relative entropy of finite matrices

This file develops the entropy calculus of finite quantum systems. A state of such a system is a
_density matrix_: a positive semidefinite matrix of trace one. The matrices have entries in any
{name}`RCLike` field, the physical case being $`\mathbb{C}`.

* The _von Neumann entropy_ of $`\rho` is
  $`S(\rho) = -\operatorname{Tr} (\rho \log \rho) = \sum_i -\lambda_i \log \lambda_i`, the trace of
  the functional calculus of {name}`Real.negMulLog`; the convention $`0 \log 0 = 0` is built in.
  {forward}`Matrix.vonNeumannEntropy`.
* The _relative entropy_ (Umegaki) of $`\rho` with respect to $`\sigma` is
  $`D(\rho \| \sigma) = \operatorname{Tr} (\rho (\log \rho - \log \sigma))` when the kernel of
  $`\sigma` is contained in the kernel of $`\rho`, and {lean}`(⊤ : EReal)` otherwise. It takes
  values in {name}`EReal`, since for references $`\sigma` which are not normalized it may be
  negative. {forward}`Matrix.relativeEntropy`.

The basic inequality is *Klein's inequality*
$`\operatorname{Tr} \rho - \operatorname{Tr} \sigma \le D(\rho \| \sigma)` for positive semidefinite
$`\rho` and $`\sigma`, which gives the positivity of relative entropy between density matrices. The
trace formula {name}`Matrix.IsHermitian.trace_cfc_mul_cfc` reduces it to the scalar inequality
$`a - b \le a \log a - a \log b` between the eigenvalues $`a` of $`\rho` and $`b` of $`\sigma`,
weighted by the doubly stochastic overlaps $`\|\langle u_i, v_j \rangle\|^2` of their chosen
eigenbasis vectors. The support condition forces zero overlap for pairs with $`b = 0 < a`, where the
scalar inequality is not guaranteed. Equality holds only for $`\rho = \sigma`: every nonnegative
weighted gap summand must vanish, so nonzero overlaps between the chosen eigenbasis vectors force
equal eigenvalues, and two Hermitian matrices with this property are equal.

Klein's inequality against a product state gives the *subadditivity* of the von Neumann entropy: for
a density matrix $`\rho` of a bipartite system, indexed by $`m \times n`, with reduced density
matrices $`\rho_A = \operatorname{Tr}_2 \rho` and $`\rho_B = \operatorname{Tr}_1 \rho`,
$`S(\rho) \le S(\rho_A) + S(\rho_B)`. Since
$`\log (\sigma_A \otimes_k \sigma_B) = \log \sigma_A \otimes_k 1 + 1 \otimes_k \log \sigma_B` for
positive definite $`\sigma_A` and $`\sigma_B`, the partial traces turn
$`\operatorname{Tr} (\rho \log (\sigma_A \otimes_k \sigma_B))` into
$`\operatorname{Tr} (\rho_A \log \sigma_A) + \operatorname{Tr} (\rho_B \log \sigma_B)`. The reduced
density matrices may be singular, so we compare $`\rho` with $`\sigma_A \otimes_k \sigma_B`, where
$`\sigma_A` and $`\sigma_B` replace the zero eigenvalues of $`\rho_A` and $`\rho_B` by $`t > 0`.
This leaves $`\operatorname{Tr} (\rho_A \log \sigma_A) = -S(\rho_A)` unchanged, and the error in the
traces vanishes as $`t \to 0`.

If $`0 \le A \le B`, that is $`A` and $`B - A` are positive semidefinite, then
$`\operatorname{Tr} (A \log A) \le \operatorname{Tr} (A \log B)`, or equivalently
$`D(A \| B) \le 0`; this trace inequality is a consequence of the operator monotonicity of the
logarithm. It bounds the entropy of a sum: $`S(A + B) \le S(A) + S(B)` for positive semidefinite
$`A` and $`B`, and hence the upper mixture bound
$`S(\sum_i p_i \rho_i) \le \sum_i p_i S(\rho_i) - \sum_i p_i \log p_i` for density matrices
$`\rho_i` and a probability vector $`p`. The matching lower bound is the *concavity* of the entropy:
$`\sum_i p_i S(\rho_i) \le S(\sum_i p_i \rho_i)`. Together these mixture bounds control the entropy
of a mixture by the entropies of its components up to the Shannon entropy of the weights, as needed
for the affinity of the mean entropy of quantum spin systems.

## Main results

* {forward}`Matrix.continuousOn_vonNeumannEntropy` — the entropy is continuous on the Hermitian
  matrices;
* {forward}`Matrix.PosSemidef.tendsto_vonNeumannEntropy_add_smul_one` — the entropy is continuous
  along the regularization $`\rho + t \cdot 1`, $`t \to 0^+`, after any continuous
  positivity-preserving map;
* {forward}`Matrix.relativeEntropy_blockDiagonal` and
  {forward}`Matrix.IsHermitian.relativeEntropy_smul_smul` — the relative entropy is additive over
  the blocks of block-diagonal matrices, and
  $`D(c \cdot \rho \| c \cdot \sigma) = c D(\rho \| \sigma)` for $`c > 0`, when the references are
  positive definite;
* {forward}`Matrix.PosSemidef.re_trace_sub_trace_le_relativeEntropy` — Klein's inequality: for
  positive semidefinite $`\rho` and $`\sigma`,
  $`\operatorname{Tr} \rho - \operatorname{Tr} \sigma \le D(\rho \| \sigma)`;
* {forward}`Matrix.IsHermitian.re_trace_mul_cfc_log_sub_sub_re_trace_sub_eq_sum` — for Hermitian
  $`\rho` and $`\sigma`, the real trace identity for
  $`\operatorname{Re} \operatorname{Tr} (\rho (\log \rho - \log \sigma)) - (\operatorname{Re} \operatorname{Tr} \rho - \operatorname{Re} \operatorname{Tr} \sigma)`
  as a double sum over pairs of eigenvalues, with weights $`\|\langle u_i, v_j \rangle\|^2`. Under
  the support condition this is the relative-entropy gap
  $`D(\rho \| \sigma) - (\operatorname{Re} \operatorname{Tr} \rho - \operatorname{Re} \operatorname{Tr} \sigma)`;
* {forward}`Matrix.PosSemidef.relativeEntropy_eq_re_trace_sub_trace_iff` — for positive semidefinite
  $`\rho` and $`\sigma`, the equality case of Klein's inequality:
  $`D(\rho \| \sigma) = \operatorname{Tr} \rho - \operatorname{Tr} \sigma` only for
  $`\rho = \sigma`;
* {forward}`Matrix.PosSemidef.relativeEntropy_eq_zero_iff` — for positive semidefinite $`\rho` and
  $`\sigma` of equal trace, $`D(\rho \| \sigma) = 0` only for $`\rho = \sigma`;
* {forward}`Matrix.PosSemidef.relativeEntropy_nonneg` — positivity of the relative entropy of two
  positive semidefinite matrices of equal trace, in particular of two density matrices;
* {forward}`Matrix.PosSemidef.vonNeumannEntropy_nonneg` and
  {forward}`Matrix.PosSemidef.vonNeumannEntropy_le_log_card` —
  $`0 \le S(\rho) \le \log(\operatorname{card} n)` for a density matrix $`\rho`;
* {forward}`Matrix.PosSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft` —
  subadditivity, $`S(\rho) \le S(\operatorname{Tr}_2 \rho) + S(\operatorname{Tr}_1 \rho)` for a
  density matrix $`\rho` of a bipartite system;
* {forward}`Matrix.IsHermitian.relativeEntropy_one_kronecker_partialTraceLeft` —
  $`D(\rho \| 1 \otimes_k \operatorname{Tr}_1 \rho) = -S(\rho) + S(\operatorname{Tr}_1 \rho)` when
  $`\operatorname{Tr}_1 \rho` is positive definite;
* {forward}`Matrix.PosSemidef.re_trace_mul_cfc_log_le` and
  {forward}`Matrix.PosSemidef.relativeEntropy_nonpos` — if $`0 \le A \le B`, then
  $`\operatorname{Tr} (A \log A) \le \operatorname{Tr} (A \log B)` and $`D(A \| B) \le 0`;
* {forward}`Matrix.concaveOn_vonNeumannEntropy` and {forward}`Matrix.sum_mul_vonNeumannEntropy_le` —
  concavity, $`\sum_i p_i S(\rho_i) \le S(\sum_i p_i \rho_i)`;
* {forward}`Matrix.vonNeumannEntropy_sum_smul_le` — the upper mixture bound
  $`S(\sum_i p_i \rho_i) \le \sum_i (p_i S(\rho_i) - p_i \log p_i \cdot \operatorname{Tr} \rho_i)`.

## References

* M. A. Nielsen, I. L. Chuang, _Quantum Computation and Quantum Information_, Cambridge
  University Press (2000), Section 11.3 (von Neumann entropy, quantum relative entropy, Klein's
  inequality, subadditivity, concavity and the upper mixture bound).
* E. A. Carlen, _Trace inequalities and quantum entropy: an introductory course_, Contemporary
  Mathematics 529 (2010), Section 2 (Klein's inequality).
* O. Bratteli, D. W. Robinson, _Operator Algebras and Quantum Statistical Mechanics 2_, second
  edition, Springer (1997), Section 6.2 (the entropy of quantum spin systems).
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexOrder Kronecker

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Von Neumann entropy -/

/-- The _von Neumann entropy_ $`S(\rho) = -\operatorname{Tr} (\rho \log \rho)` of a matrix
{lean}`ρ`: the real part of the trace of the functional calculus of $`x \mapsto -x \log x`, so that
$`0 \log 0 = 0`. It is the entropy of a quantum state when {lean}`ρ` is a density matrix. The
functional calculus of a non-Hermitian matrix is zero, so then $`S(\rho) = 0`. -/
def vonNeumannEntropy (ρ : Matrix n n 𝕜) : ℝ :=
  RCLike.re (cfc Real.negMulLog ρ).trace

/-- The defining equation of the von Neumann entropy, valid for every matrix {lean}`ρ`. -/
theorem vonNeumannEntropy_def (ρ : Matrix n n 𝕜) :
    ρ.vonNeumannEntropy = RCLike.re (cfc Real.negMulLog ρ).trace := by
  rw [vonNeumannEntropy]

@[simp]
theorem vonNeumannEntropy_zero : (0 : Matrix n n 𝕜).vonNeumannEntropy = 0 := by
  simp [vonNeumannEntropy_def, cfc_apply_zero]

@[simp]
theorem vonNeumannEntropy_one : (1 : Matrix n n 𝕜).vonNeumannEntropy = 0 := by
  simp [vonNeumannEntropy_def, cfc_apply_one]

/-- The von Neumann entropy is continuous on the Hermitian matrices. -/
theorem continuousOn_vonNeumannEntropy :
    ContinuousOn (vonNeumannEntropy : Matrix n n 𝕜 → ℝ) {A | A.IsHermitian} := by
  simp_rw [funext vonNeumannEntropy_def]
  exact (RCLike.continuous_re.comp (continuous_id.matrix_trace)).comp_continuousOn
    (TauCeti.continuousOn_matrix_cfc Real.continuous_negMulLog)

/-- Along the regularization $`\rho + t \cdot 1`, $`t \to 0^+`, of a positive semidefinite
{lean}`ρ`, the entropy of the image under a continuous positivity-preserving map {lean}`L` converges
to that of {lean}`L ρ`. -/
theorem PosSemidef.tendsto_vonNeumannEntropy_add_smul_one {ι : Type*} [DecidableEq ι]
    {ρ : Matrix ι ι 𝕜} (hρ : ρ.PosSemidef) {L : Matrix ι ι 𝕜 → Matrix n n 𝕜} (hL : Continuous L)
    (hLpsd : ∀ τ : Matrix ι ι 𝕜, τ.PosSemidef → (L τ).PosSemidef) :
    Tendsto (fun t : ℝ ↦ (L (ρ + t • 1)).vonNeumannEntropy) (𝓝[>] 0)
      (𝓝 (L ρ).vonNeumannEntropy) := by
  have hγ : Continuous fun t : ℝ ↦ ρ + t • (1 : Matrix ι ι 𝕜) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h := (continuousOn_vonNeumannEntropy.comp (hL.comp hγ).continuousOn
    fun t ht ↦ (hLpsd _ (hρ.add (PosSemidef.one.smul ht))).1).continuousWithinAt
    (Set.self_mem_Ici (a := (0 : ℝ)))
  simpa [Function.comp_def] using h.tendsto.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)

variable {ρ σ : Matrix n n 𝕜}

/-- The von Neumann entropy of a Hermitian matrix is $`\sum_i -\lambda_i \log \lambda_i` over its
eigenvalues. -/
theorem IsHermitian.vonNeumannEntropy_eq_sum_negMulLog (hρ : ρ.IsHermitian) :
    ρ.vonNeumannEntropy = ∑ i, Real.negMulLog (hρ.eigenvalues i) := by
  simp only [vonNeumannEntropy, hρ.trace_cfc, map_sum, RCLike.ofReal_re]

/-- The von Neumann entropy of a Hermitian matrix is $`-\operatorname{Tr} (\rho \log \rho)`. -/
theorem IsHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log (hρ : ρ.IsHermitian) :
    ρ.vonNeumannEntropy = -RCLike.re (ρ * cfc Real.log ρ).trace := by
  rw [vonNeumannEntropy, Real.negMulLog_eq_neg, cfc_neg, trace_neg, map_neg, ← hρ.mul_cfc]

/-- The von Neumann entropy of a positive semidefinite matrix of trace at most one is
nonnegative. -/
theorem PosSemidef.vonNeumannEntropy_nonneg (hρ : ρ.PosSemidef) (htr : RCLike.re ρ.trace ≤ 1) :
    0 ≤ ρ.vonNeumannEntropy := by
  have hsum : ∑ i, hρ.1.eigenvalues i ≤ 1 := by
    simpa [hρ.1.trace_eq_sum_eigenvalues] using htr
  rw [hρ.1.vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_nonneg fun i _ ↦ Real.negMulLog_nonneg (hρ.eigenvalues_nonneg i) ?_
  exact (Finset.single_le_sum (fun j _ ↦ hρ.eigenvalues_nonneg j) (Finset.mem_univ i)).trans hsum

/-! ### Relative entropy -/

open Classical in
/-- The _relative entropy_ (Umegaki)
$`D(\rho \| \sigma) = \operatorname{Tr} (\rho (\log \rho - \log \sigma))` of a matrix {lean}`ρ` with
respect to {lean}`σ`. It is finite exactly when the support condition holds, that is, when the
kernel of {lean}`σ` is contained in the kernel of {lean}`ρ`; otherwise it is {lean}`(⊤ : EReal)`.
For density matrices it is the quantum analogue of the Kullback–Leibler divergence, and it is
nonnegative, {forward}`Matrix.PosSemidef.relativeEntropy_nonneg`. -/
def relativeEntropy (ρ σ : Matrix n n 𝕜) : EReal :=
  if LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin then
    (RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace : EReal)
  else ⊤

/-- Under the support condition the relative entropy is the real number
$`\operatorname{Tr}(\rho(\log \rho - \log \sigma))`. -/
theorem relativeEntropy_of_ker_le (h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    relativeEntropy ρ σ = (RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace : EReal) := by
  classical
  simp only [relativeEntropy, h, ite_true]

/-- Without the support condition the relative entropy is {lean}`(⊤ : EReal)`. -/
theorem relativeEntropy_of_not_ker_le
    (h : ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) : relativeEntropy ρ σ = ⊤ := by
  classical
  simp only [relativeEntropy, h, ite_false]

/-- The relative entropy is either finite or positive infinity. -/
@[simp]
theorem relativeEntropy_ne_bot (ρ σ : Matrix n n 𝕜) : relativeEntropy ρ σ ≠ ⊥ := by
  unfold relativeEntropy
  split
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

/-- The relative entropy is infinite exactly when the support condition fails. -/
@[simp]
theorem relativeEntropy_eq_top_iff :
    relativeEntropy ρ σ = ⊤ ↔ ¬LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  refine ⟨fun h hle ↦ ?_, relativeEntropy_of_not_ker_le⟩
  rw [relativeEntropy_of_ker_le hle] at h
  exact EReal.coe_ne_top _ h

@[simp]
theorem relativeEntropy_self (ρ : Matrix n n 𝕜) : relativeEntropy ρ ρ = 0 := by
  simp [relativeEntropy_of_ker_le le_rfl]

@[simp]
theorem relativeEntropy_zero_left (σ : Matrix n n 𝕜) : relativeEntropy 0 σ = 0 := by
  rw [relativeEntropy_of_ker_le fun v _ ↦ by simp]
  simp

omit [DecidableEq n] in
/-- A positive definite reference satisfies the support condition for every {lean}`ρ`: its kernel is
trivial. -/
theorem PosDef.ker_mulVecLin_le (hσ : σ.PosDef) (ρ : Matrix n n 𝕜) :
    LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  rw [LinearMap.ker_eq_bot.mpr (by exact hσ.mulVec_injective)]
  exact bot_le

/-- The relative entropy with respect to a positive definite reference is always finite: the
support condition holds for every {lean}`ρ`. -/
theorem relativeEntropy_of_posDef (hσ : σ.PosDef) :
    relativeEntropy ρ σ = (RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace : EReal) :=
  relativeEntropy_of_ker_le (hσ.ker_mulVecLin_le ρ)

/-- Under the support condition,
$`D(\rho \| \sigma) = -S(\rho) - \operatorname{Tr} (\rho \log \sigma)`. -/
theorem IsHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub (hρ : ρ.IsHermitian)
    (h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    relativeEntropy ρ σ =
      ((-ρ.vonNeumannEntropy - RCLike.re (ρ * cfc Real.log σ).trace : ℝ) : EReal) := by
  rw [relativeEntropy_of_ker_le h, hρ.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, mul_sub,
    trace_sub, map_sub, neg_neg]

/-- The relative entropy with respect to a nonzero real multiple $`c \cdot 1` of the identity is
$`D(\rho \| c \cdot 1) = -S(\rho) - \log c \cdot \operatorname{Tr} \rho`. -/
theorem IsHermitian.relativeEntropy_smul_one (hρ : ρ.IsHermitian) {c : ℝ} (hc : c ≠ 0) :
    relativeEntropy ρ (c • 1 : Matrix n n 𝕜) =
      ((-ρ.vonNeumannEntropy - Real.log c * RCLike.re ρ.trace : ℝ) : EReal) := by
  have hker : LinearMap.ker (c • 1 : Matrix n n 𝕜).mulVecLin ≤ LinearMap.ker ρ.mulVecLin :=
    fun v hv ↦ by simp_all
  rw [hρ.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, ← Algebra.algebraMap_eq_smul_one,
    cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  simp [RCLike.smul_re]

/-- The relative entropy is *additive over blocks*: for Hermitian $`\rho k` and positive definite
$`\sigma k`,
$`D(\operatorname{blockDiagonal}(\rho) \| \operatorname{blockDiagonal}(\sigma)) = \sum_k D(\rho(k) \| \sigma(k))`.
-/
theorem relativeEntropy_blockDiagonal {o : Type*} [Fintype o] [DecidableEq o]
    {ρ σ : o → Matrix n n 𝕜} (hρ : ∀ k, (ρ k).IsHermitian) (hσ : ∀ k, (σ k).PosDef) :
    relativeEntropy (blockDiagonal ρ) (blockDiagonal σ) = ∑ k, relativeEntropy (ρ k) (σ k) := by
  simp only [relativeEntropy_of_posDef (posDef_blockDiagonal_iff.2 hσ),
    relativeEntropy_of_posDef (hσ _), cfc_blockDiagonal hρ, cfc_blockDiagonal fun k ↦ (hσ k).1,
    ← blockDiagonal_sub, ← blockDiagonal_mul, trace_blockDiagonal, map_sum, EReal.coe_finsetSum,
    Pi.sub_apply]

/-- The relative entropy is *positively homogeneous*:
$`D(c \cdot \rho \| c \cdot \sigma) = c D(\rho \| \sigma)` for Hermitian {lean}`ρ`, positive
definite {lean}`σ` and $`c > 0`. -/
theorem IsHermitian.relativeEntropy_smul_smul (hρ : ρ.IsHermitian) (hσ : σ.PosDef) {c : ℝ}
    (hc : 0 < c) : relativeEntropy (c • ρ) (c • σ) = c * relativeEntropy ρ σ := by
  rw [relativeEntropy_of_posDef (hσ.smul hc), relativeEntropy_of_posDef hσ, hσ.cfc_log_smul hc,
    ← EReal.coe_mul, EReal.coe_eq_coe_iff]
  -- `ρ log (c ρ) = log c • ρ + ρ log ρ`, since `x log (c x) = x log c + x log x` for all real `x`.
  have hlog : ρ * cfc Real.log (c • ρ) = Real.log c • ρ + ρ * cfc Real.log ρ := by
    rw [← cfc_comp_smul c Real.log ρ ((ρ.finite_real_spectrum.image _).continuousOn _)
      hρ.isSelfAdjoint, hρ.mul_cfc, hρ.mul_cfc,
      ← cfc_const_mul_id (R := ℝ) (Real.log c) ρ hρ.isSelfAdjoint,
      ← cfc_add (hf := ρ.finite_real_spectrum.continuousOn _)
        (hg := ρ.finite_real_spectrum.continuousOn _)]
    refine cfc_congr fun x _ ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [smul_eq_mul, Real.log_mul hc.ne' hx]
      ring
  have h : c • ρ * (cfc Real.log (c • ρ) - (Real.log c • 1 + cfc Real.log σ)) =
      c • (ρ * (cfc Real.log ρ - cfc Real.log σ)) := by
    rw [smul_mul_assoc, mul_sub, hlog]
    congr 1
    simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
    abel
  rw [h, trace_smul, RCLike.smul_re]

/-- The logarithmic trace difference, with matrix logarithms defined by
{lean}`(cfc Real.log : Matrix n n 𝕜 → Matrix n n 𝕜)`, as a double sum over the chosen eigenpairs of
two Hermitian matrices, weighted by the squared overlaps of their eigenvectors. Here
{lean}`Real.log 0 = 0`, and {forward_lean}`Real.log x = Real.log |x|` for negative $`x`. -/
theorem IsHermitian.re_trace_mul_cfc_log_sub_eq_sum (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) :
    RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace =
      ∑ i, ∑ j, (hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
          hρ.eigenvalues i * Real.log (hσ.eigenvalues j)) *
        ‖⟪hρ.eigenvectorBasis i, hσ.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
  have hD : ρ * (cfc Real.log ρ - cfc Real.log σ) =
      cfc (fun x ↦ x * Real.log x) ρ * cfc (fun _ : ℝ ↦ (1 : ℝ)) σ -
        cfc (fun x : ℝ ↦ x) ρ * cfc Real.log σ := by
    rw [mul_sub, hρ.mul_cfc, cfc_const_one ℝ σ hσ.isSelfAdjoint, mul_one,
      cfc_id' ℝ ρ hρ.isSelfAdjoint]
  rw [hD]
  simp only [trace_sub, map_sub, hρ.re_trace_cfc_mul_cfc hσ, mul_one,
    ← Finset.sum_sub_distrib, sub_mul]

/-- A logarithmic trace difference as a double sum over the chosen eigenpairs: with eigenpairs
$`(a_i, u_i)` of {lean}`ρ` and $`(b_j, v_j)` of {lean}`σ`,
$`\operatorname{re} \operatorname{Tr} (\rho (\log \rho - \log \sigma)) - (\operatorname{re} \operatorname{Tr} \rho - \operatorname{re} \operatorname{Tr} \sigma)`
is $`\sum_{i,j} (a_i \log a_i - a_i \log b_j - (a_i - b_j)) \|\langle u_i, v_j \rangle\|^2`. Matrix
logarithms are {lean}`(cfc Real.log : Matrix n n 𝕜 → Matrix n n 𝕜)`, with {lean}`Real.log 0 = 0` and
{forward_lean}`Real.log x = Real.log |x|` for negative $`x`. For positive semidefinite {lean}`ρ` and
{lean}`σ` satisfying the support condition
{lean}`LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin`, this is the relative-entropy gap in
Klein's inequality, viewed in {name}`EReal`. -/
theorem IsHermitian.re_trace_mul_cfc_log_sub_sub_re_trace_sub_eq_sum (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) :
    RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace -
        (RCLike.re ρ.trace - RCLike.re σ.trace) =
      ∑ i, ∑ j, (hρ.eigenvalues i * Real.log (hρ.eigenvalues i) -
          hρ.eigenvalues i * Real.log (hσ.eigenvalues j) -
            (hρ.eigenvalues i - hσ.eigenvalues j)) *
        ‖⟪hρ.eigenvectorBasis i, hσ.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
  have hρtr := hρ.re_trace_cfc_mul_cfc hσ (fun x ↦ x) (fun _ ↦ 1)
  have hσtr := hρ.re_trace_cfc_mul_cfc hσ (fun _ ↦ 1) (fun x ↦ x)
  rw [cfc_const_one ℝ σ hσ.isSelfAdjoint, mul_one, cfc_id' ℝ ρ hρ.isSelfAdjoint] at hρtr
  rw [cfc_const_one ℝ ρ hρ.isSelfAdjoint, one_mul, cfc_id' ℝ σ hσ.isSelfAdjoint] at hσtr
  rw [hρ.re_trace_mul_cfc_log_sub_eq_sum hσ, hρtr, hσtr]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Under the support condition, each term of the double sum
{name}`Matrix.IsHermitian.re_trace_mul_cfc_log_sub_sub_re_trace_sub_eq_sum` is nonnegative, by the
scalar Klein inequality. -/
private theorem PosSemidef.mul_log_sub_mul_log_sub_mul_nonneg (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) (i j : n) :
    0 ≤ (hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i) -
        hρ.1.eigenvalues i * Real.log (hσ.1.eigenvalues j) -
          (hρ.1.eigenvalues i - hσ.1.eigenvalues j)) *
      ‖⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
  by_cases hij : ⟪hρ.1.eigenvectorBasis i, hσ.1.eigenvectorBasis j⟫_𝕜 = 0
  · simp [hij]
  refine mul_nonneg ?_ (by positivity)
  linarith [Real.sub_le_mul_log_sub_mul_log (hρ.eigenvalues_nonneg i) (hσ.eigenvalues_nonneg j)
    (hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 h hij)]

/-- *Klein's inequality for the relative entropy.* For positive semidefinite {lean}`ρ` and
{lean}`σ`, $`\operatorname{Tr} \rho - \operatorname{Tr} \sigma \le D(\rho \| \sigma)`. -/
theorem PosSemidef.re_trace_sub_trace_le_relativeEntropy (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    ((RCLike.re (ρ.trace - σ.trace) : ℝ) : EReal) ≤ relativeEntropy ρ σ := by
  by_cases h : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  swap
  · rw [relativeEntropy_of_not_ker_le h]
    exact le_top
  rw [relativeEntropy_of_ker_le h, EReal.coe_le_coe_iff, ← sub_nonneg, map_sub,
    hρ.1.re_trace_mul_cfc_log_sub_sub_re_trace_sub_eq_sum hσ.1]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    hρ.mul_log_sub_mul_log_sub_mul_nonneg hσ h i j

/-- *Positivity of relative entropy.* For positive semidefinite {lean}`ρ` and {lean}`σ` of equal
trace, in particular for two density matrices, $`0 \le D(\rho \| \sigma)`. -/
theorem PosSemidef.relativeEntropy_nonneg (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (htr : ρ.trace = σ.trace) : 0 ≤ relativeEntropy ρ σ := by
  simpa [htr] using hρ.re_trace_sub_trace_le_relativeEntropy hσ

/-- *The equality case of Klein's inequality.* For positive semidefinite {lean}`ρ` and {lean}`σ`,
$`D(\rho \| \sigma) = \operatorname{Tr} \rho - \operatorname{Tr} \sigma` only for $`\rho = \sigma`.
-/
@[simp]
theorem PosSemidef.relativeEntropy_eq_re_trace_sub_trace_iff (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    relativeEntropy ρ σ = (RCLike.re ρ.trace : EReal) - (RCLike.re σ.trace : EReal) ↔ ρ = σ := by
  rw [← EReal.coe_sub]
  refine ⟨fun heq ↦ ?_, fun h ↦ by simp [h]⟩
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    by_contra h
    exact EReal.coe_ne_top _ (heq.symm.trans (relativeEntropy_of_not_ker_le h))
  rw [relativeEntropy_of_ker_le hker, EReal.coe_eq_coe_iff] at heq
  have hsum := hρ.1.re_trace_mul_cfc_log_sub_sub_re_trace_sub_eq_sum hσ.1
  rw [heq, sub_self, eq_comm] at hsum
  -- A sum of nonnegative terms vanishes only if every term does.
  have hterm := hρ.mul_log_sub_mul_log_sub_mul_nonneg hσ hker
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm i j] at hsum
  refine hρ.1.eq_of_forall_inner_ne_zero_imp_eigenvalues_eq hσ.1 fun i j hij ↦ ?_
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm i j).1 (hsum i
    (Finset.mem_univ _)) j (Finset.mem_univ _)
  rw [mul_eq_zero, or_iff_left (by simpa using hij)] at hzero
  rcases (hσ.eigenvalues_nonneg j).eq_or_lt with hb | hb
  · rw [← hb, hρ.1.eigenvalues_eq_zero_of_inner_ne_zero hσ.1 hker hij hb.symm]
  -- The vanishing term is `b klFun (a / b)`, and `klFun` vanishes on `[0, ∞)` only at `1`.
  have hkl : hσ.1.eigenvalues j * InformationTheory.klFun
      (hρ.1.eigenvalues i / hσ.1.eigenvalues j) = 0 := by
    rw [TauCeti.mul_klFun_div hb.ne']
    linarith
  rwa [mul_eq_zero, or_iff_right hb.ne',
    InformationTheory.klFun_eq_zero_iff (div_nonneg (hρ.eigenvalues_nonneg i) hb.le),
    div_eq_one_iff_eq hb.ne'] at hkl

/-- *The equality case of the positivity of relative entropy.* For positive semidefinite {lean}`ρ`
and {lean}`σ` of equal trace, in particular for two density matrices, $`D(\rho \| \sigma) = 0` only
for $`\rho = \sigma`. -/
@[simp]
theorem PosSemidef.relativeEntropy_eq_zero_iff (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (htr : ρ.trace = σ.trace) : relativeEntropy ρ σ = 0 ↔ ρ = σ := by
  rw [← hρ.relativeEntropy_eq_re_trace_sub_trace_iff hσ, htr, ← EReal.coe_sub, sub_self,
    EReal.coe_zero]

/-- The von Neumann entropy of a density matrix is at most $`\log(\operatorname{card} n)`, the
entropy of the maximally mixed state $`(\operatorname{card} n)^{-1} \cdot 1`. -/
theorem PosSemidef.vonNeumannEntropy_le_log_card (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ρ.vonNeumannEntropy ≤ Real.log (Fintype.card n) := by
  have : Nonempty n := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    simp [trace] at htr
  have hn : 0 < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
  set c : ℝ := (Fintype.card n : ℝ)⁻¹
  have hσ : (c • 1 : Matrix n n 𝕜).PosDef := PosDef.one.smul (inv_pos.mpr hn)
  have hσtr : (c • 1 : Matrix n n 𝕜).trace = 1 := by
    rw [trace_smul, trace_one, RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_natCast,
      ← RCLike.ofReal_mul, inv_mul_cancel₀ hn.ne', RCLike.ofReal_one]
  have hnonneg := hρ.relativeEntropy_nonneg hσ.posSemidef (htr.trans hσtr.symm)
  rw [hρ.1.relativeEntropy_smul_one (inv_ne_zero hn.ne'), htr, RCLike.one_re, mul_one,
    Real.log_inv, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hnonneg
  linarith

/-! ### Subadditivity -/

/-- Replacing the zero eigenvalues of a positive semidefinite {lean}`P` by $`t > 0` gives a positive
definite $`\sigma` with $`\operatorname{Tr} (P \log \sigma) = -S(P)` and
$`\operatorname{Tr} \sigma \le \operatorname{Tr} P + t \cdot \operatorname{card} n`. -/
private theorem PosSemidef.exists_posDef_regularization {P : Matrix n n 𝕜} (hP : P.PosSemidef)
    {t : ℝ} (ht : 0 < t) :
    ∃ σ : Matrix n n 𝕜, σ.PosDef ∧ RCLike.re (P * cfc Real.log σ).trace = -P.vonNeumannEntropy ∧
      ∃ r : ℝ, σ.trace = r ∧ 0 ≤ r ∧ r ≤ RCLike.re P.trace + t * Fintype.card n := by
  set g : ℝ → ℝ := fun x ↦ if x = 0 then t else x
  have hgc : ContinuousOn g (spectrum ℝ P) := P.finite_real_spectrum.continuousOn _
  have hg : ∀ x ∈ spectrum ℝ P, 0 < g x := by
    intro x hx
    rw [hP.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    by_cases h0 : hP.1.eigenvalues i = 0
    · simp [g, h0, ht]
    · simpa [g, h0] using lt_of_le_of_ne (hP.eigenvalues_nonneg i) (Ne.symm h0)
  have hgle (i : n) : g (hP.1.eigenvalues i) ≤ hP.1.eigenvalues i + t := by
    by_cases h0 : hP.1.eigenvalues i = 0 <;> simp [g, h0, ht.le]
  refine ⟨cfc g P, ?_, ?_, ∑ i, g (hP.1.eigenvalues i), by simp [hP.1.trace_cfc], ?_, ?_⟩
  · open scoped MatrixOrder in
    exact isStrictlyPositive_iff_posDef.1
      ((cfc_isStrictlyPositive_iff g P hgc hP.1.isSelfAdjoint).2 hg)
  · -- `x * log (g x) = x * log x` for every `x`, since `g` only changes the value at `0`.
    rw [← cfc_comp' Real.log g P ((P.finite_real_spectrum.image g).continuousOn _) hgc
      hP.1.isSelfAdjoint, hP.1.mul_cfc, hP.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
      hP.1.mul_cfc, neg_neg]
    congr 3
    funext x
    by_cases hx : x = 0 <;> simp [g, hx]
  · exact Finset.sum_nonneg fun i _ ↦ (hg _ (hP.1.eigenvalues_mem_spectrum_real i)).le
  · calc ∑ i, g (hP.1.eigenvalues i) ≤ ∑ i, (hP.1.eigenvalues i + t) :=
          Finset.sum_le_sum fun i _ ↦ hgle i
      _ = RCLike.re P.trace + t * Fintype.card n := by
        simp [Finset.sum_add_distrib, hP.1.trace_eq_sum_eigenvalues, mul_comm]

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- *Subadditivity of the von Neumann entropy.* For a density matrix {lean}`ρ` of a bipartite
system, indexed by $`m \times n`, the entropy is at most the sum of the entropies of its reduced
density matrices: $`S(\rho) \le S(\operatorname{Tr}_2 \rho) + S(\operatorname{Tr}_1 \rho)`. -/
theorem PosSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    ρ.vonNeumannEntropy ≤
      ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy := by
  set SA := ρ.partialTraceRight.vonNeumannEntropy
  set SB := ρ.partialTraceLeft.vonNeumannEntropy
  set a : ℝ := (Fintype.card m : ℝ)
  set b : ℝ := (Fintype.card n : ℝ)
  -- Klein's inequality against the regularized product state `σ_A ⊗ₖ σ_B` at level `t`.
  have key (t : ℝ) (ht : 0 < t) :
      ρ.vonNeumannEntropy ≤ SA + SB + ((1 + t * a) * (1 + t * b) - 1) := by
    obtain ⟨σA, hσA, hlogA, rA, htrA, -, hrA⟩ :=
      hρ.partialTraceRight.exists_posDef_regularization ht
    obtain ⟨σB, hσB, hlogB, rB, htrB, hrB0, hrB⟩ :=
      hρ.partialTraceLeft.exists_posDef_regularization ht
    have hσ := hσA.kronecker hσB
    -- The partial traces split `Tr (ρ log (σ_A ⊗ₖ σ_B))` into the two reduced terms.
    have hlog : RCLike.re (ρ * cfc Real.log (σA ⊗ₖ σB)).trace = -SA - SB := by
      rw [hσA.cfc_log_kronecker hσB, mul_add, trace_add, map_add,
        ← trace_partialTraceRight (ρ * _), partialTraceRight_mul_kronecker_one,
        ← trace_partialTraceLeft (ρ * _), partialTraceLeft_mul_one_kronecker, hlogA, hlogB]
      ring
    have htrace : RCLike.re (ρ.trace - (σA ⊗ₖ σB).trace) = 1 - rA * rB := by
      simp [trace_kronecker, htrA, htrB, htr]
    have hklein := hρ.re_trace_sub_trace_le_relativeEntropy hσ.posSemidef
    rw [hρ.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub (hσ.ker_mulVecLin_le ρ),
      EReal.coe_le_coe_iff, hlog, htrace] at hklein
    simp only [trace_partialTraceRight, trace_partialTraceLeft, htr, RCLike.one_re] at hrA hrB
    have hprod : rA * rB ≤ (1 + t * a) * (1 + t * b) :=
      mul_le_mul (by linarith) (by linarith) hrB0 (by positivity)
    linarith
  -- The error term `(1 + t a)(1 + t b) - 1` vanishes as `t → 0⁺`.
  have hlim : Tendsto (fun t : ℝ ↦ SA + SB + ((1 + t * a) * (1 + t * b) - 1)) (𝓝[>] 0)
      (𝓝 (SA + SB)) := by
    have : Continuous fun t : ℝ ↦ SA + SB + ((1 + t * a) * (1 + t * b) - 1) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- The relative entropy of a Hermitian {lean}`ρ` on a bipartite system with respect to
$`1 \otimes_k \rho_B`, where $`\rho_B = \operatorname{Tr}_1 \rho` is positive definite, is
$`D(\rho \| 1 \otimes_k \rho_B) = -S(\rho) + S(\rho_B)`. -/
theorem IsHermitian.relativeEntropy_one_kronecker_partialTraceLeft
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsHermitian) (hτ : ρ.partialTraceLeft.PosDef) :
    relativeEntropy ρ ((1 : Matrix m m 𝕜) ⊗ₖ ρ.partialTraceLeft) =
      ((-ρ.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy : ℝ) : EReal) := by
  rw [hρ.relativeEntropy_eq_neg_vonNeumannEntropy_sub
      ((PosDef.one.kronecker hτ).ker_mulVecLin_le ρ),
    cfc_one_kronecker, ← trace_partialTraceLeft, partialTraceLeft_mul_one_kronecker,
    hτ.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]
  ring_nf

/-! ### The relative entropy below the reference in the Loewner order -/

/-- *A trace inequality for the logarithm.* If {lean}`A` and $`B - A` are positive semidefinite,
that is $`0 \le A \le B`, then $`\operatorname{Tr} (A \log A) \le \operatorname{Tr} (A \log B)`. The
matrix {lean}`A` may be singular; the convention $`0 \log 0 = 0` applies. -/
theorem PosSemidef.re_trace_mul_cfc_log_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hBA : (B - A).PosSemidef) :
    RCLike.re (A * cfc Real.log A).trace ≤ RCLike.re (A * cfc Real.log B).trace := by
  have hB : B.PosSemidef := by simpa using hA.add hBA
  have hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := fun x hx ↦
    hA.mulVec_eq_zero_of_posSemidef_sub hBA hx
  rw [← sub_nonpos, ← map_sub, ← trace_sub, ← mul_sub,
    hA.1.re_trace_mul_cfc_log_sub_eq_sum hB.1]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  set a := hA.1.eigenvalues i
  set w : n → ℝ := fun j ↦ ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜‖ ^ 2
  have hw : ∑ j, w j = 1 := by
    simp only [w]
    rw [OrthonormalBasis.sum_sq_norm_inner_left, hA.1.eigenvectorBasis.orthonormal.1 i, one_pow]
  obtain ha | ha := (hA.eigenvalues_nonneg i).eq_or_lt
  · simp [a, ← ha]
  -- Bound each term by `log x ≤ x - 1`; the bounds sum to `a (a ∑ⱼ bⱼ⁻¹ wⱼ - 1)`, which is
  -- nonpositive by the inverse bound `a ⟪u, B⁻¹ u⟫ ≤ 1` for the eigenvector `u` of `a`.
  calc ∑ j, (a * Real.log a - a * Real.log (hB.1.eigenvalues j)) * w j
      ≤ ∑ j, a * (a * (hB.1.eigenvalues j)⁻¹ - 1) * w j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hij : ⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_𝕜 = 0
        · simp [w, hij]
        have hb : 0 < hB.1.eigenvalues j := (hB.eigenvalues_nonneg j).lt_of_ne fun h ↦
          ha.ne' (hA.1.eigenvalues_eq_zero_of_inner_ne_zero hB.1 hker hij h.symm)
        have key := Real.log_le_sub_one_of_pos (div_pos ha hb)
        rw [Real.log_div ha.ne' hb.ne', div_eq_mul_inv] at key
        have hw0 : 0 ≤ w j := by positivity
        nlinarith [mul_le_mul_of_nonneg_left key (mul_nonneg ha.le hw0)]
    _ = a * (a * ∑ j, (hB.1.eigenvalues j)⁻¹ * w j - ∑ j, w j) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ 0 := by
        rw [hw]
        exact mul_nonpos_of_nonneg_of_nonpos ha.le
          (by linarith [hA.eigenvalues_mul_sum_inv_mul_le_one hBA hB.1 i])

/-- *Nonpositivity of the relative entropy under Loewner domination.* If {lean}`A` and $`B - A` are
positive semidefinite, that is $`0 \le A \le B`, then $`D(A \| B) \le 0`. The support condition
holds automatically, so the relative entropy is finite. -/
theorem PosSemidef.relativeEntropy_nonpos {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hBA : (B - A).PosSemidef) : relativeEntropy A B ≤ 0 := by
  rw [relativeEntropy_of_ker_le fun x hx ↦ hA.mulVec_eq_zero_of_posSemidef_sub hBA hx, mul_sub,
    trace_sub, map_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos]
  exact hA.re_trace_mul_cfc_log_le hBA

/-! ### Concavity and mixture bounds -/

/-- Scaling a Hermitian matrix by a real number {lean}`c` scales its entropy and adds $`-c \log c`
times its trace: $`S(c \rho) = c S(\rho) - c \log c \cdot \operatorname{Tr} \rho`. -/
theorem IsHermitian.vonNeumannEntropy_smul (hρ : ρ.IsHermitian) (c : ℝ) :
    (c • ρ).vonNeumannEntropy =
      c * ρ.vonNeumannEntropy + Real.negMulLog c * RCLike.re ρ.trace := by
  rw [vonNeumannEntropy_def, ← cfc_comp_smul c Real.negMulLog ρ
    Real.continuous_negMulLog.continuousOn hρ.isSelfAdjoint, hρ.trace_cfc,
    hρ.vonNeumannEntropy_eq_sum_negMulLog, hρ.trace_eq_sum_eigenvalues]
  simp only [map_sum, RCLike.ofReal_re, smul_eq_mul, Real.negMulLog_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The von Neumann entropy is subadditive on positive semidefinite summands:
$`S(A + B) \le S(A) + S(B)`. -/
theorem PosSemidef.vonNeumannEntropy_add_le {A B : Matrix n n 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    (A + B).vonNeumannEntropy ≤ A.vonNeumannEntropy + B.vonNeumannEntropy := by
  -- Both summands lie below the sum, so `D(A ‖ A + B) ≤ 0` and `D(B ‖ A + B) ≤ 0` in trace form.
  have hlA := hA.re_trace_mul_cfc_log_le (B := A + B) (by simpa using hB)
  have hlB := hB.re_trace_mul_cfc_log_le (B := A + B) (by simpa using hA)
  rw [hA.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hB.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    (hA.1.add hB.1).vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, add_mul, trace_add, map_add]
  linarith

/-- The entropy of a finite sum of positive semidefinite matrices is at most the sum of their
entropies. -/
theorem vonNeumannEntropy_sum_le {ι : Type*} (s : Finset ι) {ρ : ι → Matrix n n 𝕜}
    (hρ : ∀ i ∈ s, (ρ i).PosSemidef) :
    (∑ i ∈ s, ρ i).vonNeumannEntropy ≤ ∑ i ∈ s, (ρ i).vonNeumannEntropy := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := posSemidef_sum s fun j hj ↦ hρ j (Finset.mem_insert_of_mem hj)
    refine ((hρ i (Finset.mem_insert_self i s)).vonNeumannEntropy_add_le hs).trans ?_
    gcongr
    exact ih fun j hj ↦ hρ j (Finset.mem_insert_of_mem hj)

/-- *Upper mixture bound for the entropy.* For positive semidefinite $`\rho_i` and weights
$`p_i \ge 0`,
$`S(\sum_i p_i \rho_i) \le \sum_i (p_i S(\rho_i) - p_i \log p_i \cdot \operatorname{Tr} \rho_i)`.
For density matrices and a probability vector {lean}`p` the error term is the Shannon entropy
$`-\sum_i p_i \log p_i` of {lean}`p`. -/
theorem vonNeumannEntropy_sum_smul_le {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    {ρ : ι → Matrix n n 𝕜} (hp : ∀ i ∈ s, 0 ≤ p i) (hρ : ∀ i ∈ s, (ρ i).PosSemidef) :
    (∑ i ∈ s, p i • ρ i).vonNeumannEntropy ≤
      ∑ i ∈ s, (p i * (ρ i).vonNeumannEntropy + Real.negMulLog (p i) * RCLike.re (ρ i).trace) :=
  (vonNeumannEntropy_sum_le s fun i hi ↦ (hρ i hi).smul (hp i hi)).trans_eq <|
    Finset.sum_congr rfl fun i hi ↦ (hρ i hi).1.vonNeumannEntropy_smul (p i)

/-- *Concavity of the von Neumann entropy* on the positive semidefinite matrices: for positive
semidefinite $`x` and $`y` and weights $`a, b \ge 0` with $`a + b = 1`,
$`a S(x) + b S(y) \le S(a x + b y)`. -/
theorem concaveOn_vonNeumannEntropy :
    ConcaveOn ℝ {ρ : Matrix n n 𝕜 | ρ.PosSemidef} vonNeumannEntropy := by
  refine ⟨fun x hx y hy a b ha hb _ ↦ (hx.smul ha).add (hy.smul hb), ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy
  obtain rfl | ha := ha.eq_or_lt
  · obtain rfl : b = 1 := by simpa using hab
    simp
  obtain rfl | hb := hb.eq_or_lt
  · obtain rfl : a = 1 := by simpa using hab
    simp
  set ρ := a • x + b • y
  have hρ : ρ.PosSemidef := (hx.smul ha.le).add (hy.smul hb.le)
  -- Klein's inequality for a summand `z` of the mixture, relative to the mixture `ρ`.
  have klein {z : Matrix n n 𝕜} (hz : z.PosSemidef) {c : ℝ} (hc : 0 < c)
      (hρz : (ρ - c • z).PosSemidef) :
      RCLike.re z.trace - RCLike.re ρ.trace ≤
        -z.vonNeumannEntropy - RCLike.re (z * cfc Real.log ρ).trace := by
    have hker : LinearMap.ker ρ.mulVecLin ≤ LinearMap.ker z.mulVecLin := fun v hv ↦ by
      have h := (hz.smul hc.le).mulVec_eq_zero_of_posSemidef_sub hρz hv
      rw [smul_mulVec, smul_eq_zero] at h
      exact h.resolve_left hc.ne'
    have h := hz.re_trace_sub_trace_le_relativeEntropy hρ
    rwa [hz.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, EReal.coe_le_coe_iff,
      map_sub] at h
  -- The weighted sum of the two Klein inequalities is `0 ≤ S(ρ) - a S(x) - b S(y)`.
  have hkx := klein hx ha (by simpa [ρ] using hy.smul hb.le)
  have hky := klein hy hb (by simpa [ρ] using hx.smul ha.le)
  have hS := hρ.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log
  have htr : RCLike.re ρ.trace = a * RCLike.re x.trace + b * RCLike.re y.trace := by
    simp [ρ, trace_add, trace_smul, RCLike.smul_re]
  have hlog : RCLike.re (ρ * cfc Real.log ρ).trace =
      a * RCLike.re (x * cfc Real.log ρ).trace + b * RCLike.re (y * cfc Real.log ρ).trace := by
    simp only [ρ, add_mul, smul_mul_assoc, trace_add, trace_smul, map_add, RCLike.smul_re]
  have hab' := congrArg (· * RCLike.re ρ.trace) hab
  simp only [smul_eq_mul, add_mul, one_mul] at hab' ⊢
  nlinarith [mul_le_mul_of_nonneg_left hkx ha.le, mul_le_mul_of_nonneg_left hky hb.le]

/-- *Lower mixture bound for the entropy*, the finite form of its concavity: for positive
semidefinite $`\rho_i` and a probability vector {lean}`p`,
$`\sum_i p_i S(\rho_i) \le S(\sum_i p_i \rho_i)`. -/
theorem sum_mul_vonNeumannEntropy_le {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    {ρ : ι → Matrix n n 𝕜} (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hρ : ∀ i ∈ s, (ρ i).PosSemidef) :
    ∑ i ∈ s, p i * (ρ i).vonNeumannEntropy ≤ (∑ i ∈ s, p i • ρ i).vonNeumannEntropy :=
  concaveOn_vonNeumannEntropy.le_map_sum (t := s) (w := p) (p := ρ) hp hp₁ hρ

end Matrix
