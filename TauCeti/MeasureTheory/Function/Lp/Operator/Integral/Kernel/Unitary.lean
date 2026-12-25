/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace
import TauCeti.Analysis.InnerProductSpace.RankOne.FiniteRank
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# The kernel unitary $`L^2(\mu \otimes \nu) \cong S_2(L^2(\nu), L^2(\mu))`

Let $`\mu` and $`\nu` be σ-finite measures, with scalars $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{C}`. The integral operator $`T_K`, that is
{forward_lean (ns := TauCeti)}`integralOperatorL2 μ ν K` of a kernel $`K \in L^2(\mu \otimes \nu)`
is Hilbert–Schmidt with $`\|T_K\|_2 = \|K\|_2`
({name}`TauCeti.hilbertSchmidtNorm_integralOperatorL2`). This file shows that every Hilbert–Schmidt
operator $`L^2(\nu) \to L^2(\mu)` arises this way, so $`K \mapsto T_K` is a unitary
$`L^2(\mu \otimes \nu) \simeq_{\ell i} S_2(L^2(\nu), L^2(\mu))` onto the Schatten class at $`p = 2`
({forward}`TauCeti.kernelUnitary`). The kernel $`k_A` of $`A \in S_2` is its inverse image
({forward}`TauCeti.SchattenClass.kernel`).

The range of the isometry $`K \mapsto T_K` is closed, and it contains every finite-rank operator:
such an operator is a finite sum $`\Sigma_i w_i \otimes u_i^*` of rank-one operators
({name}`TauCeti.exists_eq_sum_rankOne_of_rank_le`), the integral operator of the kernel
$`\sum_i w_i(x) \operatorname{conj}(u_i(y))` ({name}`TauCeti.integralOperatorL2_prodMul_star`).
Finite-rank operators are dense in $`S_2` ({name}`TauCeti.SchattenClass.dense_setOf_rank_le`), so
the range is everything. No countable basis or separability is used.

## Main declarations

* {forward}`TauCeti.schattenGauge_two_integralOperatorL2`: $`\|T_K\|_2 = \|K\|_2` for the extended
  Schatten $`2`-gauge.
* {forward}`TauCeti.integralOperatorL2S2`: $`K \mapsto T_K` as a linear isometry into
  $`S_2(L^2(\nu), L^2(\mu))`.
* {forward}`TauCeti.exists_integralOperatorL2_eq_of_rank_le`: finite-rank operators are integral
  operators of square-integrable kernels.
* {forward}`TauCeti.kernelUnitary`: the kernel unitary
  $`L^2(\mu \otimes \nu) \simeq_{\ell i}[\mathbb{k}] S_2(L^2(\nu), L^2(\mu))`.
* {forward}`TauCeti.SchattenClass.kernel`,
  {forward}`TauCeti.SchattenClass.integralOperatorL2S2_kernel`,
  {forward}`TauCeti.SchattenClass.kernel_integralOperatorL2S2`,
  {forward}`TauCeti.SchattenClass.norm_kernel`: the kernel $`k_A` of a Hilbert–Schmidt operator,
  with $`T_{k_A} = A`, $`k_{T_K} = K` and $`\|k_A\|_2 = \|A\|_2`.
* {forward}`TauCeti.SchattenClass.kernel_eq_iff`: $`k_A` is the unique $`K` with $`T_K = A`.
* {forward}`TauCeti.SchattenClass.kernel_eq_adjointKernel`: the kernel of $`A^\dagger` is the
  conjugate transpose $`k_A^\star` of the kernel of $`A`.
* {forward}`TauCeti.SchattenClass.inner_kernel`:
  $`\langle k_A, k_B \rangle = \operatorname{Tr}(A^\dagger B)`.
* {forward}`TauCeti.exists_integralOperatorL2_eq_iff`: a bounded operator $`L^2(\nu) \to L^2(\mu)`
  is the integral operator of a square-integrable kernel exactly when its Schatten $`2`-gauge is
  finite, and the kernel is then unique ({name}`TauCeti.integralOperatorL2_injective`).
* {forward}`TauCeti.not_exists_integralOperatorL2_eq_id_of_not_finiteDimensional`: when $`L^2(\mu)`
  is infinite dimensional, its identity is the integral operator of no square-integrable kernel.

## References

* G. Teschl, _Mathematical Methods in Quantum Mechanics_, 2nd ed., AMS, 2014, §6.3.
* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, revised
  edition, Academic Press, 1980, Theorem VI.23.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace TauCeti

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

/-- The extended Schatten $`2`-gauge of $`T_K` is the extended $`L^2` norm of its kernel:
$`\|T_K\|_2 = \|K\|_2`. -/
@[simp]
theorem schattenGauge_two_integralOperatorL2 (K : Lp 𝕜 2 (μ.prod ν)) :
    schattenGauge 2 (integralOperatorL2 μ ν K) = ‖K‖ₑ := by
  rw [← ofReal_norm, ← hilbertSchmidtNorm_integralOperatorL2, ← toReal_schattenGauge_two,
    ENNReal.ofReal_toReal]
  have h := OperatorGauge.mem_finiteSubmodule.1
    (integralOperatorL2_mem_finiteSubmodule_hilbertSchmidt K)
  rw [OperatorIdealFamily.operatorGauge_apply] at h
  rw [schattenGauge_two]
  exact h.ne

variable (μ ν) in
/-- *The kernel-to-operator map into $`S_2`*, a linear isometry from $`L^2(\mu \otimes \nu)` into
the Schatten class $`S_2(L^2(\nu), L^2(\mu))`. -/
def integralOperatorL2S2 : Lp 𝕜 2 (μ.prod ν) →ₗᵢ[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) where
  toFun K := ⟨integralOperatorL2 μ ν K, by
    rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply,
      schattenGauge_two_integralOperatorL2]
    exact eNorm_lt_top⟩
  map_add' K L := by ext1; simp
  map_smul' c K := by ext1; simp
  norm_map' K := by
    simp only [OperatorGauge.Carrier.norm_def, schattenOperatorGauge_apply, LinearMap.coe_mk,
      AddHom.coe_mk, schattenGauge_two_integralOperatorL2, toReal_eNorm]

@[simp]
theorem toContinuousLinearMap_integralOperatorL2S2 (K : Lp 𝕜 2 (μ.prod ν)) :
    (integralOperatorL2S2 μ ν K).toContinuousLinearMap = integralOperatorL2 μ ν K :=
  (rfl)

omit [SigmaFinite μ] in
/-- *Finite-rank operators are integral operators* of square-integrable kernels. -/
theorem exists_integralOperatorL2_eq_of_rank_le {Y : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} {k : ℕ}
    (hY : Y.rank ≤ k) : ∃ K : Lp 𝕜 2 (μ.prod ν), integralOperatorL2 μ ν K = Y := by
  obtain ⟨n, w, u, rfl⟩ := exists_eq_sum_rankOne_of_rank_le hY
  exact ⟨∑ i, prodMul (w i) (star (u i)), by simp [map_sum]⟩

/-- *Every Hilbert–Schmidt operator is an integral operator.* The isometry $`K \mapsto T_K` from
$`L^2(\mu \otimes \nu)` onto $`S_2(L^2(\nu), L^2(\mu))` is surjective. -/
theorem integralOperatorL2S2_surjective :
    Function.Surjective (integralOperatorL2S2 (𝕜 := 𝕜) μ ν) := by
  have hclosed : IsClosed (Set.range (integralOperatorL2S2 (𝕜 := 𝕜) μ ν)) :=
    (integralOperatorL2S2 μ ν).isometry.isClosedEmbedding.isClosed_range
  have hdense := (SchattenClass.dense_setOf_rank_le (𝕜 := 𝕜) 2 (E := Lp 𝕜 2 ν)
    (F := Lp 𝕜 2 μ)).mono (s₂ := Set.range (integralOperatorL2S2 (𝕜 := 𝕜) μ ν)) ?_
  · rw [← Set.range_eq_univ, ← hclosed.closure_eq, hdense.closure_eq]
  rintro Y ⟨k, hk⟩
  obtain ⟨K, hK⟩ := exists_integralOperatorL2_eq_of_rank_le hk
  exact ⟨K, OperatorGauge.Carrier.ext hK⟩

variable (𝕜 μ ν) in
/-- *The kernel unitary*
$`K \mapsto T_K : L^2(\mu \otimes \nu) \simeq_{\ell i} S_2(L^2(\nu), L^2(\mu))`. It sends the kernel
$`(x, y) \mapsto w(x) \operatorname{conj}(u(y))` to the rank-one operator $`w \otimes u^*`
({name}`TauCeti.integralOperatorL2_prodMul_star`). -/
def kernelUnitary : Lp 𝕜 2 (μ.prod ν) ≃ₗᵢ[𝕜] SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) :=
  LinearIsometryEquiv.ofSurjective (integralOperatorL2S2 μ ν) integralOperatorL2S2_surjective

@[simp]
theorem kernelUnitary_apply (K : Lp 𝕜 2 (μ.prod ν)) :
    kernelUnitary 𝕜 μ ν K = integralOperatorL2S2 μ ν K := by
  rw [kernelUnitary, LinearIsometryEquiv.coe_ofSurjective]

namespace SchattenClass

/-- The *kernel* $`k_A \in L^2(\mu \otimes \nu)` of a Hilbert–Schmidt operator
$`A \in S_2(L^2(\nu), L^2(\mu))`: the unique class with $`T_{k_A} = A`. -/
def kernel (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) : Lp 𝕜 2 (μ.prod ν) :=
  (kernelUnitary 𝕜 μ ν).symm A

@[simp]
theorem _root_.TauCeti.kernelUnitary_symm_apply (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    (kernelUnitary 𝕜 μ ν).symm A = kernel A :=
  (rfl)

/-- $`T_{k_A} = A` in $`S_2`. -/
@[simp]
theorem integralOperatorL2S2_kernel (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    integralOperatorL2S2 μ ν (kernel A) = A := by
  simpa using (kernelUnitary 𝕜 μ ν).apply_symm_apply A

/-- $`T_{k_A} = A`. -/
@[simp]
theorem integralOperatorL2_kernel (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    integralOperatorL2 μ ν (kernel A) = A.toContinuousLinearMap :=
  (toContinuousLinearMap_integralOperatorL2S2 (kernel A)).symm.trans
    (congrArg OperatorGauge.Carrier.toContinuousLinearMap (integralOperatorL2S2_kernel A))

/-- $`k_{T_K} = K`. -/
@[simp]
theorem kernel_integralOperatorL2S2 (K : Lp 𝕜 2 (μ.prod ν)) :
    kernel (integralOperatorL2S2 μ ν K) = K := by
  simpa using (kernelUnitary 𝕜 μ ν).symm_apply_apply K

/-- *Uniqueness of the kernel.* $`k_A` is the unique class {lean}`K` with $`T_K = A`. -/
theorem kernel_eq_iff {A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)} {K : Lp 𝕜 2 (μ.prod ν)} :
    kernel A = K ↔ integralOperatorL2 μ ν K = A.toContinuousLinearMap := by
  refine ⟨?_, fun h ↦ integralOperatorL2_injective ?_⟩
  · rintro rfl
    exact integralOperatorL2_kernel A
  · rw [integralOperatorL2_kernel, h]

/-- *The kernel of the adjoint.* If
{lean}`B.toContinuousLinearMap = ContinuousLinearMap.adjoint A.toContinuousLinearMap` as operators,
the kernel of {lean}`B` is the conjugate transpose of the kernel of {lean}`A`:
$`k_B(y, x) = \operatorname{conj}(k_A(x, y))`. -/
theorem kernel_eq_adjointKernel {A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)}
    {B : SchattenClass 𝕜 2 (Lp 𝕜 2 μ) (Lp 𝕜 2 ν)}
    (h : B.toContinuousLinearMap = ContinuousLinearMap.adjoint A.toContinuousLinearMap) :
    kernel B = adjointKernel (kernel A) := by
  rw [kernel_eq_iff, ← adjoint_integralOperatorL2, integralOperatorL2_kernel, h]

/-- $`\|k_A\|_2 = \|A\|_2`. -/
@[simp]
theorem norm_kernel (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) : ‖kernel A‖ = ‖A‖ :=
  (kernelUnitary 𝕜 μ ν).symm.norm_map A

@[simp]
theorem kernel_zero : kernel (0 : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) = 0 :=
  map_zero (kernelUnitary 𝕜 μ ν).symm

/-- The kernel map is linear. -/
@[simp]
theorem kernel_add (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (A + B) = kernel A + kernel B :=
  map_add (kernelUnitary 𝕜 μ ν).symm A B

/-- The kernel map is linear. -/
@[simp]
theorem kernel_smul (c : 𝕜) (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (c • A) = c • kernel A :=
  map_smul (kernelUnitary 𝕜 μ ν).symm c A

@[simp]
theorem kernel_neg (A : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) : kernel (-A) = -kernel A :=
  map_neg (kernelUnitary 𝕜 μ ν).symm A

@[simp]
theorem kernel_sub (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    kernel (A - B) = kernel A - kernel B :=
  map_sub (kernelUnitary 𝕜 μ ν).symm A B

/-- *The kernel map is injective.* Hilbert–Schmidt operators with the same kernel are equal. -/
theorem kernel_injective :
    Function.Injective (kernel : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) → _) :=
  (kernelUnitary 𝕜 μ ν).symm.injective

@[simp]
theorem kernel_inj {A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)} :
    kernel A = kernel B ↔ A = B :=
  kernel_injective.eq_iff

/-- *The Hilbert–Schmidt pairing as a kernel pairing.*
$`\langle k_A, k_B \rangle = \operatorname{Tr}(A^\dagger B)`. -/
theorem inner_kernel (A B : SchattenClass 𝕜 2 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    ⟪kernel A, kernel B⟫_𝕜 =
      (ContinuousLinearMap.adjoint A.toContinuousLinearMap ∘L B.toContinuousLinearMap).trace := by
  rw [← trace_adjoint_integralOperatorL2_comp, integralOperatorL2_kernel,
    integralOperatorL2_kernel]

end SchattenClass

/-- *Integral operators of square-integrable kernels are the Hilbert–Schmidt operators.* A bounded
operator $`L^2(\nu) \to L^2(\mu)` is $`T_K` for some $`K \in L^2(\mu \otimes \nu)` exactly when its
Schatten $`2`-gauge is finite; the kernel is then unique
({name}`TauCeti.integralOperatorL2_injective`). -/
theorem exists_integralOperatorL2_eq_iff {X : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ} :
    (∃ K : Lp 𝕜 2 (μ.prod ν), integralOperatorL2 μ ν K = X) ↔ schattenGauge 2 X < ∞ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨K, rfl⟩
    rw [schattenGauge_two_integralOperatorL2]
    exact eNorm_lt_top
  · exact ⟨SchattenClass.kernel ⟨X, by rwa [OperatorGauge.mem_finiteSubmodule,
      schattenOperatorGauge_apply]⟩, SchattenClass.integralOperatorL2_kernel _⟩

/-- *The identity of an infinite-dimensional $`L^2` has no kernel.* When $`L^2(\mu)` is infinite
dimensional, its identity has infinite Schatten $`2`-gauge, so it is the integral operator of no
square-integrable kernel. -/
theorem not_exists_integralOperatorL2_eq_id_of_not_finiteDimensional
    (h : ¬FiniteDimensional 𝕜 (Lp 𝕜 2 μ)) :
    ¬∃ K : Lp 𝕜 2 (μ.prod μ), integralOperatorL2 μ μ K = ContinuousLinearMap.id 𝕜 _ := by
  rw [exists_integralOperatorL2_eq_iff, schattenGauge_id_of_not_finiteDimensional 2 h]
  exact lt_irrefl ∞

end TauCeti
