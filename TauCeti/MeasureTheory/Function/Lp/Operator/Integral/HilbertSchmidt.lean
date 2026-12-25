/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
import TauCeti.Analysis.InnerProductSpace.L2.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# Hilbert–Schmidt integral operators of square-integrable kernels

Let $`\mu` and $`\nu` be σ-finite measures on $`\alpha` and $`\beta`, with scalars
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`. The integral operator $`T_K` =
{name}`TauCeti.integralOperatorL2` applied to $`\mu`, $`\nu`, $`K`, a continuous
$`\mathbb{k}`-linear map from $`L^2(\nu)` to $`L^2(\mu)` of a kernel $`K \in L^2(\mu \otimes \nu)`
(defined in {module}`TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2`) is Hilbert–Schmidt
with Hilbert–Schmidt norm exactly $`\|K\|_2`.

Fubini's theorem gives
$`\langle h, T_K f\rangle = \langle h \otimes \operatorname{star}(f), K\rangle` for
$`h \in L^2(\mu)` and $`f \in L^2(\nu)` ({name}`TauCeti.inner_integralOperatorL2`). For Hilbert
bases $`(a_j)` of $`L^2(\mu)` and $`(b_i)` of $`L^2(\nu)`, the tensors
$`a_j \otimes \operatorname{star}(b_i)` form a Hilbert basis of $`L^2(\mu \otimes \nu)`
({name}`HilbertBasis.prod` applied to $`(a_j)` and the conjugate basis {name}`HilbertBasis.star`),
so Parseval's identity turns the Hilbert–Schmidt energy
$`\sum_i \sum_j |\langle a_j, T_K b_i\rangle|^2` into $`\|K\|_2^2`. No countability of the bases is
needed. In particular the kernel-to-operator map is an isometric linear embedding of
$`L^2(\mu \otimes \nu)` into the Hilbert–Schmidt operators. For the rank-one kernel
$`w \otimes \operatorname{star}(u)` ({name}`TauCeti.integralOperatorL2_prodMul_star`) the norm
$`\|w\|_2 \|u\|_2` is {name}`ContinuousLinearMap.hilbertSchmidtNorm_rankOne`.

## Main declarations

* {forward}`TauCeti.hilbertSchmidtEnergy_integralOperatorL2`,
  {forward}`TauCeti.hilbertSchmidtNorm_integralOperatorL2`: the Hilbert–Schmidt energy and norm of
  $`T_K` are $`\|K\|_2^2` and $`\|K\|_2`.
* {forward}`TauCeti.integralOperatorL2_mem_finiteSubmodule_hilbertSchmidt`: $`T_K` lies in the
  Hilbert–Schmidt ideal.
* {forward}`TauCeti.integralOperatorL2_injective`: equal operators have equal kernel classes.
* {forward}`TauCeti.compKernel_add_left`, {forward}`TauCeti.compKernel_smul_left`,
  {forward}`TauCeti.compKernel_add_right`, {forward}`TauCeti.compKernel_smul_right`: the composed
  kernel is bilinear, since its integral operator is the composition of those of its factors.
* {forward}`TauCeti.hasSum_inner_integralOperatorL2_apply`: the Hilbert–Schmidt pairing
  $`\sum_j \langle T_K b_j, T_L b_j\rangle` of two integral operators is the pairing
  $`\langle K, L\rangle` of their kernels.

## Implementation notes

Only σ-finiteness of the factors is assumed, which is what {name}`HilbertBasis.prod` needs. No
standard Borel structure, separability of the $`L^2` spaces or countability of the bases is
required.

## References

* G. Teschl, _Mathematical Methods in Quantum Mechanics_, 2nd ed., AMS, 2014, §6.3,
  (6.8)–(6.13) and Lemma 6.10.
* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, revised
  edition, Academic Press, 1980, Theorem VI.23.
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Lp
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {α β 𝕜 : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β}

namespace TauCeti

/-! ### The Hilbert–Schmidt norm -/

section HilbertSchmidt

variable [SigmaFinite μ] [SigmaFinite ν]

/-- *The Hilbert–Schmidt energy of an integral operator* is the squared $`L^2` norm of its kernel,
in every Hilbert basis of the source. -/
@[simp]
theorem hilbertSchmidtEnergy_integralOperatorL2 {ι : Type*} (K : Lp 𝕜 2 (μ.prod ν))
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) :
    (integralOperatorL2 μ ν K).hilbertSchmidtEnergy b = ‖K‖ₑ ^ 2 := by
  obtain ⟨_, a, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  let e := HilbertBasis.prod a b.star
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum _ b a, ← e.tsum_eNorm_inner_sq K,
    tsum_comm, ← tsum_prod]
  refine tsum_congr fun p ↦ ?_
  rw [inner_integralOperatorL2, HilbertBasis.prod_apply, HilbertBasis.star_apply]

/-- *The Hilbert–Schmidt norm of an integral operator* is the $`L^2` norm of its kernel. -/
@[simp]
theorem hilbertSchmidtNorm_integralOperatorL2 (K : Lp 𝕜 2 (μ.prod ν)) :
    (integralOperatorL2 μ ν K).hilbertSchmidtNorm = ‖K‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_toReal_rpow _ b,
    hilbertSchmidtEnergy_integralOperatorL2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The integral operator of a square-integrable kernel lies in the Hilbert–Schmidt ideal. -/
theorem integralOperatorL2_mem_finiteSubmodule_hilbertSchmidt (K : Lp 𝕜 2 (μ.prod ν)) :
    integralOperatorL2 μ ν K ∈ ((OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge
      (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)).finiteSubmodule := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  rw [OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b,
    hilbertSchmidtEnergy_integralOperatorL2]
  exact ENNReal.pow_ne_top eNorm_ne_top

/-- *The Hilbert–Schmidt pairing of integral operators is the pairing of their kernels.* For
$`K, L \in L^2(\mu \otimes \nu)` and any Hilbert basis $`(b_j)` of $`L^2(\nu)`,
$`\sum_j \langle T_K b_j, T_L b_j\rangle = \langle K, L\rangle`. -/
theorem hasSum_inner_integralOperatorL2_apply {ι : Type*} (K L : Lp 𝕜 2 (μ.prod ν))
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) :
    HasSum (fun j ↦ ⟪integralOperatorL2 μ ν K (b j), integralOperatorL2 μ ν L (b j)⟫_𝕜)
      ⟪K, L⟫_𝕜 := by
  obtain ⟨κ, a, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  let e := HilbertBasis.prod a b.star
  have hsum : HasSum (fun p : ι × κ ↦ ⟪K, e p.swap⟫_𝕜 * ⟪e p.swap, L⟫_𝕜) ⟪K, L⟫_𝕜 :=
    (Equiv.prodComm ι κ).hasSum_iff.2 (e.hasSum_inner_mul_inner K L)
  refine hsum.prod_fiberwise fun j ↦ ?_
  convert a.hasSum_inner_mul_inner (integralOperatorL2 μ ν K (b j))
    (integralOperatorL2 μ ν L (b j)) using 2 with i
  simp only [e, Prod.swap_prod_mk, HilbertBasis.prod_apply, HilbertBasis.star_apply]
  rw [← inner_integralOperatorL2, ← inner_conj_symm K, ← inner_integralOperatorL2,
    inner_conj_symm]

/-- *Uniqueness of the kernel.* Kernels with the same integral operator are equal in
$`L^2(\mu \otimes \nu)`. -/
theorem integralOperatorL2_injective :
    Function.Injective (integralOperatorL2 μ ν : Lp 𝕜 2 (μ.prod ν) → _) := by
  intro K L h
  rw [← sub_eq_zero, ← norm_eq_zero, ← hilbertSchmidtNorm_integralOperatorL2, map_sub, h,
    sub_self, ContinuousLinearMap.hilbertSchmidtNorm_zero]

section CompKernel

variable {γ : Type*} {mγ : MeasurableSpace γ} {ρ : Measure γ} [SigmaFinite ρ]

/-- The composed kernel is additive in its first argument. -/
theorem compKernel_add_left (K₁ K₁' : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    compKernel (K₁ + K₁') K₂ = compKernel K₁ K₂ + compKernel K₁' K₂ :=
  integralOperatorL2_injective (by simp [ContinuousLinearMap.add_comp])

/-- The composed kernel is homogeneous in its first argument. -/
theorem compKernel_smul_left (c : 𝕜) (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    compKernel (c • K₁) K₂ = c • compKernel K₁ K₂ :=
  integralOperatorL2_injective (by simp [ContinuousLinearMap.smul_comp])

/-- The composed kernel is additive in its second argument. -/
theorem compKernel_add_right (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ K₂' : Lp 𝕜 2 (ν.prod ρ)) :
    compKernel K₁ (K₂ + K₂') = compKernel K₁ K₂ + compKernel K₁ K₂' :=
  integralOperatorL2_injective (by simp [ContinuousLinearMap.comp_add])

/-- The composed kernel is homogeneous in its second argument. -/
theorem compKernel_smul_right (c : 𝕜) (K₁ : Lp 𝕜 2 (μ.prod ν)) (K₂ : Lp 𝕜 2 (ν.prod ρ)) :
    compKernel K₁ (c • K₂) = c • compKernel K₁ K₂ :=
  integralOperatorL2_injective (by simp)

end CompKernel

end HilbertSchmidt

end TauCeti
