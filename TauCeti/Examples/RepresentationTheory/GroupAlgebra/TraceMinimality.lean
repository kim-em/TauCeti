/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RepresentationTheory.GroupAlgebra.Block.Basic

set_option doc.verso true

/-!
# Trace minimality on $`\mathbb{F}_2[S_3]`

The relative trace $`\operatorname{Tr}_1^{S_3}(a) = \sum_g g a g^{-1}` has coefficient $`|C_G(c)|`
times the coefficient sum of $`a` on the class of $`c` at $`c`. As $`|C_G(1)| = 6`,
$`|C_G(\rho)| = 3` and $`|C_G(s)| = 2`, over $`\mathbb{F}_2` only the $`3`-cycles survive:
$`\operatorname{Tr}_1^{S_3}(a) = (a(\rho) + a(\rho^2)) (\rho + \rho^2)`, so
$`\operatorname{Tr}_1^{S_3}(\mathbb{F}_2[S_3]) = \mathbb{F}_2 (\rho + \rho^2)`. It contains the
block $`e_1 = \rho + \rho^2 = \operatorname{Tr}_1^{S_3}(\rho)`, of defect group $`1`, and not the
principal block $`e_0 = 1 + \rho + \rho^2`, for which
$`\operatorname{Tr}_{\langle s\rangle}^{S_3}(e_0) = 3 e_0 = e_0`. Taking maximal instead of minimal
subgroups $`P` with $`e \in \operatorname{Tr}_P^{S_3}(\mathbb{F}_2[S_3]^P)` would give $`S_3` for
both blocks.
-/

public section

namespace TauCeti.GroupAlgebraTraceMinimalityExamples

open _root_.MonoidAlgebra TauCeti.GroupAlgebraBlockExamples

/-- The subgroup $`\langle s\rangle` of order $`2` has index $`3` in {name}`S₃`. -/
theorem index_zpowers_s : (Subgroup.zpowers s).index = 3 := by
  have h := (Subgroup.zpowers s).index_mul_card
  rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide), Nat.card_perm,
    Nat.card_fin] at h
  simp only [Nat.factorial] at h
  omega

/-- $`\langle s\rangle` has index $`3` in {name}`S₃`, as a subgroup of
{lean}`(⊤ : Subgroup (Equiv.Perm (Fin 3)))`. -/
private theorem index_subgroupOf_top_zpowers_s : ((Subgroup.zpowers s).subgroupOf ⊤).index = 3 :=
  (Subgroup.zpowers s).relIndex_top_right.trans index_zpowers_s

/-- The number of $`g` with $`g^{-1} c g = h`, read in $`\mathbb{F}_2`: $`|C_G(c)|` if {lean}`h` is
conjugate to {lean}`c`, which is odd only for the $`3`-cycles. -/
private theorem card_filter_conj_eq (c h : S₃) :
    ((Finset.univ.filter fun g : S₃ => g⁻¹ * c * g = h).card : ZMod 2) =
      if (c ≠ 1 ∧ c * c * c = 1) ∧ (h ≠ 1 ∧ h * h * h = 1) then 1 else 0 := by
  revert c h
  decide +kernel

/-- The $`3`-cycles of {name}`S₃` are {name}`ρ` and $`\rho^2`. -/
private theorem filter_threeCycle_eq :
    (Finset.univ.filter fun h : S₃ => h ≠ 1 ∧ h * h * h = 1) = {ρ, ρ ^ 2} := by
  decide +kernel

/-- Over $`\mathbb{F}_2`, $`\sum_g f(g^{-1} c g) = f(\rho) + f(\rho^2)` when {lean}`c` is a
$`3`-cycle and $`0` otherwise, since $`|C_G(c)|` is odd only for the $`3`-cycles. -/
theorem sum_conj_eq (f : S₃ → ZMod 2) (c : S₃) :
    ∑ g : S₃, f (g⁻¹ * c * g) =
      (if c ≠ 1 ∧ c * c * c = 1 then 1 else 0) * (f ρ + f (ρ ^ 2)) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun g : S₃ => g⁻¹ * c * g)]
  have hfib (h : S₃) : ∑ g ∈ Finset.univ.filter (fun g : S₃ => g⁻¹ * c * g = h),
      f (g⁻¹ * c * g) =
        (if (c ≠ 1 ∧ c * c * c = 1) ∧ (h ≠ 1 ∧ h * h * h = 1) then 1 else 0) * f h := by
    rw [Finset.sum_congr rfl fun g hg => by rw [(Finset.mem_filter.1 hg).2], Finset.sum_const,
      nsmul_eq_mul, card_filter_conj_eq]
  simp_rw [hfib]
  by_cases hc : c ≠ 1 ∧ c * c * c = 1
  · have hB (h : S₃) : ((c ≠ 1 ∧ c * c * c = 1) ∧ (h ≠ 1 ∧ h * h * h = 1)) ↔
        (h ≠ 1 ∧ h * h * h = 1) := and_iff_right hc
    simp only [hB, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, filter_threeCycle_eq, Finset.sum_pair (by decide)]
    exact (ite_eq_left hc).symm
  · simp [hc]

/-- *The trace from the trivial subgroup on $`\mathbb{F}_2[S_3]`*:
$`\operatorname{Tr}_1^{S_3}(a) = (a(\rho) + a(\rho^2)) (\rho + \rho^2)`. In particular every trace
from $`1` lies in $`\mathbb{F}_2 (\rho + \rho^2)`. -/
theorem relTrace_bot_top_eq (a : conjInvariants (ZMod 2) (⊥ : Subgroup S₃)) :
    (relTrace (ZMod 2) ⊥ ⊤ a : MonoidAlgebra (ZMod 2) S₃) =
      ((a : MonoidAlgebra (ZMod 2) S₃).coeff ρ + (a : MonoidAlgebra (ZMod 2) S₃).coeff (ρ ^ 2)) •
        (of (ZMod 2) S₃ ρ + of (ZMod 2) S₃ (ρ ^ 2)) := by
  classical
  rw [relTrace_bot_apply, Fintype.sum_equiv Subgroup.topEquiv.toEquiv
    (fun g : (⊤ : Subgroup S₃) => conjRepresentation (ZMod 2) S₃ g a)
    (fun g => conjRepresentation (ZMod 2) S₃ g a) fun _ => rfl]
  refine ext (Finsupp.ext fun c => ?_)
  rw [coeff_sum, sum_apply]
  simp only [coeff_conjRepresentation, coeff_smul_apply, smul_eq_mul,
    ← coe_blockTwoS₃, coeff_blockTwoS₃]
  rw [sum_conj_eq, mul_comm]

/-- $`e_1 = \rho + \rho^2 = \operatorname{Tr}_1^{S_3}(\rho)`. -/
theorem relTrace_bot_top_of_ρ :
    (relTrace (ZMod 2) ⊥ ⊤ (conjInvariantsBotEquiv (ZMod 2) (of (ZMod 2) S₃ ρ)) :
        MonoidAlgebra (ZMod 2) S₃) =
      of (ZMod 2) S₃ ρ + of (ZMod 2) S₃ (ρ ^ 2) := by
  rw [relTrace_bot_top_eq]
  have h : (of (ZMod 2) S₃ ρ).coeff ρ + (of (ZMod 2) S₃ ρ).coeff (ρ ^ 2) = 1 := by
    simp only [of_apply, coeff_single, Finsupp.single_apply]
    decide +kernel
  rw [coe_conjInvariantsBotEquiv, h, one_smul]

/-- The principal block $`e_0 = 1 + \rho + \rho^2` is not a trace from the trivial subgroup: every
$`\operatorname{Tr}_1^{S_3}(a)` has coefficient $`0` at $`1`. -/
theorem notMem_relTraceIdeal_bot_one_add_of_ρ_add_of_ρ_sq :
    (⟨_, center_le_conjInvariants ⊤ one_add_of_ρ_add_of_ρ_sq_mem_center⟩ :
      conjInvariants (ZMod 2) (⊤ : Subgroup S₃)) ∉
        relTraceIdeal (ZMod 2) (bot_le : (⊥ : Subgroup S₃) ≤ ⊤) := by
  intro hmem
  obtain ⟨a, ha⟩ := (mem_relTraceIdeal_iff _).1 hmem
  have h := congrArg (fun x : conjInvariants (ZMod 2) (⊤ : Subgroup S₃) =>
    (x : MonoidAlgebra (ZMod 2) S₃).coeff 1) ha
  simp only [relTrace_bot_top_eq, ← coe_blockOneS₃, ← coe_blockTwoS₃, coeff_smul_apply,
    coeff_blockOneS₃, coeff_blockTwoS₃] at h
  simp at h

/-- $`\operatorname{Tr}_{\langle s\rangle}^{S_3}(e_0) = 3 e_0 = e_0`: the principal block is a trace
from a subgroup of order $`2`. -/
theorem relTrace_zpowers_s_top_one_add_of_ρ_add_of_ρ_sq :
    (relTrace (ZMod 2) (Subgroup.zpowers s) ⊤
        ⟨_, center_le_conjInvariants _ one_add_of_ρ_add_of_ρ_sq_mem_center⟩ :
        MonoidAlgebra (ZMod 2) S₃) =
      1 + of (ZMod 2) S₃ ρ + of (ZMod 2) S₃ (ρ ^ 2) := by
  rw [relTrace_apply_of_mem (center_le_conjInvariants ⊤ one_add_of_ρ_add_of_ρ_sq_mem_center),
    index_subgroupOf_top_zpowers_s, ← Nat.cast_smul_eq_nsmul (ZMod 2)]
  simp [show (3 : ZMod 2) = 1 by decide]

/-- Taking maximal instead of minimal subgroups would give `S₃` for both blocks: every element of
`𝔽₂[S₃]^{S₃}` is a trace from `S₃` itself. -/
example : relTraceIdeal (ZMod 2) (le_refl (⊤ : Subgroup S₃)) = ⊤ :=
  relTraceIdeal_self

end TauCeti.GroupAlgebraTraceMinimalityExamples
