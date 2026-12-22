/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid
public import TauCeti.Algebra.TypeAHeckeAlgebra.Cocenter.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of block-multiplicative traces on the finite Hecke algebras

The elements $`\zeta_\lambda` ({name}`TauCeti.InfiniteTypeAHeckeAlgebra.cycleBlock`), for $`\lambda`
a partition of $`n`, span the cocenter of the Hecke algebra $`H_n` on $`n` strands. So every
$`x : H_n` is congruent modulo commutators to a combination
$`\sum_\lambda c(\lambda) \cdot \zeta_\lambda`, with coefficients that do not depend on any trace
({name}`TauCeti.TypeAHeckeAlgebra.exists_sub_sum_mem_commutatorSubmodule`, in
{module}`TauCeti.Algebra.TypeAHeckeAlgebra.Cocenter.Basic`). A trace $`\tau` then takes the value
$`\sum_\lambda c(\lambda) \cdot \tau(\zeta_\lambda)` on $`x`.

For a family of traces multiplicative on disjoint blocks of strands, the value on $`\zeta_\lambda`
is the product of the values on the cycle words $`\zeta_{\lambda_i}`. Hence convergence on the cycle
words implies convergence everywhere: if block-multiplicative traces $`\varphi a` on the finite
Hecke algebras have cycle values tending to those of a block-multiplicative trace $`\psi`, then
$`\varphi a x` tends to $`\psi x` for every $`x` on any number of strands
({forward}`TauCeti.TypeAHeckeAlgebra.tendsto_apply_of_tendsto_cycleWord`). This is the topological
form of {name}`TauCeti.TypeAHeckeAlgebra.trace_eq_of_cycleWord_values`, which is its case of a
constant family. It lets a trace be approximated by traces of finite models whose cycle values are
only asymptotically correct, as for truncations of infinite product models.

## Main results

* {forward}`TauCeti.TypeAHeckeAlgebra.tendsto_apply_of_tendsto_cycleWord`: convergence of
  block-multiplicative traces on the cycle words implies convergence on every element.

## References

* Yu. A. Neretin, _Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra_,
  arXiv:2101.02133, §§1.6–1.7, for the comparison of traces through their cycle values.
-/

public section

open Filter Topology

namespace TauCeti.TypeAHeckeAlgebra

open InfiniteTypeAHeckeAlgebra (cycleBlock cycleBlock_mem_stage)

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- *Convergence of block-multiplicative traces is detected on the cycle words.* Let $`\varphi a` be
families of trace functionals on the finite Hecke algebras, multiplicative along the block maps
$`(x, y) \mapsto \operatorname{castAdd}(x) \cdot \operatorname{natAdd}(y)`, and let {lean}`ψ` be
another such family. If the value of $`\varphi a` on every cycle word $`\zeta_m` tends to that of
{lean}`ψ`, then $`\varphi a x` tends to $`\psi x` for every element {lean}`x` of the Hecke algebra
on any number of strands. -/
theorem tendsto_apply_of_tendsto_cycleWord [TopologicalSpace R] [IsTopologicalRing R] {α : Type*}
    {l : Filter α} {φ : α → ∀ n, TypeAHeckeAlgebra R q n →ₗ[R] R}
    {ψ : ∀ n, TypeAHeckeAlgebra R q n →ₗ[R] R}
    (hφ : ∀ a n x y, φ a n (x * y) = φ a n (y * x)) (hψ : ∀ n x y, ψ n (x * y) = ψ n (y * x))
    (hφm : ∀ a b c x y, φ a (b + c) (castAdd R q b c x * natAdd R q b c y) = φ a b x * φ a c y)
    (hψm : ∀ a b x y, ψ (a + b) (castAdd R q a b x * natAdd R q a b y) = ψ a x * ψ b y)
    (h : ∀ m, Tendsto (fun a ↦ φ a m (cycleWord q m)) l (𝓝 (ψ m (cycleWord q m))))
    {n : ℕ} (x : TypeAHeckeAlgebra R q n) :
    Tendsto (fun a ↦ φ a n x) l (𝓝 (ψ n x)) := by
  obtain ⟨c, hc⟩ := exists_sub_sum_mem_commutatorSubmodule x
  -- Every trace sees `x` only through the combination of the `ζ_λ` it is congruent to.
  have key (τ : TypeAHeckeAlgebra R q n →ₗ[R] R) (hτ : ∀ x y, τ (x * y) = τ (y * x)) :
      τ x = ∑ μ, c μ * τ ((stageEquiv R q n).symm ⟨cycleBlock q μ, cycleBlock_mem_stage μ⟩) := by
    have := (commutatorSubmodule_le_ker_iff τ).2 hτ hc
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, map_sum] at this
    simpa only [map_smul, smul_eq_mul] using this
  have h₀ : Tendsto (fun a ↦ φ a 0 1) l (𝓝 (ψ 0 1)) := by
    simpa only [cycleWord_zero] using h 0
  simp only [key _ (hφ _ n), key _ (hψ n), apply_stageEquiv_symm_cycleBlock (hφm _),
    apply_stageEquiv_symm_cycleBlock hψm]
  exact tendsto_finsetSum _ fun μ _ ↦
    (h₀.mul (tendsto_multiset_prod _ fun m _ ↦ h m)).const_mul _

end TauCeti.TypeAHeckeAlgebra
