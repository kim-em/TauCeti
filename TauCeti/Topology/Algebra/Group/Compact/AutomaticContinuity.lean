/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.Defs
import TauCeti.Topology.Algebra.Group.Compact.Recurrence
import scripts.DocRoles

set_option doc.verso true

/-!
# Automatic continuity of homomorphisms from a topological module to a compact group

Let $`G` be a compact topological additive group, and $`\varphi : G \to X` a map to a topological
space with a left inverse $`\psi` near $`0` that is continuous at $`\varphi 0`; for instance a chart
of $`G` at $`0`. Let $`W` be a module over a division ring $`\mathbb{k}` of characteristic zero,
with a topology for which each scalar multiplication $`w \mapsto c \cdot w` is continuous; for
instance a topological vector space over $`\mathbb{R}`, $`\mathbb{C}` or $`\mathbb{Q}_p`. Then an
additive homomorphism $`\gamma` from $`W` to $`G` is continuous at $`0` as soon as
$`\varphi \circ \gamma` is.

The proof uses the uniform recurrence of multiples in $`G`
({name}`TauCeti.exists_forall_exists_nsmul_mem_of_mem_nhds_zero`). Let $`N` be a bound such that
every element of $`G` has a multiple $`j \cdot g`, $`1 \le j \le N`, in the neighbourhood of $`0` on
which $`\psi \circ \varphi` is the identity. For every $`w`, some multiple
$`j \cdot \gamma (w / N!) = \gamma (j \cdot w / N!)` with $`1 \le j \le N` lies in that
neighbourhood, so it is $`\psi (\varphi (\gamma (j \cdot w / N!)))`, which is close to $`0` when
$`w` is, as there are finitely many maps $`w \mapsto j \cdot w / N!`; and $`\gamma w` is the
$`N! / j`-fold multiple of it, one of finitely many multiples.

## Main results

* {forward}`AddMonoidHom.continuousAt_zero_of_continuousAt_comp`: the continuity criterion.
-/

public section

open Filter Topology

/-- *Automatic continuity of homomorphisms from a topological module to a compact group.* Let
{lean}`G` be a compact topological additive group and $`\varphi : G \to X` a map to a topological
space with a left inverse {lean}`ψ` near $`0` that is continuous at {lean}`φ 0`. Let {lean}`W` be a
module over a division ring {lean}`𝕜` of characteristic zero, with a topology for which each map
$`w \mapsto c \cdot w` is continuous. Then an additive homomorphism {lean}`γ : W →+ G` such that
$`\varphi \circ \gamma` is continuous at $`0` is continuous at $`0`. -/
theorem AddMonoidHom.continuousAt_zero_of_continuousAt_comp (𝕜 : Type*) {G W X : Type*}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [DivisionRing 𝕜] [CharZero 𝕜] [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    [ContinuousConstSMul 𝕜 W] [TopologicalSpace X] {φ : G → X} {ψ : X → G} (γ : W →+ G)
    (hψφ : ∀ᶠ x in 𝓝 (0 : G), ψ (φ x) = x) (hψ : ContinuousAt ψ (φ 0))
    (hγ : ContinuousAt (fun w ↦ φ (γ w)) 0) : ContinuousAt γ 0 := by
  -- every element of `G` has a multiple `j • y`, `1 ≤ j ≤ N`, at which `ψ ∘ φ` is the identity
  obtain ⟨N, hN⟩ := TauCeti.exists_forall_exists_nsmul_mem_of_mem_nhds_zero hψφ
  rw [ContinuousAt, map_zero, tendsto_def]
  intro O hO
  -- near `0`, the multiples `m • x` with `m ≤ N!` lie in `O`
  have hO' : ∀ᶠ x in 𝓝 (0 : G), ∀ m ∈ Finset.range (N.factorial + 1), m • x ∈ O := by
    rw [eventually_all_finset]
    exact fun m _ ↦ (continuous_nsmul m).continuousAt.preimage_mem_nhds (by rwa [nsmul_zero])
  have hlim : Tendsto (fun w ↦ ψ (φ (γ w))) (𝓝 0) (𝓝 0) := by
    have h := hψ.tendsto.comp (hγ.tendsto.trans_eq (by rw [map_zero]))
    rwa [hψφ.self_of_nhds] at h
  -- for `w` near `0` and `1 ≤ j ≤ N`, these multiples of `ψ (φ (γ ((j / N!) • w)))` lie in `O`
  have hW : ∀ᶠ w in 𝓝 (0 : W), ∀ j ∈ Finset.Icc 1 N, ∀ m ∈ Finset.range (N.factorial + 1),
      m • ψ (φ (γ ((j : 𝕜) • (N.factorial : 𝕜)⁻¹ • w))) ∈ O := by
    rw [eventually_all_finset]
    intro j _
    have hc : Tendsto (fun w : W ↦ (j : 𝕜) • (N.factorial : 𝕜)⁻¹ • w) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact hc.eventually (hlim.eventually hO')
  filter_upwards [hW] with w hw
  -- `γ ((j / N!) • w) = j • γ (w / N!)` is a point where `ψ ∘ φ` is the identity
  obtain ⟨j, hj, hjU⟩ := hN (γ ((N.factorial : 𝕜)⁻¹ • w))
  obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.1 hj
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hj1 hjN
  have hN0 : (N.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 N.factorial_ne_zero
  have hγw' : γ ((j : 𝕜) • (N.factorial : 𝕜)⁻¹ • w) = j • γ ((N.factorial : 𝕜)⁻¹ • w) := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul]
  -- `γ w = m • γ ((j / N!) • w)` with `m = N! / j ≤ N!`
  have hw' : γ w = m • γ ((j : 𝕜) • (N.factorial : 𝕜)⁻¹ • w) := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, smul_smul]
    simp [← Nat.cast_mul, mul_comm m, ← hm, hN0]
  have h := hw j hj m
    (Finset.mem_range.2 (Nat.lt_succ_of_le (hm ▸ Nat.le_mul_of_pos_left m hj1)))
  rw [Set.mem_ofPred_eq] at hjU
  rw [hγw', hjU] at h
  rwa [Set.mem_preimage, hw', hγw']

end
