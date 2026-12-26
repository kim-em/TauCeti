/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis

import TauCeti.Algebra.Algebra.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# Extended-coordinate approximation for $`I`-adic topological bases

This file develops extended-coordinate approximation, submodule membership, and uniqueness for an
$`I`-adic topological basis $`c`, a {name}`TauCeti.AdicBasis` indexed by $`\iota` of an $`S`-algebra
$`A` mapped into an enlargement $`B`.

* {forward}`TauCeti.AdicBasis.eventually_sub_sum_extendedCoord_mem`,
  {forward}`TauCeti.AdicBasis.mem_of_extendedCoord_mem`,
  {forward}`TauCeti.AdicBasis.eq_zero_of_forall_extendedCoord_eq_zero`,
  {forward}`TauCeti.AdicBasis.eq_of_forall_extendedCoord_eq`: extended-coordinate approximation,
  submodule membership, and uniqueness on an enlargement $`B` with an $`A`-submodule $`M` and a
  scalar $`r : S` acting regularly on $`B`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/PadicHodge/Kisin/Bicommutant.lean][Bicommutant] (the source's lemma on eventual
approximation by sums of extended coordinates), generalized from the source chart's base ring,
$`A_{\inf}`, $`A_{\max}`, and $`B^+` to arbitrary algebras, $`A`-submodules, and scalars acting
regularly on $`B`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Bicommutant]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Bicommutant.lean
-/

public section

open Ideal Submodule

namespace TauCeti.AdicBasis

section ExtendedCoord

variable {ι S A B : Type*} [CommRing S] [CommRing A] [Ring B] [Algebra S A] [Algebra S B]
  [Algebra A B] [IsScalarTower S A B] {I : Ideal S} (c : AdicBasis ι I A)
  {M : Submodule A B} {r : S} {extCoord : ι → B →ₗ[S] B}
  (hr : IsSMulRegular B r)
  (hext_alg : ∀ i (a : A), extCoord i (algebraMap A B a) = algebraMap S B (c.coord i a))
  (hext_mem : ∀ i {w : B}, w ∈ M → extCoord i w ∈ M)
  (hI : ∀ n : ℕ, ∃ N : ℕ,
    ∀ a ∈ I ^ N • (⊤ : Submodule S A), ∃ b ∈ M, algebraMap A B a = r ^ n • b)

include hr hext_alg hext_mem hI

/-- *Extended-coordinate approximation.* If each $`r^n \cdot M` contains the image of $`I^N \cdot A`
for some $`N` and $`r^k \cdot y = \operatorname{algebraMap}_{A,B}(a) + r^{k+m} \cdot w` with
$`w \in M`, then eventually
$`y - \sum_{i \in F} b_i \cdot \operatorname{extCoord}_i(y) \in r^m \cdot M`. -/
theorem eventually_sub_sum_extendedCoord_mem {y : B} {m : ℕ}
    (happrox : ∃ (k : ℕ) (a : A), ∃ w ∈ M, r ^ k • y = algebraMap A B a + r ^ (k + m) • w) :
    ∀ᶠ F : Finset ι in Filter.atTop,
      ∃ w' ∈ M, y - ∑ i ∈ F, c.b i • extCoord i y = r ^ m • w' := by
  obtain ⟨k, a, w, hw, hy⟩ := happrox
  obtain ⟨N, hN⟩ := hI (k + m)
  filter_upwards [c.eventually_sub_sum_mem a N] with F hF
  obtain ⟨b, hbM, hb⟩ := hN _ hF
  let T : B →ₗ[S] B :=
    LinearMap.id - ∑ i ∈ F, (Algebra.lmul S B (algebraMap A B (c.b i))).comp (extCoord i)
  have hT_apply (x : B) : T x = x - ∑ i ∈ F, c.b i • extCoord i x := by simp [T, Algebra.smul_def]
  have hT_alg : T (algebraMap A B a) = r ^ (k + m) • b := by
    rw [hT_apply, ← hb, map_sub, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hmap : algebraMap A B (c.coord i a • c.b i) = c.coord i a • algebraMap A B (c.b i) :=
      map_smul (IsScalarTower.toAlgHom S A B) _ _
    rw [hext_alg, hmap, Algebra.smul_def, Algebra.smul_def, Algebra.commutes]
  refine ⟨T w + b,
    add_mem (hT_apply w ▸ sub_mem hw (sum_mem fun i _ ↦ M.smul_mem _ (hext_mem i hw))) hbM, ?_⟩
  rw [← hT_apply]
  have hEq : r ^ k • T y = r ^ k • (r ^ m • (T w + b)) := by
    rw [← T.map_smul, hy, map_add, hT_alg, T.map_smul]
    simp only [smul_add, pow_add, mul_smul]
    abel
  exact hr.pow k hEq

/-- If $`r^k \cdot y` agrees with an element of {lean}`A` modulo $`r^{k + m} \cdot M` for some $`k`,
then any {lean}`A`-submodule {lean}`P : Submodule A B` containing $`r^m \cdot M` and every
$`\operatorname{extCoord}(i, y)` contains {lean}`y`. -/
theorem mem_of_extendedCoord_mem {P : Submodule A B} {y : B} {m : ℕ}
    (happrox : ∃ (k : ℕ) (a : A), ∃ w ∈ M, r ^ k • y = algebraMap A B a + r ^ (k + m) • w)
    (hP : ∀ w ∈ M, r ^ m • w ∈ P) (hy : ∀ i : ι, extCoord i y ∈ P) : y ∈ P := by
  obtain ⟨F, w', hw', hF⟩ :=
    (c.eventually_sub_sum_extendedCoord_mem hr hext_alg hext_mem hI happrox).exists
  exact (sub_mem_iff_left P (sum_mem fun i _ ↦ P.smul_mem _ (hy i))).mp (hF ▸ hP w' hw')

/-- If {lean}`M` is {lean}`r`-adically separated ({lean}`IsHausdorff (Ideal.span {r}) M`) and
$`y : B` is approximable from {lean}`A` modulo every $`r^m \cdot M`, then $`y = 0` as soon as all
its extended coordinates $`\operatorname{extCoord}(i, y)` vanish. -/
theorem eq_zero_of_forall_extendedCoord_eq_zero [H : IsHausdorff (Ideal.span {r}) M] {y : B}
    (happrox : ∀ m : ℕ,
      ∃ (k : ℕ) (a : A), ∃ w ∈ M, r ^ k • y = algebraMap A B a + r ^ (k + m) • w)
    (hy : ∀ i : ι, extCoord i y = 0) : y = 0 := by
  have hdiv : ∀ m : ℕ, ∃ w ∈ M, y = r ^ m • w := fun m ↦ by
    obtain ⟨F, w', hw', hF⟩ :=
      (c.eventually_sub_sum_extendedCoord_mem hr hext_alg hext_mem hI (happrox m)).exists
    exact ⟨w', hw', by simpa [hy] using hF⟩
  obtain ⟨w₀, hw₀, hy₀⟩ := hdiv 0
  have hyM : y ∈ M := by simpa [hy₀] using hw₀
  refine congrArg Subtype.val (H.haus ⟨y, hyM⟩ fun m ↦ SModEq.zero.2 ?_)
  obtain ⟨w, hw, hwm⟩ := hdiv m
  have hmem : (⟨y, hyM⟩ : M) = r ^ m • (⟨w, hw⟩ : M) := Subtype.ext hwm
  rw [hmem, Ideal.span_singleton_pow]
  exact smul_mem_smul (Ideal.subset_span rfl) mem_top

/-- If {lean}`M` is {lean}`r`-adically separated ({lean}`IsHausdorff (Ideal.span {r}) M`) and
$`x, y : B` are both approximable from {lean}`A` modulo every $`r^m \cdot M`, then $`x = y` as soon
as they have the same extended coordinates. -/
theorem eq_of_forall_extendedCoord_eq [IsHausdorff (Ideal.span {r}) M] {x y : B}
    (hx : ∀ m : ℕ, ∃ (k : ℕ) (a : A), ∃ w ∈ M, r ^ k • x = algebraMap A B a + r ^ (k + m) • w)
    (hy : ∀ m : ℕ, ∃ (k : ℕ) (a : A), ∃ w ∈ M, r ^ k • y = algebraMap A B a + r ^ (k + m) • w)
    (hxy : ∀ i : ι, extCoord i x = extCoord i y) : x = y := by
  refine sub_eq_zero.mp <|
    c.eq_zero_of_forall_extendedCoord_eq_zero hr hext_alg hext_mem hI (fun m ↦ ?_) fun i ↦ by
      rw [map_sub, hxy, sub_self]
  obtain ⟨k₁, a₁, w₁, hw₁, hx₁⟩ := hx m
  obtain ⟨k₂, a₂, w₂, hw₂, hy₂⟩ := hy m
  set k := max k₁ k₂
  exact ⟨k, r ^ (k - k₁) • a₁ - r ^ (k - k₂) • a₂, w₁ - w₂, sub_mem hw₁ hw₂, by
    rw [smul_sub, IsScalarTower.pow_smul_eq_algebraMap_add_of_le (le_max_left k₁ k₂) hx₁,
      IsScalarTower.pow_smul_eq_algebraMap_add_of_le (le_max_right k₁ k₂) hy₂, map_sub, smul_sub,
      add_sub_add_comm]⟩

end ExtendedCoord

end TauCeti.AdicBasis
