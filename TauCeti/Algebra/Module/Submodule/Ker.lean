/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Ker

import Mathlib.LinearAlgebra.Span.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernels of commuting endomorphisms

Let $`r_1` and $`r_2` be endomorphisms of a module $`M` with $`\ker r_1 \sqcap \ker r_2 = \bot`, let
$`l_1` and $`l_2` be endomorphisms commuting with both, and let $`Y \le \ker r_1` and
$`Z \le \ker r_2` be submodules. Then $`\xi \in (Y \sqcap \ker l_1) \sqcup (Z \sqcap \ker l_2)` if
and only if $`\xi \in Y \sqcup Z`, $`r_1 \xi \in \ker l_2` and $`r_2 \xi \in \ker l_1`.

This is the exactness step in the proof of §3 Theorem 2 of Popa and Zagier, with $`r_1`, $`r_2` the
right multiplications by $`\pi_S`, $`\pi_U` on their $`\mathcal{R}` (whose kernels meet trivially by
the right-action form of their Lemma 2), $`l_1`, $`l_2` the left multiplications by $`1 - \pi_S`,
$`1 - \pi_U`, $`Y = \mathcal{R} (1 - \pi_S)` and $`Z = \mathcal{R} (1 - \pi_U)`: an element of
$`Y + Z` in their $`\mathcal{B}` (6) is in their $`\mathcal{J}` (7).

## Main results

* {forward}`TauCeti.End.mem_inf_ker_sup_inf_ker_iff`: the splitting statement above.

## References

* A. Popa and D. Zagier, _An elementary proof of the Eichler–Selberg trace formula_,
  J. Reine Angew. Math. 762 (2020), 105–122, arXiv:1711.00327, Section 3, proof of Theorem 2.
-/

public section

namespace TauCeti.End

open Module LinearMap

/-- *Splitting along disjoint kernels of commuting endomorphisms*: let {lean}`r₁` and {lean}`r₂`
have disjoint kernels, let {lean}`l₁`, {lean}`l₂` commute with both, and let {lean}`Y ≤ ker r₁` and
{lean}`Z ≤ ker r₂` be submodules. Then {lean}`ξ ∈ Y ⊓ ker l₁ ⊔ Z ⊓ ker l₂` if and only if
$`\xi \in Y \sqcup Z`, {lean}`r₁ ξ ∈ ker l₂` and {lean}`r₂ ξ ∈ ker l₁`. -/
theorem mem_inf_ker_sup_inf_ker_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {l₁ l₂ r₁ r₂ : End R M} (h₁₁ : Commute l₁ r₁) (h₁₂ : Commute l₁ r₂) (h₂₁ : Commute l₂ r₁)
    (h₂₂ : Commute l₂ r₂) (hr : Disjoint (ker r₁) (ker r₂)) {Y Z : Submodule R M} (hY : Y ≤ ker r₁)
    (hZ : Z ≤ ker r₂) {ξ : M} :
    ξ ∈ Y ⊓ ker l₁ ⊔ Z ⊓ ker l₂ ↔ ξ ∈ Y ⊔ Z ∧ r₁ ξ ∈ ker l₂ ∧ r₂ ξ ∈ ker l₁ := by
  have hc : ∀ {l r : End R M}, Commute l r → ∀ x, r (l x) = l (r x) := fun h ↦
    LinearMap.congr_fun h.eq.symm
  constructor
  · intro hξ
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hξ
    rw [Submodule.mem_inf, mem_ker] at hy hz
    have hy' := mem_ker.1 (hY hy.1)
    have hz' := mem_ker.1 (hZ hz.1)
    exact ⟨Submodule.add_mem_sup hy.1 hz.1, by simp [hy', ← hc h₂₁, hz.2],
      by simp [hz', ← hc h₁₂, hy.2]⟩
  · rintro ⟨hξ, hr₁ξ, hr₂ξ⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hξ
    have hy' := mem_ker.1 (hY hy)
    have hz' := mem_ker.1 (hZ hz)
    -- `r₁` and `r₂` both kill `l₁ y`, as `r₁ y = 0` and `r₂ y = r₂ ξ ∈ ker l₁`, so `l₁ y = 0` as
    -- their kernels are disjoint; dually `l₂ z = 0`
    exact Submodule.add_mem_sup
      ⟨hy, Submodule.disjoint_def.1 hr _ (by simp [hc h₁₁, hy'])
        (by simpa [hc h₁₂, hz'] using hr₂ξ)⟩
      ⟨hz, Submodule.disjoint_def.1 hr _ (by simpa [hc h₂₁, hy'] using hr₁ξ)
        (by simp [hc h₂₂, hz'])⟩

end TauCeti.End
