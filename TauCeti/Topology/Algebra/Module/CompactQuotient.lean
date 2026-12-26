/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# A subgroup with compact quotient spans a finite-dimensional space

Let $`\mathbb{k}` be a complete nontrivially normed field (such as $`\mathbb{R}`, $`\mathbb{C}` or
$`\mathbb{Q}_p`). An additive subgroup $`L` of a finite-dimensional Hausdorff topological vector
space $`V` over $`\mathbb{k}` whose quotient $`V / L` is compact spans $`V` over $`\mathbb{k}`.
Otherwise a nonzero linear functional vanishes on the span of $`L`; it is continuous because $`V` is
finite-dimensional, so it descends to a continuous surjection $`V / L \to \mathbb{k}`, whose range
would be compact, and $`\mathbb{k}` is not.

Over $`\mathbb{R}`, this is the half of the characterisation of lattices that produces the spanning
condition of {name (scope := "Mathlib.Algebra.Module.ZLattice.Basic")}`IsZLattice` from compactness
of the quotient; the other half, that a discrete subgroup is closed and that a lattice has compact
quotient, is Mathlib's.

## Main results

* {forward}`AddSubgroup.span_eq_top_of_compactSpace_quotient`: an additive subgroup with compact
  quotient spans the space.

## References

* N. Bourbaki, _General Topology_, Chapters 5–10, Springer (1989), Chapter VII (The additive
  groups $`\mathbb{R}^n`), § 1 (Subgroups and quotient groups of $`\mathbb{R}^n`).
-/

public section

namespace AddSubgroup

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup V]
  [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V]
  [FiniteDimensional 𝕜 V]

/-- *An additive subgroup of a finite-dimensional Hausdorff vector space over a complete
nontrivially normed field with compact quotient spans the space.* -/
theorem span_eq_top_of_compactSpace_quotient (L : AddSubgroup V) [CompactSpace (V ⧸ L)] :
    Submodule.span 𝕜 (L : Set V) = ⊤ := by
  -- A functional vanishing on the span descends to the compact quotient, so its range in `𝕜`
  -- is compact; a nonzero functional is surjective, and `𝕜` is not compact.
  by_contra hne
  obtain ⟨f, hf0, hfker⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (Ne.lt_top hne) inferInstance
  have hker : L ≤ f.toAddMonoidHom.ker := fun x hx =>
    AddMonoidHom.mem_ker.mpr <| LinearMap.mem_ker.mp <|
      LinearMap.le_ker_iff_map.mpr hfker (Submodule.subset_span hx)
  let φ := QuotientAddGroup.lift L f.toAddMonoidHom hker
  have hφ : Continuous φ :=
    (QuotientAddGroup.isQuotientMap_mk L).continuous_iff.mpr
      (LinearMap.continuous_of_finiteDimensional f)
  have hsurj : Function.Surjective φ := fun r => by
    obtain ⟨X, hX⟩ := LinearMap.surjective hf0 r
    exact ⟨QuotientAddGroup.mk X, by rw [QuotientAddGroup.lift_mk]; exact hX⟩
  exact noncompact_univ 𝕜 (Set.range_eq_univ.mpr hsurj ▸ isCompact_range hφ)

end AddSubgroup
