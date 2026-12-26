/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Filter.Cofinite.Lift
public import Mathlib.Topology.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting a convergent family along a map

A family $`g : \iota \to N` converges to $`n_0` along the cofinite filter when all but finitely many
of its members lie in any given neighbourhood of $`n_0`. This file shows that a map which carries
the neighbourhood filter of $`m_0` into that of $`n_0` lifts such a family, when it is valued in the
range of the map, to one converging to $`m_0`: the lift can be chosen convergent, not merely made to
exist.

*Openness is not the hypothesis, and would not suffice on its own.* $`\varphi` is an open map puts
the image of a neighbourhood of $`m_0` around $`\varphi m_0`, which is a neighbourhood of $`n_0`
only when $`\varphi m_0 = n_0`. The hypothesis used here is
$`\mathcal{N}(n_0) \le \operatorname{map}(\varphi, \mathcal{N}(m_0))`, which is exactly what the
proof consumes; a zero-preserving open surjection — an $`A`-linear map, say — is one way to supply
it, and that is the form the Huber part of TauCeti uses it in.

That the lifts exist pointwise is only the range hypothesis. The content is that they can be chosen
_uniformly enough to still converge_, and this genuinely needs a construction: choosing a preimage
of $`g \alpha` for each $`\alpha` independently can leave the lifts spread out even when the
$`g \alpha` collapse to $`n_0`. The fix is to choose the preimage of $`g \alpha` from a
neighbourhood whose index grows with $`\alpha`, so that convergence is forced by the choice rather
than hoped for.

## Main results

* {forward (full := TauCeti.exists_lift_tendsto_cofinite_nhds)}`exists_lift_tendsto_cofinite_nhds`:
  the lifting statement.

## Implementation notes

The proof applies {name}`TauCeti.exists_lift_eventually_mem_cofinite` to an antitone basis of
$`\mathcal{N} m_0`, supplied by {name}`Filter.exists_antitone_basis`. The filter inequality gives
the required image condition for each basis member. No algebraic structure is used.
-/

namespace TauCeti

open Filter Topology Set

public section

variable {ι : Type*} [Countable ι] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- *A convergent family lifts to a convergent family.* If {lean}`φ` carries the neighbourhood
filter of {lean}`m₀` into that of {lean}`n₀`, then any family valued in the range of {lean}`φ` and
tending to {lean}`n₀` cofinitely has a {lean}`φ`-preimage family tending to {lean}`m₀` cofinitely.

Pointwise lifting is the range hypothesis alone; the statement is that a _single_ choice of lifts
can be made to converge. Note that {lean}`IsOpenMap φ` supplies the filter hypothesis only together
with {lean}`φ m₀ = n₀`; openness by itself places the images around {lean}`φ m₀`, not around
{lean}`n₀`.

*Two countability hypotheses are essential*, and both are instance arguments rather than explicit
ones. {lean}`[(𝓝 m₀).IsCountablyGenerated]` is what produces the antitone basis the lifts are drawn
from, and {lean}`[Countable ι]` — from the variable block — is what supplies the injection
$`\iota \hookrightarrow \mathbb{N}` that caps the construction. Neither is bookkeeping: without the
first there is no sequence of neighbourhoods to index, and without the second the cap has nothing to
grow along. -/
theorem exists_lift_tendsto_cofinite_nhds {m₀ : M} {n₀ : N} [(𝓝 m₀).IsCountablyGenerated]
    (φ : M → N) (hmap : 𝓝 n₀ ≤ Filter.map φ (𝓝 m₀)) (g : ι → N) (hrange : ∀ α, g α ∈ range φ)
    (hg : Tendsto g (Filter.cofinite : Filter ι) (𝓝 n₀)) :
    ∃ f : ι → M, (∀ α, φ (f α) = g α) ∧ Tendsto f (Filter.cofinite : Filter ι) (𝓝 m₀) := by
  obtain ⟨V, hV⟩ := (𝓝 m₀).exists_antitone_basis
  have hVmem : ∀ i, φ '' V i ∈ 𝓝 n₀ := fun i ↦ hmap (Filter.image_mem_map (hV.mem i))
  obtain ⟨f, hf, hbound⟩ := exists_lift_eventually_mem_cofinite φ
    (fun i _ ↦ V i) (fun _ ↦ hV.antitone) g hrange
    (fun i ↦ hg.eventually_mem (hVmem i))
  exact ⟨f, hf, hV.toHasBasis.tendsto_right_iff.mpr fun i _ ↦ hbound i⟩

end

end TauCeti
