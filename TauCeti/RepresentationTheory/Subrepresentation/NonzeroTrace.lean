/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.RepresentationTheory.Subrepresentation

import TauCeti.RepresentationTheory.Subrepresentation.GenEigenspace
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonzero-trace hypotheses around a vector on subrepresentations

For a representation $`\rho` of a monoid $`G` on an $`R`-module $`V`, we define
{forward}`Representation.HasNonzeroTraceAround` of $`\rho`, $`T`, $`Y`, $`f`, requiring $`T` to
have nonzero trace on $`Y \sqcap W` for every subrepresentation $`W \ni f` with $`Y \sqcap W`
finitely generated and $`T`-invariant. Assuming {forward}`Representation.HasNonzeroTraceAround`
of $`\rho`, $`T`, $`Y`, $`f`, a subrepresentation $`V_0 \ni f` with $`Y \sqcap V_0` Noetherian,
and $`T`-invariance of the resulting intersection, we deduce that $`T` has nonzero trace on
$`Y \sqcap V_0 \sqcap \bigcap_i \operatorname{genEigenspace}(S(i), \operatorname{ev}(i), k(i))`
for any family $`S` of $`\rho`-commuting operators with
$`f \in \operatorname{genEigenspace}(S(i), \operatorname{ev}(i), k(i))`.

## Main definitions & results

* {forward}`Representation.HasNonzeroTraceAround`,
  {forward}`Representation.hasNonzeroTraceAround_iff`,
  {forward}`Representation.HasNonzeroTraceAround.trace_restrict_ne_zero`: nonzero-trace hypothesis
  around $`f` on $`Y` and its characterizing lemmas.
* {forward}`Representation.HasNonzeroTraceAround.trace_restrict_inf_iInf_genEigenspace_ne_zero`:
  assuming {forward}`Representation.HasNonzeroTraceAround` of $`\rho`, $`T`, $`Y`, $`f`, a
  subrepresentation $`V_0 \ni f` with $`Y \sqcap V_0` Noetherian, and $`T`-invariance of
  $`Y \sqcap V_0 \sqcap \bigcap_i \operatorname{genEigenspace}(S(i), \operatorname{ev}(i), k(i))`,
  deduces nonzero trace of $`T` on that intersection.

## Provenance

Adapted and generalized from the source's nonzero-trace-around definition and the source's lemma on
the nonzero trace of the restricted Hecke family in
[src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) at commit
[647eeedb4f0aad9f7b0068b7d46818b5e505f4fe](https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Module

namespace Representation

variable {R G V : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]

/-- {lean}`T` has nonzero trace around {lean}`f` on {lean}`Y` for {lean}`ρ` if for every
subrepresentation $`W \ni f` with $`Y \sqcap W` finitely generated and {lean}`T`-invariant,
{lean}`T` restricted to $`Y \sqcap W` has nonzero trace. -/
def HasNonzeroTraceAround (ρ : Representation R G V) (T : Module.End R V)
    (Y : Submodule R V) (f : V) : Prop :=
  ∀ W : Subrepresentation ρ, f ∈ W → Module.Finite R ↥(Y ⊓ W.toSubmodule) →
    ∀ h_maps : ∀ x ∈ Y ⊓ W.toSubmodule, T x ∈ Y ⊓ W.toSubmodule,
      LinearMap.trace R ↥(Y ⊓ W.toSubmodule) (T.restrict h_maps) ≠ 0

/-- Characterization of {name}`Representation.HasNonzeroTraceAround`. -/
theorem hasNonzeroTraceAround_iff {ρ : Representation R G V} {T : Module.End R V}
    {Y : Submodule R V} {f : V} :
    ρ.HasNonzeroTraceAround T Y f ↔
      ∀ W : Subrepresentation ρ, f ∈ W → Module.Finite R ↥(Y ⊓ W.toSubmodule) →
        ∀ h_maps : ∀ x ∈ Y ⊓ W.toSubmodule, T x ∈ Y ⊓ W.toSubmodule,
          LinearMap.trace R ↥(Y ⊓ W.toSubmodule) (T.restrict h_maps) ≠ 0 :=
  Iff.rfl

/-- Applying {name}`HasNonzeroTraceAround` to a specific subrepresentation $`W \ni f` with
$`Y \sqcap W` finitely generated and {lean}`T`-invariant. -/
theorem HasNonzeroTraceAround.trace_restrict_ne_zero {ρ : Representation R G V}
    {T : Module.End R V} {Y : Submodule R V} {f : V} (h : ρ.HasNonzeroTraceAround T Y f)
    (W : Subrepresentation ρ) (hf : f ∈ W) [hfin : Module.Finite R ↥(Y ⊓ W.toSubmodule)]
    (h_maps : ∀ x ∈ Y ⊓ W.toSubmodule, T x ∈ Y ⊓ W.toSubmodule) :
    LinearMap.trace R ↥(Y ⊓ W.toSubmodule) (T.restrict h_maps) ≠ 0 :=
  h W hf hfin h_maps

/-- If {lean}`T` has nonzero trace around {lean}`f` on {lean}`Y`, $`V_0 \ni f` is a
subrepresentation with $`Y \sqcap V_0` Noetherian, and {lean}`S` is a family of {lean}`ρ`-commuting
endomorphisms with {lean}`∀ i, f ∈ (S i).genEigenspace (ev i) (k i)`, then {lean}`T` has nonzero
trace on {lean}`Y ⊓ V₀.toSubmodule ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i)` whenever this submodule
is {lean}`T`-invariant. -/
theorem HasNonzeroTraceAround.trace_restrict_inf_iInf_genEigenspace_ne_zero
    {ρ : Representation R G V} {T : Module.End R V} {Y : Submodule R V} {f : V}
    (h_trace : ρ.HasNonzeroTraceAround T Y f) {V₀ : Subrepresentation ρ} (hf₀ : f ∈ V₀)
    [IsNoetherian R ↥(Y ⊓ V₀.toSubmodule)] {ι : Type*} {S : ι → Module.End R V}
    (hS : ∀ i g, Commute (S i) (ρ g)) {ev : ι → R} {k : ι → ℕ∞}
    (hf : ∀ i, f ∈ (S i).genEigenspace (ev i) (k i))
    (h_maps : ∀ x ∈ Y ⊓ V₀.toSubmodule ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i),
      T x ∈ Y ⊓ V₀.toSubmodule ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i)) :
    LinearMap.trace R ↥(Y ⊓ V₀.toSubmodule ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i))
      (T.restrict h_maps) ≠ 0 := by
  let W : Subrepresentation ρ := V₀ ⊓ ρ.iInfGenEigenspaceSubrepresentation hS ev k
  have hW : W.toSubmodule = V₀.toSubmodule ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i) := by
    rw [Subrepresentation.toSubmodule_inf, toSubmodule_iInfGenEigenspaceSubrepresentation]
  have hle : Y ⊓ W.toSubmodule ≤ Y ⊓ V₀.toSubmodule := by
    rw [hW]
    exact inf_le_inf_left Y inf_le_left
  have : Module.Finite R ↥(Y ⊓ W.toSubmodule) := (isNoetherian_of_le hle).finite
  have hfW : f ∈ W := by
    rw [← Subrepresentation.mem_toSubmodule, hW, Submodule.mem_inf, Submodule.mem_iInf]
    exact ⟨Subrepresentation.mem_toSubmodule.mpr hf₀, hf⟩
  revert h_maps
  rw [inf_assoc Y V₀.toSubmodule _, ← hW]
  exact h_trace.trace_restrict_ne_zero W hfW

end Representation
