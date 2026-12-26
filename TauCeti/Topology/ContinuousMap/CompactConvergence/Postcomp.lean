/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.CompactConvergence
import scripts.DocRoles

set_option doc.verso true

/-!
# Convergence of maps through an inducing map into a uniform space

On a compact space $`X`, convergence in $`C(X, F)` for a uniform space $`F` is uniform convergence
({name}`ContinuousMap.tendsto_iff_tendstoUniformly`). A space $`M` need carry no uniform structure
of its own, but if $`e : M \to F` is an inducing map into a uniform space, such as an embedding of a
manifold into a Euclidean space, then convergence of maps $`X \to M` in $`C(X, M)` is uniform
convergence after $`e`.

## Main results

* {forward}`ContinuousMap.tendsto_iff_tendstoUniformly_comp`: for compact $`X` and an inducing
  $`e : M \to F` into a uniform space, $`g i \to \gamma` in $`C(X, M)` exactly when
  $`e \circ g i \to e \circ \gamma` uniformly.
-/

public section

open Filter Topology

namespace ContinuousMap

variable {ι X M F : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace M]
  [UniformSpace F]

/-- *Convergence in $`C(X, M)` through an inducing map.* For compact {lean}`X` and an inducing map
$`e : M \to F` into a uniform space, a family $`g(i)` of continuous maps converges to {lean}`γ` in
$`C(X, M)` exactly when the maps $`e \circ g i` converge uniformly to $`e \circ \gamma`. -/
theorem tendsto_iff_tendstoUniformly_comp {e : M → F} (he : IsInducing e) {l : Filter ι}
    {g : ι → C(X, M)} {γ : C(X, M)} :
    Tendsto g l (𝓝 γ) ↔ TendstoUniformly (fun i x => e (g i x)) (e ∘ γ) l := by
  rw [(isInducing_postcomp ⟨e, he.continuous⟩ he).tendsto_nhds_iff, tendsto_iff_tendstoUniformly]
  simp [Function.comp_def]

end ContinuousMap
