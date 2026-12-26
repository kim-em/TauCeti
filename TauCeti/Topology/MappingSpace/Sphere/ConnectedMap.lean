/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Loop
public import TauCeti.Topology.MappingSpace.Sphere.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Based sphere maps of $`n`-connected maps

For $`k \ge 1`, postcomposition with a based map $`f : X \to Y`, $`f(x) = y`, induces the map
$`\operatorname{Map}_*(S^k, X) \to \operatorname{Map}_*(S^k, Y)` of based mapping spaces out of the
sphere $`S^k \subseteq \mathbb{R}^{k+1}` ({name}`TauCeti.BasedMap.mapContinuousMap`). If $`f` is
$`(n + k)`-connected, this map is $`n`-connected
({forward}`ContinuousMap.IsNConnected.basedMapMap`).

The based mapping space $`\operatorname{Map}_*(S^k, X)` is the $`k`-fold iterated loop space
$`\Omega^k X`, naturally in $`X`
({name}`TauCeti.BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace_map`), and each loop
space lowers connectivity by one ({name}`ContinuousMap.IsNConnected.iteratedLoopSpace`).

For $`k = 2` this compares the double loop spaces $`\operatorname{Map}_*(S^2, X) = \Omega^2 X` of
the fibre and of the total space of a fibration over a highly connected base: there the fibre
inclusion is highly connected, so its based sphere maps induce isomorphisms on homology in a range.

## Main results

* {forward}`ContinuousMap.IsNConnected.basedMapMap`: the map
  $`\operatorname{Map}_*(S^k, X) \to \operatorname{Map}_*(S^k, Y)` induced by an
  $`(n + k)`-connected map is $`n`-connected.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1.
* G. W. Whitehead, _Elements of Homotopy Theory_, GTM 61, Springer, 1978, Chapters I and III.
-/

public section

open Metric TauCeti TauCeti.BasedTopologicalSpace

universe u

namespace ContinuousMap.IsNConnected

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y} {f : C(X, Y)}
  {n k : ℕ}

/-- *Based sphere maps of an $`(n + k)`-connected map are {lean}`n`-connected.* For $`k \ge 1` and a
based map $`f : X \to Y`, {lean}`f x = y`, that is $`(n + k)`-connected, postcomposition with
{lean}`f` is an {lean}`n`-connected map
$`\operatorname{Map}_*(S^k, X) \to \operatorname{Map}_*(S^k, Y)` of based mapping spaces out of the
sphere. -/
theorem basedMapMap [NeZero k] (hf : f.IsNConnected (n + k)) (hx : f x = y)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    (BasedMap.mapContinuousMap (B := sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (b₀ := s₀) f
      hx).IsNConnected n := by
  -- Read through `Map_*(Sᵏ, -) ≃ₜ Ω^[k] -`, which is natural, the map is `Ω^[k] f`.
  let g : Hom ⟨X, x⟩ ⟨Y, y⟩ := ⟨f, hx⟩
  let eX := basedMapSphereHomeomorphIteratedLoopSpace k ⟨X, x⟩ s₀
  let eY := basedMapSphereHomeomorphIteratedLoopSpace k ⟨Y, y⟩ s₀
  refine (eX.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected_iff_of_comp_eq
    eY.toHomotopyEquiv.isWeakHomotopyEquivalence
    (i := BasedMap.mapContinuousMap f hx)
    (j := (g.iteratedLoopSpace k).toContinuousMap)
    (ContinuousMap.ext fun φ ↦ by
      simpa using basedMapSphereHomeomorphIteratedLoopSpace_map k g s₀ φ)).1 ?_
  exact iteratedLoopSpace (f := g) hf

end ContinuousMap.IsNConnected
