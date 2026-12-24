/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
public import TauCeti.Geometry.Manifold.PoincareConjecture
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.CWComplex.Classical.ULift
import scripts.DocRoles

set_option doc.verso true

/-!
# Exotic spheres

A smooth $`n`-manifold $`M` is an *exotic $`n`-sphere* ({forward}`TauCeti.IsExoticSphere` applied to
$`n` and $`M`) if it is homeomorphic, but not diffeomorphic, to the unit sphere $`S^n` of
$`\mathbb{R}^{n+1}` with its standard smooth structure. The smooth atlas of $`M` is part of the
data, so the same topological space can be exotic for one atlas and standard for another; $`S^n`
with its own atlas is not exotic ({forward}`TauCeti.not_isExoticSphere_sphere`), and the notion is
invariant under diffeomorphism ({forward}`Diffeomorph.isExoticSphere_iff`). The model
$`\mathbb{R}^n` has no boundary.

The homeomorphism to $`S^n` makes an exotic sphere Hausdorff, compact and second countable, simply
connected when $`2 \le n` ({forward}`TauCeti.IsExoticSphere.simplyConnectedSpace`), of finite CW
type, and of Euler characteristic $`\chi(S^n) = 1 + (-1)^n`
({forward}`TauCeti.IsExoticSphere.eulerChar_eq`), which is $`2` for $`n = 4`.

Mathlib's smooth Poincaré statement {name}`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere`
applied to $`M` and $`n` asks that every smooth atlas on $`M` for which $`M` is homotopy equivalent
to $`S^n` make $`M` diffeomorphic to $`S^n`. A homeomorphism is a homotopy equivalence, so an exotic
sphere is a counterexample to it ({forward}`TauCeti.IsExoticSphere.not_nonemptyDiffeomorphSphere`),
and the existence of an exotic $`n`-sphere refutes the smooth Poincaré statement in dimension $`n`
({forward}`TauCeti.not_forall_nonemptyDiffeomorphSphere_of_exists_isExoticSphere`). Likewise an
exotic $`n`-sphere, $`2 \le n`, is a closed simply connected smooth $`n`-manifold of Euler
characteristic $`1 + (-1)^n` that is not diffeomorphic to $`S^n`
({forward}`TauCeti.exists_eulerChar_eq_of_exists_isExoticSphere`).

In dimension four the converses of the last two statements hold as well, but they need the
topological Poincaré conjecture: a smooth four-manifold homotopy equivalent to $`S^4`, or closed,
simply connected and of Euler characteristic two, is homeomorphic to $`S^4` by Freedman's theorem.
These converses are not proved here. Whether an exotic four-sphere exists is open.

## Main definitions

* {forward}`TauCeti.IsExoticSphere` applied to $`n` and $`M`: $`M` is a smooth $`n`-manifold
  homeomorphic but not diffeomorphic to $`S^n`.

## Main results

* {forward}`TauCeti.not_isExoticSphere_sphere`: the standard sphere is not exotic.
* {forward}`Diffeomorph.isExoticSphere_iff`: diffeomorphic smooth manifolds are exotic spheres
  together.
* {forward}`TauCeti.IsExoticSphere.compactSpace`,
  {forward}`TauCeti.IsExoticSphere.simplyConnectedSpace`,
  {forward}`TauCeti.IsExoticSphere.eulerChar_eq`: an exotic sphere is compact, simply connected in
  dimension at least two, and has the Euler characteristic of $`S^n`.
* {forward}`TauCeti.IsExoticSphere.not_nonemptyDiffeomorphSphere`: an exotic $`n`-sphere violates
  the smooth Poincaré statement in dimension $`n`.
* {forward}`TauCeti.not_forall_nonemptyDiffeomorphSphere_of_exists_isExoticSphere`: if an exotic
  $`n`-sphere exists, the smooth Poincaré statement fails in dimension $`n`.
* {forward}`TauCeti.exists_eulerChar_eq_of_exists_isExoticSphere`: if an exotic $`n`-sphere exists,
  $`2 \le n`, then some closed simply connected smooth $`n`-manifold with $`\chi = 1 + (-1)^n` is
  not diffeomorphic to $`S^n`.

## References

* J. Milnor, _On manifolds homeomorphic to the 7-sphere_, Ann. of Math. 64 (1956), 399–405.
* M. H. Freedman, _The topology of four-dimensional manifolds_, J. Differential Geom. 17 (1982),
  357–453.
* R. E. Gompf, A. I. Stipsicz, _4-Manifolds and Kirby Calculus_, Graduate Studies in Mathematics
  20, American Mathematical Society, 1999, §9.4 (exotic structures on $`S^4`).
-/

public section

open Metric (sphere)
open ContinuousMap (HomotopyEquiv)
open scoped Manifold ContDiff

universe u

namespace TauCeti

variable (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A type {lean}`M` with an atlas modelled on $`\mathbb{R}^n` is an *exotic {lean}`n`-sphere* if
the atlas is smooth and {lean}`M` is homeomorphic, but not diffeomorphic, to the unit sphere $`S^n`
of $`\mathbb{R}^{n+1}` with its standard smooth structure. -/
structure IsExoticSphere : Prop where
  /-- The atlas of {lean}`M` is smooth. -/
  isManifold : IsManifold (𝓡 n) ∞ M
  /-- {lean}`M` is homeomorphic to $`S^n`. -/
  nonempty_homeomorph : Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  /-- {lean}`M` is not diffeomorphic to $`S^n`. -/
  isEmpty_diffeomorph : IsEmpty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- *The standard sphere is not exotic*: the identity is a diffeomorphism of $`S^n`. -/
theorem not_isExoticSphere_sphere :
    ¬ IsExoticSphere n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  fun h ↦ h.isEmpty_diffeomorph.false (Diffeomorph.refl _ _ _)

namespace IsExoticSphere

variable {n M}

/-- An exotic sphere is Hausdorff. -/
theorem t2Space (h : IsExoticSphere n M) : T2Space M :=
  h.nonempty_homeomorph.some.isEmbedding.t2Space

/-- An exotic sphere is compact. -/
theorem compactSpace (h : IsExoticSphere n M) : CompactSpace M :=
  h.nonempty_homeomorph.some.symm.compactSpace

/-- An exotic sphere is second countable. -/
theorem secondCountableTopology (h : IsExoticSphere n M) : SecondCountableTopology M :=
  h.nonempty_homeomorph.some.secondCountableTopology

/-- An exotic {lean}`n`-sphere with $`2 \le n` is simply connected. -/
theorem simplyConnectedSpace (h : IsExoticSphere n M) (hn : 2 ≤ n) : SimplyConnectedSpace M :=
  h.nonempty_homeomorph.some.toHomotopyEquiv.simplyConnectedSpace_of_sphere_euclideanSpace hn

/-- An exotic sphere has finite CW type. -/
theorem finiteCWType (h : IsExoticSphere n M) : FiniteCWType M :=
  (h.nonempty_homeomorph.some.trans Homeomorph.ulift.{u}.symm).finiteCWType

/-- *The Euler characteristic of an exotic sphere* is that of $`S^n`, namely $`1 + (-1)^n`; in
particular it is $`2` for an exotic four-sphere. -/
theorem eulerChar_eq (h : IsExoticSphere n M) [FiniteCWType M] : eulerChar M = 1 + (-1) ^ n := by
  rw [(h.nonempty_homeomorph.some.trans Homeomorph.ulift.{u}.symm).eulerChar_eq, eulerChar_ulift,
    eulerChar_sphere finrank_euclideanSpace_fin]

/-- *An exotic {lean}`n`-sphere violates the smooth Poincaré statement in dimension {lean}`n`*: with
its own atlas it is homotopy equivalent, through its homeomorphism, but not diffeomorphic to $`S^n`.
The statement {name}`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere` is phrased for Hausdorff
types; an exotic sphere is Hausdorff ({name}`TauCeti.IsExoticSphere.t2Space`). -/
theorem not_nonemptyDiffeomorphSphere [T2Space M] (h : IsExoticSphere n M) :
    ¬ HomotopyEquiv.NonemptyDiffeomorphSphere M n := fun hP ↦
  h.isEmpty_diffeomorph.false
    (hP ‹_› h.isManifold h.nonempty_homeomorph.some.toHomotopyEquiv).some

end IsExoticSphere

variable {n M} in
/-- *Being an exotic sphere is invariant under diffeomorphism*: for smooth {lean}`n`-manifolds
{lean}`M` and {lean}`N` and a diffeomorphism $`M \simeq N`, {lean}`M` is an exotic {lean}`n`-sphere
exactly when {lean}`N` is. -/
theorem _root_.Diffeomorph.isExoticSphere_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N]
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) : IsExoticSphere n M ↔ IsExoticSphere n N :=
  ⟨fun h ↦ ⟨‹_›, ⟨e.toHomeomorph.symm.trans h.nonempty_homeomorph.some⟩,
      ⟨fun d ↦ h.isEmpty_diffeomorph.false (e.trans d)⟩⟩,
    fun h ↦ ⟨‹_›, ⟨e.toHomeomorph.trans h.nonempty_homeomorph.some⟩,
      ⟨fun d ↦ h.isEmpty_diffeomorph.false (e.symm.trans d)⟩⟩⟩

/-- *An exotic sphere refutes the smooth Poincaré conjecture.* If an exotic {lean}`n`-sphere exists,
then the smooth {lean}`n`-dimensional Poincaré statement
{name}`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere` applied to $`M` and $`n` fails for
some Hausdorff type $`M`.

In dimension four the converse also holds, by Freedman's topological Poincaré conjecture; it is not
proved here. -/
theorem not_forall_nonemptyDiffeomorphSphere_of_exists_isExoticSphere {n : ℕ}
    (h : ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M),
      IsExoticSphere n M) :
    ¬ ∀ (M : Type u) [TopologicalSpace M] [T2Space M],
      HomotopyEquiv.NonemptyDiffeomorphSphere M n := fun hP ↦ by
  obtain ⟨M, _, _, hM⟩ := h
  have := hM.t2Space
  exact hM.not_nonemptyDiffeomorphSphere (hP M)

/-- *An exotic sphere is a closed simply connected smooth manifold with the Euler characteristic of
a sphere, not diffeomorphic to it.* If an exotic {lean}`n`-sphere exists, $`2 \le n`, then there is
a compact, Hausdorff, simply connected smooth {lean}`n`-manifold of finite CW type with Euler
characteristic $`1 + (-1)^n`, which is $`2` for $`n = 4`, that is not diffeomorphic to $`S^n`.

In dimension four the converse also holds, by Freedman's recognition of homotopy four-spheres; it
is not proved here. -/
theorem exists_eulerChar_eq_of_exists_isExoticSphere {n : ℕ} (hn : 2 ≤ n)
    (h : ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M),
      IsExoticSphere n M) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : SimplyConnectedSpace M) (_ : FiniteCWType M),
      eulerChar M = 1 + (-1) ^ n ∧
        IsEmpty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  obtain ⟨M, _, _, hM⟩ := h
  have := hM.finiteCWType
  exact ⟨M, _, _, hM.isManifold, hM.t2Space, hM.compactSpace, hM.simplyConnectedSpace hn,
    this, hM.eulerChar_eq, hM.isEmpty_diffeomorph⟩

end TauCeti
