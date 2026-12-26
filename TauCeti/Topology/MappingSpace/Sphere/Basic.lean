/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Cube.Sphere
public import TauCeti.Topology.Homotopy.IteratedLoopSpace.Homeomorph
public import TauCeti.Topology.MappingSpace.Based
import scripts.DocRoles

set_option doc.verso true

/-!
# Based mapping spaces out of spheres

For $`k \ge 1`, the space $`\operatorname{Map}_*(S^k, X)` of continuous maps from the unit sphere
$`S^k \subseteq \mathbb{R}^{k+1}` to a space $`X`, sending a basepoint of the sphere to a point $`x`
of $`X`, with the compact-open topology, is homeomorphic to the space
$`\Omega^{\operatorname{Fin}(k)}(X, x)` of generalized loops $`I^k \to X` sending the cube boundary
to $`x`, and to the $`k`-fold iterated loop space $`\Omega^k X`. The homeomorphism is precomposition
with the map $`I^k \to S^k` that collapses the boundary of the cube to the basepoint, which for
$`k \ge 1` is a quotient map: the cube is the closed unit ball of the sup norm on $`\mathbb{R}^k`,
which with its boundary collapsed is the one-point compactification of $`\mathbb{R}^k` (for
$`k \ge 1`), which is homeomorphic to $`S^k`. It is natural in $`X` by postcomposition.

## Main declarations

The collapse map {name}`TauCeti.sphereCollapse` is in
{module}`TauCeti.Topology.Homotopy.Cube.Sphere`.

* {forward}`TauCeti.basedMapSphereHomeomorph`:
  $`\operatorname{Map}_*(S^k, X) \simeq_t \Omega^{\operatorname{Fin}(k)}(X, x)`.
* {forward}`TauCeti.BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace`:
  $`\operatorname{Map}_*(S^k, X) \simeq_t \Omega^k X`, natural in $`X` by
  {forward}`TauCeti.BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace_map`.

## References

* G. W. Whitehead, _Elements of Homotopy Theory_, Chapter I.
-/

public section

noncomputable section

open Metric Module OnePoint Submodule Set Topology.Homotopy
open scoped unitInterval

namespace TauCeti


section Maps

variable (k : ℕ) [NeZero k] {X : Type*} [TopologicalSpace X] (x : X)
  (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

/-- *Based maps out of the sphere are generalized loops.* For $`k \ge 1`, the space
$`\operatorname{Map}_*(S^k, X)` of continuous maps from the unit sphere in $`\mathbb{R}^{k+1}` to
{lean}`X` sending the basepoint {lean}`s₀` to {lean}`x` is homeomorphic to the space
{lean}`Ω^ (Fin k) X x` of maps $`I^k \to X` sending the cube boundary to {lean}`x`, by
precomposition with the quotient map {name}`sphereCollapse` (a quotient map as $`k \ge 1`). -/
def basedMapSphereHomeomorph :
    BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x ≃ₜ Ω^ (Fin k) X x :=
  BasedMap.homeomorphGenLoop (sphereCollapse k s₀) s₀ (sphereCollapse_eq_basepoint_iff k s₀)
    (sphereCollapse_surjective k s₀) fun _ _ h => eq_or_mem_boundary_of_sphereCollapse_eq k s₀ h

/-- The homeomorphism {name}`basedMapSphereHomeomorph` takes a based map {lean}`f` to the
generalized loop {lean}`fun z => f.val (sphereCollapse k s₀ z)`. -/
@[simp]
theorem basedMapSphereHomeomorph_apply
    (f : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x) (z : Fin k → I) :
    basedMapSphereHomeomorph k x s₀ f z = f.val (sphereCollapse k s₀ z) :=
  BasedMap.homeomorphGenLoop_apply _ _ _ _ _ _ _

/-- The inverse of {name}`basedMapSphereHomeomorph` evaluates at {forward_lean}`sphereCollapse z` to
the value of the generalized loop at {lean}`z`. -/
@[simp]
theorem basedMapSphereHomeomorph_symm_apply (p : Ω^ (Fin k) X x) (z : Fin k → I) :
    ((basedMapSphereHomeomorph k x s₀).symm p).val (sphereCollapse k s₀ z) = p z :=
  BasedMap.homeomorphGenLoop_symm_apply_comp _ _ _ _ _ _ _

/-- The homeomorphism {name}`basedMapSphereHomeomorph` is natural in {lean}`X`: it commutes with
postcomposition by a based map $`g : X \to Y`. -/
theorem basedMapSphereHomeomorph_map {Y : Type*} [TopologicalSpace Y] {y : Y} (g : C(X, Y))
    (hg : g x = y)
    (f : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X s₀ x) :
    basedMapSphereHomeomorph k y s₀ (BasedMap.map g hg f) =
      GenLoop.map g hg (basedMapSphereHomeomorph k x s₀ f) :=
  BasedMap.homeomorphGenLoop_map _ _ _ _ _ _ _ _

/-- The homeomorphism {name}`basedMapSphereHomeomorph` is based: it takes the constant map to the
constant generalized loop. -/
@[simp]
theorem basedMapSphereHomeomorph_const :
    basedMapSphereHomeomorph k x s₀
        ⟨ContinuousMap.const _ x, ContinuousMap.const_apply x s₀⟩ = GenLoop.const :=
  GenLoop.ext _ _ fun z ↦ by
    rw [basedMapSphereHomeomorph_apply, ContinuousMap.const_apply, GenLoop.const_apply]

end Maps

namespace BasedTopologicalSpace

universe u

/-- *Based maps out of the sphere are iterated loops.* For $`k \ge 1` and a based space {lean}`X`,
the space $`\operatorname{Map}_*(S^k, X)` of maps from the unit sphere in $`\mathbb{R}^{k+1}`, based
at {lean}`s₀`, to {lean}`X` is homeomorphic to the {lean}`k`-fold iterated loop space $`\Omega^k X`.
-/
def basedMapSphereHomeomorphIteratedLoopSpace (k : ℕ) [NeZero k] (X : BasedTopologicalSpace.{u})
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X.carrier s₀ X.basepoint ≃ₜ
      (X.iteratedLoopSpace k).carrier :=
  (basedMapSphereHomeomorph k X.basepoint s₀).trans (iteratedLoopSpaceHomeomorph k X).symm

/-- The cube-loop homeomorphism of the iterated loop space takes a based sphere map to the
generalized loop of {name}`basedMapSphereHomeomorph`. -/
@[simp]
theorem iteratedLoopSpaceHomeomorph_basedMapSphereHomeomorphIteratedLoopSpace (k : ℕ) [NeZero k]
    (X : BasedTopologicalSpace.{u}) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (φ : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X.carrier s₀ X.basepoint) :
    iteratedLoopSpaceHomeomorph k X (basedMapSphereHomeomorphIteratedLoopSpace k X s₀ φ) =
      basedMapSphereHomeomorph k X.basepoint s₀ φ :=
  (iteratedLoopSpaceHomeomorph k X).apply_symm_apply _

/-- The homeomorphism {name}`basedMapSphereHomeomorphIteratedLoopSpace` is based: it takes the
constant map to the constant iterated loop. -/
@[simp]
theorem basedMapSphereHomeomorphIteratedLoopSpace_const (k : ℕ) [NeZero k]
    (X : BasedTopologicalSpace.{u}) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    basedMapSphereHomeomorphIteratedLoopSpace k X s₀
        ⟨ContinuousMap.const _ X.basepoint, ContinuousMap.const_apply X.basepoint s₀⟩ =
      (X.iteratedLoopSpace k).basepoint := by
  rw [basedMapSphereHomeomorphIteratedLoopSpace, Homeomorph.trans_apply,
    basedMapSphereHomeomorph_const, iteratedLoopSpaceHomeomorph_symm_const]

/-- The homeomorphism {name}`basedMapSphereHomeomorphIteratedLoopSpace` is natural in {lean}`X`: it
commutes with postcomposition by a based map and the induced map $`\Omega^k f` of iterated loop
spaces. -/
theorem basedMapSphereHomeomorphIteratedLoopSpace_map (k : ℕ) [NeZero k]
    {X Y : BasedTopologicalSpace.{u}} (f : Hom X Y)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (φ : BasedMap (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X.carrier s₀ X.basepoint) :
    basedMapSphereHomeomorphIteratedLoopSpace k Y s₀
        (BasedMap.map f.toContinuousMap f.map_basepoint φ) =
      f.iteratedLoopSpace k (basedMapSphereHomeomorphIteratedLoopSpace k X s₀ φ) := by
  apply (iteratedLoopSpaceHomeomorph k Y).injective
  rw [iteratedLoopSpaceHomeomorph_map]
  rw [iteratedLoopSpaceHomeomorph_basedMapSphereHomeomorphIteratedLoopSpace,
    basedMapSphereHomeomorph_map,
    iteratedLoopSpaceHomeomorph_basedMapSphereHomeomorphIteratedLoopSpace]

end BasedTopologicalSpace

end TauCeti
