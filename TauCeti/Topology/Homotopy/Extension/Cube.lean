/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Extension.Ball
public import TauCeti.Topology.Homotopy.Cube.Basic
public import TauCeti.Topology.Homotopy.Cube.Radius
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary of a cube is a closed cofibration

For a finite index type $`N`, the boundary {forward_lean}`Cube.boundary N` of the cube $`I^N` has
the homotopy extension property in the cube. The affine homeomorphism
{name}`TauCeti.cubeHomeomorphClosedBall` of the cube onto the closed unit ball of the sup norm on
$`N \to \mathbb{R}` carries the boundary onto the unit sphere
({name}`TauCeti.norm_cubeHomeomorphClosedBall_eq_one_iff`), and the unit sphere has the homotopy
extension property in the closed unit ball
({name}`TauCeti.hasHomotopyExtensionProperty_sphere_closedBall`).

The same holds for the boundary {forward_lean}`TauCeti.Cube.prodBoundary N` of the cube
$`I \times I^N` with a distinguished first direction, on which relative cubes are defined: it
corresponds to the boundary of $`I^{\operatorname{Option}(N)}` under
{name}`TauCeti.piOptionEquivProdHomeomorph`, and likewise for the boundary of the cube
$`I \times (I \times I^N)`, which homotopies of relative cubes are defined on.

## Main declarations

* {forward}`TauCeti.hasHomotopyExtensionProperty_cubeBoundary`: the boundary of $`I^N` has the
  homotopy extension property.
* {forward}`TauCeti.hasHomotopyExtensionProperty_prodBoundary`: the boundary of $`I \times I^N` has
  the homotopy extension property.
* {forward}`TauCeti.hasHomotopyExtensionProperty_boundary_prod`: the boundary of
  $`I \times (I \times I^N)` has the homotopy extension property.
* {forward}`TauCeti.hasHomotopyExtensionProperty_zero_one`: the end points $`\{0, 1\}` of the unit
  interval, the boundary of the one-dimensional cube, have the homotopy extension property.
-/

public section

open Metric Set Topology unitInterval

namespace TauCeti

variable {N : Type*} [Finite N]

/-- The boundary of the cube $`I^N` has the homotopy extension property in the cube. -/
theorem hasHomotopyExtensionProperty_cubeBoundary :
    HasHomotopyExtensionProperty (Cube.boundary N) := by
  have := Fintype.ofFinite N
  convert (hasHomotopyExtensionProperty_sphere_closedBall (E := N → ℝ)).image
    (cubeHomeomorphClosedBall N).symm using 1
  ext y
  simp [Homeomorph.image_symm, norm_cubeHomeomorphClosedBall_eq_one_iff]

/-- The boundary of the cube $`I \times I^N` has the homotopy extension property in the cube. -/
theorem hasHomotopyExtensionProperty_prodBoundary :
    HasHomotopyExtensionProperty (Cube.prodBoundary N) := by
  convert (hasHomotopyExtensionProperty_cubeBoundary (N := Option N)).image
    (piOptionEquivProdHomeomorph fun _ ↦ I) using 1
  ext y
  rw [Homeomorph.image_eq_preimage_symm, mem_preimage,
    ← piOptionEquivProdHomeomorph_mem_prodBoundary_iff, Homeomorph.apply_symm_apply]

/-- The boundary of the cube $`I \times (I \times I^N)` has the homotopy extension property in the
cube. -/
theorem hasHomotopyExtensionProperty_boundary_prod :
    HasHomotopyExtensionProperty
      {x : I × (I × I^N) | (x.1 = 0 ∨ x.1 = 1) ∨ x.2 ∈ Cube.prodBoundary N} := by
  convert (hasHomotopyExtensionProperty_prodBoundary (N := Option N)).image
    ((Homeomorph.refl I).prodCongr (piOptionEquivProdHomeomorph fun _ ↦ I)) using 1
  ext ⟨t, w⟩
  rw [Homeomorph.image_eq_preimage_symm, mem_preimage]
  simp [← piOptionEquivProdHomeomorph_mem_prodBoundary_iff]

/-- The end points $`\{0, 1\}` of the unit interval have the homotopy extension property in $`I`:
they form the boundary of the one-dimensional cube {lean}`I^Unit`. -/
theorem hasHomotopyExtensionProperty_zero_one : HasHomotopyExtensionProperty ({0, 1} : Set I) := by
  convert (hasHomotopyExtensionProperty_cubeBoundary (N := Unit)).image
    (Homeomorph.funUnique Unit I) using 1
  ext t
  rw [Homeomorph.image_eq_preimage_symm]
  simp [Cube.boundary]

end TauCeti
