/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Orientation
public import TauCeti.Topology.VectorBundle.Complex.Structure
public import TauCeti.Topology.VectorBundle.Orientation.Basic

import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.VectorBundle.FiniteDimensional
import TauCeti.Geometry.Symplectic.ExistsCompatible
import TauCeti.Topology.Algebra.Module.BilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex orientation of a complex vector bundle

A continuous complex structure $`J` on a real vector bundle $`V` with finite-dimensional model fibre
({name}`TauCeti.Bundle.ContinuousComplexStructure`) orients each fibre $`V(b)` by the complex
orientation of $`J(b)` ({name}`TauCeti.AlmostComplexStructure.orientation`), in which the
$`J(b)`-adapted bases $`(v_1, J v_1, \ldots, v_n, J v_n)` are positive. These fibre orientations
form an orientation of the bundle, the *complex orientation*
{forward}`TauCeti.Bundle.ContinuousComplexStructure.orientation`.

Local constancy needs no derivative of $`J`, only its continuity. Read in the trivialization of $`V`
at $`b`, $`J` is a continuous family $`\operatorname{coord}(J, b, x)` of endomorphisms of the model
fibre $`F`, and it carries the complex orientation of $`J(x)` to that of
$`\operatorname{coord}(J, b, x)` ({name}`TauCeti.AlmostComplexStructure.map_orientation`). A
symplectic form on $`F` taming {name}`TauCeti.Bundle.ContinuousComplexStructure.coord` of $`J` at
$`b` and $`b` still tames {name}`TauCeti.Bundle.ContinuousComplexStructure.coord` of $`J` at $`b`
and $`x` for $`x` near $`b`, since taming a fixed form is an open condition on the endomorphism
({name}`TauCeti.isOpen_setOf_forall_endomorphism_pos`), and every form taming
{name}`TauCeti.Bundle.ContinuousComplexStructure.coord` of $`J` at $`b` and $`x` induces its complex
orientation ({name}`TauCeti.AlmostComplexStructure.orientation_eq_of_tames`).

## Main definitions

* {forward}`TauCeti.Bundle.ContinuousComplexStructure.orientation`: the complex orientation of $`V`.

## Main results

* {forward}`TauCeti.Bundle.ContinuousComplexStructure.orientation_apply`: its orientation of the
  fibre over $`b` is the complex orientation of $`J(b)`.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Chapter 4 (almost complex structures and the orientations they induce).
-/

public section

open Bundle Filter Module
open scoped Topology

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  (J : ContinuousComplexStructure F V) {k : ℕ} (hk : finrank ℝ F = k)

/-- The fibre complex orientations are locally constant in the preferred trivializations of
{lean}`V`. -/
private theorem eventually_mapOrientation_orientation_eq (b : B) :
    ∀ᶠ x in 𝓝 b, ∀ hx : x ∈ (trivializationAt F V b).baseSet,
      haveI := VectorBundle.finiteDimensional ℝ F V x
      haveI := VectorBundle.finiteDimensional ℝ F V b
      (trivializationAt F V b).mapOrientation (Fin k) hx
          ((J.almostComplexStructureAt x).orientation
            ((VectorBundle.finrank_eq ℝ F V x).trans hk)) =
        (trivializationAt F V b).mapOrientation (Fin k)
          (FiberBundle.mem_baseSet_trivializationAt' b)
          ((J.almostComplexStructureAt b).orientation
            ((VectorBundle.finrank_eq ℝ F V b).trans hk)) := by
  have (x : B) : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  set e := trivializationAt F V b
  have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
  -- A symplectic form on `F` taming `J` read at `x` induces the orientation at `x`.
  have hmap {x : B} (hx : x ∈ e.baseSet) (τ : SymplecticForm F)
      (hτ : ∀ u ≠ 0, 0 < τ u (J.coord b x u)) :
      e.mapOrientation (Fin k) hx
        ((J.almostComplexStructureAt x).orientation ((VectorBundle.finrank_eq ℝ F V x).trans hk)) =
          τ.orientation hk := by
    rw [Trivialization.mapOrientation_apply, AlmostComplexStructure.map_orientation
      (AlmostComplexStructure.isComplexLinearMap_transport _ _)
      ((VectorBundle.finrank_eq ℝ F V x).trans hk)]
    refine AlmostComplexStructure.orientation_eq_of_tames (fun u hu ↦ ?_) _
    rw [transport_almostComplexStructureAt_apply]
    exact hτ u hu
  -- A form taming `J` read at `b` still tames it nearby.
  obtain ⟨τ, hτ⟩ := ((J.almostComplexStructureAt b).transport (e.linearEquivAt ℝ b hb)).exists_tames
  have hτb : ∀ u ≠ 0, 0 < τ u (J.coord b b u) := fun u hu ↦ by
    rw [← transport_almostComplexStructureAt_apply J hb]
    exact hτ u hu
  have hc : ContinuousAt (J.coord b) b :=
    (J.continuousOn_coord b).continuousAt (e.open_baseSet.mem_nhds hb)
  filter_upwards [hc.eventually_mem ((isOpen_setOf_forall_endomorphism_pos
    (LinearMap.toContinuousBilinearMap τ.toBilinForm)).mem_nhds (by simpa using hτb))]
    with x hx hxe
  rw [hmap hxe τ (by simpa using hx), hmap hb τ hτb]

/-- The *complex orientation* of a real vector bundle {lean}`V` with a continuous complex structure
{lean}`J`: on the fibre over $`b` it is the complex orientation of $`J(b)`, in which the
$`J(b)`-adapted bases $`(v_1, J v_1, \ldots, v_n, J v_n)` are positive. -/
noncomputable def orientation : VectorBundleOrientation F V (Fin k) :=
  ⟨fun b ↦ haveI := VectorBundle.finiteDimensional ℝ F V b
    (J.almostComplexStructureAt b).orientation ((VectorBundle.finrank_eq ℝ F V b).trans hk),
    J.eventually_mapOrientation_orientation_eq hk⟩

/-- The complex orientation of {lean}`V` orients the fibre over {lean}`b` by the complex orientation
of {lean}`J b`. -/
@[simp]
theorem orientation_apply (b : B) :
    haveI := VectorBundle.finiteDimensional ℝ F V b
    J.orientation hk b =
      (J.almostComplexStructureAt b).orientation ((VectorBundle.finrank_eq ℝ F V b).trans hk) :=
  (rfl)

end TauCeti.Bundle.ContinuousComplexStructure
