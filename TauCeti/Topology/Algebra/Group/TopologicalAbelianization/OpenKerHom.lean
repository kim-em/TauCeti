/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.OpenKerHom.Basic
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting homomorphisms with open kernel

{forward}`TauCeti.openKerHom.lift` factors open-kernel homomorphisms through the topological
abelianization. The evaluation and composition laws characterize the factorization, and
{forward}`TauCeti.openKerHom.isOpen_ker_lift` preserves openness of the kernel.
-/

public section

open Subgroup TopologicalAbelianization

namespace TauCeti

/-- The factorization of bundled open-kernel homomorphisms {lean}`openKerHom G A` through
{lean}`TopologicalAbelianization G`, as a group homomorphism. -/
def openKerHom.lift {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup A] : openKerHom G A →* (TopologicalAbelianization G →* A) where
  toFun χ := liftOfIsClosedKer χ.val (χ.val.ker.isClosed_of_isOpen (mem_openKerHom.1 χ.property))
  map_one' := by ext g; simp
  map_mul' χ ψ := by ext g; simp

/-- On the class of $`g : G`, {lean}`openKerHom.lift χ` evaluates to {lean}`χ.val g`. -/
@[simp]
theorem openKerHom.lift_mk {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup A] (χ : openKerHom G A) (g : G) :
    openKerHom.lift χ (g : TopologicalAbelianization G) = χ.val g := by
  simp [openKerHom.lift]

/-- Composing a lifted open-kernel character with the quotient projection recovers it. -/
@[simp]
theorem openKerHom.lift_comp_mk' {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup A] (χ : openKerHom G A) :
    (openKerHom.lift χ).comp (QuotientGroup.mk' (commutator G).topologicalClosure) = χ.val :=
  liftOfIsClosedKer_comp_mk' χ.val (χ.val.ker.isClosed_of_isOpen (mem_openKerHom.1 χ.property))

/-- The lifted homomorphism {lean}`openKerHom.lift χ` has open kernel in
{lean}`TopologicalAbelianization G`. -/
theorem openKerHom.isOpen_ker_lift {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CommGroup A] (χ : openKerHom G A) :
    IsOpen ((openKerHom.lift χ).ker : Set (TopologicalAbelianization G)) := by
  simpa [openKerHom.lift] using isOpen_ker_liftOfIsClosedKer χ.val (mem_openKerHom.1 χ.property)

end TauCeti
