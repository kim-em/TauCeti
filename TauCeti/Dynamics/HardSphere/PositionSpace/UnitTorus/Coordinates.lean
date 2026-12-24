/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.UnitTorus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinates on the unit flat torus

The unit flat torus $`\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d`
({forward_lean}`TauCeti.HardSphere.UnitFlatTorus d`) and Mathlib's
$`\operatorname{UnitAddTorus}(\operatorname{Fin}(d)) = \operatorname{Fin}(d) \to \mathbb{R} / \mathbb{Z}`
are the same compact group: reducing each coordinate modulo $`\mathbb{Z}` identifies them
({forward}`TauCeti.HardSphere.UnitFlatTorus.coordEquiv`), as topological additive groups. It is the
circle-coordinate isomorphism {name}`Module.Basis.quotientLatticeEquiv` of a lattice basis, for the
standard basis of $`\mathbb{Z}^d`. The lattice Haar measure of $`\mathbb{T}^d` and the product of
the Haar probability measures of the circle factors are both Haar probability measures, so the
identification is measure preserving
({forward}`TauCeti.HardSphere.UnitFlatTorus.measurePreserving_coordEquiv`).

The norms differ: $`\mathbb{T}^d` carries the Euclidean quotient norm, the distance to the lattice,
while {forward_lean}`UnitAddTorus (Fin d)` carries the supremum of the circle norms, so the
identification is not an isometry in dimension at least two.

## Main definitions

* {forward}`TauCeti.HardSphere.UnitFlatTorus.coordEquiv`: the coordinate identification an
  isomorphism of topological additive groups from $`\mathbb{T}^d` to
  {forward_lean}`UnitAddTorus (Fin d)`.

## Main results

* {forward}`TauCeti.HardSphere.UnitFlatTorus.coordEquiv_mk`: the identification reduces the
  coordinates of a lift modulo $`\mathbb{Z}`, and
  {forward}`TauCeti.HardSphere.UnitFlatTorus.coordEquiv_symm_apply` inverts it.
* {forward}`TauCeti.HardSphere.UnitFlatTorus.measurePreserving_coordEquiv`: it is measure
  preserving.
-/

public noncomputable section

open Module Set MeasureTheory

namespace TauCeti.HardSphere

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

variable {d : ℕ}

namespace UnitFlatTorus

/-- The coordinate identification of the unit flat torus
$`\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d` with {lean}`UnitAddTorus (Fin d)`, reducing each
coordinate of a lift modulo $`\mathbb{Z}`, as an isomorphism of topological additive groups:
{name}`Module.Basis.quotientLatticeEquiv` for the standard basis {lean}`FlatTorus.latticeBasis d` of
$`\mathbb{Z}^d`. It is measure preserving ({forward}`measurePreserving_coordEquiv`) but not an
isometry: the two tori carry the Euclidean and the supremum quotient norms. -/
def coordEquiv (d : ℕ) : UnitFlatTorus d ≃ₜ+ UnitAddTorus (Fin d) :=
  -- `quotientLatticeEquiv` is stated for an additive subgroup `L` through `L.toIntSubmodule`; for
  -- `L = (FlatTorus.lattice d).toAddSubgroup` this is `FlatTorus.lattice d` by structure
  -- projections, as in `Module.Basis.orbitRelQuotientLatticeEquiv`.
  haveI : IsZLattice ℝ (FlatTorus.lattice d).toAddSubgroup.toIntSubmodule :=
    FlatTorus.instIsZLatticeLattice
  (FlatTorus.latticeBasis d).quotientLatticeEquiv (L := (FlatTorus.lattice d).toAddSubgroup)

/-- The coordinate identification reduces the coordinates of a lift modulo $`\mathbb{Z}`. -/
@[simp]
theorem coordEquiv_mk (x : E[d]) :
    coordEquiv d (LatticeTorus.mk _ x) = fun i ↦ ((x i : ℝ) : UnitAddCircle) := by
  have : IsZLattice ℝ (FlatTorus.lattice d).toAddSubgroup.toIntSubmodule :=
    FlatTorus.instIsZLatticeLattice
  funext i
  rw [coordEquiv, LatticeTorus.coe_mk]
  -- The evaluation lemma of `quotientLatticeEquiv` gives the coordinate in the real basis of
  -- `latticeBasis d`, read on `(lattice d).toAddSubgroup.toIntSubmodule`; this is
  -- `FlatTorus.lattice d` by structure projections, where that basis is the standard basis.
  refine (Basis.quotientLatticeEquiv_apply_mk (L := (FlatTorus.lattice d).toAddSubgroup)
    (FlatTorus.latticeBasis d) x i).trans ?_
  change (((FlatTorus.latticeBasis d).ofZLatticeBasis ℝ (FlatTorus.lattice d)).repr x i :
    UnitAddCircle) = _
  simp

/-- The inverse coordinate identification sends reduced coordinates to the class of the vector
with these coordinates. -/
@[simp]
theorem coordEquiv_symm_apply (x : Fin d → ℝ) :
    (coordEquiv d).symm (fun i ↦ ((x i : ℝ) : UnitAddCircle)) =
      LatticeTorus.mk _ (WithLp.toLp 2 x) := by
  rw [ContinuousAddEquiv.symm_apply_eq, coordEquiv_mk]

/-- The coordinate identification of $`\mathbb{T}^d` with {lean}`UnitAddTorus (Fin d)` carries the
lattice Haar measure to the product of the Haar probability measures of the circle factors. -/
theorem measurePreserving_coordEquiv :
    MeasurePreserving (coordEquiv d) volume volume := by
  have : IsProbabilityMeasure (volume : Measure (UnitFlatTorus d)) := ⟨volume_univ⟩
  have := FlatPositionSpace.isAddHaarMeasure_volume (d := d) (X := UnitFlatTorus d)
  have hm : Measurable (coordEquiv d) := (coordEquiv d).continuous.measurable
  exact ⟨hm, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

end UnitFlatTorus

end TauCeti.HardSphere
