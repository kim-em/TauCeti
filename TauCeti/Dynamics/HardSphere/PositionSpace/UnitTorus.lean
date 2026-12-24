/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.Torus
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit flat torus

The unit flat torus $`\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d`
({forward}`TauCeti.HardSphere.UnitFlatTorus`) is the lattice torus of the integer lattice
{forward_lean}`TauCeti.FlatTorus.lattice d`, the $`\mathbb{Z}`-span of the standard basis of
{forward_lean}`EuclideanSpace ℝ (Fin d)`, with the Euclidean quotient norm and the lattice Haar
measure. A nonzero vector of $`\mathbb{Z}^d` has norm at least one
({name}`TauCeti.FlatTorus.one_le_norm_of_mem_lattice`), attained by the standard basis vectors, so
in positive dimension the first successive minimum of $`\mathbb{Z}^d` is $`1`
({name}`TauCeti.FlatTorus.successiveMin_lattice`) and the injectivity radius of $`\mathbb{T}^d` is
$`1/2`. The integer lattice has covolume one, so $`\mathbb{T}^d` has total mass $`1`.

## Main results

* {forward}`TauCeti.HardSphere.UnitFlatTorus.volume_univ`: $`\mathbb{T}^d` has total mass one.
* {forward}`TauCeti.HardSphere.UnitFlatTorus.radius_eq`: in positive dimension the injectivity
  radius of $`\mathbb{T}^d` is $`1/2`.
* {forward}`TauCeti.HardSphere.UnitFlatTorus.mk_single_one`: the standard basis vectors are lattice
  vectors, so their classes in $`\mathbb{T}^d` vanish.
-/

public noncomputable section

open Module Set MeasureTheory
open scoped ENNReal

namespace TauCeti.HardSphere

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The unit flat torus $`\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d`, with the Euclidean quotient
norm and the lattice Haar measure. This is the {name}`LatticeTorus` model, as an additive group with
the quotient norm, of the same quotient as the Riemannian manifold {lean}`TauCeti.FlatTorus d`. -/
abbrev UnitFlatTorus (d : ℕ) := LatticeTorus (FlatTorus.lattice d)

variable {d : ℕ}

namespace UnitFlatTorus

/-- The unit flat torus has total mass one. -/
@[simp]
theorem volume_univ : volume (univ : Set (UnitFlatTorus d)) = 1 := by
  rw [LatticeTorus.volume_univ, FlatTorus.covolume_lattice, ENNReal.ofReal_one]

/-- In positive dimension the injectivity radius of the unit flat torus is $`1/2`. -/
theorem radius_eq (hd : 0 < d) :
    FlatPositionSpace.radius d (UnitFlatTorus d) = ENNReal.ofReal (1 / 2) := by
  have h : 0 < finrank ℝ E[d] := by rwa [finrank_euclideanSpace_fin]
  rw [LatticeTorus.radius_eq, LatticeTorus.injectivityRadius_eq_of_finrank_pos _ h,
    FlatTorus.successiveMin_lattice h]

/-- The class of a standard basis vector in the unit flat torus is zero. -/
@[simp]
theorem mk_single_one (i : Fin d) :
    LatticeTorus.mk (FlatTorus.lattice d) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
  rw [LatticeTorus.mk_eq_zero_iff]
  exact_mod_cast FlatTorus.single_mem_lattice i 1

end UnitFlatTorus

end TauCeti.HardSphere
