/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.D8Plus.Isometry
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.CoveringRadius
import scripts.DocRoles

set_option doc.verso true

/-!
# The covering radius of $`E_8` is at most one

Every vector of the ambient rational space of the $`E_8` root lattice lies within norm $`1` of a
lattice vector: for each $`x` there is $`w` in $`E_8` with $`\langle x - w, x - w\rangle \le 1`.
This is the classical bound on the covering radius of $`E_8` (which is in fact equal to $`1`,
attained at the deep holes).

The bound is transported along the isometry $`E_8 \simeq D_8^+` from the covering bound for the
spinor glue lattice $`D_8^+`, where it is the decoding argument of Conway and Sloane.

## Main results

* {forward}`TauCeti.IntegralLattice.exists_norm_sub_le_one_typeE₈RootLattice`: every rational vector
  is within norm $`1` of the $`E_8` root lattice.

## References

* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 4, §8.1, and
  Chapter 20, §2.
-/

public section

namespace TauCeti.IntegralLattice

/-- *The covering radius of $`E_8` is at most one.* Every vector {lean}`x` of the ambient rational
space of the $`E_8` root lattice lies within norm $`1` of a lattice vector $`w`. -/
theorem exists_norm_sub_le_one_typeE₈RootLattice (x : Fin 8 → ℚ) :
    ∃ w ∈ typeE₈RootLattice.carrier, typeE₈RootLattice.norm (x - w) ≤ 1 := by
  obtain ⟨z, hz, hle⟩ :=
    exists_norm_sub_le_checkerboardPlusLattice (n := 8) (by decide) (typeE₈IsometryD8Plus x)
  refine ⟨typeE₈IsometryD8Plus.symm z, ?_, ?_⟩
  · rwa [← typeE₈IsometryD8Plus.apply_mem_carrier_iff, Isometry.apply_symm_apply]
  · rw [← Isometry.norm_apply typeE₈IsometryD8Plus, map_sub, Isometry.apply_symm_apply]
    exact hle.trans_eq (by norm_num)

end TauCeti.IntegralLattice
