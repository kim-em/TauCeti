/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Datum
import scripts.DocRoles

set_option doc.verso true

/-!
# Simple-root coefficients and the highest root of type $`E_7`

Type $`E_7` is simply laced, so the simple-root coefficients of a root of the pinned datum are the
simple-coroot coordinates of its coroot, which the datum stores in the table
{name}`TauCeti.DynkinType.e7Coroot`. By {name}`TauCeti.DynkinType.e7Coroot_le_apply_62` the root at
index $`62` dominates every root coefficientwise. Hence it is the highest root, with the Bourbaki
marks $`(2, 2, 3, 4, 3, 2, 1)` as coefficients and height $`17`, and it lies above every root in the
positive root cone. The datum has $`63` positive roots.

Over $`\mathbb{Z}` the datum is not irreducible in the sense of {name}`RootPairing.IsIrreducible`,
since for instance the sublattice of even vectors is reflection-invariant, so the general
highest-root theorems for irreducible root pairings do not apply to it directly; the statements here
are proved from the table instead.

## Main results

* {forward}`TauCeti.DynkinType.rootCoefficients_e7SimplyConnectedBase`: the coefficients of a root
  are the coordinates of its coroot.
* {forward}`TauCeti.DynkinType.highestRoot_e7SimplyConnectedBase`: the highest root has index $`62`.
* {forward}`TauCeti.DynkinType.rootCoefficients_highestRoot_e7SimplyConnectedBase`: its coefficients
  are $`(2, 2, 3, 4, 3, 2, 1)`.
* {forward}`TauCeti.DynkinType.root_highestRoot_sub_mem_posRootCone_e7`: it lies above every root.
* {forward}`TauCeti.DynkinType.height_highestRoot_e7SimplyConnectedBase`: its height is $`17`.
* {forward}`TauCeti.DynkinType.ncard_posRoots_e7SimplyConnectedRootDatum`: there are $`63` positive
  roots, for any base.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plate VI.
-/

public section

namespace TauCeti.DynkinType

open _root_.Matrix

private lemma bijOn_e7SimpleIndex :
    Set.BijOn e7SimpleIndex Set.univ e7SimplyConnectedBase.support :=
  ⟨fun i _ ↦ mem_support_e7SimplyConnectedBase.mpr (by simp), e7SimpleIndex_injective.injOn,
    fun j hj ↦ ⟨⟨j, mem_support_e7SimplyConnectedBase.mp hj⟩, trivial, Fin.ext (by simp)⟩⟩

private lemma root_e7_eq_sum_coroot_smul (j : Fin 126) :
    e7SimplyConnectedRootDatum.root j =
      ∑ i, e7Coroot j i • e7SimplyConnectedRootDatum.root (e7SimpleIndex i) := by
  rw [e7SimplyConnectedRootDatum_root, e7Root_apply, vecMul_eq_sum]
  simp

/-- *The simple-root coefficients of an $`E_7` root are the coordinates of its coroot*, in the
Bourbaki numbering of the simple roots. -/
@[simp]
theorem rootCoefficients_e7SimplyConnectedBase (j : Fin 126) (i : Fin 7) :
    e7SimplyConnectedBase.rootCoefficients j ⟨e7SimpleIndex i, by simp⟩ = e7Coroot j i :=
  e7SimplyConnectedBase.rootCoefficients_apply_of_injective e7SimpleIndex_injective
    (fun _ ↦ by simp) (root_e7_eq_sum_coroot_smul j) i

private lemma rootCoefficients_le_e7 (j : Fin 126) :
    e7SimplyConnectedBase.rootCoefficients j ≤ e7SimplyConnectedBase.rootCoefficients 62 :=
  (e7SimplyConnectedBase.rootCoefficients_le_iff_of_surjOn (fun _ ↦ by simp)
    bijOn_e7SimpleIndex.surjOn).mpr fun i ↦ by simpa using e7Coroot_le_apply_62 j i

/-- *The highest root of the pinned $`E_7` datum has index $`62`*, the last positive root of the
table. -/
theorem highestRoot_e7SimplyConnectedBase : e7SimplyConnectedBase.highestRoot = 62 :=
  (e7SimplyConnectedBase.eq_highestRoot_of_forall_rootCoefficients_le rootCoefficients_le_e7).symm

/-- *The simple-root coefficients of the highest root of $`E_7`* are the Bourbaki marks
$`(2, 2, 3, 4, 3, 2, 1)`. -/
@[simp high]
theorem rootCoefficients_highestRoot_e7SimplyConnectedBase (i : Fin 7) :
    e7SimplyConnectedBase.rootCoefficients e7SimplyConnectedBase.highestRoot
        ⟨e7SimpleIndex i, by simp⟩ = ![2, 2, 3, 4, 3, 2, 1] i := by
  rw [highestRoot_e7SimplyConnectedBase, rootCoefficients_e7SimplyConnectedBase, e7Coroot_apply_62]

/-- *Every root of $`E_7` lies below the highest root* in the positive root cone. -/
theorem root_highestRoot_sub_mem_posRootCone_e7 (j : Fin 126) :
    e7SimplyConnectedRootDatum.root e7SimplyConnectedBase.highestRoot -
        e7SimplyConnectedRootDatum.root j ∈
      posRootCone e7SimplyConnectedRootDatum e7SimplyConnectedBase := by
  rw [RootPairing.Base.root_sub_root_mem_posRootCone_iff, highestRoot_e7SimplyConnectedBase]
  exact rootCoefficients_le_e7 j

/-- The height of the highest root of $`E_7` is $`17`. -/
@[simp]
theorem height_highestRoot_e7SimplyConnectedBase :
    e7SimplyConnectedBase.height e7SimplyConnectedBase.highestRoot = 17 := by
  rw [e7SimplyConnectedBase.height_eq_sum_rootCoefficients_of_bijOn bijOn_e7SimpleIndex]
  simp only [rootCoefficients_highestRoot_e7SimplyConnectedBase]
  decide

/-- *The pinned $`E_7` datum has $`63` positive roots.* Exactly half of its $`126` roots are
positive, for any base. -/
@[simp]
theorem ncard_posRoots_e7SimplyConnectedRootDatum (b : e7SimplyConnectedRootDatum.Base) :
    (posRoots e7SimplyConnectedRootDatum b).ncard = 63 := by
  rw [ncard_posRoots_eq_natCard_div_two]
  norm_num

end TauCeti.DynkinType

end
