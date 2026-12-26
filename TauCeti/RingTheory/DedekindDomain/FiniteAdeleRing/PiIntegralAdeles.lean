/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.LinearAlgebra.Pi.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral vectors $`\hat{O}^i` of the finite adeles

Let $`R` be a Dedekind domain with fraction field $`K` and $`\hat{O} = \prod_v \mathcal{O}_v` the
integral finite adeles ({name}`IsDedekindDomain.FiniteAdeleRing.integralAdeles`). For an index type
$`\iota`, the vectors of $`\mathbb{A}_f^i` all of whose coordinates are integral form the additive
subgroup $`\hat{O}^i`, the standard lattice of $`\mathbb{A}_f^i`. For finite $`\iota` it is open, as
{forward_lean}`Ô` is.

For the finite adeles of a CM field it carries the lattice vacuum of the Weil representation at
the finite places.

## Main definitions

* {forward}`IsDedekindDomain.FiniteAdeleRing.piIntegralAdeles` of $`R`, $`K`, $`\iota`: the
  additive subgroup $`\hat{O}^i` of $`\iota \to \operatorname{FiniteAdeleRing}(R, K)`.

## Main results

* {forward}`IsDedekindDomain.FiniteAdeleRing.mem_piIntegralAdeles`,
  {forward}`IsDedekindDomain.FiniteAdeleRing.coe_piIntegralAdeles`: membership is integrality of
  every coordinate, and $`\hat{O}^i` is the box {forward_lean}`Set.univ.pi fun _ ↦ Ô`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.mem_comap_piIntegralAdeles`: a vector lies in the
  preimage of $`\hat{O}^i` under a matrix $`A` exactly when every coordinate of $`A a` is integral.
* {forward}`IsDedekindDomain.FiniteAdeleRing.toAddSubgroup_range_compLeft_algebraLinearMap`:
  $`\hat{O}^i` is the image of the {forward_lean}`Ô`-module {forward_lean}`ι → Ô`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.isOpen_piIntegralAdeles`: $`\hat{O}^i` is open for
  finite $`\iota`.
-/

public section

noncomputable section

open scoped Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable (R : Type*) [CommRing R] [IsDedekindDomain R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] (ι : Type*)

/-- The *integral vectors* $`\hat{O}^i`: the additive subgroup of {lean}`ι → FiniteAdeleRing R K` of
the vectors all of whose coordinates are integral finite adeles. -/
def piIntegralAdeles : AddSubgroup (ι → FiniteAdeleRing R K) :=
  AddSubgroup.pi Set.univ fun _ ↦ (integralAdeles R K).toSubring.toAddSubgroup

variable {R K ι}

/-- A vector lies in $`\hat{O}^i` exactly when each of its coordinates is integral. -/
@[simp]
theorem mem_piIntegralAdeles {x : ι → FiniteAdeleRing R K} :
    x ∈ piIntegralAdeles R K ι ↔ ∀ i, x i ∈ integralAdeles R K := by
  simp [piIntegralAdeles, AddSubgroup.mem_pi]

/-- $`\hat{O}^i` is the image of the {forward_lean}`Ô`-module {forward_lean}`ι → Ô` under the
coordinatewise inclusion. -/
@[simp]
theorem toAddSubgroup_range_compLeft_algebraLinearMap :
    (LinearMap.range ((Algebra.linearMap (integralAdeles R K) (FiniteAdeleRing R K)).compLeft
      ι)).toAddSubgroup = piIntegralAdeles R K ι := by
  ext x
  rw [Submodule.mem_toAddSubgroup, Subalgebra.mem_range_compLeft_algebraLinearMap_iff,
    mem_piIntegralAdeles]

/-- A vector lies in the preimage of $`\hat{O}^i` under a matrix {lean}`A` exactly when its image
under {lean}`A` is integral in every coordinate. -/
theorem mem_comap_piIntegralAdeles {m : Type*} [Fintype ι]
    {A : Matrix m ι (FiniteAdeleRing R K)} {a : ι → FiniteAdeleRing R K} :
    a ∈ (piIntegralAdeles R K m).comap A.mulVecLin.toAddMonoidHom ↔
      ∀ i, (A *ᵥ a) i ∈ integralAdeles R K := by
  simp only [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply,
    mem_piIntegralAdeles]

variable (R K ι)

/-- $`\hat{O}^i` is the box with every factor {forward_lean}`Ô`. -/
theorem coe_piIntegralAdeles :
    (piIntegralAdeles R K ι : Set (ι → FiniteAdeleRing R K)) =
      Set.univ.pi fun _ ↦ (integralAdeles R K : Set (FiniteAdeleRing R K)) := by
  ext x
  simp

/-- For finite {lean}`ι`, $`\hat{O}^i` is open in {lean}`ι → FiniteAdeleRing R K`. -/
theorem isOpen_piIntegralAdeles [Finite ι] :
    IsOpen (piIntegralAdeles R K ι : Set (ι → FiniteAdeleRing R K)) := by
  rw [coe_piIntegralAdeles]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_integralAdeles R K

end IsDedekindDomain.FiniteAdeleRing
