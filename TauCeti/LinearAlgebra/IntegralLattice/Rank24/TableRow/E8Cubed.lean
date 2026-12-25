/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.CoordinatePower
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Niemeier
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.D8Plus.Isometry
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Roots

import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Covolume
import scripts.DocRoles

set_option doc.verso true

/-!
# The table row $`E_8^3` and its 720-root shell

The row $`E_8^3` ({name}`TauCeti.RootfulNiemeierType.e8Cubed`) of Conway--Sloane's Table 16.1 has
three $`E_8` components and printed glue generator $`[000]`. Because each $`E_8` component is
already even and unimodular, its glue alphabet is trivial; the module of glue words of the row has a
single element, and the generated glue subgroup is $`\bot`. Conversely, every other row of the
rootful rank-24 table lists a nonzero printed glue word, so $`E_8^3` is the unique row whose glue
subgroup is trivial ({name}`TauCeti.RootfulNiemeierType.glueSubgroup_eq_bot_iff_eq_e8Cubed`) and
equivalently the unique row whose uniform table lattice {name}`TauCeti.RootfulNiemeierType.lattice`
of the row $`r` coincides with the orthogonal sum
{name}`TauCeti.RootfulNiemeierType.rootLattice` (of $`r`) of its component root lattices
({name}`TauCeti.RootfulNiemeierType.lattice_eq_rootLattice_iff_eq_e8Cubed`).

Constructed through the uniform gluing API as
{lean}`TauCeti.niemeierE8Cubed = TauCeti.RootfulNiemeierType.e8Cubed.lattice`, the lattice has the
literal carrier consisting of families of three rational 8-vectors whose twenty-four Bourbaki
simple-root coordinates are all integers ({forward}`TauCeti.mem_niemeierE8Cubed_carrier_iff`). Two
explicit coordinate-power isometries connect this table lattice to standard models on
{lean}`Fin 3 → Fin 8 → ℚ`:

* {forward}`TauCeti.e8CubedSimpleRootIsometry` identifies {name}`TauCeti.niemeierE8Cubed` with the
  coordinate power {lean}`TauCeti.IntegralLattice.typeE₈RootLattice.coordinatePower (Fin 3)`,
  keeping every simple-root coordinate;
* {forward}`TauCeti.e8CubedD8PlusIsometry` identifies {name}`TauCeti.niemeierE8Cubed` with
  Conway--Sloane's Euclidean block model $`(D_8^+)^3`, carrying each block's simple roots to the
  Bourbaki--Conway--Sloane vectors {name (full := TauCeti.IntegralLattice.e8GlueRoot)}`e8GlueRoot`
  of $`D_8^+ = D_8 \cup (s + D_8)` and intertwining the lattice form with the standard
  24-dimensional dot product ({forward}`TauCeti.sum_mul_e8CubedD8PlusIsometry`).

Unimodularity and the norm-$`2` representation number $`720` specialize directly from the uniform
table theorems {name}`TauCeti.RootfulNiemeierType.isUnimodular_lattice` and
{name}`TauCeti.RootfulNiemeierType.representationNumber_lattice_two`. Unlike rows with nontrivial
glue vectors, {name}`TauCeti.niemeierE8Cubed` is spanned over $`\mathbb{Z}` by its own norm-$`2`
shell ({forward}`TauCeti.span_vectorsOfNorm_two_niemeierE8Cubed_eq_top`). Combining the orthogonal
norm-shell decomposition of {name}`TauCeti.IntegralLattice.piVectorsOfNormTwoEquiv` with the
240-root Bourbaki enumeration {name}`TauCeti.IntegralLattice.typeE₈RootEquiv` yields the explicit
720-root shell equivalence {forward}`TauCeti.e8CubedRootEquiv`, together with minimum $`2` and
kissing number $`720`.

## Main declarations

* {forward}`TauCeti.niemeierE8Cubed_eq_rootLattice` and
  {forward}`TauCeti.mem_niemeierE8Cubed_carrier_iff`: identification with the component root lattice
  and literal integer-coordinate carrier.
* {forward}`TauCeti.e8CubedSimpleRootIsometry`: explicit isometry onto
  {lean}`TauCeti.IntegralLattice.typeE₈RootLattice.coordinatePower (Fin 3)`.
* {forward}`TauCeti.e8CubedD8PlusIsometry`: explicit isometry onto Conway--Sloane's Euclidean block
  power $`(D_8^+)^3`, with
  {forward}`TauCeti.sum_mul_e8CubedD8PlusIsometry`.
* {forward}`TauCeti.discriminant_niemeierE8Cubed`, {forward}`TauCeti.determinant_niemeierE8Cubed`:
  discriminant $`1` and determinant $`1`.
* {forward}`TauCeti.span_vectorsOfNorm_two_niemeierE8Cubed_eq_top`: the norm-$`2` roots span the
  whole lattice.
* {forward}`TauCeti.e8CubedRootVector`, {forward}`TauCeti.e8CubedRootEquiv`: explicit 720-vector
  enumeration of the norm-$`2` shell
  {forward_lean (ns := TauCeti.RootfulNiemeierType)}`niemeierE8Cubed.vectorsOfNorm 2`.
* {forward}`TauCeti.minimum_niemeierE8Cubed`, {forward}`TauCeti.kissingNumber_niemeierE8Cubed`:
  minimum $`2` and kissing number $`720`.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plate VII.
* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, 3rd ed., Chapter 4,
  §8.1, and Chapter 16, §1, Table 16.1.
* W. Ebeling, _Lattices and Codes_, 3rd ed., Chapters 1--3.
-/

public section

namespace TauCeti

namespace RootfulNiemeierType

open DynkinType

/-! ### Components of the row -/

/-- The row $`E_8^3` has three components. -/
@[simp]
theorem length_components_e8Cubed : e8Cubed.components.length = 3 :=
  List.length_replicate

/-- Every component of the row $`E_8^3` has type $`E_8`. -/
@[simp]
theorem componentType_e8Cubed (i : Fin e8Cubed.components.length) :
    e8Cubed.componentType i = E8 :=
  congrArg Subtype.val (List.getElem_replicate _)

end RootfulNiemeierType

/-! ### Literal carrier of {name}`niemeierE8Cubed` -/

/-- Because the glue subgroup of $`E_8^3` is trivial, {name}`niemeierE8Cubed` is literally the
orthogonal sum of the three component $`E_8` root lattices. -/
theorem niemeierE8Cubed_eq_rootLattice :
    niemeierE8Cubed = RootfulNiemeierType.e8Cubed.rootLattice :=
  (RootfulNiemeierType.lattice_eq_rootLattice_iff_eq_e8Cubed .e8Cubed).mpr rfl

/-- *Literal carrier of {name}`niemeierE8Cubed`*: a family of three rational vectors lies in the
table lattice $`E_8^3` if and only if all twenty-four of its Bourbaki simple-root coordinates are
integers. -/
theorem mem_niemeierE8Cubed_carrier_iff
    (x : ∀ i, Fin (RootfulNiemeierType.e8Cubed.componentType i).rank → ℚ) :
    x ∈ niemeierE8Cubed.carrier ↔ ∀ i j, ∃ z : ℤ, (z : ℚ) = x i j := by
  rw [niemeierE8Cubed_eq_rootLattice, IntegralLattice.mem_pi_carrier_iff]
  exact forall_congr' fun i ↦ DynkinType.mem_rootLattice_carrier_iff _ _ (x i)

/-! ### Simple-root coordinate-power model -/

/-- *The table lattice $`E_8^3` is the coordinate power $`E_8^3` in Bourbaki simple-root
coordinates*: an explicit isometry onto
{lean}`TauCeti.IntegralLattice.typeE₈RootLattice.coordinatePower (Fin 3)` keeping every coordinate.
-/
noncomputable def e8CubedSimpleRootIsometry :
    IntegralLattice.Isometry niemeierE8Cubed
      (IntegralLattice.typeE₈RootLattice.coordinatePower (Fin 3)) :=
  (IntegralLattice.Isometry.ofEq niemeierE8Cubed_eq_rootLattice).trans <|
    (IntegralLattice.Isometry.piCongrLeft
        (fun i ↦ (RootfulNiemeierType.e8Cubed.componentType i).rootLattice
          (RootfulNiemeierType.e8Cubed.isSimplyLaced_componentType i))
        (finCongr RootfulNiemeierType.length_components_e8Cubed.symm)).symm.trans <|
      IntegralLattice.Isometry.pi fun _ : Fin 3 ↦
        ((RootfulNiemeierType.e8Cubed.componentType _).rootLatticeIsometryOfEq _
            (RootfulNiemeierType.componentType_e8Cubed _) DynkinType.isSimplyLaced_E8).trans
          (IntegralLattice.Isometry.ofEq (DynkinType.rootLattice_E8 DynkinType.isSimplyLaced_E8))

/-- {name}`e8CubedSimpleRootIsometry` reads coordinate $`(k, j)` on {lean}`Fin 3 × Fin 8` directly
from the corresponding table coordinate. -/
theorem e8CubedSimpleRootIsometry_apply
    (x : ∀ i, Fin (RootfulNiemeierType.e8Cubed.componentType i).rank → ℚ)
    (k : Fin 3) (j : Fin 8) :
    e8CubedSimpleRootIsometry x k j =
      x (Fin.cast RootfulNiemeierType.length_components_e8Cubed.symm k)
        (Fin.cast (congrArg DynkinType.rank
          (RootfulNiemeierType.componentType_e8Cubed _)).symm j) := by
  rw [e8CubedSimpleRootIsometry]
  simp only [IntegralLattice.Isometry.trans_apply, IntegralLattice.Isometry.pi_apply,
    IntegralLattice.Isometry.piCongrLeft_symm_apply, IntegralLattice.Isometry.ofEq_apply]
  -- `rootLattice_E8` equates lattices on `Fin E8.rank → ℚ` and `Fin 8 → ℚ`, whose `Module`
  -- instances and index types agree at semireducible rather than `simp`'s instance transparency.
  exact (congrFun (IntegralLattice.Isometry.trans_apply _ _ _) j).trans <|
    (congrFun (IntegralLattice.Isometry.ofEq_apply (DynkinType.rootLattice_E8 _) _) j).trans <|
      DynkinType.rootLatticeIsometryOfEq_apply (s := .E8) _ _ _ _ _ j

/-- The inverse of {name}`e8CubedSimpleRootIsometry` writes a triple of $`E_8` vectors into the
table coordinates. -/
theorem e8CubedSimpleRootIsometry_symm_apply
    (y : Fin 3 → Fin 8 → ℚ)
    (i : Fin RootfulNiemeierType.e8Cubed.components.length)
    (j : Fin (RootfulNiemeierType.e8Cubed.componentType i).rank) :
    e8CubedSimpleRootIsometry.symm y i j =
      y (Fin.cast RootfulNiemeierType.length_components_e8Cubed i)
        (Fin.cast (congrArg DynkinType.rank
          (RootfulNiemeierType.componentType_e8Cubed i)) j) := by
  have key := e8CubedSimpleRootIsometry_apply (e8CubedSimpleRootIsometry.symm y)
    (Fin.cast RootfulNiemeierType.length_components_e8Cubed i)
    (Fin.cast (congrArg DynkinType.rank (RootfulNiemeierType.componentType_e8Cubed i)) j)
  rw [e8CubedSimpleRootIsometry.apply_symm_apply] at key
  refine Eq.trans ?_ key.symm
  have hcast : ∀ (i' : Fin RootfulNiemeierType.e8Cubed.components.length) (_ : i' = i)
      (j' : Fin (RootfulNiemeierType.e8Cubed.componentType i').rank),
      j'.val = j.val →
      e8CubedSimpleRootIsometry.symm y i j = e8CubedSimpleRootIsometry.symm y i' j' := by
    rintro _ rfl j' hj
    exact congrArg _ (Fin.ext hj.symm)
  exact hcast _ (Fin.ext rfl) _ rfl

/-! ### Conway--Sloane Euclidean $`(D_8^+)^3` block model -/

/-- *The table lattice $`E_8^3` in Conway--Sloane Euclidean coordinates*: an explicit isometry onto
$`(D_8^+)^3`, that is
{lean}`(IntegralLattice.checkerboardPlusLattice 8 (by decide)).coordinatePower (Fin 3)`, acting on
each 8-coordinate block by {name}`TauCeti.IntegralLattice.typeE₈IsometryD8Plus`. -/
noncomputable def e8CubedD8PlusIsometry :
    IntegralLattice.Isometry niemeierE8Cubed
      ((IntegralLattice.checkerboardPlusLattice 8 (by decide)).coordinatePower (Fin 3)) :=
  e8CubedSimpleRootIsometry.trans
    (IntegralLattice.Isometry.pi fun _ : Fin 3 ↦ IntegralLattice.typeE₈IsometryD8Plus)

/-- On each block {lean}`k : Fin 3`, {name}`e8CubedD8PlusIsometry` applies the
Bourbaki--Conway--Sloane comparison map
{name (full := TauCeti.IntegralLattice.e8GlueMap)}`e8GlueMap` to the {lean}`k`-th simple-root block.
-/
theorem e8CubedD8PlusIsometry_apply
    (x : ∀ i, Fin (RootfulNiemeierType.e8Cubed.componentType i).rank → ℚ) (k : Fin 3) :
    e8CubedD8PlusIsometry x k =
      IntegralLattice.e8GlueMap (e8CubedSimpleRootIsometry x k) := by
  rw [e8CubedD8PlusIsometry, IntegralLattice.Isometry.trans_apply,
    IntegralLattice.Isometry.pi_apply, IntegralLattice.typeE₈IsometryD8Plus_apply]

/-- On the {lean}`j`-th simple root of block {lean}`k`, {name}`e8CubedD8PlusIsometry` produces the
{lean}`j`-th Bourbaki glue root $`\operatorname{e8GlueRoot}(j)` of $`D_8^+` supported in block
{lean}`k`. -/
@[simp]
theorem e8CubedD8PlusIsometry_e8CubedSimpleRootIsometry_symm_single_typeE₈SimpleRoot
    (k : Fin 3) (j : Fin 8) :
    e8CubedD8PlusIsometry
        (e8CubedSimpleRootIsometry.symm (Pi.single k (IntegralLattice.typeE₈SimpleRoot j))) =
      Pi.single k (IntegralLattice.e8GlueRoot j) := by
  ext m c
  rw [e8CubedD8PlusIsometry_apply, e8CubedSimpleRootIsometry.apply_symm_apply]
  rcases eq_or_ne m k with rfl | hmk
  · simp [IntegralLattice.e8GlueMap_typeE₈SimpleRoot]
  · simp [Pi.single_eq_of_ne hmk]

/-- *The Conway--Sloane Euclidean dot product computes the bilinear form of
{name}`niemeierE8Cubed`*: the sum of coordinate products across all three 8-blocks equals
{lean}`niemeierE8Cubed.form x y`. -/
theorem sum_mul_e8CubedD8PlusIsometry
    (x y : ∀ i, Fin (RootfulNiemeierType.e8Cubed.componentType i).rank → ℚ) :
    (∑ k : Fin 3, ∑ j : Fin 8,
        e8CubedD8PlusIsometry x k j * e8CubedD8PlusIsometry y k j) =
      niemeierE8Cubed.form x y := by
  rw [← e8CubedD8PlusIsometry.map_app x y, IntegralLattice.pi_form,
    LinearMap.BilinForm.pi_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [IntegralLattice.checkerboardPlusLattice_form,
    IntegralLattice.checkerboardLattice_form_apply]

/-! ### Discriminant, root generation, and the 720-root shell -/

/-- The discriminant of {name}`niemeierE8Cubed` is $`1`. -/
@[simp]
theorem discriminant_niemeierE8Cubed : niemeierE8Cubed.discriminant = 1 :=
  niemeierE8Cubed.isUnimodular_iff_discriminant_eq_one.mp
    (RootfulNiemeierType.isUnimodular_lattice .e8Cubed)

/-- The signed determinant of {name}`niemeierE8Cubed` is $`1`. -/
@[simp]
theorem determinant_niemeierE8Cubed : niemeierE8Cubed.determinant = 1 :=
  (RootfulNiemeierType.isPosDef_lattice .e8Cubed).determinant_eq_one_of_isUnimodular
    (RootfulNiemeierType.isUnimodular_lattice .e8Cubed)

/-- In the ambient space, the norm-$`2` vectors of {name}`niemeierE8Cubed` span its entire carrier.
-/
theorem span_vectorsOfNorm_two_niemeierE8Cubed :
    Submodule.span ℤ
        ((fun x : niemeierE8Cubed ↦
          (x : ∀ i, Fin (RootfulNiemeierType.e8Cubed.componentType i).rank → ℚ)) ''
          niemeierE8Cubed.vectorsOfNorm 2) =
      niemeierE8Cubed.carrier :=
  (RootfulNiemeierType.span_vectorsOfNorm_two_lattice .e8Cubed).trans
    (congrArg IntegralLattice.carrier niemeierE8Cubed_eq_rootLattice.symm)

/-- *Unlike rows with nontrivial glue, {name}`niemeierE8Cubed` is generated over $`\mathbb{Z}` by
its norm-$`2` roots.* -/
@[simp]
theorem span_vectorsOfNorm_two_niemeierE8Cubed_eq_top :
    Submodule.span ℤ (niemeierE8Cubed.vectorsOfNorm 2) = ⊤ := by
  apply Submodule.map_injective_of_injective niemeierE8Cubed.carrier.injective_subtype
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  exact span_vectorsOfNorm_two_niemeierE8Cubed

/-- The $`(k, r)`-th root of {name}`niemeierE8Cubed`, obtained by placing the {lean}`r`-th Bourbaki
root of {name (full := TauCeti.IntegralLattice.typeE₈RootLattice)}`typeE₈RootLattice` in component
{lean}`k : Fin 3`. -/
noncomputable def e8CubedRootVector (k : Fin 3) (r : Fin 240) : niemeierE8Cubed :=
  e8CubedSimpleRootIsometry.carrierEquiv.symm
    ⟨Pi.single k (IntegralLattice.typeE₈RootVector r : Fin 8 → ℚ),
      IntegralLattice.single_mem_pi_carrier _ k (IntegralLattice.typeE₈RootVector r).property⟩

/-- In simple-root coordinates, {lean}`e8CubedRootVector k r` is
{lean}`IntegralLattice.typeE₈RootVector r` supported in component {lean}`k`. -/
@[simp]
theorem e8CubedSimpleRootIsometry_e8CubedRootVector (k : Fin 3) (r : Fin 240) :
    e8CubedSimpleRootIsometry (e8CubedRootVector k r) =
      Pi.single k (IntegralLattice.typeE₈RootVector r : Fin 8 → ℚ) := by
  rw [e8CubedRootVector, IntegralLattice.Isometry.coe_carrierEquiv_symm_apply,
    e8CubedSimpleRootIsometry.apply_symm_apply]

/-- Literal table coordinates of {lean}`e8CubedRootVector k r`: it agrees with the Bourbaki root
{lean}`DynkinType.e8Coroot r` in component {lean}`k` and vanishes in the other two components. -/
theorem e8CubedRootVector_apply (k : Fin 3) (r : Fin 240)
    (i : Fin RootfulNiemeierType.e8Cubed.components.length)
    (j : Fin (RootfulNiemeierType.e8Cubed.componentType i).rank) :
    (e8CubedRootVector k r :
        ∀ m, Fin (RootfulNiemeierType.e8Cubed.componentType m).rank → ℚ) i j =
      if Fin.cast RootfulNiemeierType.length_components_e8Cubed i = k then
        (DynkinType.e8Coroot r
          (Fin.cast (congrArg DynkinType.rank
            (RootfulNiemeierType.componentType_e8Cubed i)) j) : ℚ)
      else 0 := by
  rw [e8CubedRootVector, IntegralLattice.Isometry.coe_carrierEquiv_symm_apply,
    e8CubedSimpleRootIsometry_symm_apply]
  by_cases hik : Fin.cast RootfulNiemeierType.length_components_e8Cubed i = k <;> simp [hik]

/-- In Conway--Sloane $`(D_8^+)^3` coordinates, {lean}`e8CubedRootVector k r` is the Euclidean root
{lean}`IntegralLattice.e8GlueMap (IntegralLattice.typeE₈RootVector r)` supported in block {lean}`k`.
-/
@[simp]
theorem e8CubedD8PlusIsometry_e8CubedRootVector (k : Fin 3) (r : Fin 240) :
    e8CubedD8PlusIsometry (e8CubedRootVector k r) =
      Pi.single k (IntegralLattice.e8GlueMap (IntegralLattice.typeE₈RootVector r)) := by
  ext m c
  rw [e8CubedD8PlusIsometry_apply, e8CubedSimpleRootIsometry_e8CubedRootVector]
  rcases eq_or_ne m k with rfl | hmk
  · simp
  · simp [Pi.single_eq_of_ne hmk]

/-- Every enumerated root {lean}`e8CubedRootVector k r` has norm $`2`. -/
@[simp]
theorem norm_e8CubedRootVector (k : Fin 3) (r : Fin 240) :
    niemeierE8Cubed.norm (e8CubedRootVector k r) = 2 := by
  rw [IntegralLattice.norm_apply, ← e8CubedSimpleRootIsometry.map_app,
    ← IntegralLattice.norm_apply, e8CubedSimpleRootIsometry_e8CubedRootVector,
    IntegralLattice.norm_pi_single, IntegralLattice.norm_typeE₈RootVector]

/-- Every enumerated root {lean}`e8CubedRootVector k r` has integral norm $`2`. -/
@[simp]
theorem integralNorm_e8CubedRootVector (k : Fin 3) (r : Fin 240) :
    niemeierE8Cubed.integralNorm (e8CubedRootVector k r) = 2 := by
  exact_mod_cast (niemeierE8Cubed.integralNorm_cast _).trans (norm_e8CubedRootVector k r)

/-- *Explicit 720-element enumeration of the norm-$`2` shell of {name}`niemeierE8Cubed`*,
decomposing the shell across the three $`E_8` summands via
{name (full := TauCeti.IntegralLattice.piVectorsOfNormTwoEquiv)}`piVectorsOfNormTwoEquiv` and
indexing each summand shell by
{name (full := TauCeti.IntegralLattice.typeE₈RootEquiv)}`typeE₈RootEquiv`. -/
noncomputable def e8CubedRootEquiv :
    Fin 3 × Fin 240 ≃ niemeierE8Cubed.vectorsOfNorm 2 :=
  ((Equiv.prodCongr (Equiv.refl (Fin 3)) IntegralLattice.typeE₈RootEquiv).trans
      (Equiv.sigmaEquivProd (Fin 3) (IntegralLattice.typeE₈RootLattice.vectorsOfNorm 2)).symm).trans
    ((IntegralLattice.piVectorsOfNormTwoEquiv
        (fun _ : Fin 3 ↦ IntegralLattice.typeE₈RootLattice)
        (fun _ ↦ IntegralLattice.isPosDef_typeE₈RootLattice)
        (fun _ ↦ IntegralLattice.isEven_typeE₈RootLattice)).trans
      (e8CubedSimpleRootIsometry.symm.carrierEquiv.toEquiv.subtypeEquiv fun y ↦
        (e8CubedSimpleRootIsometry.symm.carrierEquiv_mem_vectorsOfNorm_iff y 2).symm))

/-- {name}`e8CubedRootEquiv` sends $`(k, r)` to {forward_lean}`e8CubedRootVector k r`. -/
@[simp]
theorem coe_e8CubedRootEquiv_apply (p : Fin 3 × Fin 240) :
    (e8CubedRootEquiv p : niemeierE8Cubed) = e8CubedRootVector p.1 p.2 := by
  apply Subtype.ext
  rw [e8CubedRootEquiv, e8CubedRootVector]
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd,
    id_eq, Equiv.sigmaEquivProd_symm_apply, Equiv.subtypeEquiv_apply, LinearEquiv.coe_toEquiv,
    IntegralLattice.Isometry.coe_carrierEquiv_apply,
    IntegralLattice.Isometry.coe_carrierEquiv_symm_apply,
    IntegralLattice.coe_piVectorsOfNormTwoEquiv_apply, IntegralLattice.typeE₈RootEquiv_apply]

/-- Distinct $`(k, r)` pairs give distinct root vectors in {name}`niemeierE8Cubed`. -/
theorem e8CubedRootVector_injective :
    Function.Injective (Function.uncurry e8CubedRootVector) := fun p q h ↦
  e8CubedRootEquiv.injective <| Subtype.ext <|
    (coe_e8CubedRootEquiv_apply p).trans (h.trans (coe_e8CubedRootEquiv_apply q).symm)

/-- A vector of {name}`niemeierE8Cubed` has norm $`2` if and only if it is one of the 720 enumerated
roots {forward_lean}`e8CubedRootVector k r`. -/
theorem norm_niemeierE8Cubed_eq_two_iff (x : niemeierE8Cubed) :
    niemeierE8Cubed.norm x = 2 ↔ ∃ k r, e8CubedRootVector k r = x := by
  rw [← IntegralLattice.mem_vectorsOfNorm]
  constructor
  · intro hx
    obtain ⟨⟨k, r⟩, hkr⟩ := e8CubedRootEquiv.surjective ⟨x, hx⟩
    exact ⟨k, r, (coe_e8CubedRootEquiv_apply (k, r)).symm.trans (congrArg Subtype.val hkr)⟩
  · rintro ⟨k, r, rfl⟩
    rw [← coe_e8CubedRootEquiv_apply (k, r)]
    exact (e8CubedRootEquiv (k, r)).property

/-- *The minimum of {name}`niemeierE8Cubed` is $`2`.* -/
@[simp]
theorem minimum_niemeierE8Cubed : niemeierE8Cubed.minimum = 2 :=
  (RootfulNiemeierType.isPosDef_lattice .e8Cubed).minimum_eq_two
    (RootfulNiemeierType.isEven_lattice .e8Cubed) (integralNorm_e8CubedRootVector 0 0)

/-- *The kissing number of {name}`niemeierE8Cubed` is $`720`.* -/
@[simp]
theorem kissingNumber_niemeierE8Cubed : niemeierE8Cubed.kissingNumber = 720 := by
  rw [IntegralLattice.kissingNumber_eq_representationNumber (by simp [minimum_niemeierE8Cubed]),
    minimum_niemeierE8Cubed, Nat.cast_ofNat]
  exact RootfulNiemeierType.representationNumber_lattice_two .e8Cubed

end TauCeti
