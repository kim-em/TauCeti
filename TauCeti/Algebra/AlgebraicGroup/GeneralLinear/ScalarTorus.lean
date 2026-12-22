/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Center
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Points
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The scalar subgroup of the general linear group

The scalar matrices $`t \mapsto t \cdot 1` form the homomorphism
$`\mathbb{G}_m \to \operatorname{GL}_n` given by the weight cocharacter with every weight equal to
$`1`, that is, {name}`TauCeti.GeneralLinear.weightCocharacter` applied to the constant
function $`1`. On points it is
{name}`TauCeti.GeneralLinear.scalarTorusPoints`. The kernel of its comorphism cuts out the
scheme-theoretic image of $`\mathbb{G}_m`, the scalar subgroup of $`\operatorname{GL}_n`: a copy of
$`\mathbb{G}_m` for $`0 < n`, trivial for $`n = 0`.

Over a field the scalar subgroup is the center: a coordinate function lies in
{name}`TauCeti.CommHopfAlgCat.centerDefiningIdeal` exactly when it vanishes on scalar matrices. One
inclusion is centrality of scalar points, read at the universal point of $`\mathbb{G}_m`; the other
is that the universally central quotient point of the center is a scalar point
({name}`TauCeti.GeneralLinear.mem_centerPointsSubgroup_iff_exists_scalarTorusPoints`).

## Main declarations

* {forward}`TauCeti.GeneralLinear.weightCocharacterPoints_const_one`: the weight cocharacter with
  all weights $`1` is the scalar-matrix map on points.
* {forward}`TauCeti.GeneralLinear.mem_centerDefiningIdeal_iff`: a coordinate function lies in the
  center ideal of $`\operatorname{GL}_n` exactly when it vanishes on scalar matrices.
* {forward}`TauCeti.GeneralLinear.ker_weightCocharacter_const_one`: the center ideal of
  $`\operatorname{GL}_n` is the kernel of the scalar cocharacter, so the center is the scalar
  subgroup.
* {forward}`TauCeti.GeneralLinear.ker_weightCocharacter_const`: for $`m \ne 0`, the kernel of
  $`t \mapsto t^m \cdot 1` is still the center ideal.
-/
public section

open CategoryTheory WithConv
open scoped LaurentPolynomial

namespace TauCeti.GeneralLinear

universe u w

variable {R : Type u} [CommRing R] (n : ℕ)

/-- The weight cocharacter with every weight equal to $`1` is the scalar-matrix map on points. -/
theorem weightCocharacterPoints_const_one {A : Type w} [CommRing A] [Algebra R A]
    (f : WithConv (R[T;T⁻¹] →ₐ[R] A)) :
    weightCocharacterPoints (N := n) (fun _ ↦ 1) f = scalarTorusPoints n f := by
  apply (pointsMulEquiv (R := R) (A := A) n).injective
  rw [pointsMulEquiv_weightCocharacterPoints, pointsMulEquiv_scalarTorusPoints]
  ext i j
  simp [Matrix.diagonal_apply]

section Field

variable (k : Type u) [Field k]

/-- Scalar matrices are central: a coordinate function in the center ideal vanishes on scalar
matrices. -/
private theorem centerDefiningIdeal_le_ker {x : coordinateHopfAlgebra k n}
    (hx : x ∈ CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n)) :
    weightCocharacter (R := k) (N := n) (fun _ ↦ 1) x = 0 := by
  let p : WithConv (k[T;T⁻¹] →ₐ[k] k[T;T⁻¹]) := toConv (AlgHom.id k k[T;T⁻¹])
  have hp := scalarTorusPoints_mem_centerPointsSubgroup n p
  rw [← weightCocharacterPoints_const_one, ← mapDomain_weightCocharacter,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hp
  simpa only [BialgHom.mapDomain_apply_apply, p, ofConv_toConv, AlgHom.id_apply] using hp x hx

/-- The center of $`\operatorname{GL}_n` consists of scalars: a coordinate function vanishing on
scalar matrices lies in the center ideal. -/
private theorem mem_centerDefiningIdeal_of_ker {x : coordinateHopfAlgebra k n}
    (hx : weightCocharacter (R := k) (N := n) (fun _ ↦ 1) x = 0) :
    x ∈ CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n) := by
  let I := CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n)
  let A : CommAlgCat.{u} k := CommAlgCat.of k (coordinateHopfAlgebra k n ⧸ I.toIdeal)
  let q : WithConv (coordinateHopfAlgebra k n →ₐ[k] A) :=
    toConv (Ideal.Quotient.mkₐ k I.toIdeal)
  have hq : q ∈ CommHopfAlgCat.centerPointsSubgroup (coordinateHopfAlgebra k n) A := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro y hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (HopfIdeal.mem_toIdeal.mpr hy)
  obtain ⟨f, hf⟩ := (mem_centerPointsSubgroup_iff_exists_scalarTorusPoints n A q).mp hq
  rw [← weightCocharacterPoints_const_one, ← mapDomain_weightCocharacter] at hf
  have hqx : q.ofConv x = 0 := by
    rw [← hf, BialgHom.mapDomain_apply_apply, hx, map_zero]
  exact HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hqx)

/-- *The center of $`\operatorname{GL}_n` is its scalar subgroup*: a coordinate function lies in the
center ideal exactly when it vanishes on scalar matrices. -/
theorem mem_centerDefiningIdeal_iff {x : coordinateHopfAlgebra k n} :
    x ∈ CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n) ↔
      weightCocharacter (R := k) (N := n) (fun _ ↦ 1) x = 0 :=
  ⟨centerDefiningIdeal_le_ker n k, mem_centerDefiningIdeal_of_ker n k⟩

/-- *The center of $`\operatorname{GL}_n` is its scalar subgroup*: the center ideal is the kernel of
the cocharacter $`t \mapsto t \cdot 1`. -/
theorem ker_weightCocharacter_const_one :
    HopfIdeal.ker (weightCocharacter (R := k) (N := n) (fun _ ↦ 1)) =
      CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n) := by
  ext x
  rw [HopfIdeal.mem_ker, mem_centerDefiningIdeal_iff]

/-- For $`m \ne 0`, the cocharacter $`t \mapsto t^m \cdot 1` has the same kernel as
$`t \mapsto t \cdot 1`: the center ideal of $`\operatorname{GL}_n`. Scheme-theoretically its image
is the whole scalar subgroup. -/
theorem ker_weightCocharacter_const {m : ℤ} (hm : m ≠ 0) :
    HopfIdeal.ker (weightCocharacter (R := k) (N := n) (fun _ ↦ m)) =
      CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n) := by
  have hpow := powCocharacter_weightCocharacter (R := k) (N := n) (fun _ ↦ 1) m
  simp only [one_mul] at hpow
  ext x
  rw [HopfIdeal.mem_ker, mem_centerDefiningIdeal_iff, ← hpow,
    BialgHom.powCocharacter_apply_eq_zero_iff _ hm]

end Field

end TauCeti.GeneralLinear
