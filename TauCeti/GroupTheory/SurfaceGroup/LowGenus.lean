/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.GroupTheory.SurfaceGroup.Free
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Surface groups of small genus

This file identifies the surface groups $`S\pm(g, m)` of
{module}`TauCeti.GroupTheory.SurfaceGroup.Basic` for the smallest surfaces.

* *Genus zero with boundary.* In $`S^+(0, m + 1)` the relation $`p_1 \cdots p_{m+1} = 1` only
  determines the last peripheral element, so $`S^+(0, m + 1)` is free on $`p_1, \ldots, p_m`: this
  is the genus-zero case of {name}`TauCeti.SurfaceGroup.Orientable.freeBasis`. In particular the
  disc group $`S^+(0, 1)` is trivial and the pair-of-pants group $`S^+(0, 3)` is free of rank two on
  $`p_1` and $`p_2`, with $`p_3 = (p_1 p_2)^{-1}`.
* *The sphere.* $`S^+(0, 0)` has no generators, so it is trivial.
* *The torus.* $`S^+(1, 0) = \langle a, b | a^{-1} b^{-1} a b\rangle` is free abelian of rank two.
* *The projective plane.* $`S^-(1, 0) = \langle c | c^2\rangle` is cyclic of order two.

These are the first consistency checks on the presentations: the Euler characteristics
$`\chi = 2 - 2g - m` and $`\chi = 2 - g - m` of the disc, sphere, pair of pants, torus and
projective plane are $`1, 2, -1, 0, 1`, and in each case with boundary the group is free of rank
$`1 - \chi`. The closed orientable surface of genus two has $`\chi = -2`, and the Klein bottle, the
closed nonorientable surface of genus two, has $`\chi = 0`, like the torus.

## Main definitions

* {forward}`TauCeti.SurfaceGroup.Orientable.genusZeroBasis`: the free basis $`p_1, \ldots, p_m` of
  $`S^+(0, m + 1)`.
* {forward}`TauCeti.SurfaceGroup.Orientable.torusEquiv`: $`S^+(1, 0)` is isomorphic as a group to
  {lean}`Multiplicative (Fin 2 → ℤ)`.
* {forward}`TauCeti.SurfaceGroup.Nonorientable.projectivePlaneEquiv`:
  $`S^-(1, 0)` is isomorphic as a group to {lean}`Multiplicative (ZMod 2)`.

## Main results

* {forward}`TauCeti.SurfaceGroup.Orientable.instSubsingletonOrientableZeroZero` and
  {forward}`TauCeti.SurfaceGroup.Orientable.instSubsingletonOrientableZeroOne`: the sphere and disc
  groups are trivial.
* {forward}`TauCeti.SurfaceGroup.Orientable.commute_torus_a_b`: the two generators of the torus
  group commute.
* {forward}`TauCeti.SurfaceGroup.Nonorientable.natCard_projectivePlane`: $`S^-(1, 0)` has order two.
* {forward}`TauCeti.SurfaceGroup.Orientable.eulerChar_zero_zero`,
  {forward (full := TauCeti.SurfaceGroup.Orientable.eulerChar_zero_one)}`eulerChar_zero_one`,
  {forward (full := TauCeti.SurfaceGroup.Orientable.eulerChar_zero_three)}`eulerChar_zero_three`,
  {forward_lean (ns := TauCeti.SurfaceGroup.Orientable)}`eulerChar_one_zero`,
  {forward_lean (ns := TauCeti.SurfaceGroup.Orientable)}`eulerChar_two_zero` and
  {forward}`TauCeti.SurfaceGroup.Nonorientable.eulerChar_one_zero`,
  {forward_lean (ns := TauCeti.SurfaceGroup.Orientable)}`eulerChar_two_zero`: the Euler
  characteristics of the sphere, disc, pair of pants, torus, closed genus-two surface, projective
  plane and Klein bottle.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge
  University Press, 2002, Section 1.2 (the fundamental groups of the torus, the projective plane and
  the closed surfaces from their polygon presentations) and Section 2.2, p. 147 (the Euler
  characteristics $`\chi(M_g) = 2 - 2g` and $`\chi(N_g) = 2 - g` of the closed surfaces).
-/

public section

namespace TauCeti

namespace SurfaceGroup

open FreeGroup (of)

namespace Orientable

/-- The sphere group $`S^+(0, 0)` has no generators. -/
instance instIsEmptyOrientableGeneratorZeroZero : IsEmpty (OrientableGenerator 0 0) :=
  ⟨fun
    | .a i => i.elim0
    | .b i => i.elim0
    | .peripheral j => j.elim0⟩

/-- The orientable surface group $`S^+(0, 0)` of the sphere is trivial. -/
instance instSubsingletonOrientableZeroZero : Subsingleton (Orientable 0 0) := by
  refine subsingleton_of_forall_eq 1 fun x ↦ ?_
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
  rw [Subsingleton.elim w 1, map_one]

/-- The free basis $`p_1, \ldots, p_m` of the genus-zero orientable surface group $`S^+(0, m + 1)`:
the free basis of $`S^+(g, m + 1)` for $`g = 0`, indexed by {lean}`Fin m`. In particular the
pair-of-pants group $`S^+(0, 3)` is free on $`p_1` and $`p_2`. -/
def genusZeroBasis (m : ℕ) : FreeGroupBasis (Fin m) (Orientable 0 (m + 1)) :=
  (freeBasis 0 m).reindex ((Equiv.emptySum _ _).trans (Equiv.emptySum _ _))

@[simp]
theorem genusZeroBasis_apply {m : ℕ} (j : Fin m) :
    genusZeroBasis m j = peripheral 0 (m + 1) j.castSucc := by
  simp [genusZeroBasis]

/-- The orientable surface group $`S^+(0, 1)` of the disc is trivial. -/
instance instSubsingletonOrientableZeroOne : Subsingleton (Orientable 0 1) :=
  (equivFreeGroup 0 0).toEquiv.subsingleton

/-- The two generators of the torus group $`S^+(1, 0)` commute. -/
theorem commute_torus_a_b : Commute (a 1 0 0) (b 1 0 0) := by
  have h := orientableWord_a_b_peripheral 1 0
  simp only [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one] at h
  refine (inv_mul_eq_one.mp ?_).symm
  rw [mul_inv_rev, ← h]
  group

/-- The isomorphism from $`\mathbb{Z}^2` to the torus group $`S^+(1, 0)`, sending $`(x, y)` to
$`a^x \cdot b^y`; it is a homomorphism because {name}`a` and {name}`b` commute. -/
private def torusEquivSymm : Multiplicative (Fin 2 → ℤ) →* Orientable 1 0 where
  toFun v := a 1 0 0 ^ v.toAdd 0 * b 1 0 0 ^ v.toAdd 1
  map_one' := by simp
  map_mul' v w := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add, mul_assoc,
      (commute_torus_a_b.zpow_zpow (w.toAdd 0) (v.toAdd 1)).symm.left_comm]

/-- *The torus group is free abelian of rank two.* The orientable surface group $`S^+(1, 0)` is
isomorphic to $`\mathbb{Z}^2`, written multiplicatively, by sending {name}`a` and {name}`b` to the
two standard basis vectors. -/
def torusEquiv : Orientable 1 0 ≃* Multiplicative (Fin 2 → ℤ) :=
  MonoidHom.toMulEquiv
    (lift (fun _ ↦ .ofAdd (Pi.single 0 1)) (fun _ ↦ .ofAdd (Pi.single 1 1)) Fin.elim0
      (by simp [orientableWord_def]))
    torusEquivSymm
    (hom_ext (fun i ↦ by simp [Subsingleton.elim i 0, torusEquivSymm])
      (fun i ↦ by simp [Subsingleton.elim i 0, torusEquivSymm]) fun j ↦ j.elim0)
    (MonoidHom.ext fun v ↦ by
      ext k
      fin_cases k <;> simp [torusEquivSymm])

@[simp]
theorem torusEquiv_a (i : Fin 1) : torusEquiv (a 1 0 i) = .ofAdd (Pi.single 0 1) := by
  simp [torusEquiv]

@[simp]
theorem torusEquiv_b (i : Fin 1) : torusEquiv (b 1 0 i) = .ofAdd (Pi.single 1 1) := by
  simp [torusEquiv]

@[simp]
theorem torusEquiv_symm_apply (v : Multiplicative (Fin 2 → ℤ)) :
    torusEquiv.symm v = a 1 0 0 ^ v.toAdd 0 * b 1 0 0 ^ v.toAdd 1 :=
  (rfl)

/-- The sphere, the closed orientable surface of genus zero, has Euler characteristic $`2`. -/
@[simp]
theorem eulerChar_zero_zero : eulerChar 0 0 = 2 := by norm_num [eulerChar_def]

/-- The disc, of genus zero with one boundary component, has Euler characteristic $`1`. -/
@[simp]
theorem eulerChar_zero_one : eulerChar 0 1 = 1 := by norm_num [eulerChar_def]

/-- The pair of pants, of genus zero with three boundary components, has Euler
characteristic $`-1`. -/
@[simp]
theorem eulerChar_zero_three : eulerChar 0 3 = -1 := by norm_num [eulerChar_def]

/-- The torus, the closed orientable surface of genus one, has Euler characteristic $`0`. -/
@[simp]
theorem eulerChar_one_zero : eulerChar 1 0 = 0 := by norm_num [eulerChar_def]

/-- The closed orientable surface of genus two has Euler characteristic $`-2`. -/
@[simp]
theorem eulerChar_two_zero : eulerChar 2 0 = -2 := by norm_num [eulerChar_def]

end Orientable

namespace Nonorientable

/-- The homomorphism from $`\mathbb{Z} / 2` to the projective-plane group $`S^-(1, 0)`, sending the
generator to {name}`c`; it is well defined because $`c^2 = 1`. -/
private def projectivePlaneEquivSymm : Multiplicative (ZMod 2) →* Nonorientable 1 0 :=
  AddMonoidHom.toMultiplicativeLeft <| ZMod.lift 2
    ⟨zmultiplesHom _ (Additive.ofMul (c 1 0 0)), by
      have h := nonorientableWord_c_peripheral 1 0
      simp only [nonorientableWord_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one] at h
      simp [← ofMul_zpow, h]⟩

private theorem projectivePlaneEquivSymm_intCast (k : ℤ) :
    projectivePlaneEquivSymm (.ofAdd (k : ZMod 2)) = c 1 0 0 ^ k := by
  simp [projectivePlaneEquivSymm, ZMod.lift_coe]

/-- *The projective-plane group has order two.* The nonorientable surface group $`S^-(1, 0)` is
isomorphic to $`\mathbb{Z} / 2`, written multiplicatively, by sending {name}`c` to the generator. -/
def projectivePlaneEquiv : Nonorientable 1 0 ≃* Multiplicative (ZMod 2) :=
  MonoidHom.toMulEquiv
    (lift (fun _ ↦ .ofAdd 1) Fin.elim0 (by simp [nonorientableWord_def]; rfl))
    projectivePlaneEquivSymm
    (hom_ext (fun i ↦ by
      simpa [Subsingleton.elim i 0] using projectivePlaneEquivSymm_intCast 1) fun j ↦ j.elim0)
    (MonoidHom.ext fun x ↦ by
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
      rw [MonoidHom.comp_apply, ← ofAdd_toAdd x, ← hk, projectivePlaneEquivSymm_intCast, map_zpow,
        lift_c, ← ofAdd_zsmul, zsmul_one, MonoidHom.id_apply])

@[simp]
theorem projectivePlaneEquiv_c (i : Fin 1) : projectivePlaneEquiv (c 1 0 i) = .ofAdd 1 := by
  simp [projectivePlaneEquiv]

@[simp]
theorem projectivePlaneEquiv_symm_ofAdd_intCast (k : ℤ) :
    projectivePlaneEquiv.symm (.ofAdd (k : ZMod 2)) = c 1 0 0 ^ k :=
  projectivePlaneEquivSymm_intCast k

/-- The nonorientable surface group $`S^-(1, 0)` of the projective plane has order two. -/
theorem natCard_projectivePlane : Nat.card (Nonorientable 1 0) = 2 := by
  rw [Nat.card_congr (projectivePlaneEquiv.toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]

/-- The projective plane, the closed nonorientable surface of genus one, has Euler
characteristic $`1`. -/
@[simp]
theorem eulerChar_one_zero : eulerChar 1 0 = 1 := by norm_num [eulerChar_def]

/-- The Klein bottle, the closed nonorientable surface of genus two, has Euler characteristic $`0`,
the same as the torus. -/
@[simp]
theorem eulerChar_two_zero : eulerChar 2 0 = 0 := by norm_num [eulerChar_def]

end Nonorientable

end SurfaceGroup

end TauCeti
