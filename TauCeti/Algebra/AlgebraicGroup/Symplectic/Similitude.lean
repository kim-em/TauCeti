/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The symplectic similitude group scheme $`\operatorname{GSp}_{2m}`

For a commutative ring $`R` and $`m : \mathbb{N}`, the symplectic similitude group scheme
$`\operatorname{GSp}_{2m}` is the closed subgroup scheme of
$`\operatorname{GL} (m + m) \times \mathbb{G}_m` of pairs $`(h, r)` with

```
h Jₘ hᵀ = r Jₘ,
```

for $`J_m` the standard alternating form in {forward_lean}`Fin (m + m)` coordinates: the
specialization of the {name}`TauCeti.ConstantFormSimilitude.groupScheme` construction at $`C = J_m`.
Its multiplier character $`\nu : \operatorname{GSp}_{2m} \to \mathbb{G}_m` is $`(h, r) \mapsto r`.
On every commutative $`R`-algebra $`A`, its points are the pairs $`(h, r)` in
$`\operatorname{GL} (m + m) (A) \times A^x` with $`h J_m h^T = r J_m`
({forward}`TauCeti.SymplecticSimilitude.pointsMulEquiv`); since $`J_m^2 = -1`, this is equivalent to
the column convention $`h^T J_m h = r J_m`
({forward}`TauCeti.SymplecticSimilitude.mem_pointsSubgroup_iff'`, via
{name}`TauCeti.transpose_mul_JFin_mul_eq_smul`). The sign of $`J_m` does not matter, so these are
also the similitudes of $`-J_m = [[0, I], [-I, 0]]`.

A point lies in the kernel of the multiplier exactly when it is a pair $`(h, 1)` with $`h`
symplectic ({forward}`TauCeti.SymplecticSimilitude.mem_ker_multiplierPoints_iff`); such pairs are
built with {forward}`TauCeti.SymplecticSimilitude.mk_one_mem_pointsSubgroup`. For $`m = 1` the
multiplier is the determinant, so that $`\operatorname{GSp}_2(A) \simeq \operatorname{GL}_2(A)`
({forward}`TauCeti.SymplecticSimilitude.pointsMulEquivGLTwo`).

The multiplier has a section: the Siegel cocharacter
$`\mu(r) = \operatorname{diag}(1, \ldots, 1, r, \ldots, r)` ({name}`TauCeti.GSp.siegelCocharacter`,
read in {forward_lean}`Fin (m + m)` coordinates as {name}`TauCeti.GSp.siegelCocharacterFin`), with
$`m` entries $`1` followed by $`m` entries $`r`, satisfies $`\mu(r) J_m \mu(r)^T = r J_m`
({name}`TauCeti.GSp.siegelCocharacterFin_mul_JFin_mul_transpose`), so $`r \mapsto (\mu(r), r)`
splits the multiplier on points ({forward}`TauCeti.SymplecticSimilitude.siegelCocharacterPoints`).

## Main declarations

* {forward}`TauCeti.SymplecticSimilitude.definingHopfIdeal`,
  {forward}`TauCeti.SymplecticSimilitude.coordinateHopfAlgebra`,
  {forward}`TauCeti.SymplecticSimilitude.groupScheme` and
  {forward}`TauCeti.SymplecticSimilitude.inclusion`: the Hopf ideal of $`h J_m h^T - r J_m`, the
  coordinate Hopf algebra, and the group scheme $`\operatorname{GSp}_{2m}` with its closed immersion
  into $`\operatorname{GL} (m + m) \times \mathbb{G}_m`.
* {forward}`TauCeti.SymplecticSimilitude.multiplier`: the multiplier character
  $`\nu : \operatorname{GSp}_{2m} \to \mathbb{G}_m`.
* {forward}`TauCeti.SymplecticSimilitude.pointsSubgroup` and
  {forward}`TauCeti.SymplecticSimilitude.pointsMulEquiv`: the group of points, natural in the value
  algebra ({forward}`TauCeti.SymplecticSimilitude.pointsMulEquiv_mapValue`).
* {forward}`TauCeti.SymplecticSimilitude.multiplierPoints` and
  {forward}`TauCeti.SymplecticSimilitude.mem_ker_multiplierPoints_iff`: the multiplier on points; a
  point is in its kernel exactly when it is a pair $`(h, 1)` with $`h` symplectic
  ({forward}`TauCeti.SymplecticSimilitude.mk_one_mem_pointsSubgroup` builds such pairs).
* {forward}`TauCeti.SymplecticSimilitude.pointsMulEquivGLTwo`:
  $`\operatorname{GSp}_2(A) \simeq \operatorname{GL}_2(A)`, with multiplier the determinant
  ({forward}`TauCeti.SymplecticSimilitude.det_pointsMulEquivGLTwo`), natural in the value algebra
  ({forward}`TauCeti.SymplecticSimilitude.pointsMulEquivGLTwo_mapValue`).
* {forward}`TauCeti.SymplecticSimilitude.siegelCocharacterPoints`: the section
  $`r \mapsto (\mu(r), r)` of the multiplier on points, with
  {forward (full := TauCeti.SymplecticSimilitude.multiplierPoints_siegelCocharacterPoints)}`multiplierPoints_siegelCocharacterPoints`;
  hence the multiplier $`\operatorname{GSp}_{2m}(A) \to A^\times` is surjective
  ({forward}`TauCeti.SymplecticSimilitude.multiplierPoints_surjective`).

## References

* J. S. Milne, _Algebraic Groups_ (2017), 2.10, for the group-valued functors cut out of
  $`\operatorname{GL}_n` by a constant form; $`\operatorname{Sp}_{2m}` is the multiplier-one part of
  $`\operatorname{GSp}_{2m}`.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.SymplecticSimilitude

universe u w

variable (R : Type u) [CommRing R] (m : ℕ)

/-! ### The symplectic specialization of the similitude construction -/

/-- *The Hopf ideal of $`\operatorname{GSp}_{2m}`*: the ideal of the coordinate Hopf algebra of
$`\operatorname{GL} (m + m) \times \mathbb{G}_m` generated by the entries of $`X J_m X^T - r J_m`.
-/
noncomputable abbrev definingHopfIdeal :
    HopfIdeal R (ConstantFormSimilitude.ambientHopfAlgebra R (m + m)) :=
  ConstantFormSimilitude.definingHopfIdeal R (m + m) (JFin m R)

/-- The coordinate Hopf algebra of $`\operatorname{GSp}_{2m}`. -/
noncomputable abbrev coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  ConstantFormSimilitude.coordinateHopfAlgebra R (m + m) (JFin m R)

/-- *The symplectic similitude group scheme $`\operatorname{GSp}_{2m}`* over {lean}`R`. -/
noncomputable abbrev groupScheme := ConstantFormSimilitude.groupScheme R (m + m) (JFin m R)

/-- The closed immersion of $`\operatorname{GSp}_{2m}` into
$`\operatorname{GL} (m + m) \times \mathbb{G}_m`. -/
noncomputable abbrev inclusion := ConstantFormSimilitude.inclusion R (m + m) (JFin m R)

/-- *The multiplier character* $`\nu : \operatorname{GSp}_{2m} \to \mathbb{G}_m`,
$`(h, r) \mapsto r`. -/
noncomputable abbrev multiplier := ConstantFormSimilitude.multiplier R (m + m) (JFin m R)

/-! ### Algebra-valued points -/

section Points

variable (A : Type w) [CommRing A] [Algebra R A]

/-- The group $`\operatorname{GSp}_{2m}(A)` of symplectic similitudes: pairs $`(h, r)` in
$`\operatorname{GL} (m + m) (A) \times A^x` with $`h J_m h^T = r J_m`. -/
abbrev pointsSubgroup : Subgroup (GL (Fin (m + m)) A × Aˣ) :=
  ConstantFormSimilitude.pointsSubgroup R (m + m) (JFin m R) A

variable {R m A}

/-- Membership in $`\operatorname{GSp}_{2m}(A)`, in the row convention $`h J_m h^T = r J_m`. -/
theorem mem_pointsSubgroup_iff (p : GL (Fin (m + m)) A × Aˣ) :
    p ∈ pointsSubgroup R m A ↔
      (p.1 : Matrix (Fin (m + m)) (Fin (m + m)) A) * JFin m A *
          (p.1 : Matrix (Fin (m + m)) (Fin (m + m)) A)ᵀ = (p.2 : A) • JFin m A := by
  rw [ConstantFormSimilitude.mem_pointsSubgroup_iff, JFin_map]

/-- *Membership in $`\operatorname{GSp}_{2m}(A)` in the column convention* $`h^T J_m h = r J_m`. -/
theorem mem_pointsSubgroup_iff' (p : GL (Fin (m + m)) A × Aˣ) :
    p ∈ pointsSubgroup R m A ↔
      (p.1 : Matrix (Fin (m + m)) (Fin (m + m)) A)ᵀ * JFin m A *
          (p.1 : Matrix (Fin (m + m)) (Fin (m + m)) A) = (p.2 : A) • JFin m A := by
  rw [mem_pointsSubgroup_iff]
  refine ⟨transpose_mul_JFin_mul_eq_smul p.2, fun h => ?_⟩
  have := transpose_mul_JFin_mul_eq_smul (M := (p.1 : Matrix _ _ A)ᵀ) p.2
    (by rwa [Matrix.transpose_transpose])
  rwa [Matrix.transpose_transpose] at this

variable (R m A)

/-- *The points identification*: the group of algebra-valued points of the coordinate Hopf
algebra of $`\operatorname{GSp}_{2m}` is $`\operatorname{GSp}_{2m}(A)`. -/
noncomputable abbrev pointsMulEquiv :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A) ≃*
      pointsSubgroup R m A :=
  ConstantFormSimilitude.pointsMulEquiv R (m + m) (JFin m R)

/-- The multiplier on points, $`\operatorname{GSp}_{2m}(A) \to A^\times`, $`(h, r) \mapsto r`. -/
abbrev multiplierPoints : pointsSubgroup R m A →* Aˣ :=
  ConstantFormSimilitude.multiplierPoints R (m + m) (JFin m R) A

variable {R m A}

/-- The multiplier of a point is its unit component. -/
theorem multiplierPoints_apply (p : pointsSubgroup R m A) :
    multiplierPoints R m A p = (p : GL (Fin (m + m)) A × Aˣ).2 :=
  ConstantFormSimilitude.multiplierPoints_apply R (m + m) (JFin m R) p

/-- Under the points identification, the multiplier on points is the multiplier character. -/
theorem multiplierPoints_pointsMulEquiv
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A)) :
    ((multiplierPoints R m A (pointsMulEquiv R m A f) : Aˣ) : A) =
      f.ofConv ((ConstantFormSimilitude.multiplierCoordinateMap R (m + m) (JFin m R)).hom
        (LaurentPolynomial.T 1)) :=
  ConstantFormSimilitude.multiplierPoints_pointsMulEquiv R (m + m) (JFin m R) f

/-- *The points identification is natural in the value algebra*: post-composing a point with
{lean}`phi` maps its similitude $`(h, r)` to $`(\operatorname{phi}(h), \operatorname{phi}(r))`. -/
theorem pointsMulEquiv_mapValue {B : Type*} [CommRing B] [Algebra R B] (phi : A →ₐ[R] B)
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R m) (CommAlgCat.of R A)) :
    pointsMulEquiv R m B (AlgHom.mapValue (H := coordinateHopfAlgebra R m) phi f) =
      ConstantFormSimilitude.pointsSubgroupMap R (m + m) (JFin m R) phi
        (pointsMulEquiv R m A f) :=
  ConstantFormSimilitude.pointsMulEquiv_mapValue R (m + m) (JFin m R) phi f

/-- *The kernel of the multiplier*: a similitude lies in the kernel of the multiplier exactly
when it is a pair $`(h, 1)` with $`h` symplectic. Such pairs are built with
{forward}`TauCeti.SymplecticSimilitude.mk_one_mem_pointsSubgroup`. -/
theorem mem_ker_multiplierPoints_iff (p : pointsSubgroup R m A) :
    p ∈ (multiplierPoints R m A).ker ↔
      (p : GL (Fin (m + m)) A × Aˣ).1 ∈ GLSymplecticFin m A ∧
        (p : GL (Fin (m + m)) A × Aˣ).2 = 1 := by
  rw [MonoidHom.mem_ker, multiplierPoints_apply, GLSymplecticFin.mem_iff]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have hp := (mem_pointsSubgroup_iff _).mp p.property
  rwa [h, Units.val_one, one_smul] at hp

/-- A symplectic matrix with multiplier $`1` is a similitude. -/
theorem mk_one_mem_pointsSubgroup {h : GL (Fin (m + m)) A} (hh : h ∈ GLSymplecticFin m A) :
    (h, (1 : Aˣ)) ∈ pointsSubgroup R m A := by
  rw [mem_pointsSubgroup_iff, Units.val_one, one_smul]
  exact GLSymplecticFin.mem_iff.mp hh

/-! ### $`\operatorname{GSp}_2 = \operatorname{GL}_2` -/

/-- *In rank two the multiplier is the determinant*: $`(h, r) \in \operatorname{GSp}_2(A)` exactly
when $`r = \det h`. -/
theorem mem_pointsSubgroup_one_iff (p : GL (Fin (1 + 1)) A × Aˣ) :
    p ∈ pointsSubgroup R 1 A ↔ p.2 = Matrix.GeneralLinearGroup.det p.1 := by
  rw [mem_pointsSubgroup_iff, mul_JFin_one_mul_transpose_eq_smul_iff, Units.ext_iff,
    Matrix.GeneralLinearGroup.val_det_apply, eq_comm]

variable (R A)

/-- *$`\operatorname{GSp}_2 = \operatorname{GL}_2`*: every invertible $`2 \times 2` matrix is a
symplectic similitude, with multiplier its determinant. -/
noncomputable def pointsSubgroupOneMulEquiv :
    GL (Fin (1 + 1)) A ≃* pointsSubgroup R 1 A where
  toFun h := ⟨(h, Matrix.GeneralLinearGroup.det h), (mem_pointsSubgroup_one_iff _).mpr rfl⟩
  invFun p := (p : GL (Fin (1 + 1)) A × Aˣ).1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl ((mem_pointsSubgroup_one_iff _).mp p.property).symm)
  map_mul' g h := Subtype.ext (Prod.ext rfl (map_mul _ g h))

variable {R A}

/-- The similitude attached to $`h : \operatorname{GL}_2(A)` is $`(h, \det h)`. -/
@[simp]
theorem coe_pointsSubgroupOneMulEquiv_apply (h : GL (Fin (1 + 1)) A) :
    (pointsSubgroupOneMulEquiv R A h : GL (Fin (1 + 1)) A × Aˣ) =
      (h, Matrix.GeneralLinearGroup.det h) := by
  unfold pointsSubgroupOneMulEquiv
  rfl

/-- The matrix of a rank-two similitude is its first component. -/
@[simp]
theorem pointsSubgroupOneMulEquiv_symm_apply (p : pointsSubgroup R 1 A) :
    (pointsSubgroupOneMulEquiv R A).symm p = (p : GL (Fin (1 + 1)) A × Aˣ).1 := by
  unfold pointsSubgroupOneMulEquiv
  rfl

variable (R A)

/-- *$`\operatorname{GSp}_2 = \operatorname{GL}_2` on points*: the group of algebra-valued points of
$`\operatorname{GSp}_2` is $`\operatorname{GL}_2(A)`. -/
noncomputable def pointsMulEquivGLTwo :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 1) (CommAlgCat.of R A) ≃*
      GL (Fin (1 + 1)) A :=
  (pointsMulEquiv R 1 A).trans (pointsSubgroupOneMulEquiv R A).symm

variable {R A}

/-- Under $`\operatorname{GSp}_2 = \operatorname{GL}_2`, the multiplier is the determinant. -/
theorem multiplierPoints_pointsSubgroupOneMulEquiv (h : GL (Fin (1 + 1)) A) :
    multiplierPoints R 1 A (pointsSubgroupOneMulEquiv R A h) =
      Matrix.GeneralLinearGroup.det h := by
  rw [multiplierPoints_apply, coe_pointsSubgroupOneMulEquiv_apply]

/-- The invertible matrix attached to a point of $`\operatorname{GSp}_2` is the matrix of its
similitude. -/
@[simp]
theorem pointsMulEquivGLTwo_apply
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 1) (CommAlgCat.of R A)) :
    pointsMulEquivGLTwo R A f = (pointsMulEquiv R 1 A f : GL (Fin (1 + 1)) A × Aˣ).1 := by
  rw [pointsMulEquivGLTwo, MulEquiv.trans_apply, pointsSubgroupOneMulEquiv_symm_apply]

/-- *Under $`\operatorname{GSp}_2 = \operatorname{GL}_2` on points, the multiplier is the
determinant.* -/
theorem det_pointsMulEquivGLTwo
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 1) (CommAlgCat.of R A)) :
    Matrix.GeneralLinearGroup.det (pointsMulEquivGLTwo R A f) =
      multiplierPoints R 1 A (pointsMulEquiv R 1 A f) := by
  rw [pointsMulEquivGLTwo_apply, multiplierPoints_apply]
  exact ((mem_pointsSubgroup_one_iff _).mp (pointsMulEquiv R 1 A f).property).symm

/-- *$`\operatorname{GSp}_2 = \operatorname{GL}_2` on points is natural in the value algebra*:
post-composing a point with {lean}`phi` applies {lean}`phi` to the entries of its invertible matrix.
-/
theorem pointsMulEquivGLTwo_mapValue {B : Type*} [CommRing B] [Algebra R B] (phi : A →ₐ[R] B)
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R 1) (CommAlgCat.of R A)) :
    pointsMulEquivGLTwo R B (AlgHom.mapValue (H := coordinateHopfAlgebra R 1) phi f) =
      Matrix.GeneralLinearGroup.map (phi : A →+* B) (pointsMulEquivGLTwo R A f) := by
  rw [pointsMulEquivGLTwo_apply, pointsMulEquivGLTwo_apply, pointsMulEquiv_mapValue,
    ConstantFormSimilitude.coe_pointsSubgroupMap, Prod.map_fst]

end Points

/-! ### The section of the multiplier -/

section SectionPoints

variable (A : Type*) [CommRing A] [Algebra R A]

/-- *The section of the multiplier on points*: $`c \mapsto (\mu(c), c)`, a homomorphism
$`A^\times \to \operatorname{GSp}_{2m}(A)` for the Siegel cocharacter $`\mu`. -/
def siegelCocharacterPoints : Aˣ →* pointsSubgroup R m A :=
  ((MonoidHom.prod (GSp.siegelCocharacterFin m) (MonoidHom.id _)).codRestrict _ fun c ↦ by
    rw [mem_pointsSubgroup_iff]
    exact GSp.siegelCocharacterFin_mul_JFin_mul_transpose c)

variable {R m A}

/-- The similitude {lean}`siegelCocharacterPoints R m A r` is $`(\mu(r), r)`. -/
@[simp]
theorem coe_siegelCocharacterPoints (r : Aˣ) :
    (siegelCocharacterPoints R m A r : GL (Fin (m + m)) A × Aˣ) =
      (GSp.siegelCocharacterFin m r, r) :=
  (rfl)

/-- *{name}`siegelCocharacterPoints` splits the multiplier*: $`\nu(\mu(r), r) = r`. -/
theorem multiplierPoints_siegelCocharacterPoints (r : Aˣ) :
    multiplierPoints R m A (siegelCocharacterPoints R m A r) = r := by
  rw [multiplierPoints_apply, coe_siegelCocharacterPoints]

variable (R m A) in
/-- *The multiplier $`\operatorname{GSp}_{2m}(A) \to A^\times` is surjective*: the Siegel
cocharacter is a section. -/
theorem multiplierPoints_surjective : Function.Surjective (multiplierPoints R m A) :=
  Function.RightInverse.surjective multiplierPoints_siegelCocharacterPoints

end SectionPoints

end TauCeti.SymplecticSimilitude
