/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.OrthogonalGroup
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.GlueAlphabet.Quaternary
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
public import TauCeti.LinearAlgebra.RootSystem.DiagramPermutations.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The triality isometry of $`D_4`

The Dynkin diagram of $`D_4` has a rotation of order three fixing the central node and cycling the
three outer nodes, the diagram symmetry {name}`TauCeti.trialityPermD4`. In the Conway--Sloane
coordinates $`D_4 = \{x \in \mathbb{Z}^4 \mid \sum_i x_i \text{ even}\}` it is induced by the
rational orthogonal map

```
τ(x) = (h, h - x₂ - x₃, h - x₁ - x₃, h - x₀ - x₃),    h = (x₀ + x₁ + x₂ + x₃) / 2,
```

which sends the simple roots, numbered as in {name}`CartanMatrix.D`,
$`\alpha_3 \mapsto \alpha_1 \mapsto \alpha_0 \mapsto \alpha_3` and fixes $`\alpha_2`. It preserves
$`D_4`, and on the discriminant group it cycles the three nonzero classes,

```
v ↦ c ↦ s ↦ v,
```

where $`v`, $`s`, $`c` are the vector, spinor and cospinor classes. Under the identification of the
$`D_4` glue labels $`0, s, v, c` with $`0, \omega, 1, \omega^2` in a field $`F_4` of four elements,
this is multiplication by $`\omega^2`, and $`\tau^2 = \tau^{-1}` is multiplication by $`\omega`.
Triality is what lets the $`F_4`-scalar symmetries of a quaternary glue code, such as the coordinate
scalings of the hexacode, act on a lattice glued from copies of $`D_4`.

## Main declarations

* {forward}`TauCeti.IntegralLattice.checkerboardTriality`: the isometry $`\tau` of the checkerboard
  lattice $`D_4`, with coordinate formula
  {forward (full := TauCeti.IntegralLattice.checkerboardTriality_apply)}`checkerboardTriality_apply`.
* {forward}`TauCeti.IntegralLattice.checkerboardTriality_checkerboardSimpleRoot`: $`\tau` permutes
  the simple roots by {forward_lean (ns := TauCeti.DynkinType)}`trialityPermD4`.
* {forward}`TauCeti.IntegralLattice.checkerboardTriality_pow_three`: $`\tau^3 = 1`.
* {forward (full := TauCeti.IntegralLattice.discriminantGroupEquiv_checkerboardTriality_checkerboardVectorClass)}`discriminantGroupEquiv_checkerboardTriality_checkerboardVectorClass`
  and its two companions: $`\tau` acts on the discriminant classes by
  $`v \mapsto c \mapsto s \mapsto v`.
* {forward (full := TauCeti.IntegralLattice.discriminantGroupEquiv_checkerboardTriality_typeD4QuaternaryDiscriminantQuadraticIsometry)}`discriminantGroupEquiv_checkerboardTriality_typeD4QuaternaryDiscriminantQuadraticIsometry`:
  in the quaternary coordinates of the discriminant group, $`\tau` is multiplication by $`\omega^2`,
  and its powers give {forward}`TauCeti.IntegralLattice.checkerboardScalarIsometry`, realizing every
  unit of $`F_4` on the checkerboard discriminant group.
* {forward}`TauCeti.DynkinType.typeD4Triality`: the triality isometry of the root lattice of type
  $`D_4`, permuting the simple-root coordinates by
  {forward_lean (ns := TauCeti.DynkinType)}`trialityPermD4`
  ({forward (full := TauCeti.DynkinType.typeD4Triality_single)}`typeD4Triality_single`), of order
  three ({forward (full := TauCeti.DynkinType.typeD4Triality_pow_three)}`typeD4Triality_pow_three`),
  whose induced glue-alphabet isometry
  {forward (full := TauCeti.DynkinType.typeD4GlueAlphabetTriality)}`typeD4GlueAlphabetTriality`
  cycles the Conway--Sloane labels by {forward}`TauCeti.DynkinType.typeD4TrialityLabelPerm`
  ($`1 \mapsto 2 \mapsto 3 \mapsto 1`, of order three by
  {forward (full := TauCeti.DynkinType.orderOf_typeD4TrialityLabelPerm)}`orderOf_typeD4TrialityLabelPerm`;
  {forward (full := TauCeti.DynkinType.glueAlphabetIsometryOfIsometry_typeD4Triality_glueLabelEquiv)}`glueAlphabetIsometryOfIsometry_typeD4Triality_glueLabelEquiv`,
  {forward (full := TauCeti.DynkinType.glueAlphabetIsometryOfIsometry_typeD4Triality_pow_glueLabelEquiv)}`glueAlphabetIsometryOfIsometry_typeD4Triality_pow_glueLabelEquiv`).
* {forward}`TauCeti.DynkinType.discriminantGroupEquiv_typeD4Triality_glueAlphabetIsometry`: on the
  $`D_4` glue alphabet, read in $`F_4`, it is multiplication by $`\omega^2`
  ({forward (full := TauCeti.DynkinType.typeD4GlueAlphabetQuaternaryIsometry_typeD4GlueAlphabetTriality)}`typeD4GlueAlphabetQuaternaryIsometry_typeD4GlueAlphabetTriality`);
  its powers give every nonzero scaling
  ({forward (full := TauCeti.DynkinType.discriminantGroupEquiv_typeD4Triality_pow_glueAlphabetIsometry)}`discriminantGroupEquiv_typeD4Triality_pow_glueAlphabetIsometry`).
  In the Conway--Sloane labels it cycles $`[1] \mapsto [2] \mapsto [3] \mapsto [1]`
  ({forward (full := TauCeti.DynkinType.discriminantGroupEquiv_typeD4Triality_glueLabelEquiv)}`discriminantGroupEquiv_typeD4Triality_glueLabelEquiv`).
* {forward}`TauCeti.DynkinType.typeD4ScalarIsometry`: the power of triality realizing a given unit
  of $`F_4` on the glue alphabet
  ({forward (full := TauCeti.DynkinType.typeD4ScalarIsometry_eq_pow)}`typeD4ScalarIsometry_eq_pow`),
  compatible with
  {forward (full := TauCeti.IntegralLattice.checkerboardScalarIsometry)}`checkerboardScalarIsometry`
  under {forward_lean (ns := TauCeti.DynkinType)}`rootLatticeIsometryCheckerboard`
  ({forward (full := TauCeti.DynkinType.typeD4ScalarIsometry_eq_conjMulEquiv)}`typeD4ScalarIsometry_eq_conjMulEquiv`,
  {forward (full := TauCeti.DynkinType.rootLatticeIsometryCheckerboard_typeD4ScalarIsometry_apply)}`rootLatticeIsometryCheckerboard_typeD4ScalarIsometry_apply`).

## References

* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, 3rd ed., Chapter 4,
  §§3 and 7.1, and Chapter 7, §§8–9.
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Plate IV.
-/

public section

namespace TauCeti

namespace IntegralLattice

/-! ## Triality on the checkerboard lattice -/

/-- The linear map underlying triality on $`\mathbb{Q}^4`. -/
private def trialityLinearMap : (Fin 4 → ℚ) →ₗ[ℚ] Fin 4 → ℚ where
  toFun x := ![(x 0 + x 1 + x 2 + x 3) / 2, (x 0 + x 1 - x 2 - x 3) / 2,
    (x 0 - x 1 + x 2 - x 3) / 2, (-x 0 + x 1 + x 2 - x 3) / 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

private theorem trialityLinearMap_apply (x : Fin 4 → ℚ) :
    trialityLinearMap x = ![(x 0 + x 1 + x 2 + x 3) / 2, (x 0 + x 1 - x 2 - x 3) / 2,
      (x 0 - x 1 + x 2 - x 3) / 2, (-x 0 + x 1 + x 2 - x 3) / 2] :=
  (rfl)

/-- Triality has order three on $`\mathbb{Q}^4`. -/
private theorem trialityLinearMap_apply_apply_apply (x : Fin 4 → ℚ) :
    trialityLinearMap (trialityLinearMap (trialityLinearMap x)) = x := by
  ext i
  fin_cases i <;> simp [trialityLinearMap_apply] <;> ring

/-- Triality on $`\mathbb{Q}^4` as a linear equivalence, with inverse its square. -/
private def trialityLinearEquiv : (Fin 4 → ℚ) ≃ₗ[ℚ] Fin 4 → ℚ :=
  LinearEquiv.ofLinearMap trialityLinearMap (trialityLinearMap ∘ₗ trialityLinearMap)
    (LinearMap.ext trialityLinearMap_apply_apply_apply)
    (LinearMap.ext trialityLinearMap_apply_apply_apply)

private theorem trialityLinearEquiv_apply (x : Fin 4 → ℚ) :
    trialityLinearEquiv x = trialityLinearMap x :=
  (rfl)

/-- Triality maps the checkerboard carrier into itself: with $`h` half the coordinate sum, the image
$`(h, h - x_2 - x_3, h - x_1 - x_3, h - x_0 - x_3)` is integral, of coordinate sum $`2 (h - x_3)`.
-/
private theorem trialityLinearMap_mem_checkerboardCarrier {x : Fin 4 → ℚ}
    (hx : x ∈ checkerboardCarrier 4) : trialityLinearMap x ∈ checkerboardCarrier 4 := by
  obtain ⟨hxZ, m, hm⟩ := (mem_checkerboardCarrier_iff x).1 hx
  choose z hz using hxZ
  simp only [Fin.sum_univ_four, hz] at hm
  have hm' : z 0 + z 1 + z 2 + z 3 = 2 * m := by exact_mod_cast hm
  refine mem_checkerboardCarrier_of_even_sum ![m, m - z 2 - z 3, m - z 1 - z 3, m - z 0 - z 3]
    (fun i ↦ ?_) ⟨m - z 3, by simp only [Fin.sum_univ_four]; simp; linear_combination -hm'⟩
  fin_cases i <;> simp [trialityLinearMap_apply, hz] <;> linarith

/-- Triality preserves the dot product on $`\mathbb{Q}^4`. -/
private theorem sum_trialityLinearMap_mul_trialityLinearMap (x y : Fin 4 → ℚ) :
    ∑ i, trialityLinearMap x i * trialityLinearMap y i = ∑ i, x i * y i := by
  simp only [Fin.sum_univ_four, trialityLinearMap_apply]
  simp
  ring

/-- *The triality isometry of $`D_4`*: the isometry of the checkerboard lattice of rank four given
by $`x \mapsto (h, h - x_2 - x_3, h - x_1 - x_3, h - x_0 - x_3)`, where
$`h = (x_0 + x_1 + x_2 + x_3) / 2`. It permutes the simple roots by the diagram symmetry
{name}`trialityPermD4` ({forward}`checkerboardTriality_checkerboardSimpleRoot`) and cycles the
nonzero discriminant classes $`v \mapsto c \mapsto s \mapsto v`. -/
noncomputable def checkerboardTriality :
    Isometry (checkerboardLattice 4) (checkerboardLattice 4) where
  toIsometryEquiv :=
    { toLinearEquiv := trialityLinearEquiv
      map_app' x y := by
        rw [checkerboardLattice_form_apply, checkerboardLattice_form_apply]
        simp only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap, trialityLinearEquiv_apply]
        exact sum_trialityLinearMap_mul_trialityLinearMap x y }
  map_carrier := by
    rw [checkerboardLattice_carrier]
    -- Images under the `ℤ`-restriction of the isometry structure under construction unfold
    -- definitionally to `trialityLinearMap`, so both inclusions are proved with the
    -- `trialityLinearMap` lemmas.
    refine le_antisymm ?_ fun x hx ↦ ⟨trialityLinearMap (trialityLinearMap x),
      trialityLinearMap_mem_checkerboardCarrier (trialityLinearMap_mem_checkerboardCarrier hx),
      trialityLinearMap_apply_apply_apply x⟩
    rintro _ ⟨x, hx, rfl⟩
    exact trialityLinearMap_mem_checkerboardCarrier hx

private theorem checkerboardTriality_eq_trialityLinearMap (x : Fin 4 → ℚ) :
    checkerboardTriality x = trialityLinearMap x :=
  (rfl)

/-- The coordinate formula of triality: the matrix
$`\frac{1}{2} \begin{pmatrix} 1 & 1 & 1 & 1 \\ 1 & 1 & -1 & -1 \\ 1 & -1 & 1 & -1 \\ -1 & 1 & 1 & -1 \end{pmatrix}`.
-/
@[simp]
theorem checkerboardTriality_apply (x : Fin 4 → ℚ) :
    checkerboardTriality x = ![(x 0 + x 1 + x 2 + x 3) / 2, (x 0 + x 1 - x 2 - x 3) / 2,
      (x 0 - x 1 + x 2 - x 3) / 2, (-x 0 + x 1 + x 2 - x 3) / 2] :=
  (rfl)

/-- *Triality is the diagram rotation of $`D_4`*: it permutes the simple roots by
{name}`trialityPermD4`, sending the simple roots
$`\alpha_3 \mapsto \alpha_1 \mapsto \alpha_0 \mapsto \alpha_3` and fixing the central root
$`\alpha_2`. -/
theorem checkerboardTriality_checkerboardSimpleRoot (i : Fin 4) :
    checkerboardTriality (checkerboardSimpleRoot 4 le_rfl i) =
      checkerboardSimpleRoot 4 le_rfl (trialityPermD4 i) := by
  ext j
  fin_cases i <;> fin_cases j <;>
    norm_num [DynkinType.typeDSimpleRoot_eq, Fin.rev]

/-- *Triality has order three.* -/
@[simp]
theorem checkerboardTriality_pow_three : checkerboardTriality ^ 3 = 1 :=
  Isometry.ext fun x ↦ by
    simp only [pow_three, Isometry.mul_apply, Isometry.one_apply,
      checkerboardTriality_eq_trialityLinearMap]
    exact trialityLinearMap_apply_apply_apply x

/-! ## The action on the discriminant group -/

/-- Triality sends the vector class to the cospinor class. -/
@[simp]
theorem discriminantGroupEquiv_checkerboardTriality_checkerboardVectorClass :
    checkerboardTriality.discriminantGroupEquiv (checkerboardVectorClass 4) =
      checkerboardCospinorClass 4 := by
  rw [checkerboardVectorClass_def, Isometry.discriminantGroupEquiv_mk,
    mk_eq_checkerboardCospinorClass_iff, Isometry.coe_dualCarrierEquiv_apply]
  refine mem_checkerboardCarrier_of_even_sum ![0, -1, -1, 0] (fun i ↦ ?_) ⟨-1, by decide⟩
  fin_cases i <;> norm_num [Fin.ext_iff]

/-- Triality sends the spinor class to the vector class. -/
@[simp]
theorem discriminantGroupEquiv_checkerboardTriality_checkerboardSpinorClass :
    checkerboardTriality.discriminantGroupEquiv (checkerboardSpinorClass 4) =
      checkerboardVectorClass 4 := by
  rw [checkerboardSpinorClass_def, Isometry.discriminantGroupEquiv_mk,
    mk_eq_checkerboardVectorClass_iff, Isometry.coe_dualCarrierEquiv_apply]
  refine mem_checkerboardCarrier_of_even_sum ![1, 0, 0, -1] (fun i ↦ ?_) ⟨0, by decide⟩
  fin_cases i <;> norm_num [Fin.ext_iff]

/-- Triality sends the cospinor class to the spinor class: it maps the cospinor vector
$`(\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, -\tfrac{1}{2})` to the spinor vector
$`(\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2})`. -/
@[simp]
theorem discriminantGroupEquiv_checkerboardTriality_checkerboardCospinorClass :
    checkerboardTriality.discriminantGroupEquiv (checkerboardCospinorClass 4) =
      checkerboardSpinorClass 4 := by
  rw [checkerboardCospinorClass_def, Isometry.discriminantGroupEquiv_mk,
    mk_eq_checkerboardSpinorClass_iff, Isometry.coe_dualCarrierEquiv_apply]
  refine mem_checkerboardCarrier_of_even_sum 0 (fun i ↦ ?_) ⟨0, by decide⟩
  fin_cases i <;> norm_num [Fin.ext_iff]

variable {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 4) {ω : F} (hω : ω ^ 2 + ω + 1 = 0)

/-- *Triality is multiplication by $`\omega^2`* on the discriminant group of $`D_4`, read in the
quaternary coordinates sending $`1, \omega, \omega^2` to the vector, spinor and cospinor classes. -/
theorem discriminantGroupEquiv_checkerboardTriality_typeD4QuaternaryDiscriminantQuadraticIsometry
    (y : F) :
    checkerboardTriality.discriminantGroupEquiv
        (typeD4QuaternaryDiscriminantQuadraticIsometry hF hω y) =
      typeD4QuaternaryDiscriminantQuadraticIsometry hF hω (ω ^ 2 * y) := by
  obtain ⟨i, rfl⟩ := (finFourEquiv hF hω).surjective y
  have hω3 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hω₁ : ω ^ 2 * ω = 1 := by linear_combination hω3
  have hω₂ : ω ^ 2 * ω ^ 2 = ω := by linear_combination ω * hω3
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, finFourEquiv_apply,
    Matrix.cons_val]
  -- The quaternary isometry takes values in the carrier of the discriminant quadratic module,
  -- which is the discriminant group only up to unfolding, so the class computations above are
  -- applied with `exact` rather than `rw`.
  · rw [mul_zero, map_zero]
    exact checkerboardTriality.discriminantGroupEquiv.map_zero
  · rw [mul_one, typeD4QuaternaryDiscriminantQuadraticIsometry_one,
      typeD4QuaternaryDiscriminantQuadraticIsometry_root_sq]
    exact discriminantGroupEquiv_checkerboardTriality_checkerboardVectorClass
  · rw [hω₁, typeD4QuaternaryDiscriminantQuadraticIsometry_root,
      typeD4QuaternaryDiscriminantQuadraticIsometry_one]
    exact discriminantGroupEquiv_checkerboardTriality_checkerboardSpinorClass
  · rw [hω₂, typeD4QuaternaryDiscriminantQuadraticIsometry_root_sq,
      typeD4QuaternaryDiscriminantQuadraticIsometry_root]
    exact discriminantGroupEquiv_checkerboardTriality_checkerboardCospinorClass

/-- *The powers of triality act on the discriminant group of $`D_4` as multiplication by the powers
of $`\omega^2`*, read in the quaternary coordinates
{name}`typeD4QuaternaryDiscriminantQuadraticIsometry`. -/
theorem
    discriminantGroupEquiv_checkerboardTriality_pow_typeD4QuaternaryDiscriminantQuadraticIsometry
    (k : ℕ) (y : F) :
    (checkerboardTriality ^ k).discriminantGroupEquiv
        (typeD4QuaternaryDiscriminantQuadraticIsometry hF hω y) =
      typeD4QuaternaryDiscriminantQuadraticIsometry hF hω ((ω ^ 2) ^ k * y) := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero, pow_zero, one_mul, Isometry.one_def, Isometry.discriminantGroupEquiv_refl]
    -- `LinearEquiv.refl_apply` does not rewrite here: the argument is typed in the carrier of
    -- the discriminant quadratic module rather than in the discriminant group.
    rfl
  | succ k ih =>
    rw [pow_succ checkerboardTriality k, Isometry.mul_def, Isometry.discriminantGroupEquiv_trans]
    refine (congrArg _
      (discriminantGroupEquiv_checkerboardTriality_typeD4QuaternaryDiscriminantQuadraticIsometry
        hF hω y)).trans ((ih _).trans ?_)
    rw [pow_succ (ω ^ 2) k, mul_assoc]

/-- *Triality realizes every nonzero scalar of $`F_4` on the checkerboard $`D_4` discriminant
group.* For a unit {lean}`a` of a field {lean}`F` of four elements, this is the power of
{name}`checkerboardTriality` acting on the discriminant group, read in the quaternary coordinates
{name}`typeD4QuaternaryDiscriminantQuadraticIsometry`, as multiplication by {lean}`a`. For
$`a = 1, \omega, \omega^2` it is the power $`0, 2, 1` of triality. -/
noncomputable def checkerboardScalarIsometry (a : Fˣ) :
    Isometry (checkerboardLattice 4) (checkerboardLattice 4) :=
  checkerboardTriality ^ ![0, 0, 2, 1] ((finFourEquiv hF hω).symm a)

/-- *{lean}`checkerboardScalarIsometry hF hω a` acts on the $`D_4` discriminant group as
multiplication by {lean}`a`*, read through {name}`typeD4QuaternaryDiscriminantQuadraticIsometry`. -/
theorem
    discriminantGroupEquiv_checkerboardScalarIsometry_typeD4QuaternaryDiscriminantQuadraticIsometry
    (a : Fˣ) (y : F) :
    (checkerboardScalarIsometry hF hω a).discriminantGroupEquiv
        (typeD4QuaternaryDiscriminantQuadraticIsometry hF hω y) =
      typeD4QuaternaryDiscriminantQuadraticIsometry hF hω (a * y) := by
  rw [checkerboardScalarIsometry,
    discriminantGroupEquiv_checkerboardTriality_pow_typeD4QuaternaryDiscriminantQuadraticIsometry
      hF hω,
    sq_pow_finFourEquiv_symm]

/-- *{lean}`checkerboardScalarIsometry hF hω a` is the power of triality realizing {lean}`a`*: if
$`(\omega^2)^k = a`, then it is {lean}`checkerboardTriality ^ k`. -/
theorem checkerboardScalarIsometry_eq_pow (a : Fˣ) {k : ℕ} (hk : (ω ^ 2) ^ k = a) :
    checkerboardScalarIsometry hF hω a = checkerboardTriality ^ k := by
  -- Both `ω²` and triality have order three, so only the exponent modulo three matters.
  have h3 : (ω ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω,
      one_pow]
  have h1 : ω ^ 2 ≠ 1 := fun h ↦ one_ne_zero (α := F) <| by
    linear_combination ω * hω - (ω + 1) * h - ω * two_eq_zero_of_natCard_eq_four hF
  have hmod := (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, h3⟩).pow_inj_mod.mp
    ((sq_pow_finFourEquiv_symm hF hω a).trans hk.symm)
  rw [orderOf_eq_prime h3 h1] at hmod
  exact (pow_eq_pow_mod _ checkerboardTriality_pow_three).trans
    ((congrArg _ hmod).trans (pow_eq_pow_mod k checkerboardTriality_pow_three).symm)

/-- The scalar $`1` is realized on the checkerboard lattice by the identity isometry. -/
@[simp]
theorem checkerboardScalarIsometry_one : checkerboardScalarIsometry hF hω 1 = 1 :=
  (checkerboardScalarIsometry_eq_pow hF hω 1 (k := 0) (by rw [pow_zero, Units.val_one])).trans
    (pow_zero _)

/-- The checkerboard isometries realizing two scalars compose to the isometry realizing their
product. -/
theorem checkerboardScalarIsometry_mul (a b : Fˣ) :
    checkerboardScalarIsometry hF hω (a * b) =
      checkerboardScalarIsometry hF hω a * checkerboardScalarIsometry hF hω b := by
  rw [checkerboardScalarIsometry_eq_pow hF hω a (sq_pow_finFourEquiv_symm hF hω a),
    checkerboardScalarIsometry_eq_pow hF hω b (sq_pow_finFourEquiv_symm hF hω b), ← pow_add]
  refine checkerboardScalarIsometry_eq_pow hF hω _ ?_
  rw [pow_add, sq_pow_finFourEquiv_symm, sq_pow_finFourEquiv_symm, Units.val_mul]

/-- The checkerboard isometry realizing the inverse of a scalar is the inverse self-isometry. -/
@[simp]
theorem checkerboardScalarIsometry_inv (a : Fˣ) :
    checkerboardScalarIsometry hF hω a⁻¹ = (checkerboardScalarIsometry hF hω a)⁻¹ :=
  mul_eq_one_iff_eq_inv.mp <|
    (checkerboardScalarIsometry_mul hF hω a⁻¹ a).symm.trans <| by
      rw [inv_mul_cancel, checkerboardScalarIsometry_one]

end IntegralLattice

/-! ## Triality on the root lattice of type $`D_4` -/

namespace DynkinType

open IntegralLattice

variable (ht : (D 4).IsSimplyLaced)

/-- *The triality isometry of the root lattice of type $`D_4`*: {name}`checkerboardTriality`,
transported along the identification {name}`rootLatticeIsometryCheckerboard` with the checkerboard
lattice. It is the diagram rotation of $`D_4`, permuting the simple-root coordinates by
{name}`trialityPermD4` ({forward}`typeD4Triality_single`). -/
noncomputable def typeD4Triality : Isometry ((D 4).rootLattice ht) ((D 4).rootLattice ht) :=
  (rootLatticeIsometryCheckerboard 4 le_rfl ht).symm.conjMulEquiv checkerboardTriality

/-- Triality on the root lattice is triality on the checkerboard lattice, conjugated by
{name}`rootLatticeIsometryCheckerboard`. -/
theorem typeD4Triality_apply (x : Fin (D 4).rank → ℚ) :
    typeD4Triality ht x = (rootLatticeIsometryCheckerboard 4 le_rfl ht).symm
      (checkerboardTriality (rootLatticeIsometryCheckerboard 4 le_rfl ht x)) := by
  rw [typeD4Triality, Isometry.conjMulEquiv_apply, Isometry.symm_symm]

/-- *Triality permutes the simple roots of $`D_4` by {name}`trialityPermD4`*:
$`\alpha_3 \mapsto \alpha_1 \mapsto \alpha_0 \mapsto \alpha_3`, fixing $`\alpha_2`. -/
-- Not a `simp` lemma: `rank_D` rewrites the index type `Fin (D 4).rank` of `Pi.single`, so the
-- statement is not in simp-normal form.
theorem typeD4Triality_single (i : Fin 4) :
    typeD4Triality ht (Pi.single i 1) = Pi.single (trialityPermD4 i) 1 := by
  rw [typeD4Triality_apply, rootLatticeIsometryCheckerboard_single,
    checkerboardTriality_checkerboardSimpleRoot,
    ← rootLatticeIsometryCheckerboard_single 4 le_rfl ht, Isometry.symm_apply_apply]
  -- The two sides differ only in spelling the index type as `Fin 4` or `Fin (D 4).rank`.
  rfl

/-- *Triality has order three.* -/
@[simp]
theorem typeD4Triality_pow_three : typeD4Triality ht ^ 3 = 1 := by
  rw [typeD4Triality, ← map_pow, checkerboardTriality_pow_three, map_one]

/-- *The Conway--Sloane label permutation of $`D_4` triality*: the 3-cycle
$`1 \mapsto 2 \mapsto 3 \mapsto 1` fixing $`0` ($`s \mapsto v \mapsto c \mapsto s`). -/
def typeD4TrialityLabelPerm : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 2 * Equiv.swap 2 3

/-- {name}`typeD4TrialityLabelPerm` is the 3-cycle
$`\operatorname{swap}(1, 2) \cdot \operatorname{swap}(2, 3)` on {lean}`Fin 4`. -/
theorem typeD4TrialityLabelPerm_def :
    typeD4TrialityLabelPerm = Equiv.swap 1 2 * Equiv.swap 2 3 :=
  (rfl)

@[simp]
theorem typeD4TrialityLabelPerm_zero : typeD4TrialityLabelPerm 0 = 0 := by decide

@[simp]
theorem typeD4TrialityLabelPerm_one : typeD4TrialityLabelPerm 1 = 2 := by decide

@[simp]
theorem typeD4TrialityLabelPerm_two : typeD4TrialityLabelPerm 2 = 3 := by decide

@[simp]
theorem typeD4TrialityLabelPerm_three : typeD4TrialityLabelPerm 3 = 1 := by decide

/-- The triality permutation of the $`D_4` labels has order three. -/
@[simp]
theorem typeD4TrialityLabelPerm_pow_three : typeD4TrialityLabelPerm ^ 3 = 1 := by decide

/-- The triality permutation of the $`D_4` labels has exact order $`3`. -/
@[simp]
theorem orderOf_typeD4TrialityLabelPerm : orderOf typeD4TrialityLabelPerm = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine orderOf_eq_prime typeD4TrialityLabelPerm_pow_three fun h ↦ ?_
  have h1 := Equiv.congr_fun h 1
  simp at h1

/-- *Triality cycles the nonzero Conway--Sloane $`D_4` labels by $`1 \mapsto 2 \mapsto 3 \mapsto 1`
($`s \mapsto v \mapsto c \mapsto s`)* and fixes $`0`. -/
@[simp]
theorem glueAlphabetIsometryOfIsometry_typeD4Triality_glueLabelEquiv (i : Fin 4) :
    glueAlphabetIsometryOfIsometry (valid_D.mpr le_rfl) (valid_D.mpr le_rfl)
        (typeD4Triality ht) ((D 4).glueLabelEquiv ht i) =
      (D 4).glueLabelEquiv ht (typeD4TrialityLabelPerm i) := by
  have hv : (D 4).Valid := valid_D.mpr le_rfl
  apply EquivLike.injective ((D 4).glueAlphabetIsometry hv ht)
  rw [glueAlphabetIsometry_glueAlphabetIsometryOfIsometry]
  refine (Isometry.discriminantQuadraticIsometry_apply _ _ _).trans ?_
  rw [glueAlphabetIsometry_D_apply_of_even 4 hv ht (by decide),
    glueAlphabetIsometry_D_apply_of_even 4 hv ht (by decide), typeD4Triality,
    Isometry.discriminantGroupEquiv_conjMulEquiv_apply]
  apply congrArg
    (rootLatticeIsometryCheckerboard 4 le_rfl ht).symm.discriminantGroupEquiv
  rw [zmodTwoProdAddEquivCheckerboardDiscriminantGroup_glueLabelEquiv_D_of_even 4 ht (by decide) i,
    zmodTwoProdAddEquivCheckerboardDiscriminantGroup_glueLabelEquiv_D_of_even 4 ht (by decide)
      (typeD4TrialityLabelPerm i)]
  fin_cases i <;> simp

/-- *Powers of $`D_4` triality act on the Conway--Sloane $`D_4` labels as powers of
{name}`typeD4TrialityLabelPerm`.* -/
@[simp]
theorem glueAlphabetIsometryOfIsometry_typeD4Triality_pow_glueLabelEquiv
    (k : ℕ) (i : Fin 4) :
    glueAlphabetIsometryOfIsometry (valid_D.mpr le_rfl) (valid_D.mpr le_rfl)
        (typeD4Triality ht ^ k) ((D 4).glueLabelEquiv ht i) =
      (D 4).glueLabelEquiv ht ((typeD4TrialityLabelPerm ^ k) i) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, glueAlphabetIsometryOfIsometry_one, Equiv.Perm.one_apply]
    -- `QuadraticMap.IsometryEquiv.refl` acts as the identity on the glue alphabet carrier.
    rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', glueAlphabetIsometryOfIsometry_mul,
      FiniteQuadraticModule.Isometry.trans_apply, ih,
      glueAlphabetIsometryOfIsometry_typeD4Triality_glueLabelEquiv, Equiv.Perm.mul_apply]

/-- *Triality on the $`D_4` glue alphabet*: the quadratic self-isometry of
{lean}`(D 4).glueAlphabet` induced by {name}`typeD4Triality` across
{lean}`(D 4).glueAlphabetIsometry`. -/
noncomputable def typeD4GlueAlphabetTriality :
    FiniteQuadraticModule.Isometry ((D 4).glueAlphabet ht) ((D 4).glueAlphabet ht) :=
  glueAlphabetIsometryOfIsometry (valid_D.mpr le_rfl) (valid_D.mpr le_rfl) (typeD4Triality ht)

/-- {name}`typeD4GlueAlphabetTriality` is the glue-alphabet isometry induced by
{name}`typeD4Triality`. -/
theorem typeD4GlueAlphabetTriality_def :
    typeD4GlueAlphabetTriality ht =
      glueAlphabetIsometryOfIsometry (valid_D.mpr le_rfl) (valid_D.mpr le_rfl)
        (typeD4Triality ht) :=
  (rfl)

/-- Reading the Conway--Sloane label after {name}`typeD4GlueAlphabetTriality` applies
{name}`typeD4TrialityLabelPerm`. -/
@[simp]
theorem glueLabelEquiv_symm_typeD4GlueAlphabetTriality (x : (D 4).glueAlphabet ht) :
    ((D 4).glueLabelEquiv ht).symm (typeD4GlueAlphabetTriality ht x) =
      typeD4TrialityLabelPerm (((D 4).glueLabelEquiv ht).symm x) := by
  obtain ⟨i, rfl⟩ := ((D 4).glueLabelEquiv ht).surjective x
  rw [typeD4GlueAlphabetTriality, glueAlphabetIsometryOfIsometry_typeD4Triality_glueLabelEquiv,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

variable (hv : (D 4).Valid) {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 4) {ω : F}
  (hω : ω ^ 2 + ω + 1 = 0)

/-- *Triality acts on the $`D_4` glue alphabet as multiplication by $`\omega^2`*: read through the
identification {name}`typeD4GlueAlphabetQuaternaryIsometry` of the labels $`0, s, v, c` with
$`0, \omega, 1, \omega^2`, the induced action of {name}`typeD4Triality` on the discriminant group is
$`y \mapsto \omega^2 y`. -/
theorem discriminantGroupEquiv_typeD4Triality_glueAlphabetIsometry
    (x : (D 4).glueAlphabet ht) :
    (typeD4Triality ht).discriminantGroupEquiv ((D 4).glueAlphabetIsometry hv ht x) =
      (D 4).glueAlphabetIsometry hv ht ((typeD4GlueAlphabetQuaternaryIsometry hF hω).symm
        (ω ^ 2 * typeD4GlueAlphabetQuaternaryIsometry hF hω x)) := by
  -- Both glue identifications factor through the quaternary coordinates of the checkerboard
  -- discriminant group.
  rw [glueAlphabetIsometry_D_four_apply hF hω, glueAlphabetIsometry_D_four_apply hF hω]
  refine (Isometry.discriminantGroupEquiv_conjMulEquiv_apply _ _ _).trans (congrArg _ ((
    discriminantGroupEquiv_checkerboardTriality_typeD4QuaternaryDiscriminantQuadraticIsometry
      hF hω _).trans ?_))
  rw [QuadraticMap.IsometryEquiv.apply_symm_apply]

/-- *In the quaternary $`F_4` coordinates, {name}`typeD4GlueAlphabetTriality` acts as multiplication
by $`\omega^2`.* -/
@[simp]
theorem typeD4GlueAlphabetQuaternaryIsometry_typeD4GlueAlphabetTriality
    (x : (D 4).glueAlphabet ht) :
    typeD4GlueAlphabetQuaternaryIsometry hF hω (typeD4GlueAlphabetTriality ht x) =
      ω ^ 2 * typeD4GlueAlphabetQuaternaryIsometry hF hω x := by
  have hv' : (D 4).Valid := valid_D.mpr le_rfl
  apply EquivLike.injective (typeD4GlueAlphabetQuaternaryIsometry hF hω).symm
  apply EquivLike.injective ((D 4).glueAlphabetIsometry hv' ht)
  rw [QuadraticMap.IsometryEquiv.symm_apply_apply, typeD4GlueAlphabetTriality,
    glueAlphabetIsometry_glueAlphabetIsometryOfIsometry]
  exact (Isometry.discriminantQuadraticIsometry_apply _ _ _).trans
    (discriminantGroupEquiv_typeD4Triality_glueAlphabetIsometry ht hv' hF hω x)

/-- *The powers of triality act on the $`D_4` glue alphabet as multiplication by the powers of
$`\omega^2`*, read through {name}`typeD4GlueAlphabetQuaternaryIsometry`. Every nonzero element of
$`F_4` is a power of $`\omega^2`, so every nonzero scaling of the quaternary alphabet is induced by
an isometry of the root lattice. -/
theorem discriminantGroupEquiv_typeD4Triality_pow_glueAlphabetIsometry (k : ℕ)
    (x : (D 4).glueAlphabet ht) :
    (typeD4Triality ht ^ k).discriminantGroupEquiv ((D 4).glueAlphabetIsometry hv ht x) =
      (D 4).glueAlphabetIsometry hv ht ((typeD4GlueAlphabetQuaternaryIsometry hF hω).symm
        ((ω ^ 2) ^ k * typeD4GlueAlphabetQuaternaryIsometry hF hω x)) := by
  rw [typeD4Triality, ← map_pow, glueAlphabetIsometry_D_four_apply hF hω,
    glueAlphabetIsometry_D_four_apply hF hω]
  refine (Isometry.discriminantGroupEquiv_conjMulEquiv_apply _ _ _).trans (congrArg _ ((
    discriminantGroupEquiv_checkerboardTriality_pow_typeD4QuaternaryDiscriminantQuadraticIsometry
      hF hω k _).trans ?_))
  rw [QuadraticMap.IsometryEquiv.apply_symm_apply]

/-- *Triality cycles the Conway--Sloane labels of $`D_4`* as
$`[1] \mapsto [2] \mapsto [3] \mapsto [1]`, fixing $`[0]`: on the discriminant classes it is
$`s \mapsto v \mapsto c \mapsto s`. -/
theorem discriminantGroupEquiv_typeD4Triality_glueLabelEquiv (i : Fin 4) :
    (typeD4Triality ht).discriminantGroupEquiv
        ((D 4).glueAlphabetIsometry hv ht ((D 4).glueLabelEquiv ht i)) =
      (D 4).glueAlphabetIsometry hv ht ((D 4).glueLabelEquiv ht (![0, 2, 3, 1] i)) := by
  -- Read the labels in a field of four elements, where triality is multiplication by `ω²`.
  have hF : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 two_ne_zero
  obtain ⟨ω, hω⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF
  rw [discriminantGroupEquiv_typeD4Triality_glueAlphabetIsometry ht hv hF hω]
  congr 1
  refine (typeD4GlueAlphabetQuaternaryIsometry hF hω).symm_apply_eq.mpr ?_
  rw [typeD4GlueAlphabetQuaternaryIsometry_glueLabelEquiv hF hω (![0, 2, 3, 1] i),
    typeD4GlueAlphabetQuaternaryIsometry_glueLabelEquiv hF hω i]
  have hω3 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have hω4 : ω ^ 4 = ω := by linear_combination ω * hω3
  fin_cases i <;> simp [← pow_succ, ← pow_add, hω3, hω4]

/-- *Triality realizes every nonzero scalar of $`F_4` on the $`D_4` glue alphabet.* For a unit
{lean}`a` of a field {lean}`F` of four elements, this is the power of {name}`typeD4Triality` acting
on the glue alphabet, read in {lean}`F` through {name}`typeD4GlueAlphabetQuaternaryIsometry`, as
multiplication by {lean}`a`
({forward}`discriminantGroupEquiv_typeD4ScalarIsometry_glueAlphabetIsometry`). For
$`a = 1, \omega, \omega^2` it is the power $`0, 2, 1` of triality. -/
noncomputable def typeD4ScalarIsometry (a : Fˣ) :
    Isometry ((D 4).rootLattice ht) ((D 4).rootLattice ht) :=
  typeD4Triality ht ^ ![0, 0, 2, 1] ((finFourEquiv hF hω).symm a)

/-- {lean}`typeD4ScalarIsometry ht hF hω a` is {lean}`checkerboardScalarIsometry hF hω a`,
conjugated along {name}`rootLatticeIsometryCheckerboard`. -/
theorem typeD4ScalarIsometry_eq_conjMulEquiv (a : Fˣ) :
    typeD4ScalarIsometry ht hF hω a =
      (rootLatticeIsometryCheckerboard 4 le_rfl ht).symm.conjMulEquiv
        (checkerboardScalarIsometry hF hω a) := by
  rw [typeD4ScalarIsometry, checkerboardScalarIsometry, typeD4Triality, map_pow]

/-- {lean}`typeD4ScalarIsometry ht hF hω a` acts on the root lattice by conjugating
{lean}`checkerboardScalarIsometry hF hω a` with {name}`rootLatticeIsometryCheckerboard`. -/
-- Not `@[simp]`: `simp` rewrites `(D 4).rank` inside the argument `x` by `rank_D`.
theorem typeD4ScalarIsometry_apply (a : Fˣ) (x : Fin (D 4).rank → ℚ) :
    typeD4ScalarIsometry ht hF hω a x = (rootLatticeIsometryCheckerboard 4 le_rfl ht).symm
      (checkerboardScalarIsometry hF hω a (rootLatticeIsometryCheckerboard 4 le_rfl ht x)) := by
  rw [typeD4ScalarIsometry_eq_conjMulEquiv, Isometry.conjMulEquiv_apply, Isometry.symm_symm]

/-- *{name}`rootLatticeIsometryCheckerboard` intertwines {name}`typeD4ScalarIsometry` and
{name}`checkerboardScalarIsometry` pointwise.* -/
-- Not `@[simp]`: `simp` rewrites `(D 4).rank` inside the argument `x` by `rank_D`.
theorem rootLatticeIsometryCheckerboard_typeD4ScalarIsometry_apply (a : Fˣ)
    (x : Fin (D 4).rank → ℚ) :
    rootLatticeIsometryCheckerboard 4 le_rfl ht (typeD4ScalarIsometry ht hF hω a x) =
      checkerboardScalarIsometry hF hω a (rootLatticeIsometryCheckerboard 4 le_rfl ht x) := by
  rw [typeD4ScalarIsometry_apply, Isometry.apply_symm_apply]

/-- *{lean}`typeD4ScalarIsometry ht hF hω a` acts on the $`D_4` glue alphabet as multiplication by
{lean}`a`*, read through {name}`typeD4GlueAlphabetQuaternaryIsometry`. -/
theorem discriminantGroupEquiv_typeD4ScalarIsometry_glueAlphabetIsometry (a : Fˣ)
    (x : (D 4).glueAlphabet ht) :
    (typeD4ScalarIsometry ht hF hω a).discriminantGroupEquiv
        ((D 4).glueAlphabetIsometry hv ht x) =
      (D 4).glueAlphabetIsometry hv ht ((typeD4GlueAlphabetQuaternaryIsometry hF hω).symm
        (a * typeD4GlueAlphabetQuaternaryIsometry hF hω x)) := by
  rw [typeD4ScalarIsometry_eq_conjMulEquiv, glueAlphabetIsometry_D_four_apply hF hω,
    glueAlphabetIsometry_D_four_apply hF hω]
  refine (Isometry.discriminantGroupEquiv_conjMulEquiv_apply _ _ _).trans (congrArg _ ((
    discriminantGroupEquiv_checkerboardScalarIsometry_typeD4QuaternaryDiscriminantQuadraticIsometry
      hF hω a _).trans ?_))
  rw [QuadraticMap.IsometryEquiv.apply_symm_apply]

/-- *{lean}`typeD4ScalarIsometry ht hF hω a` is the power of triality realizing {lean}`a`*: if
$`(\omega^2)^k = a`, then it is {lean}`typeD4Triality ht ^ k`. -/
theorem typeD4ScalarIsometry_eq_pow (a : Fˣ) {k : ℕ} (hk : (ω ^ 2) ^ k = a) :
    typeD4ScalarIsometry ht hF hω a = typeD4Triality ht ^ k := by
  rw [typeD4ScalarIsometry_eq_conjMulEquiv, checkerboardScalarIsometry_eq_pow hF hω a hk,
    map_pow, typeD4Triality]

/-- The scalar $`1` is realized by the identity isometry. -/
@[simp]
theorem typeD4ScalarIsometry_one : typeD4ScalarIsometry ht hF hω 1 = 1 := by
  rw [typeD4ScalarIsometry_eq_conjMulEquiv, checkerboardScalarIsometry_one, map_one]

/-- The isometries realizing two scalars compose to the isometry realizing their product. -/
theorem typeD4ScalarIsometry_mul (a b : Fˣ) :
    typeD4ScalarIsometry ht hF hω (a * b) =
      typeD4ScalarIsometry ht hF hω a * typeD4ScalarIsometry ht hF hω b := by
  rw [typeD4ScalarIsometry_eq_conjMulEquiv, checkerboardScalarIsometry_mul, map_mul,
    ← typeD4ScalarIsometry_eq_conjMulEquiv, ← typeD4ScalarIsometry_eq_conjMulEquiv]

/-- The isometry realizing the inverse of a scalar is the inverse self-isometry. -/
@[simp]
theorem typeD4ScalarIsometry_inv (a : Fˣ) :
    typeD4ScalarIsometry ht hF hω a⁻¹ = (typeD4ScalarIsometry ht hF hω a)⁻¹ := by
  rw [typeD4ScalarIsometry_eq_conjMulEquiv, checkerboardScalarIsometry_inv, map_inv,
    ← typeD4ScalarIsometry_eq_conjMulEquiv]

end DynkinType

end TauCeti
