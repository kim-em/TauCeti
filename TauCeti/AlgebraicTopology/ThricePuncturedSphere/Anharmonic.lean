/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Basic
import TauCeti.GroupTheory.Perm.FinThree.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The anharmonic self-homeomorphisms of the thrice-punctured sphere

The six Möbius transformations permuting the three punctures $`\{0, 1, \infty\}` of the Riemann
sphere restrict to self-homeomorphisms of the thrice-punctured sphere
$`U = \mathbb{C} \setminus \{0, 1\}`:

```table
| map         | formula       | punctures  | image of $`b = 1/2` |
| ----------- | ------------- | ---------- | ------------------ |
| identity    | $`z`           | {lean}`()`       | $`1/2`              |
| {forward_lean (ns := TauCeti.ThricePuncturedSphere)}`mob01`     | $`1 - z`       | $`(0 1)`    | $`1/2`              |
| {forward (full := TauCeti.ThricePuncturedSphere.mob1Inf)}`mob1Inf`   | $`z / (z - 1)` | $`(1 \infty)`    | $`-1`               |
| {forward (full := TauCeti.ThricePuncturedSphere.mob0Inf)}`mob0Inf`   | $`1 / z`       | $`(0 \infty)`    | $`2`                |
| {forward (full := TauCeti.ThricePuncturedSphere.mobRot)}`mobRot`    | $`1 / (1 - z)` | $`(0 1 \infty)`  | $`2`                |
| {forward (full := TauCeti.ThricePuncturedSphere.mobRotInv)}`mobRotInv` | $`(z - 1) / z` | $`(0 \infty 1)`  | $`-1`               |
```

The identity is {name}`Homeomorph.refl`, and
{forward_lean (ns := TauCeti.ThricePuncturedSphere)}`mob01` is defined with the thrice-punctured
sphere itself. The two involutions {forward_lean (ns := TauCeti.ThricePuncturedSphere)}`mob01` and
{forward (full := TauCeti.ThricePuncturedSphere.mob1Inf)}`mob1Inf` generate the other four:
{forward (full := TauCeti.ThricePuncturedSphere.mobRot)}`mobRot` and
{forward (full := TauCeti.ThricePuncturedSphere.mobRotInv)}`mobRotInv` are _defined_ as their two
composites, and {forward (full := TauCeti.ThricePuncturedSphere.mob0Inf)}`mob0Inf` is the composite
{forward_lean (ns := TauCeti.ThricePuncturedSphere)}`mob01 ∘ mob1Inf ∘ mob01`, which is also
{forward_lean (ns := TauCeti.ThricePuncturedSphere)}`mob1Inf ∘ mob01 ∘ mob1Inf` (the braid relation
of $`S_3`).

Pulling covers back along these maps is the topological counterpart of the action of $`S_3` on
permutation triples by permuting the branch points. The identity and
{forward_lean (ns := TauCeti.ThricePuncturedSphere)}`mob01` fix the basepoint $`b = 1/2`; among the
nonidentity maps, only {forward_lean (ns := TauCeti.ThricePuncturedSphere)}`mob01` does. The other
four maps move it, so they induce maps between fundamental groups at different basepoints. A
connecting path identifies these with automorphisms at $`b`, up to inner conjugacy. This choice is
separate from their canonical pullback action on covers.

The puncture permutations are recorded by identifying each map with the restriction of a Möbius
transformation of the Riemann sphere {lean}`OnePoint ℂ`, that is, with the action of an element of
{lean}`GL (Fin 2) ℂ` (Mathlib's {name}`OnePoint.instGLAction`). The matrices of the two generators
are
{forward_lean (ns := TauCeti.ThricePuncturedSphere)}`(mob01GL : Matrix (Fin 2) (Fin 2) ℂ) = !![-1, 1; 0, 1]`
and
{forward_lean (ns := TauCeti.ThricePuncturedSphere)}`(mob1InfGL : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 1, -1]`,
and the value lemmas record where each sends $`0`, $`1` and $`\infty`:
{forward}`TauCeti.ThricePuncturedSphere.mob01GL_smul_zero`,
{forward}`TauCeti.ThricePuncturedSphere.mob01GL_smul_one`,
{forward}`TauCeti.ThricePuncturedSphere.mob01GL_smul_infty`,
{forward}`TauCeti.ThricePuncturedSphere.mob1InfGL_smul_zero`,
{forward}`TauCeti.ThricePuncturedSphere.mob1InfGL_smul_one` and
{forward}`TauCeti.ThricePuncturedSphere.mob1InfGL_smul_infty`.

## Main definitions

* {forward}`TauCeti.ThricePuncturedSphere.mob1Inf`: $`z \mapsto z / (z - 1)`, exchanging $`1` and
  $`\infty`.
* {forward}`TauCeti.ThricePuncturedSphere.mob0Inf`: $`z \mapsto 1 / z`, exchanging $`0` and
  $`\infty`.
* {forward}`TauCeti.ThricePuncturedSphere.mobRot`,
  {forward}`TauCeti.ThricePuncturedSphere.mobRotInv`: the two rotations $`z \mapsto 1 / (1 - z)` and
  $`z \mapsto (z - 1) / z`, inverse to each other.
* {forward}`TauCeti.ThricePuncturedSphere.mob01GL`,
  {forward}`TauCeti.ThricePuncturedSphere.mob1InfGL`: the matrices of the two generators.

* {forward}`Equiv.Perm.anharmonic`: the six maps indexed by their puncture permutations.

## Main results

* {forward (full := TauCeti.ThricePuncturedSphere.coe_mob1Inf)}`coe_mob1Inf`,
  {forward (full := TauCeti.ThricePuncturedSphere.coe_mob0Inf)}`coe_mob0Inf`,
  {forward (full := TauCeti.ThricePuncturedSphere.coe_mobRot)}`coe_mobRot`,
  {forward (full := TauCeti.ThricePuncturedSphere.coe_mobRotInv)}`coe_mobRotInv`: the formulas.
* {forward (full := TauCeti.ThricePuncturedSphere.mob01_mob1Inf_mob01)}`mob01_mob1Inf_mob01`,
  {forward (full := TauCeti.ThricePuncturedSphere.mob1Inf_mob01_mob1Inf)}`mob1Inf_mob01_mob1Inf`:
  {forward (full := TauCeti.ThricePuncturedSphere.mob0Inf)}`mob0Inf` is the composite of the
  generators either way round.
* {forward (full := TauCeti.ThricePuncturedSphere.mobRot_mobRot)}`mobRot_mobRot`,
  {forward (full := TauCeti.ThricePuncturedSphere.mobRot_mobRot_mobRot)}`mobRot_mobRot_mobRot`:
  {forward (full := TauCeti.ThricePuncturedSphere.mobRot)}`mobRot` has order three, with square
  {forward (full := TauCeti.ThricePuncturedSphere.mobRotInv)}`mobRotInv`.
* {forward (full := TauCeti.ThricePuncturedSphere.toOnePoint_mob01)}`toOnePoint_mob01`,
  {forward (full := TauCeti.ThricePuncturedSphere.toOnePoint_mob1Inf)}`toOnePoint_mob1Inf`,
  {forward (full := TauCeti.ThricePuncturedSphere.toOnePoint_mob0Inf)}`toOnePoint_mob0Inf`,
  {forward (full := TauCeti.ThricePuncturedSphere.toOnePoint_mobRot)}`toOnePoint_mobRot`,
  {forward (full := TauCeti.ThricePuncturedSphere.toOnePoint_mobRotInv)}`toOnePoint_mobRotInv`: each
  map is the restriction of the Möbius action of a product of
  {forward (full := TauCeti.ThricePuncturedSphere.mob01GL)}`mob01GL` and
  {forward (full := TauCeti.ThricePuncturedSphere.mob1InfGL)}`mob1InfGL`.

* {forward}`Equiv.Perm.anharmonic_mul`: composition agrees with multiplication of puncture
  permutations.

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants*, London Mathematical Society Student Texts 79, Cambridge University Press, 2012,
  §§1.1 and 2.4 (Möbius transformations, and the thrice-punctured sphere as the base of
  three-point covers).
-/

public section

open OnePoint

namespace TauCeti

namespace ThricePuncturedSphere

/-! ### The generators and their composites -/

/-- $`z \mapsto z / (z - 1)` as a map of the thrice-punctured sphere. It is an involution
({forward}`TauCeti.ThricePuncturedSphere.involutive_mob1InfFun`), and {forward}`mob1Inf` is the
resulting self-homeomorphism. -/
private noncomputable def mob1InfFun (z : ThricePuncturedSphere) : ThricePuncturedSphere :=
  ⟨z / (z - 1), div_ne_zero z.ne_zero (sub_ne_zero.mpr z.ne_one), fun h ↦ by
    rw [div_eq_one_iff_eq (sub_ne_zero.mpr z.ne_one)] at h
    exact one_ne_zero (by linear_combination h)⟩

private theorem involutive_mob1InfFun : Function.Involutive mob1InfFun := fun z ↦ by
  have h₁ : (z : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr z.ne_one
  refine Subtype.ext ?_
  simp only [mob1InfFun]
  field_simp
  ring

private theorem continuous_mob1InfFun : Continuous mob1InfFun :=
  (continuous_subtypeVal.div (continuous_subtypeVal.sub continuous_const)
    fun z : ThricePuncturedSphere ↦ sub_ne_zero.mpr z.ne_one).subtype_mk _

/-- The self-homeomorphism $`z \mapsto z / (z - 1)` of the thrice-punctured sphere. It is the
anharmonic transformation exchanging the punctures $`1` and $`\infty` and fixing $`0`; it moves the
basepoint $`1/2` to $`-1`. -/
noncomputable def mob1Inf : ThricePuncturedSphere ≃ₜ ThricePuncturedSphere where
  toEquiv := involutive_mob1InfFun.toPerm _
  continuous_toFun := continuous_mob1InfFun
  continuous_invFun := continuous_mob1InfFun

/-- {name}`mob1Inf` has the formula $`z \mapsto z / (z - 1)`. -/
@[simp]
theorem coe_mob1Inf (z : ThricePuncturedSphere) : (mob1Inf z : ℂ) = z / (z - 1) := (rfl)

/-- $`z \mapsto z / (z - 1)` is an involution. -/
@[simp]
theorem mob1Inf_mob1Inf (z : ThricePuncturedSphere) : mob1Inf (mob1Inf z) = z :=
  involutive_mob1InfFun z

/-- {name}`mob1Inf` is its own inverse. -/
@[simp]
theorem symm_mob1Inf : mob1Inf.symm = mob1Inf :=
  Homeomorph.ext fun z ↦ mob1Inf.symm_apply_eq.mpr (mob1Inf_mob1Inf z).symm

/-- The self-homeomorphism $`z \mapsto 1 / (1 - z)` of the thrice-punctured sphere, the composite
{lean}`mob01 ∘ mob1Inf`. It is the anharmonic transformation rotating the punctures
$`0 \mapsto 1 \mapsto \infty \mapsto 0`; it moves the basepoint $`1/2` to $`2`. -/
noncomputable def mobRot : ThricePuncturedSphere ≃ₜ ThricePuncturedSphere :=
  mob1Inf.trans mob01

/-- The self-homeomorphism $`z \mapsto (z - 1) / z` of the thrice-punctured sphere, the composite
{lean}`mob1Inf ∘ mob01`. It is the anharmonic transformation rotating the punctures
$`0 \mapsto \infty \mapsto 1 \mapsto 0`, inverse to {name}`mobRot`; it moves the basepoint $`1/2` to
$`-1`. -/
noncomputable def mobRotInv : ThricePuncturedSphere ≃ₜ ThricePuncturedSphere :=
  mob01.trans mob1Inf

/-- {name}`mobRot` is {lean}`mob01 ∘ mob1Inf`. -/
theorem mobRot_apply (z : ThricePuncturedSphere) : mobRot z = mob01 (mob1Inf z) := (rfl)

/-- {name}`mobRotInv` is {lean}`mob1Inf ∘ mob01`. -/
theorem mobRotInv_apply (z : ThricePuncturedSphere) : mobRotInv z = mob1Inf (mob01 z) := (rfl)

/-- {name}`mobRot` has the formula $`z \mapsto 1 / (1 - z)`. -/
@[simp]
theorem coe_mobRot (z : ThricePuncturedSphere) : (mobRot z : ℂ) = 1 / (1 - z) := by
  have h : (z : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr z.ne_one
  have h' : 1 - (z : ℂ) ≠ 0 := sub_ne_zero.mpr z.ne_one.symm
  rw [mobRot_apply, coe_mob01, coe_mob1Inf]
  field_simp
  ring

/-- {name}`mobRotInv` has the formula $`z \mapsto (z - 1) / z`. -/
@[simp]
theorem coe_mobRotInv (z : ThricePuncturedSphere) : (mobRotInv z : ℂ) = (z - 1) / z := by
  have h : (z : ℂ) ≠ 0 := z.ne_zero
  rw [mobRotInv_apply, coe_mob1Inf, coe_mob01]
  field_simp
  ring

/-- {name}`mobRot` and {name}`mobRotInv` are inverse when composed in this order. -/
@[simp]
theorem mobRot_mobRotInv (z : ThricePuncturedSphere) : mobRot (mobRotInv z) = z := by
  rw [mobRot_apply, mobRotInv_apply, mob1Inf_mob1Inf, mob01_mob01]

/-- {name}`mobRotInv` and {name}`mobRot` are inverse when composed in this order. -/
@[simp]
theorem mobRotInv_mobRot (z : ThricePuncturedSphere) : mobRotInv (mobRot z) = z := by
  rw [mobRot_apply, mobRotInv_apply, mob01_mob01, mob1Inf_mob1Inf]

/-- The inverse of {name}`mobRot` is {name}`mobRotInv`. -/
@[simp]
theorem symm_mobRot : mobRot.symm = mobRotInv :=
  Homeomorph.ext fun z ↦ mobRot.symm_apply_eq.mpr (mobRot_mobRotInv z).symm

/-- The inverse of {name}`mobRotInv` is {name}`mobRot`. -/
@[simp]
theorem symm_mobRotInv : mobRotInv.symm = mobRot := by
  rw [← symm_mobRot, Homeomorph.symm_symm]

/-- The square of the rotation {name}`mobRot` is its inverse. -/
@[simp]
theorem mobRot_mobRot (z : ThricePuncturedSphere) : mobRot (mobRot z) = mobRotInv z :=
  Subtype.ext <| by
    have h : (z : ℂ) ≠ 0 := z.ne_zero
    have h' : 1 - (z : ℂ) ≠ 0 := sub_ne_zero.mpr z.ne_one.symm
    rw [coe_mobRot, coe_mobRot, coe_mobRotInv]
    field_simp
    ring

/-- The rotation {name}`mobRot` has order three. -/
theorem mobRot_mobRot_mobRot (z : ThricePuncturedSphere) : mobRot (mobRot (mobRot z)) = z := by
  rw [mobRot_mobRot, mobRotInv_mobRot]

/-- The self-homeomorphism $`z \mapsto 1 / z` of the thrice-punctured sphere, the composite
{lean}`mob01 ∘ mob1Inf ∘ mob01`. It is the anharmonic transformation exchanging the punctures $`0`
and $`\infty` and fixing $`1`; it moves the basepoint $`1/2` to $`2`. -/
noncomputable def mob0Inf : ThricePuncturedSphere ≃ₜ ThricePuncturedSphere :=
  mob01.trans mobRot

/-- {name}`mob0Inf` is {lean}`mob01 ∘ mob1Inf ∘ mob01`. -/
theorem mob01_mob1Inf_mob01 (z : ThricePuncturedSphere) :
    mob01 (mob1Inf (mob01 z)) = mob0Inf z := (rfl)

/-- {name}`mob0Inf` has the formula $`z \mapsto 1 / z`. -/
@[simp]
theorem coe_mob0Inf (z : ThricePuncturedSphere) : (mob0Inf z : ℂ) = 1 / z := by
  rw [← mob01_mob1Inf_mob01, ← mobRot_apply, coe_mobRot, coe_mob01, sub_sub_cancel]

/-- The braid relation of $`S_3`: {name}`mob0Inf` is also {lean}`mob1Inf ∘ mob01 ∘ mob1Inf`. -/
theorem mob1Inf_mob01_mob1Inf (z : ThricePuncturedSphere) :
    mob1Inf (mob01 (mob1Inf z)) = mob0Inf z :=
  Subtype.ext <| by
    have h : (z : ℂ) ≠ 0 := z.ne_zero
    have h' : (z : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr z.ne_one
    rw [← mobRotInv_apply, coe_mobRotInv, coe_mob1Inf, coe_mob0Inf]
    field_simp
    ring

/-- $`z \mapsto 1 / z` is an involution. -/
@[simp]
theorem mob0Inf_mob0Inf (z : ThricePuncturedSphere) : mob0Inf (mob0Inf z) = z :=
  Subtype.ext <| by rw [coe_mob0Inf, coe_mob0Inf, one_div_one_div]

/-- {name}`mob0Inf` is its own inverse. -/
@[simp]
theorem symm_mob0Inf : mob0Inf.symm = mob0Inf :=
  Homeomorph.ext fun z ↦ mob0Inf.symm_apply_eq.mpr (mob0Inf_mob0Inf z).symm

/-! ### The images of the basepoint -/

-- These are not simp lemmas: the simp formulas `coe_mob1Inf`, `coe_mob0Inf`, `coe_mobRot`,
-- `coe_mobRotInv` and `coe_basePt` already rewrite each left-hand side, so extra simp attributes
-- would fail the simpNF linter.
/-- {name}`mob1Inf` sends the basepoint to $`-1`. -/
theorem coe_mob1Inf_basePt : (mob1Inf basePt : ℂ) = -1 := by
  rw [coe_mob1Inf, coe_basePt]
  norm_num

/-- {name}`mob0Inf` sends the basepoint to $`2`. -/
theorem coe_mob0Inf_basePt : (mob0Inf basePt : ℂ) = 2 := by
  rw [coe_mob0Inf, coe_basePt]
  norm_num

/-- {name}`mobRot` sends the basepoint to $`2`. -/
theorem coe_mobRot_basePt : (mobRot basePt : ℂ) = 2 := by
  rw [coe_mobRot, coe_basePt]
  norm_num

/-- {name}`mobRotInv` sends the basepoint to $`-1`. -/
theorem coe_mobRotInv_basePt : (mobRotInv basePt : ℂ) = -1 := by
  rw [coe_mobRotInv, coe_basePt]
  norm_num

/-! ### The Möbius transformations of the Riemann sphere -/

/-- The matrix {lean}`!![-1, 1; 0, 1]` of the Möbius transformation $`z \mapsto 1 - z`, which
restricts to {name}`mob01` on the thrice-punctured sphere. -/
noncomputable def mob01GL : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two_of])

/-- The matrix {lean}`!![1, 0; 1, -1]` of the Möbius transformation $`z \mapsto z / (z - 1)`, which
restricts to {name}`mob1Inf` on the thrice-punctured sphere. -/
noncomputable def mob1InfGL : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp [Matrix.det_fin_two_of])

@[simp]
theorem coe_mob01GL : (mob01GL : Matrix (Fin 2) (Fin 2) ℂ) = !![-1, 1; 0, 1] := (rfl)

@[simp]
theorem coe_mob1InfGL : (mob1InfGL : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 1, -1] := (rfl)

/-- The Möbius transformation of {name}`mob01GL` sends $`0` to $`1`. -/
@[simp]
theorem mob01GL_smul_zero : mob01GL • ((0 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  simp [smul_some_eq_ite]

/-- The Möbius transformation of {name}`mob01GL` sends $`1` to $`0`. -/
@[simp]
theorem mob01GL_smul_one : mob01GL • ((1 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  simp [smul_some_eq_ite]

/-- The Möbius transformation of {name}`mob01GL` fixes $`\infty`. -/
@[simp]
theorem mob01GL_smul_infty : mob01GL • (∞ : OnePoint ℂ) = ∞ := by
  simp [smul_infty_eq_ite]

/-- The Möbius transformation of {name}`mob1InfGL` fixes $`0`. -/
@[simp]
theorem mob1InfGL_smul_zero : mob1InfGL • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  simp [smul_some_eq_ite]

/-- The Möbius transformation of {name}`mob1InfGL` sends $`1` to $`\infty`. -/
@[simp]
theorem mob1InfGL_smul_one : mob1InfGL • ((1 : ℂ) : OnePoint ℂ) = ∞ := by
  simp [smul_some_eq_ite]

/-- The Möbius transformation of {name}`mob1InfGL` sends $`\infty` to $`1`. -/
@[simp]
theorem mob1InfGL_smul_infty : mob1InfGL • (∞ : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  simp [smul_infty_eq_ite]

/-- {name}`mob01` is the restriction of the Möbius transformation of {name}`mob01GL` to the
thrice-punctured sphere. -/
theorem toOnePoint_mob01 (z : ThricePuncturedSphere) :
    toOnePoint (mob01 z) = mob01GL • toOnePoint z := by
  simp [toOnePoint_apply, smul_some_eq_ite, sub_eq_neg_add]

/-- {name}`mob1Inf` is the restriction of the Möbius transformation of {name}`mob1InfGL` to the
thrice-punctured sphere. -/
theorem toOnePoint_mob1Inf (z : ThricePuncturedSphere) :
    toOnePoint (mob1Inf z) = mob1InfGL • toOnePoint z := by
  have h : (z : ℂ) + -1 ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr z.ne_one
  simp [toOnePoint_apply, smul_some_eq_ite, sub_eq_add_neg, h]

/-- {name}`mobRot` is the restriction of the Möbius transformation of {lean}`mob01GL * mob1InfGL` to
the thrice-punctured sphere. -/
theorem toOnePoint_mobRot (z : ThricePuncturedSphere) :
    toOnePoint (mobRot z) = (mob01GL * mob1InfGL) • toOnePoint z := by
  rw [mobRot_apply, toOnePoint_mob01, toOnePoint_mob1Inf, mul_smul]

/-- {name}`mobRotInv` is the restriction of the Möbius transformation of {lean}`mob1InfGL * mob01GL`
to the thrice-punctured sphere. -/
theorem toOnePoint_mobRotInv (z : ThricePuncturedSphere) :
    toOnePoint (mobRotInv z) = (mob1InfGL * mob01GL) • toOnePoint z := by
  rw [mobRotInv_apply, toOnePoint_mob1Inf, toOnePoint_mob01, mul_smul]

/-- {name}`mob0Inf` is the restriction of the Möbius transformation of
{lean}`mob01GL * mob1InfGL * mob01GL` to the thrice-punctured sphere. -/
theorem toOnePoint_mob0Inf (z : ThricePuncturedSphere) :
    toOnePoint (mob0Inf z) = (mob01GL * mob1InfGL * mob01GL) • toOnePoint z := by
  rw [← mob01_mob1Inf_mob01, toOnePoint_mob01, toOnePoint_mob1Inf, toOnePoint_mob01, mul_smul,
    mul_smul]

end ThricePuncturedSphere

end TauCeti

/-! ### Indexing by puncture permutations -/

namespace Equiv.Perm

open TauCeti TauCeti.ThricePuncturedSphere

/-- The anharmonic self-homeomorphism whose puncture permutation is {lean}`ρ`, with $`0, 1, \infty`
numbered by {lean}`(0 : Fin 3)`, {lean}`(1 : Fin 3)`, {lean}`(2 : Fin 3)`. In particular the cycle
$`0 \mapsto 1 \mapsto 2 \mapsto 0` gives {name}`mobRot`. -/
noncomputable def anharmonic (ρ : Equiv.Perm (Fin 3)) :
    ThricePuncturedSphere ≃ₜ ThricePuncturedSphere :=
  match ρ 0, ρ 1 with
  | 1, 0 => mob01
  | 0, 2 => mob1Inf
  | 2, 1 => mob0Inf
  | 1, 2 => mobRot
  | 2, 0 => mobRotInv
  | _, _ => Homeomorph.refl _

/-- The identity puncture permutation indexes the identity homeomorphism. -/
@[simp] theorem anharmonic_one : anharmonic 1 = Homeomorph.refl _ := (rfl)

/-- The transposition of $`0` and $`1` indexes {name}`mob01`. -/
@[simp] theorem anharmonic_swap_zero_one : anharmonic (Equiv.swap 0 1) = mob01 := (rfl)

/-- The transposition of $`1` and $`\infty` indexes {name}`mob1Inf`. -/
@[simp] theorem anharmonic_swap_one_two : anharmonic (Equiv.swap 1 2) = mob1Inf := (rfl)

/-- The transposition of $`0` and $`\infty` indexes {name}`mob0Inf`. -/
@[simp] theorem anharmonic_swap_zero_two : anharmonic (Equiv.swap 0 2) = mob0Inf := (rfl)

/-- The cycle $`0 \mapsto 1 \mapsto \infty \mapsto 0` indexes {name}`mobRot`. -/
@[simp] theorem anharmonic_finRotate : anharmonic (finRotate 3) = mobRot := (rfl)

/-- The cycle $`0 \mapsto \infty \mapsto 1 \mapsto 0` indexes {name}`mobRotInv`. -/
@[simp] theorem anharmonic_finRotate_inv : anharmonic (finRotate 3)⁻¹ = mobRotInv := (rfl)

/-- Left multiplication by the transposition of $`0` and $`1` composes with {name}`mob01`. -/
private theorem anharmonic_swap_zero_one_mul (τ : Equiv.Perm (Fin 3)) :
    anharmonic (Equiv.swap 0 1 * τ) = (anharmonic τ).trans mob01 := by
  rcases fin_three_cases τ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply Homeomorph.ext <;> intro z
  · rfl
  · exact (mob01_mob01 z).symm
  · rfl
  · have h : swap (0 : Fin 3) 1 * swap 0 2 = (finRotate 3)⁻¹ := by decide
    rw [h, anharmonic_finRotate_inv, Homeomorph.trans_apply, anharmonic_swap_zero_two,
      ← mob01_mob1Inf_mob01, mob01_mob01, mobRotInv_apply]
  · have h : swap (0 : Fin 3) 1 * finRotate 3 = swap 1 2 := by decide
    rw [h, anharmonic_swap_one_two, Homeomorph.trans_apply, anharmonic_finRotate,
      mobRot_apply, mob01_mob01]
  · rfl

/-- Left multiplication by the transposition of $`1` and $`\infty` composes with {name}`mob1Inf`. -/
private theorem anharmonic_swap_one_two_mul (τ : Equiv.Perm (Fin 3)) :
    anharmonic (Equiv.swap 1 2 * τ) = (anharmonic τ).trans mob1Inf := by
  rcases fin_three_cases τ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply Homeomorph.ext <;> intro z
  · rfl
  · rfl
  · exact (mob1Inf_mob1Inf z).symm
  · have h : swap (1 : Fin 3) 2 * swap 0 2 = finRotate 3 := by decide
    rw [h, anharmonic_finRotate, Homeomorph.trans_apply, anharmonic_swap_zero_two,
      ← mob1Inf_mob01_mob1Inf, mob1Inf_mob1Inf, mobRot_apply]
  · exact (mob1Inf_mob01_mob1Inf z).symm
  · have h : swap (1 : Fin 3) 2 * (finRotate 3)⁻¹ = swap 0 1 := by decide
    rw [h, anharmonic_swap_zero_one, Homeomorph.trans_apply, anharmonic_finRotate_inv,
      mobRotInv_apply, mob1Inf_mob1Inf]

/-- Composition of anharmonic maps agrees with composition of puncture permutations. -/
theorem anharmonic_mul (ρ τ : Equiv.Perm (Fin 3)) :
    anharmonic (ρ * τ) = (anharmonic τ).trans (anharmonic ρ) := by
  have hst : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = finRotate 3 := by decide
  have hts : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = (finRotate 3)⁻¹ := by decide
  have hsts : Equiv.swap (0 : Fin 3) 1 * (Equiv.swap 1 2 * Equiv.swap 0 1) =
      Equiv.swap 0 2 := by decide
  rcases fin_three_cases ρ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [one_mul, anharmonic_one]
    rfl
  · exact anharmonic_swap_zero_one_mul τ
  · exact anharmonic_swap_one_two_mul τ
  · rw [← hsts, mul_assoc, mul_assoc, anharmonic_swap_zero_one_mul,
      anharmonic_swap_one_two_mul, anharmonic_swap_zero_one_mul]
    rfl
  · rw [← hst, mul_assoc, anharmonic_swap_zero_one_mul, anharmonic_swap_one_two_mul]
    rfl
  · rw [← hts, mul_assoc, anharmonic_swap_one_two_mul, anharmonic_swap_zero_one_mul]
    rfl

end Equiv.Perm
