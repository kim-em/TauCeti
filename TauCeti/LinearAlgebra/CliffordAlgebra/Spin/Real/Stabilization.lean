/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Prod
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Stabilizer
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# First-coordinate stabilization and block sums of compact real Spin groups

Splitting off the first coordinate of the positive-definite form
{forward_lean (ns := TauCeti)}`realCliffordForm (n + 1) 0` identifies its underlying space
{forward_lean}`Fin (n + 1) → ℝ` with {forward_lean}`ℝ × (Fin n → ℝ)` via
{forward_lean}`fun (r : ℝ) (v : Fin n → ℝ) => (Fin.cons r v : Fin (n + 1) → ℝ)`
({name}`TauCeti.realCliffordFirstSplitIsometry`). Composing with the right-summand inclusion
$`v \mapsto (0, v)` yields the first-coordinate quadratic isometry
{forward_lean}`TauCeti.realCliffordSpinFirstInclusionIsometry n` from
{forward_lean (ns := TauCeti)}`realCliffordForm n 0` to
{forward_lean (ns := TauCeti)}`realCliffordForm (n + 1) 0`, sending $`v` to
{forward_lean}`(Fin.cons 0 v : Fin (n + 1) → ℝ)`, and its Spin-group map

{forward}`TauCeti.realCliffordSpinFirstInclusion` for $`n`, a monoid homomorphism from
$`\operatorname{Spin}(n)` to $`\operatorname{Spin}(n + 1)`.

Its image fixes the first basis vector {forward_lean}`(Pi.single 0 1 : Fin (n + 1) → ℝ)`, acts by
the original Spin element on the remaining $`n` coordinates, preserves the central element $`-1` in
positive rank, and commutes with the Spin projections onto the corresponding special-orthogonal
first-coordinate block inclusions {forward}`TauCeti.realCliffordSpecialOrthogonalFirstInclusion` for
$`n`, a monoid homomorphism from $`\operatorname{SO}(n)` to $`\operatorname{SO}(n + 1)`.

For arbitrary ranks $`p` and $`q`, splitting
{forward_lean (ns := TauCeti)}`realCliffordForm (p + q) 0` into its first $`p` and last $`q`
coordinates ({forward_lean}`TauCeti.realCliffordSplitIsometry p q 0 0`, whose inverse is
{name}`Fin.append`) and applying {name}`CliffordAlgebra.spinGroupProd` gives the compact Spin
block-sum homomorphism

{forward}`TauCeti.realCliffordSpinBlockSum` for $`p` and $`q`, a monoid homomorphism from
$`\operatorname{Spin}(p) \times \operatorname{Spin}(q)` to $`\operatorname{Spin}(p + q)`

and its special-orthogonal counterpart {forward}`TauCeti.realCliffordSpecialOrthogonalBlockSum` for
$`p` and $`q`, a monoid homomorphism from $`\operatorname{SO}(p) \times \operatorname{SO}(q)` to
$`\operatorname{SO}(p + q)`. Placing the stabilization coordinate first makes block sum and
stabilization strictly compatible up to {name}`Fin.cast` reindexing
({name}`TauCeti.realCliffordFormCongr`): stabilizing $`x \in \operatorname{Spin}(n)` agrees with
forming the block sum $`(1, x) \in \operatorname{Spin}(1) \times \operatorname{Spin}(n)`, and
stabilizing the first factor of a block sum
$`(x, y) \in \operatorname{Spin}(p) \times \operatorname{Spin}(q)` agrees with stabilizing
{forward_lean (ns := TauCeti)}`realCliffordSpinBlockSum p q (x, y)`. This file also proves the left-
and right-unit, associativity, and block-swap ({name}`finAddFlip`) permutation coherences of both
block-sum homomorphisms, as well as the kernel and quotient description
$`(\operatorname{Spin}(p) \times \operatorname{Spin}(q)) / \langle (-1, -1) \rangle` in positive
ranks.

## Main definitions

* {forward_lean}`TauCeti.realCliffordSpinFirstInclusionIsometry n` and
  {forward_lean}`TauCeti.realCliffordSpinFirstInclusion n`: the quadratic isometry
  {forward_lean}`fun v : Fin n → ℝ => (Fin.cons 0 v : Fin (n + 1) → ℝ)` and induced stabilization
  homomorphism from $`\operatorname{Spin}(n)` to $`\operatorname{Spin}(n + 1)`.
* {forward_lean}`TauCeti.realCliffordSpecialOrthogonalFirstInclusion n`: the corresponding block
  inclusion from $`\operatorname{SO}(n)` to $`\operatorname{SO}(n + 1)` fixing the first coordinate.
* {forward_lean}`TauCeti.realCliffordSpinBlockInlIsometry p q` and
  {forward_lean}`TauCeti.realCliffordSpinBlockInrIsometry p q`: the two block-inclusion quadratic
  isometries {forward_lean}`fun u : Fin p → ℝ => (Fin.append u 0 : Fin (p + q) → ℝ)` and
  {forward_lean}`fun v : Fin q → ℝ => (Fin.append 0 v : Fin (p + q) → ℝ)`.
* {forward_lean}`TauCeti.realCliffordSpinBlockSum p q` and
  {forward_lean}`TauCeti.realCliffordSpecialOrthogonalBlockSum p q`: the compact Spin and special
  orthogonal block-sum homomorphisms.
* {forward}`TauCeti.realCliffordSpinBlockSumQuotientEquiv` for $`p` and $`q`: the isomorphism of
  $`(\operatorname{Spin}(p) \times \operatorname{Spin}(q)) / \langle (-1, -1) \rangle` with the
  range of {forward_lean (ns := TauCeti)}`realCliffordSpinBlockSum p q` for positive $`p` and $`q`.

## Main results

* {forward}`TauCeti.realCliffordSpinFirstInclusion_injective` and
  {forward}`TauCeti.realCliffordSpecialOrthogonalFirstInclusion_injective`: injectivity of the
  first-coordinate Spin and special-orthogonal stabilization maps.
* {forward}`TauCeti.spinToSpecialOrthogonal_realCliffordSpinFirstInclusion` and
  {forward}`TauCeti.spinToSpecialOrthogonal_realCliffordSpinBlockSum`: compatibility of Spin
  stabilization and Spin block sum with the projections to $`\operatorname{SO}`.
* {forward}`TauCeti.realCliffordSpinBlockSum_zero_left` and
  {forward}`TauCeti.realCliffordSpinBlockSum_zero_right`: left- and right-unit coherences.
* {forward}`TauCeti.realCliffordSpinBlockSum_one_mk_eq_realCliffordSpinFirstInclusion`,
  {forward}`TauCeti.realCliffordSpinBlockSum_mk_one_eq_realCliffordSpinInclusion`, and
  {forward}`TauCeti.realCliffordSpinBlockSum_firstInclusion_left`: compatibility of block sum with
  first- and last-coordinate stabilization.
* {forward}`TauCeti.realCliffordSpinBlockSum_assoc`: associativity coherence of the Spin block sum.
* {forward}`TauCeti.spinGroupEquiv_realCliffordBlockSwapIsometry_realCliffordSpinBlockSum`:
  permutation coherence of the Spin block sum under swapping the two coordinate blocks.
* {forward}`TauCeti.spinGroupEquiv_realCliffordMiddleSwapIsometry_realCliffordSpinBlockSum` and
  {forward (full := TauCeti.specialOrthogonalGroupCongr_realCliffordMiddleSwapIsometry_realCliffordSpecialOrthogonalBlockSum)}`specialOrthogonalGroupCongr_realCliffordMiddleSwapIsometry_realCliffordSpecialOrthogonalBlockSum`
  (in TauCeti): middle-block exchange coherences of the Spin and special-orthogonal block sums.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I §§2–3.
-/

public section

open QuadraticMap

namespace TauCeti

open _root_.CliffordAlgebra TauCeti.QuadraticMap

noncomputable section

/-! ### First-coordinate Spin and special-orthogonal stabilization -/

/-- The quadratic isometry {forward_lean}`fun v : Fin n → ℝ => (Fin.cons 0 v : Fin (n + 1) → ℝ)`
including {lean}`realCliffordForm n 0` into {lean}`realCliffordForm (n + 1) 0` after the new first
coordinate. -/
def realCliffordSpinFirstInclusionIsometry (n : ℕ) :
    realCliffordForm n 0 →qᵢ realCliffordForm (n + 1) 0 :=
  (realCliffordFirstSplitIsometry n).symm.toIsometry.comp
    (Isometry.inr (QuadraticMap.sq (R := ℝ) (A := ℝ)) (realCliffordForm n 0))

/-- {name}`realCliffordSpinFirstInclusionIsometry` prepends $`0` in the first coordinate. -/
@[simp]
theorem realCliffordSpinFirstInclusionIsometry_apply (n : ℕ) (v : Fin n → ℝ) :
    realCliffordSpinFirstInclusionIsometry n v = Fin.cons 0 v := by
  simp [realCliffordSpinFirstInclusionIsometry]

/-- The first-coordinate stabilization homomorphism from $`\operatorname{Spin}(n)` to
$`\operatorname{Spin}(n + 1)` induced by
{forward_lean}`fun v : Fin n → ℝ => (Fin.cons 0 v : Fin (n + 1) → ℝ)`. -/
def realCliffordSpinFirstInclusion (n : ℕ) :
    realCliffordSpinGroupZero n →* realCliffordSpinGroupZero (n + 1) :=
  (realCliffordSpinFirstInclusionIsometry n).spinGroupMap

/-- {name}`realCliffordSpinFirstInclusion` is the Spin-group map of its defining quadratic isometry.
-/
theorem realCliffordSpinFirstInclusion_eq_spinGroupMap (n : ℕ) :
    realCliffordSpinFirstInclusion n = (realCliffordSpinFirstInclusionIsometry n).spinGroupMap :=
  (rfl)

/-- The Clifford-algebra value of {name}`realCliffordSpinFirstInclusion` is the image under
{lean}`CliffordAlgebra.map (realCliffordSpinFirstInclusionIsometry n)`. -/
@[simp]
theorem coe_realCliffordSpinFirstInclusion_apply (n : ℕ) (x : realCliffordSpinGroupZero n) :
    (realCliffordSpinFirstInclusion n x : _root_.CliffordAlgebra (realCliffordForm (n + 1) 0)) =
      _root_.CliffordAlgebra.map (realCliffordSpinFirstInclusionIsometry n)
        (x : _root_.CliffordAlgebra (realCliffordForm n 0)) :=
  Isometry.coe_spinGroupMap_apply _ _

/-- {name}`realCliffordSpinFirstInclusion` agrees with {name}`spinGroupProd` on $`(1, x)`
transported along {name}`realCliffordFirstSplitIsometry`. -/
theorem realCliffordSpinFirstInclusion_eq_spinGroupProd (n : ℕ) (x : realCliffordSpinGroupZero n) :
    realCliffordSpinFirstInclusion n x =
      (realCliffordFirstSplitIsometry n).symm.spinGroupEquiv
        (spinGroupProd (QuadraticMap.sq (R := ℝ) (A := ℝ)) (realCliffordForm n 0) (1, x)) := by
  rw [spinGroupProd_one_mk, IsometryEquiv.spinGroupEquiv_apply, Isometry.spinGroupMap_spinGroupMap,
    ← realCliffordSpinFirstInclusionIsometry, ← realCliffordSpinFirstInclusion_eq_spinGroupMap]

/-- The Clifford-algebra map induced by {name}`realCliffordSpinFirstInclusionIsometry` is injective.
-/
theorem realCliffordSpinFirstInclusionIsometry_map_injective (n : ℕ) :
    Function.Injective (_root_.CliffordAlgebra.map (realCliffordSpinFirstInclusionIsometry n)) := by
  have hequiv : ⇑(_root_.CliffordAlgebra.map (realCliffordFirstSplitIsometry n).symm.toIsometry) =
      ⇑(_root_.CliffordAlgebra.equivOfIsometry (realCliffordFirstSplitIsometry n).symm) :=
    funext fun x ↦ (_root_.CliffordAlgebra.equivOfIsometry_apply _ x).symm
  rw [realCliffordSpinFirstInclusionIsometry, ← _root_.CliffordAlgebra.map_comp_map,
    AlgHom.coe_comp, hequiv]
  exact (_root_.CliffordAlgebra.equivOfIsometry
      (realCliffordFirstSplitIsometry n).symm).injective.comp
    (_root_.CliffordAlgebra.map_inr_injective (QuadraticMap.sq (R := ℝ) (A := ℝ))
      (realCliffordForm n 0))

/-- The first-coordinate stabilization homomorphism from $`\operatorname{Spin}(n)` to
$`\operatorname{Spin}(n + 1)` is injective. -/
theorem realCliffordSpinFirstInclusion_injective (n : ℕ) :
    Function.Injective (realCliffordSpinFirstInclusion n) :=
  (realCliffordSpinFirstInclusionIsometry n).spinGroupMap_injective
    (realCliffordSpinFirstInclusionIsometry_map_injective n)

/-- In positive rank, first-coordinate Spin stabilization preserves the nontrivial kernel element
$`-1`. -/
@[simp]
theorem realCliffordSpinFirstInclusion_negOne (n : ℕ) [NeZero n] :
    realCliffordSpinFirstInclusion n
        (spinGroup.negOne (realCliffordForm n 0) (nondegenerate_realCliffordForm n 0).ne_zero) =
      spinGroup.negOne (realCliffordForm (n + 1) 0)
        (nondegenerate_realCliffordForm (n + 1) 0).ne_zero :=
  (realCliffordSpinFirstInclusionIsometry n).spinGroupMap_negOne
    (nondegenerate_realCliffordForm n 0).ne_zero

/-- {name}`realCliffordSpinFirstInclusion` fixes the first coordinate {lean}`r` and acts by the
original Spin element on the tail {lean}`v` of {forward_lean}`Fin.cons r v`. -/
@[simp]
theorem spinVectorAction_realCliffordSpinFirstInclusion_cons (n : ℕ)
    (x : realCliffordSpinGroupZero n) (r : ℝ) (v : Fin n → ℝ) :
    spinVectorAction (realCliffordForm (n + 1) 0) (realCliffordSpinFirstInclusion n x)
        (Fin.cons r v) =
      Fin.cons r (spinVectorAction (realCliffordForm n 0) x v) := by
  have h := Isometry.spinGroupMap_spinVectorAction
    (realCliffordFirstSplitIsometry n).symm.toIsometry
    (spinGroupProd (QuadraticMap.sq (R := ℝ) (A := ℝ)) (realCliffordForm n 0) (1, x)) (r, v)
  rw [← IsometryEquiv.spinGroupEquiv_apply, ← realCliffordSpinFirstInclusion_eq_spinGroupProd,
    spinVectorAction_spinGroupProd, spinVectorAction_one] at h
  simpa using h

/-- {name}`realCliffordSpinFirstInclusion` fixes the first standard basis vector
{forward_lean}`(Pi.single 0 1 : Fin (n + 1) → ℝ)`. -/
@[simp]
theorem realCliffordSpinFirstInclusion_fixed_zero (n : ℕ) (x : realCliffordSpinGroupZero n) :
    spinVectorAction (realCliffordForm (n + 1) 0) (realCliffordSpinFirstInclusion n x)
        (Pi.single 0 1) =
      Pi.single 0 1 := by
  rw [← (realCliffordFirstSplitIsometry n).symm_apply_apply (Pi.single 0 1)]
  simp

/-- The first-coordinate block inclusion from $`\operatorname{SO}(n)` to $`\operatorname{SO}(n + 1)`
acting as the identity on coordinate $`0` and by the given special orthogonal transformation on the
remaining {lean}`n` coordinates. -/
def realCliffordSpecialOrthogonalFirstInclusion (n : ℕ) :
    specialOrthogonalGroup (realCliffordForm n 0) →*
      specialOrthogonalGroup (realCliffordForm (n + 1) 0) :=
  (realCliffordFirstSplitIsometry n).symm.specialOrthogonalGroupCongr.toMonoidHom.comp
    ((specialOrthogonalGroupProd (QuadraticMap.sq (R := ℝ) (A := ℝ)) (realCliffordForm n 0)).comp
      (MonoidHom.inr _ _))

/-- {name}`realCliffordSpecialOrthogonalFirstInclusion` fixes {lean}`r` and applies {lean}`g` to
{lean}`v` on {forward_lean}`Fin.cons r v`. -/
@[simp]
theorem realCliffordSpecialOrthogonalFirstInclusion_apply_cons (n : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm n 0)) (r : ℝ) (v : Fin n → ℝ) :
    (realCliffordSpecialOrthogonalFirstInclusion n g :
        (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (Fin.cons r v) =
      Fin.cons r ((g : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) v) := by
  simp [realCliffordSpecialOrthogonalFirstInclusion]

/-- {name}`realCliffordSpecialOrthogonalFirstInclusion` fixes the first standard basis vector
{forward_lean}`(Pi.single 0 1 : Fin (n + 1) → ℝ)`. -/
@[simp]
theorem realCliffordSpecialOrthogonalFirstInclusion_fixed_zero (n : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm n 0)) :
    (realCliffordSpecialOrthogonalFirstInclusion n g :
        (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) (Pi.single 0 1) =
      Pi.single 0 1 := by
  rw [← (realCliffordFirstSplitIsometry n).symm_apply_apply (Pi.single 0 1)]
  simp

/-- The first-coordinate block inclusion from $`\operatorname{SO}(n)` to $`\operatorname{SO}(n + 1)`
is injective. -/
theorem realCliffordSpecialOrthogonalFirstInclusion_injective (n : ℕ) :
    Function.Injective (realCliffordSpecialOrthogonalFirstInclusion n) := by
  intro f g h
  have hprod := (specialOrthogonalGroupProd_injective
    (QuadraticMap.sq (R := ℝ) (A := ℝ)) (realCliffordForm n 0)) <|
    (realCliffordFirstSplitIsometry n).symm.specialOrthogonalGroupCongr.injective h
  exact (Prod.mk.inj hprod).2

/-- *First-coordinate Spin stabilization commutes with the projection to $`\operatorname{SO}`.* -/
@[simp]
theorem spinToSpecialOrthogonal_realCliffordSpinFirstInclusion (n : ℕ)
    (x : realCliffordSpinGroupZero n) :
    spinToSpecialOrthogonal (realCliffordForm (n + 1) 0) (realCliffordSpinFirstInclusion n x) =
      realCliffordSpecialOrthogonalFirstInclusion n
        (spinToSpecialOrthogonal (realCliffordForm n 0) x) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro (w : Fin (n + 1) → ℝ)
  rw [← Fin.cons_self_tail w, coe_spinToSpecialOrthogonal_apply,
    spinVectorAction_realCliffordSpinFirstInclusion_cons,
    realCliffordSpecialOrthogonalFirstInclusion_apply_cons, coe_spinToSpecialOrthogonal_apply]

/-- Homomorphism-level compatibility of {name}`realCliffordSpinFirstInclusion` with
{name}`spinToSpecialOrthogonal`. -/
theorem spinToSpecialOrthogonal_comp_realCliffordSpinFirstInclusion (n : ℕ) :
    (spinToSpecialOrthogonal (realCliffordForm (n + 1) 0)).comp
        (realCliffordSpinFirstInclusion n) =
      (realCliffordSpecialOrthogonalFirstInclusion n).comp
        (spinToSpecialOrthogonal (realCliffordForm n 0)) :=
  MonoidHom.ext (spinToSpecialOrthogonal_realCliffordSpinFirstInclusion n)

/-- Compatibility of {name}`realCliffordSpinFirstInclusion` with the packaged compact Spin double
cover in positive rank. -/
theorem realCliffordSpinDoubleCoverZero_rightHom_firstInclusion (n : ℕ) [NeZero n]
    (x : realCliffordSpinGroupZero n) :
    (realCliffordSpinDoubleCoverZero (n + 1)).rightHom (realCliffordSpinFirstInclusion n x) =
      realCliffordSpecialOrthogonalFirstInclusion n
        ((realCliffordSpinDoubleCoverZero n).rightHom x) := by
  simp

/-! ### Compact Spin and special-orthogonal block sums -/

/-- The quadratic isometry {forward_lean}`fun u : Fin p → ℝ => (Fin.append u 0 : Fin (p + q) → ℝ)`
embedding {lean}`realCliffordForm p 0` as the first {lean}`p` coordinates of
{lean}`realCliffordForm (p + q) 0`. -/
def realCliffordSpinBlockInlIsometry (p q : ℕ) :
    realCliffordForm p 0 →qᵢ realCliffordForm (p + q) 0 :=
  (realCliffordSplitIsometry p q 0 0).symm.toIsometry.comp
    (Isometry.inl (realCliffordForm p 0) (realCliffordForm q 0))

/-- {name}`realCliffordSpinBlockInlIsometry` pads {lean}`u` on the right by $`0`. -/
@[simp]
theorem realCliffordSpinBlockInlIsometry_apply (p q : ℕ) (u : Fin p → ℝ) :
    realCliffordSpinBlockInlIsometry p q u = (Fin.append u 0 : Fin (p + q) → ℝ) := by
  rw [realCliffordSpinBlockInlIsometry, Isometry.comp_apply, IsometryEquiv.toIsometry_apply,
    Isometry.inl_apply, realCliffordSplitIsometry_zero_symm_apply]

/-- The quadratic isometry {forward_lean}`fun v : Fin q → ℝ => (Fin.append 0 v : Fin (p + q) → ℝ)`
embedding {lean}`realCliffordForm q 0` as the last {lean}`q` coordinates of
{lean}`realCliffordForm (p + q) 0`. -/
def realCliffordSpinBlockInrIsometry (p q : ℕ) :
    realCliffordForm q 0 →qᵢ realCliffordForm (p + q) 0 :=
  (realCliffordSplitIsometry p q 0 0).symm.toIsometry.comp
    (Isometry.inr (realCliffordForm p 0) (realCliffordForm q 0))

/-- {name}`realCliffordSpinBlockInrIsometry` pads {lean}`v` on the left by $`0`. -/
@[simp]
theorem realCliffordSpinBlockInrIsometry_apply (p q : ℕ) (v : Fin q → ℝ) :
    realCliffordSpinBlockInrIsometry p q v = (Fin.append 0 v : Fin (p + q) → ℝ) := by
  rw [realCliffordSpinBlockInrIsometry, Isometry.comp_apply, IsometryEquiv.toIsometry_apply,
    Isometry.inr_apply, realCliffordSplitIsometry_zero_symm_apply]

/-- Spin elements coming from the first {lean}`p` and last {lean}`q` coordinate blocks commute in
$`\operatorname{Spin}(p + q)`. -/
theorem commute_realCliffordSpinBlockInl_inr (p q : ℕ)
    (x : realCliffordSpinGroupZero p) (y : realCliffordSpinGroupZero q) :
    Commute ((realCliffordSpinBlockInlIsometry p q).spinGroupMap x)
      ((realCliffordSpinBlockInrIsometry p q).spinGroupMap y) := by
  rw [realCliffordSpinBlockInlIsometry, realCliffordSpinBlockInrIsometry,
    ← Isometry.spinGroupMap_spinGroupMap, ← Isometry.spinGroupMap_spinGroupMap]
  exact (commute_spinGroupMap_inl_spinGroupMap_inr
    (realCliffordForm p 0) (realCliffordForm q 0) x y).map _

/-- *The compact Spin block-sum homomorphism from
$`\operatorname{Spin}(p) \times \operatorname{Spin}(q)` to $`\operatorname{Spin}(p + q)`*,
multiplying the images of the two native block-inclusion Spin maps. -/
def realCliffordSpinBlockSum (p q : ℕ) :
    realCliffordSpinGroupZero p × realCliffordSpinGroupZero q →*
      realCliffordSpinGroupZero (p + q) :=
  (realCliffordSplitIsometry p q 0 0).symm.spinGroupEquiv.toMonoidHom.comp
    (spinGroupProd (realCliffordForm p 0) (realCliffordForm q 0))

/-- {name}`realCliffordSpinBlockSum` is {name}`spinGroupProd` transported along
{lean}`(realCliffordSplitIsometry p q 0 0).symm`. -/
theorem realCliffordSpinBlockSum_apply (p q : ℕ)
    (x : realCliffordSpinGroupZero p × realCliffordSpinGroupZero q) :
    realCliffordSpinBlockSum p q x =
      (realCliffordSplitIsometry p q 0 0).symm.spinGroupEquiv
        (spinGroupProd (realCliffordForm p 0) (realCliffordForm q 0) x) :=
  (rfl)

/-- {name}`realCliffordSpinBlockSum` multiplies the Spin images of the two coordinate-block
inclusions {forward_lean}`fun u : Fin p → ℝ => (Fin.append u 0 : Fin (p + q) → ℝ)` and
{forward_lean}`fun v : Fin q → ℝ => (Fin.append 0 v : Fin (p + q) → ℝ)`. -/
theorem realCliffordSpinBlockSum_eq_mul (p q : ℕ)
    (x : realCliffordSpinGroupZero p × realCliffordSpinGroupZero q) :
    realCliffordSpinBlockSum p q x =
      (realCliffordSpinBlockInlIsometry p q).spinGroupMap x.1 *
        (realCliffordSpinBlockInrIsometry p q).spinGroupMap x.2 := by
  simp [realCliffordSpinBlockSum_apply, spinGroupProd_apply, realCliffordSpinBlockInlIsometry,
    realCliffordSpinBlockInrIsometry]

/-- Restricting {name}`realCliffordSpinBlockSum` to $`(x, 1)` gives the left-block Spin map. -/
theorem realCliffordSpinBlockSum_mk_one (p q : ℕ) (x : realCliffordSpinGroupZero p) :
    realCliffordSpinBlockSum p q (x, 1) =
      (realCliffordSpinBlockInlIsometry p q).spinGroupMap x := by
  rw [realCliffordSpinBlockSum_eq_mul, map_one, mul_one]

/-- Restricting {name}`realCliffordSpinBlockSum` to $`(1, y)` gives the right-block Spin map. -/
theorem realCliffordSpinBlockSum_one_mk (p q : ℕ) (y : realCliffordSpinGroupZero q) :
    realCliffordSpinBlockSum p q (1, y) =
      (realCliffordSpinBlockInrIsometry p q).spinGroupMap y := by
  rw [realCliffordSpinBlockSum_eq_mul, map_one, one_mul]

/-- {name}`realCliffordSpinBlockSum` acts blockwise on {lean}`Fin.append u v`. -/
@[simp]
theorem spinVectorAction_realCliffordSpinBlockSum_append (p q : ℕ)
    (x : realCliffordSpinGroupZero p × realCliffordSpinGroupZero q)
    (u : Fin p → ℝ) (v : Fin q → ℝ) :
    spinVectorAction (realCliffordForm (p + q) 0) (realCliffordSpinBlockSum p q x)
        (Fin.append u v : Fin (p + q) → ℝ) =
      Fin.append (spinVectorAction (realCliffordForm p 0) x.1 u)
        (spinVectorAction (realCliffordForm q 0) x.2 v) := by
  have h := Isometry.spinGroupMap_spinVectorAction
    (realCliffordSplitIsometry p q 0 0).symm.toIsometry
    (spinGroupProd (realCliffordForm p 0) (realCliffordForm q 0) x) (u, v)
  rwa [← IsometryEquiv.spinGroupEquiv_apply, ← realCliffordSpinBlockSum_apply,
    spinVectorAction_spinGroupProd, IsometryEquiv.toIsometry_apply,
    IsometryEquiv.toIsometry_apply, realCliffordSplitIsometry_zero_symm_apply,
    realCliffordSplitIsometry_zero_symm_apply] at h

/-- *The compact special-orthogonal block-sum homomorphism from
$`\operatorname{SO}(p) \times \operatorname{SO}(q)` to $`\operatorname{SO}(p + q)`.* -/
def realCliffordSpecialOrthogonalBlockSum (p q : ℕ) :
    specialOrthogonalGroup (realCliffordForm p 0) ×
        specialOrthogonalGroup (realCliffordForm q 0) →*
      specialOrthogonalGroup (realCliffordForm (p + q) 0) :=
  (realCliffordSplitIsometry p q 0 0).symm.specialOrthogonalGroupCongr.toMonoidHom.comp
    (specialOrthogonalGroupProd (realCliffordForm p 0) (realCliffordForm q 0))

/-- {name}`realCliffordSpecialOrthogonalBlockSum` is {name}`specialOrthogonalGroupProd` transported
along {lean}`(realCliffordSplitIsometry p q 0 0).symm`. -/
theorem realCliffordSpecialOrthogonalBlockSum_apply (p q : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm p 0) ×
      specialOrthogonalGroup (realCliffordForm q 0)) :
    realCliffordSpecialOrthogonalBlockSum p q g =
      (realCliffordSplitIsometry p q 0 0).symm.specialOrthogonalGroupCongr
        (specialOrthogonalGroupProd (realCliffordForm p 0) (realCliffordForm q 0) g) :=
  (rfl)

/-- {name}`realCliffordSpecialOrthogonalBlockSum` acts blockwise on {lean}`Fin.append u v`. -/
@[simp]
theorem realCliffordSpecialOrthogonalBlockSum_apply_append (p q : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm p 0) ×
      specialOrthogonalGroup (realCliffordForm q 0))
    (u : Fin p → ℝ) (v : Fin q → ℝ) :
    (realCliffordSpecialOrthogonalBlockSum p q g :
        (Fin (p + q) → ℝ) ≃ₗ[ℝ] (Fin (p + q) → ℝ)) (Fin.append u v : Fin (p + q) → ℝ) =
      Fin.append ((g.1 : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ)) u)
        ((g.2 : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ)) v) := by
  have h : (Fin.append u v : Fin (p + q) → ℝ) =
      (realCliffordSplitIsometry p q 0 0).symm (u, v) :=
    (realCliffordSplitIsometry_zero_symm_apply p q (u, v)).symm
  rw [h, realCliffordSpecialOrthogonalBlockSum_apply,
    IsometryEquiv.coe_specialOrthogonalGroupCongr_apply, IsometryEquiv.symm_symm,
    IsometryEquiv.apply_symm_apply, specialOrthogonalGroupProd_apply,
    realCliffordSplitIsometry_zero_symm_apply]

/-- The special-orthogonal block-sum homomorphism from
$`\operatorname{SO}(p) \times \operatorname{SO}(q)` to $`\operatorname{SO}(p + q)` is injective. -/
theorem realCliffordSpecialOrthogonalBlockSum_injective (p q : ℕ) :
    Function.Injective (realCliffordSpecialOrthogonalBlockSum p q) :=
  (realCliffordSplitIsometry p q 0 0).symm.specialOrthogonalGroupCongr.injective.comp
    (specialOrthogonalGroupProd_injective (realCliffordForm p 0) (realCliffordForm q 0))

/-- *The projection of {name}`realCliffordSpinBlockSum` to $`\operatorname{SO}(p + q)`* is the
special-orthogonal block sum of the projections of its two factors. -/
@[simp]
theorem spinToSpecialOrthogonal_realCliffordSpinBlockSum (p q : ℕ)
    (x : realCliffordSpinGroupZero p × realCliffordSpinGroupZero q) :
    spinToSpecialOrthogonal (realCliffordForm (p + q) 0) (realCliffordSpinBlockSum p q x) =
      realCliffordSpecialOrthogonalBlockSum p q
        (spinToSpecialOrthogonal (realCliffordForm p 0) x.1,
          spinToSpecialOrthogonal (realCliffordForm q 0) x.2) := by
  rw [realCliffordSpinBlockSum_apply,
    ← IsometryEquiv.specialOrthogonalGroupCongr_spinToSpecialOrthogonal,
    spinToSpecialOrthogonal_spinGroupProd, realCliffordSpecialOrthogonalBlockSum_apply]

section Kernel

variable (p q : ℕ) [NeZero p] [NeZero q]

/-- For positive {lean}`p` and {lean}`q`, a pair in
$`\operatorname{Spin}(p) \times \operatorname{Spin}(q)` lies in the kernel of
{lean}`realCliffordSpinBlockSum p q` exactly when it is $`(1, 1)` or $`(-1, -1)`. -/
theorem mem_ker_realCliffordSpinBlockSum_iff
    (x : realCliffordSpinGroupZero p × realCliffordSpinGroupZero q) :
    x ∈ (realCliffordSpinBlockSum p q).ker ↔
      x = 1 ∨ x = (spinGroup.negOne (realCliffordForm p 0)
          (nondegenerate_realCliffordForm p 0).ne_zero,
        spinGroup.negOne (realCliffordForm q 0) (nondegenerate_realCliffordForm q 0).ne_zero) := by
  -- `realCliffordForm m 0` lives on `Fin (m + 0) → ℝ`, which is `Fin m → ℝ` by definition.
  have : Nontrivial (Fin (p + 0) → ℝ) := inferInstanceAs (Nontrivial (Fin p → ℝ))
  have : Nontrivial (Fin (q + 0) → ℝ) := inferInstanceAs (Nontrivial (Fin q → ℝ))
  rw [realCliffordSpinBlockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.ker_mulEquiv_comp]
  exact mem_ker_spinGroupProd_iff (nondegenerate_realCliffordForm p 0)
    (nondegenerate_realCliffordForm q 0) x

/-- For positive {lean}`p` and {lean}`q`, the kernel of {lean}`realCliffordSpinBlockSum p q` is
generated by $`(-1, -1)`. -/
theorem ker_realCliffordSpinBlockSum :
    (realCliffordSpinBlockSum p q).ker =
      Subgroup.zpowers (spinGroup.negOne (realCliffordForm p 0)
          (nondegenerate_realCliffordForm p 0).ne_zero,
        spinGroup.negOne (realCliffordForm q 0) (nondegenerate_realCliffordForm q 0).ne_zero) := by
  -- `realCliffordForm m 0` lives on `Fin (m + 0) → ℝ`, which is `Fin m → ℝ` by definition.
  have : Nontrivial (Fin (p + 0) → ℝ) := inferInstanceAs (Nontrivial (Fin p → ℝ))
  have : Nontrivial (Fin (q + 0) → ℝ) := inferInstanceAs (Nontrivial (Fin q → ℝ))
  rw [realCliffordSpinBlockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.ker_mulEquiv_comp]
  exact ker_spinGroupProd (nondegenerate_realCliffordForm p 0) (nondegenerate_realCliffordForm q 0)

/-- For positive {lean}`p` and {lean}`q`,
$`(\operatorname{Spin}(p) \times \operatorname{Spin}(q)) / \langle (-1, -1) \rangle` is
multiplicatively isomorphic to the image of {lean}`realCliffordSpinBlockSum p q` in
$`\operatorname{Spin}(p + q)`. -/
def realCliffordSpinBlockSumQuotientEquiv :
    (realCliffordSpinGroupZero p × realCliffordSpinGroupZero q) ⧸
        Subgroup.zpowers (spinGroup.negOne (realCliffordForm p 0)
          (nondegenerate_realCliffordForm p 0).ne_zero,
        spinGroup.negOne (realCliffordForm q 0) (nondegenerate_realCliffordForm q 0).ne_zero) ≃*
      (realCliffordSpinBlockSum p q).range :=
  (QuotientGroup.quotientMulEquivOfEq (ker_realCliffordSpinBlockSum p q).symm).trans
    (QuotientGroup.quotientKerEquivRange _)

/-- {name}`realCliffordSpinBlockSumQuotientEquiv` sends the class of {lean}`x` to its block-sum
image in {lean}`(realCliffordSpinBlockSum p q).range`. -/
@[simp]
theorem realCliffordSpinBlockSumQuotientEquiv_mk
    (x : realCliffordSpinGroupZero p × realCliffordSpinGroupZero q) :
    realCliffordSpinBlockSumQuotientEquiv p q x = ⟨realCliffordSpinBlockSum p q x, ⟨x, rfl⟩⟩ :=
  (rfl)

-- Not `@[simp]`: `realCliffordSpinBlockSumQuotientEquiv_mk` already simplifies the inner term.
/-- Coercing {lean}`realCliffordSpinBlockSumQuotientEquiv p q x` to $`\operatorname{Spin}(p + q)`
gives {lean}`realCliffordSpinBlockSum p q x`. -/
theorem coe_realCliffordSpinBlockSumQuotientEquiv_mk
    (x : realCliffordSpinGroupZero p × realCliffordSpinGroupZero q) :
    (realCliffordSpinBlockSumQuotientEquiv p q x : realCliffordSpinGroupZero (p + q)) =
      realCliffordSpinBlockSum p q x := by
  simp

/-- The inverse of {name}`realCliffordSpinBlockSumQuotientEquiv` sends a range element
$`\langle\operatorname{realCliffordSpinBlockSum}(p, q, x), hx\rangle` back to the class of
{lean}`x`. -/
@[simp]
theorem realCliffordSpinBlockSumQuotientEquiv_symm_apply
    (x : realCliffordSpinGroupZero p × realCliffordSpinGroupZero q)
    (hx : realCliffordSpinBlockSum p q x ∈ (realCliffordSpinBlockSum p q).range) :
    (realCliffordSpinBlockSumQuotientEquiv p q).symm ⟨realCliffordSpinBlockSum p q x, hx⟩ = x :=
  (realCliffordSpinBlockSumQuotientEquiv p q).symm_apply_eq.mpr <| Subtype.ext (rfl)

end Kernel

/-! ### Unit, stabilization, associativity, and permutation coherences -/

/-- *Right-unit coherence for {name}`realCliffordSpinBlockSum`*: summing with
$`\operatorname{Spin}(0)` on the right is the projection onto the first factor (with no cast needed,
since $`p + 0 = p` definitionally). -/
@[simp]
theorem realCliffordSpinBlockSum_zero_right (p : ℕ)
    (x : realCliffordSpinGroupZero p × realCliffordSpinGroupZero 0) :
    realCliffordSpinBlockSum p 0 x = x.1 := by
  rw [realCliffordSpinBlockSum_apply, realCliffordSplitIsometry_zero_right_symm_eq_prodUnique]
  exact spinGroupEquiv_prodUnique_spinGroupProd (realCliffordForm p 0)
    (show QuadraticForm ℝ (Fin 0 → ℝ) from realCliffordForm 0 0) x

/-- *Right-unit coherence for {name}`realCliffordSpecialOrthogonalBlockSum`*. -/
@[simp]
theorem realCliffordSpecialOrthogonalBlockSum_zero_right (p : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm p 0) ×
      specialOrthogonalGroup (realCliffordForm 0 0)) :
    realCliffordSpecialOrthogonalBlockSum p 0 g = g.1 := by
  rw [realCliffordSpecialOrthogonalBlockSum_apply,
    realCliffordSplitIsometry_zero_right_symm_eq_prodUnique]
  exact specialOrthogonalGroupCongr_prodUnique_specialOrthogonalGroupProd
    (realCliffordForm p 0) (show QuadraticForm ℝ (Fin 0 → ℝ) from realCliffordForm 0 0) g

-- Not `@[simp]`: `IsometryEquiv.spinGroupEquiv_apply` simplifies the LHS head to `spinGroupMap`.
/-- *Left-unit coherence for {name}`realCliffordSpinBlockSum`*: summing with
$`\operatorname{Spin}(0)` on the left and reindexing $`0 + q = q` recovers the second factor. -/
theorem realCliffordSpinBlockSum_zero_left (q : ℕ)
    (x : realCliffordSpinGroupZero 0 × realCliffordSpinGroupZero q) :
    (realCliffordFormCongr (Nat.zero_add q) rfl).spinGroupEquiv
        (realCliffordSpinBlockSum 0 q x) = x.2 := by
  rw [realCliffordSpinBlockSum_apply, ← MulEquiv.trans_apply,
    ← IsometryEquiv.spinGroupEquiv_trans,
    realCliffordSplitIsometry_zero_left_symm_trans_eq_uniqueProd]
  exact spinGroupEquiv_uniqueProd_spinGroupProd
    (show QuadraticForm ℝ (Fin 0 → ℝ) from realCliffordForm 0 0) (realCliffordForm q 0) x

/-- *Left-unit coherence for {name}`realCliffordSpecialOrthogonalBlockSum`*. -/
@[simp]
theorem realCliffordSpecialOrthogonalBlockSum_zero_left (q : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm 0 0) ×
      specialOrthogonalGroup (realCliffordForm q 0)) :
    (realCliffordFormCongr (Nat.zero_add q) rfl).specialOrthogonalGroupCongr
        (realCliffordSpecialOrthogonalBlockSum 0 q g) = g.2 := by
  rw [realCliffordSpecialOrthogonalBlockSum_apply, ← MulEquiv.trans_apply,
    ← IsometryEquiv.specialOrthogonalGroupCongr_trans,
    realCliffordSplitIsometry_zero_left_symm_trans_eq_uniqueProd]
  exact specialOrthogonalGroupCongr_uniqueProd_specialOrthogonalGroupProd
    (show QuadraticForm ℝ (Fin 0 → ℝ) from realCliffordForm 0 0) (realCliffordForm q 0) g

-- Not `@[simp]`: `IsometryEquiv.spinGroupEquiv_apply` simplifies the LHS head to `spinGroupMap`.
/-- *Single-step stabilization via left block sum*: forming
{lean}`realCliffordSpinBlockSum 1 n (1, x)` and reindexing $`1 + n = n + 1` gives
{lean}`realCliffordSpinFirstInclusion n x`. -/
theorem realCliffordSpinBlockSum_one_mk_eq_realCliffordSpinFirstInclusion (n : ℕ)
    (x : realCliffordSpinGroupZero n) :
    (realCliffordFormCongr (Nat.add_comm 1 n) rfl).spinGroupEquiv
        (realCliffordSpinBlockSum 1 n (1, x)) =
      realCliffordSpinFirstInclusion n x := by
  have hiso : (realCliffordFormCongr (Nat.add_comm 1 n) rfl).toIsometry.comp
      (realCliffordSpinBlockInrIsometry 1 n) =
      realCliffordSpinFirstInclusionIsometry n :=
    Isometry.ext fun v ↦ funext fun i ↦ by
      simp [Fin.append_left_eq_cons]
  rw [realCliffordSpinBlockSum_one_mk, IsometryEquiv.spinGroupEquiv_apply,
    Isometry.spinGroupMap_spinGroupMap, hiso, realCliffordSpinFirstInclusion_eq_spinGroupMap]

/-- *Single-step special-orthogonal stabilization via left block sum*. -/
@[simp]
theorem realCliffordSpecialOrthogonalBlockSum_one_mk_eq_realCliffordSpecialOrthogonalFirstInclusion
    (n : ℕ) (g : specialOrthogonalGroup (realCliffordForm n 0)) :
    (realCliffordFormCongr (Nat.add_comm 1 n) rfl).specialOrthogonalGroupCongr
        (realCliffordSpecialOrthogonalBlockSum 1 n (1, g)) =
      realCliffordSpecialOrthogonalFirstInclusion n g := by
  obtain ⟨x, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm n 0) (posDef_realCliffordForm_zero n) g
  have hsum := spinToSpecialOrthogonal_realCliffordSpinBlockSum 1 n (1, x)
  rw [map_one] at hsum
  rw [← hsum, IsometryEquiv.specialOrthogonalGroupCongr_spinToSpecialOrthogonal,
    realCliffordSpinBlockSum_one_mk_eq_realCliffordSpinFirstInclusion,
    spinToSpecialOrthogonal_realCliffordSpinFirstInclusion]

-- Not `@[simp]`: rewriting `(x, 1)` here would preempt `spinVectorAction` and
-- `spinToSpecialOrthogonal` `@[simp]` lemmas on `realCliffordSpinBlockSum n 1 (x, 1)`.
/-- *Last-coordinate inclusion via right block sum*: {lean}`realCliffordSpinBlockSum n 1 (x, 1)`
equals the last-coordinate inclusion {lean}`realCliffordSpinInclusion n x` on the nose. -/
theorem realCliffordSpinBlockSum_mk_one_eq_realCliffordSpinInclusion (n : ℕ)
    (x : realCliffordSpinGroupZero n) :
    realCliffordSpinBlockSum n 1 (x, 1) = realCliffordSpinInclusion n x := by
  have hiso : realCliffordSpinBlockInlIsometry n 1 = realCliffordSpinInclusionIsometry n :=
    Isometry.ext fun u ↦ by
      rw [realCliffordSpinBlockInlIsometry_apply, realCliffordSpinInclusionIsometry_apply,
        Fin.append_right_eq_snoc, Pi.zero_apply]
  rw [realCliffordSpinBlockSum_mk_one, hiso, realCliffordSpinInclusion_eq_spinGroupMap]

-- Not `@[simp]`: `IsometryEquiv.spinGroupEquiv_apply` simplifies the LHS head to `spinGroupMap`.
/-- *Compatibility of Spin block sum with first-coordinate stabilization*: stabilizing the first
factor of $`(x, y) \in \operatorname{Spin}(p) \times \operatorname{Spin}(q)` and reindexing
$`(p + 1) + q = (p + q) + 1` agrees with stabilizing {lean}`realCliffordSpinBlockSum p q (x, y)`. -/
theorem realCliffordSpinBlockSum_firstInclusion_left (p q : ℕ)
    (x : realCliffordSpinGroupZero p) (y : realCliffordSpinGroupZero q) :
    (realCliffordFormCongr (Nat.add_right_comm p 1 q) rfl).spinGroupEquiv
        (realCliffordSpinBlockSum (p + 1) q (realCliffordSpinFirstInclusion p x, y)) =
      realCliffordSpinFirstInclusion (p + q) (realCliffordSpinBlockSum p q (x, y)) := by
  have h₁ : (realCliffordFormCongr (Nat.add_right_comm p 1 q) rfl).toIsometry.comp
        ((realCliffordSpinBlockInlIsometry (p + 1) q).comp
          (realCliffordSpinFirstInclusionIsometry p)) =
      (realCliffordSpinFirstInclusionIsometry (p + q)).comp
        (realCliffordSpinBlockInlIsometry p q) :=
    Isometry.ext fun u ↦ funext fun i ↦ by simp [Fin.append_cons]
  have hzero : (0 : Fin (p + 1) → ℝ) = Fin.cons 0 0 := by
    simpa using (map_zero (realCliffordFirstSplitIsometry p).symm).symm
  have h₂ : (realCliffordFormCongr (Nat.add_right_comm p 1 q) rfl).toIsometry.comp
      (realCliffordSpinBlockInrIsometry (p + 1) q) =
      (realCliffordSpinFirstInclusionIsometry (p + q)).comp
        (realCliffordSpinBlockInrIsometry p q) :=
    Isometry.ext fun v ↦ funext fun i ↦ by
      rw [Isometry.comp_apply, IsometryEquiv.toIsometry_apply, realCliffordFormCongr_apply,
        realCliffordSpinBlockInrIsometry_apply, hzero]
      simp [Fin.append_cons]
  simp only [realCliffordSpinBlockSum_eq_mul, realCliffordSpinFirstInclusion_eq_spinGroupMap,
    IsometryEquiv.spinGroupEquiv_apply, map_mul, Isometry.spinGroupMap_spinGroupMap, h₁, h₂]

/-- *Compatibility of special-orthogonal block sum with first-coordinate stabilization*. -/
@[simp]
theorem realCliffordSpecialOrthogonalBlockSum_firstInclusion_left (p q : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm p 0))
    (h : specialOrthogonalGroup (realCliffordForm q 0)) :
    (realCliffordFormCongr (Nat.add_right_comm p 1 q) rfl).specialOrthogonalGroupCongr
        (realCliffordSpecialOrthogonalBlockSum (p + 1) q
          (realCliffordSpecialOrthogonalFirstInclusion p g, h)) =
      realCliffordSpecialOrthogonalFirstInclusion (p + q)
        (realCliffordSpecialOrthogonalBlockSum p q (g, h)) := by
  obtain ⟨x, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm p 0) (posDef_realCliffordForm_zero p) g
  obtain ⟨y, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm q 0) (posDef_realCliffordForm_zero q) h
  rw [← spinToSpecialOrthogonal_realCliffordSpinFirstInclusion,
    ← spinToSpecialOrthogonal_realCliffordSpinBlockSum (p + 1) q
      (realCliffordSpinFirstInclusion p x, y),
    IsometryEquiv.specialOrthogonalGroupCongr_spinToSpecialOrthogonal,
    realCliffordSpinBlockSum_firstInclusion_left,
    spinToSpecialOrthogonal_realCliffordSpinFirstInclusion,
    spinToSpecialOrthogonal_realCliffordSpinBlockSum]

-- Not `@[simp]`: `IsometryEquiv.spinGroupEquiv_apply` simplifies the LHS head to `spinGroupMap`.
/-- *Associativity coherence of {name}`realCliffordSpinBlockSum`*: the two parenthesizations of a
threefold compact Spin block sum agree along
{lean}`realCliffordFormCongr (Nat.add_assoc p q r) rfl`. -/
theorem realCliffordSpinBlockSum_assoc (p q r : ℕ)
    (x : realCliffordSpinGroupZero p) (y : realCliffordSpinGroupZero q)
    (z : realCliffordSpinGroupZero r) :
    (realCliffordFormCongr (Nat.add_assoc p q r) rfl).spinGroupEquiv
        (realCliffordSpinBlockSum (p + q) r (realCliffordSpinBlockSum p q (x, y), z)) =
      realCliffordSpinBlockSum p (q + r) (x, realCliffordSpinBlockSum q r (y, z)) := by
  let eL : (((realCliffordForm p 0).prod (realCliffordForm q 0)).prod
      (realCliffordForm r 0)).IsometryEquiv (realCliffordForm (p + (q + r)) 0) :=
    (((realCliffordSplitIsometry p q 0 0).symm.prod (.refl _)).trans
      (realCliffordSplitIsometry (p + q) r 0 0).symm).trans
      (realCliffordFormCongr (Nat.add_assoc p q r) rfl)
  let eR : ((realCliffordForm p 0).prod ((realCliffordForm q 0).prod
      (realCliffordForm r 0))).IsometryEquiv (realCliffordForm (p + (q + r)) 0) :=
    ((IsometryEquiv.refl _).prod (realCliffordSplitIsometry q r 0 0).symm).trans
      (realCliffordSplitIsometry p (q + r) 0 0).symm
  have he : eL = (IsometryEquiv.prodAssoc _ _ _).trans eR :=
    DFunLike.ext _ _ fun ⟨⟨u, v⟩, w⟩ ↦ funext fun i ↦ by
      simp only [eL, eR, IsometryEquiv.trans_apply, IsometryEquiv.prod_apply,
        IsometryEquiv.prodAssoc_apply, IsometryEquiv.refl_apply]
      rw [realCliffordSplitIsometry_zero_symm_apply, realCliffordSplitIsometry_zero_symm_apply,
        realCliffordSplitIsometry_zero_symm_apply, realCliffordSplitIsometry_zero_symm_apply,
        realCliffordFormCongr_apply]
      simp [Fin.append_assoc]
  have hL : eL.spinGroupEquiv (spinGroupProd _ _ (spinGroupProd _ _ (x, y), z)) =
      (realCliffordFormCongr (Nat.add_assoc p q r) rfl).spinGroupEquiv
        (realCliffordSpinBlockSum (p + q) r (realCliffordSpinBlockSum p q (x, y), z)) := by
    dsimp only [eL]
    rw [IsometryEquiv.spinGroupEquiv_trans, IsometryEquiv.spinGroupEquiv_trans,
      MulEquiv.trans_apply, MulEquiv.trans_apply, spinGroupEquiv_prod_spinGroupProd,
      IsometryEquiv.spinGroupEquiv_refl, MulEquiv.refl_apply, ← realCliffordSpinBlockSum_apply,
      ← realCliffordSpinBlockSum_apply]
  have hR : eR.spinGroupEquiv (spinGroupProd _ _ (x, spinGroupProd _ _ (y, z))) =
      realCliffordSpinBlockSum p (q + r) (x, realCliffordSpinBlockSum q r (y, z)) := by
    dsimp only [eR]
    rw [IsometryEquiv.spinGroupEquiv_trans, MulEquiv.trans_apply,
      spinGroupEquiv_prod_spinGroupProd, IsometryEquiv.spinGroupEquiv_refl,
      MulEquiv.refl_apply, ← realCliffordSpinBlockSum_apply, ← realCliffordSpinBlockSum_apply]
  rw [← hL, ← hR, he, IsometryEquiv.spinGroupEquiv_trans, MulEquiv.trans_apply,
    spinGroupEquiv_prodAssoc_spinGroupProd]

/-- *Associativity coherence of {name}`realCliffordSpecialOrthogonalBlockSum`*. -/
@[simp]
theorem realCliffordSpecialOrthogonalBlockSum_assoc (p q r : ℕ)
    (f : specialOrthogonalGroup (realCliffordForm p 0))
    (g : specialOrthogonalGroup (realCliffordForm q 0))
    (h : specialOrthogonalGroup (realCliffordForm r 0)) :
    (realCliffordFormCongr (Nat.add_assoc p q r) rfl).specialOrthogonalGroupCongr
        (realCliffordSpecialOrthogonalBlockSum (p + q) r
          (realCliffordSpecialOrthogonalBlockSum p q (f, g), h)) =
      realCliffordSpecialOrthogonalBlockSum p (q + r)
        (f, realCliffordSpecialOrthogonalBlockSum q r (g, h)) := by
  obtain ⟨x, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm p 0) (posDef_realCliffordForm_zero p) f
  obtain ⟨y, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm q 0) (posDef_realCliffordForm_zero q) g
  obtain ⟨z, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm r 0) (posDef_realCliffordForm_zero r) h
  rw [← spinToSpecialOrthogonal_realCliffordSpinBlockSum p q (x, y),
    ← spinToSpecialOrthogonal_realCliffordSpinBlockSum (p + q) r
      (realCliffordSpinBlockSum p q (x, y), z),
    IsometryEquiv.specialOrthogonalGroupCongr_spinToSpecialOrthogonal,
    realCliffordSpinBlockSum_assoc, spinToSpecialOrthogonal_realCliffordSpinBlockSum,
    spinToSpecialOrthogonal_realCliffordSpinBlockSum]

-- Not `@[simp]`: `IsometryEquiv.spinGroupEquiv_apply` simplifies the LHS head to `spinGroupMap`.
/-- *Permutation coherence of {name}`realCliffordSpinBlockSum`*: transporting along
{lean}`realCliffordBlockSwapIsometry p q` swaps the two factors of {name}`realCliffordSpinBlockSum`
in every dimension, with no sign. -/
theorem spinGroupEquiv_realCliffordBlockSwapIsometry_realCliffordSpinBlockSum (p q : ℕ)
    (x : realCliffordSpinGroupZero p × realCliffordSpinGroupZero q) :
    (realCliffordBlockSwapIsometry p q).spinGroupEquiv
        (realCliffordSpinBlockSum p q x) =
      realCliffordSpinBlockSum q p x.swap := by
  have he : (realCliffordSplitIsometry p q 0 0).symm.trans
      (realCliffordBlockSwapIsometry p q) =
      (IsometryEquiv.prodComm (realCliffordForm p 0) (realCliffordForm q 0)).trans
        (realCliffordSplitIsometry q p 0 0).symm :=
    DFunLike.ext _ _ fun ⟨u, v⟩ ↦ by
      rw [IsometryEquiv.trans_apply, IsometryEquiv.trans_apply,
        realCliffordSplitIsometry_zero_symm_apply, realCliffordBlockSwapIsometry_append,
        realCliffordSplitIsometry_zero_symm_apply]
      simp
  rw [realCliffordSpinBlockSum_apply, ← MulEquiv.trans_apply, ← IsometryEquiv.spinGroupEquiv_trans,
    he, IsometryEquiv.spinGroupEquiv_trans, MulEquiv.trans_apply,
    spinGroupEquiv_prodComm_spinGroupProd, realCliffordSpinBlockSum_apply]

/-- *Permutation coherence of {name}`realCliffordSpecialOrthogonalBlockSum`*. -/
@[simp]
theorem
    specialOrthogonalGroupCongr_realCliffordBlockSwapIsometry_realCliffordSpecialOrthogonalBlockSum
    (p q : ℕ)
    (g : specialOrthogonalGroup (realCliffordForm p 0) ×
      specialOrthogonalGroup (realCliffordForm q 0)) :
    (realCliffordBlockSwapIsometry p q).specialOrthogonalGroupCongr
        (realCliffordSpecialOrthogonalBlockSum p q g) =
      realCliffordSpecialOrthogonalBlockSum q p g.swap := by
  obtain ⟨g₁, g₂⟩ := g
  obtain ⟨x, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm p 0) (posDef_realCliffordForm_zero p) g₁
  obtain ⟨y, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm q 0) (posDef_realCliffordForm_zero q) g₂
  rw [← spinToSpecialOrthogonal_realCliffordSpinBlockSum p q (x, y),
    IsometryEquiv.specialOrthogonalGroupCongr_spinToSpecialOrthogonal,
    spinGroupEquiv_realCliffordBlockSwapIsometry_realCliffordSpinBlockSum,
    spinToSpecialOrthogonal_realCliffordSpinBlockSum]
  simp only [Prod.swap_prod_mk]

private theorem realCliffordNestedSplitIsometry_symm_spinGroupEquiv (a b c d : ℕ)
    (x₁ : realCliffordSpinGroupZero a) (x₂ : realCliffordSpinGroupZero b)
    (x₃ : realCliffordSpinGroupZero c) (x₄ : realCliffordSpinGroupZero d) :
    (realCliffordNestedSplitIsometry a b c d).symm.spinGroupEquiv
        (spinGroupProd _ _ (spinGroupProd _ _ (x₁, x₂), spinGroupProd _ _ (x₃, x₄))) =
      realCliffordSpinBlockSum (a + b) (c + d)
        (realCliffordSpinBlockSum a b (x₁, x₂), realCliffordSpinBlockSum c d (x₃, x₄)) := by
  rw [realCliffordNestedSplitIsometry_symm_eq, IsometryEquiv.spinGroupEquiv_trans,
    MulEquiv.trans_apply, spinGroupEquiv_prod_spinGroupProd, ← realCliffordSpinBlockSum_apply,
    ← realCliffordSpinBlockSum_apply, ← realCliffordSpinBlockSum_apply]

-- Not `@[simp]`: `IsometryEquiv.spinGroupEquiv_apply` simplifies the LHS head to `spinGroupMap`.
/-- *Middle-block exchange coherence of {name}`realCliffordSpinBlockSum`*: transporting a four-block
Spin sum along {lean}`realCliffordMiddleSwapIsometry p q` swaps the middle two blocks with no sign.
-/
theorem spinGroupEquiv_realCliffordMiddleSwapIsometry_realCliffordSpinBlockSum (p q : ℕ)
    (x₁ x₃ : realCliffordSpinGroupZero p) (x₂ x₄ : realCliffordSpinGroupZero q) :
    (realCliffordMiddleSwapIsometry p q).spinGroupEquiv
        (realCliffordSpinBlockSum (p + q) (p + q)
          (realCliffordSpinBlockSum p q (x₁, x₂), realCliffordSpinBlockSum p q (x₃, x₄))) =
      realCliffordSpinBlockSum (p + p) (q + q)
        (realCliffordSpinBlockSum p p (x₁, x₃), realCliffordSpinBlockSum q q (x₂, x₄)) := by
  rw [← realCliffordNestedSplitIsometry_symm_spinGroupEquiv p q p q, ← MulEquiv.trans_apply,
    ← IsometryEquiv.spinGroupEquiv_trans,
    realCliffordNestedSplitIsometry_symm_trans_realCliffordMiddleSwapIsometry,
    IsometryEquiv.spinGroupEquiv_trans, MulEquiv.trans_apply,
    spinGroupEquiv_prodProdProdComm_spinGroupProd,
    realCliffordNestedSplitIsometry_symm_spinGroupEquiv p p q q]

/-- *Middle-block exchange coherence of {name}`realCliffordSpecialOrthogonalBlockSum`*: transporting
a four-block special-orthogonal sum along {lean}`realCliffordMiddleSwapIsometry p q` swaps the
middle two blocks. -/
@[simp]
theorem
    specialOrthogonalGroupCongr_realCliffordMiddleSwapIsometry_realCliffordSpecialOrthogonalBlockSum
    (p q : ℕ)
    (g₁ g₃ : specialOrthogonalGroup (realCliffordForm p 0))
    (g₂ g₄ : specialOrthogonalGroup (realCliffordForm q 0)) :
    (realCliffordMiddleSwapIsometry p q).specialOrthogonalGroupCongr
        (realCliffordSpecialOrthogonalBlockSum (p + q) (p + q)
          (realCliffordSpecialOrthogonalBlockSum p q (g₁, g₂),
            realCliffordSpecialOrthogonalBlockSum p q (g₃, g₄))) =
      realCliffordSpecialOrthogonalBlockSum (p + p) (q + q)
        (realCliffordSpecialOrthogonalBlockSum p p (g₁, g₃),
          realCliffordSpecialOrthogonalBlockSum q q (g₂, g₄)) := by
  obtain ⟨x₁, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm p 0) (posDef_realCliffordForm_zero p) g₁
  obtain ⟨x₂, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm q 0) (posDef_realCliffordForm_zero q) g₂
  obtain ⟨x₃, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm p 0) (posDef_realCliffordForm_zero p) g₃
  obtain ⟨x₄, rfl⟩ := spinToSpecialOrthogonal_surjective_of_posDef
    (realCliffordForm q 0) (posDef_realCliffordForm_zero q) g₄
  simpa only [← IsometryEquiv.specialOrthogonalGroupCongr_spinToSpecialOrthogonal,
    spinToSpecialOrthogonal_realCliffordSpinBlockSum] using
    congrArg (spinToSpecialOrthogonal (realCliffordForm ((p + p) + (q + q)) 0))
      (spinGroupEquiv_realCliffordMiddleSwapIsometry_realCliffordSpinBlockSum p q x₁ x₃ x₂ x₄)

end

end TauCeti
