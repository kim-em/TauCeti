/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Representable
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Weight
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weierstrass Hopf algebroid

Let $`A = \mathbb{Z}[a_1, a_2, a_3, a_4, a_6]` be the ring of coefficients of the universal
Weierstrass curve and $`\Gamma = A[u, u^{-1}, r, s, t]`. Ring homomorphisms from $`\Gamma` to $`R`
classify pairs $`(W, C)` of a Weierstrass curve $`W` over $`R` and an admissible change of variables
$`C` over $`R`, that is, arrows $`W \to C \cdot W` of the groupoid of Weierstrass curves over $`R`
({forward}`TauCeti.WeierstrassHopfAlgebroid.arrowEquiv`). This file constructs the structure maps
classifying the groupoid operations, and proves the Hopf algebroid equations: the pair
$`(A, \Gamma)` is a cogroupoid object in commutative rings, corepresenting the groupoid of
Weierstrass curves and their changes of variables. Its invariants of weight $`k`, the $`f \in A`
with $`\eta_R f = u^{-k} \eta_L f`, are the integral modular forms of weight $`k`
({forward}`WeierstrassCurve.isIntegralModularForm_iff_rightUnit`).

The *left unit* $`\eta_L`, a ring homomorphism from $`A` to $`\Gamma`, is the inclusion
{name}`algebraMap`, classifying the source $`W`, and the *right unit* $`\eta_R`
({forward (full := TauCeti.WeierstrassHopfAlgebroid.rightUnit)}`rightUnit`) classifies the target
$`C \cdot W`, given by Mathlib's {name}`WeierstrassCurve.variableChange_def`. The *counit*
$`\varepsilon` classifies the identity arrows.

Composable pairs $`W \to C_1 \cdot W \to C_2 \cdot (C_1 \cdot W)` are classified by the pushout
$`\Gamma \otimes_A \Gamma` of $`\eta_R` on the left factor and $`\eta_L` on the right factor. Since
$`\Gamma` is the ring $`A[u, u^{-1}, r, s, t]` over $`A` through $`\eta_L`, this pushout is
$`\Gamma[u, u^{-1}, r, s, t]`, with left factor {name}`algebraMap` and right factor the coefficient
extension of $`\eta_R`
({name (full := TauCeti.WeierstrassChange.ChangeRing.pushoutLift)}`ChangeRing.pushoutLift` is its
universal property). The *coproduct* $`\Delta : \Gamma \to \Gamma \otimes_A \Gamma` classifies the
composite $`C_2 \cdot C_1`; in coordinates $`\Delta u = u_1 u_2`, $`\Delta r = r_1 + u_1^2 r_2`,
$`\Delta s = s_1 + u_1 s_2` and $`\Delta t = t_1 + u_1^3 t_2 + s_1 u_1^2 r_2`, where the index $`1`
marks the left factor (the first arrow) and $`2` the right factor
({forward (full := TauCeti.WeierstrassHopfAlgebroid.coproduct_u)}`coproduct_u`,
{forward (full := TauCeti.WeierstrassHopfAlgebroid.coproduct_r)}`coproduct_r`,
{forward (full := TauCeti.WeierstrassHopfAlgebroid.coproduct_s)}`coproduct_s`,
{forward (full := TauCeti.WeierstrassHopfAlgebroid.coproduct_t)}`coproduct_t`). The *conjugation*
$`c : \Gamma \to \Gamma` classifies the inverse $`C^{-1} : C \cdot W \to W`.

The general construction is the ring $`\operatorname{ChangeRing}(B) = B[u, u^{-1}, r, s, t]` over an
arbitrary commutative ring $`B` from
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Representable`. Its homomorphisms
classify pairs of a homomorphism out of $`B` and a change of variables
({name (full := TauCeti.WeierstrassChange.ChangeRing.lift)}`ChangeRing.lift`); for
$`B = \mathbb{Z}[a_1, \cdots, a_6]` it is $`\Gamma`, and for $`B = \Gamma` it is
$`\Gamma \otimes_A \Gamma`, and the triple tensor product
$`\Gamma \otimes_A \Gamma \otimes_A \Gamma` is the case $`B = \Gamma \otimes_A \Gamma`.

A ring homomorphism out of $`B[u, u^{-1}, r, s, t]` is determined by its restriction to $`B` and by
the change of variables it classifies
({name (full := TauCeti.WeierstrassChange.ChangeRing.ringHom_ext)}`ChangeRing.ringHom_ext`). The
structure maps and their equations follow those of the Hopf algebroid $`(L, L[b_1, b_2, \ldots])` of
strict coordinate changes of formal group laws in
{module -checked}`TauCeti.RingTheory.FormalGroup.CoordinateChange.HopfAlgebroid`.

## Main definitions

* {forward}`TauCeti.WeierstrassHopfAlgebroid.ArrowRing`: the ring
  $`\Gamma = \mathbb{Z}[a_1, \cdots, a_6][u, u^{-1}, r, s, t]`.
* {forward}`TauCeti.WeierstrassHopfAlgebroid.rightUnit`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.counit)}`counit`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.coproduct)}`coproduct`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.conjugation)}`conjugation`: the structure maps
  $`\eta_R`, $`\varepsilon`, $`\Delta` and $`c`.

## Main results

* {forward}`TauCeti.WeierstrassHopfAlgebroid.arrowEquiv`: homomorphisms from $`\Gamma` to $`R`
  classify pairs of a Weierstrass curve and a change of variables over $`R`;
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.map_comp_rightUnit)}`map_comp_rightUnit`
  identifies the target classified by $`\eta_R`.
* {forward}`WeierstrassCurve.map_specialize_comp_rightUnit`: extending coefficients along the
  classifying map of $`W` turns $`\eta_R` into the classifying map of the universal change of
  variables of $`W`.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.counit_comp_algebraMap)}`counit_comp_algebraMap`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.counit_comp_rightUnit)}`counit_comp_rightUnit`:
  $`\varepsilon \eta_L = id = \varepsilon \eta_R`.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.coproduct_comp_algebraMap)}`coproduct_comp_algebraMap`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.coproduct_comp_rightUnit)}`coproduct_comp_rightUnit`:
  $`\Delta \eta_L = (\eta_L \otimes 1) \eta_L` and $`\Delta \eta_R = (1 \otimes \eta_R) \eta_R`.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.pushoutLift_counit_id_comp_coproduct)}`pushoutLift_counit_id_comp_coproduct`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.pushoutLift_id_counit_comp_coproduct)}`pushoutLift_id_counit_comp_coproduct`:
  the counit laws $`(\varepsilon \otimes id) \Delta = id = (id \otimes \varepsilon) \Delta`.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.coproduct_coassoc)}`coproduct_coassoc`:
  coassociativity $`(\Delta \otimes id) \Delta = (id \otimes \Delta) \Delta`.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.conjugation_comp_algebraMap)}`conjugation_comp_algebraMap`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.conjugation_comp_rightUnit)}`conjugation_comp_rightUnit`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.conjugation_comp_conjugation)}`conjugation_comp_conjugation`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.counit_comp_conjugation)}`counit_comp_conjugation`:
  $`c \eta_L = \eta_R`, $`c \eta_R = \eta_L`, $`c c = id` and $`\varepsilon c = \varepsilon`.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.pushoutLift_conjugation_id_comp_coproduct)}`pushoutLift_conjugation_id_comp_coproduct`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.pushoutLift_id_conjugation_comp_coproduct)}`pushoutLift_id_conjugation_comp_coproduct`:
  the antipode equations $`\mu (c \otimes id) \Delta = \eta_R \varepsilon` and
  $`\mu (id \otimes c) \Delta = \eta_L \varepsilon`.
* {forward}`WeierstrassCurve.isIntegralModularForm_iff_rightUnit`: $`f` is an integral modular form
  of weight $`k` exactly when $`\eta_R f = u^{-k} \eta_L f`.
* {forward}`WeierstrassCurve.IsIntegralModularForm.hasWeight_specialize`: specializing an integral
  modular form over a commutative ring in any universe preserves its weight.

## References

* T. Bauer, _Computation of the homotopy of the spectrum tmf_, in *Groups, homotopy and
  configuration spaces*, Geom. Topol. Monogr. 13 (2008), §3 (the Weierstrass Hopf algebroid).
* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Appendix A1.1
  (Hopf algebroids).
-/

public section

noncomputable section

namespace TauCeti.WeierstrassHopfAlgebroid

open MvPolynomial _root_.WeierstrassCurve TauCeti.WeierstrassChange
open TauCeti.WeierstrassChange.ChangeRing

variable {R : Type*} [CommRing R]

/- Each Hopf algebroid equation below is proved by `ChangeRing.ringHom_ext`, which reduces it to
a groupoid law in the group `VariableChange R` acting on Weierstrass curves. This follows the proof
strategy of the formal-group Hopf algebroid file cited in the module docstring. -/

/-! ### The arrows of the Weierstrass Hopf algebroid -/

/-- The ring $`\Gamma = \mathbb{Z}[a_1, a_2, a_3, a_4, a_6][u, u^{-1}, r, s, t]` of arrows of the
Weierstrass Hopf algebroid. Its homomorphisms to $`R` classify a Weierstrass curve $`W` over $`R`,
the source, with a change of variables {name}`C` over $`R` ({forward}`arrowEquiv`), the arrow
$`W \to C \cdot W`. -/
abbrev ArrowRing : Type := ChangeRing (MvPolynomial Coeff ℤ)

/-- The *right unit* $`\eta_R`, a ring homomorphism from $`\mathbb{Z}[a_1, \cdots, a_6]` to
$`\Gamma`, classifying the target $`C \cdot W` of the universal arrow $`W \to C \cdot W`; the left
unit $`\eta_L` is {name}`algebraMap`, classifying its source $`W`. -/
def rightUnit : MvPolynomial Coeff ℤ →+* ArrowRing :=
  (universalChange (MvPolynomial Coeff ℤ) •
    WeierstrassCurve.map Universal.curve (algebraMap (MvPolynomial Coeff ℤ) ArrowRing)).specialize

/-- The right unit specializes the universal curve to the target $`C \cdot W` of the universal
arrow: its coefficients are given by Mathlib's {name}`WeierstrassCurve.variableChange_def`. -/
@[simp]
theorem map_rightUnit :
    WeierstrassCurve.map Universal.curve rightUnit =
      universalChange (MvPolynomial Coeff ℤ) •
        WeierstrassCurve.map Universal.curve (algebraMap (MvPolynomial Coeff ℤ) ArrowRing) :=
  map_specialize _

/-- If a ring homomorphism $`k` from $`\Gamma` to $`R` classifies the arrow $`W \to C \cdot W`, then
$`k \circ \eta_R` classifies its target $`C \cdot W`. -/
theorem map_comp_rightUnit (k : ArrowRing →+* R) :
    WeierstrassCurve.map Universal.curve (k.comp rightUnit) =
      (universalChange (MvPolynomial Coeff ℤ)).map k •
        WeierstrassCurve.map Universal.curve (k.comp (algebraMap (MvPolynomial Coeff ℤ) ArrowRing))
      := by
  rw [← WeierstrassCurve.map_map, map_rightUnit, ← map_variableChange, WeierstrassCurve.map_map]

/-- Equivalently to {name}`map_comp_rightUnit`, $`k \circ \eta_R` is the specialization at the
target of the arrow classified by {lean}`k`. -/
theorem comp_rightUnit (k : ArrowRing →+* R) :
    k.comp rightUnit =
      ((universalChange (MvPolynomial Coeff ℤ)).map k •
        WeierstrassCurve.map Universal.curve
          (k.comp (algebraMap (MvPolynomial Coeff ℤ) ArrowRing))).specialize := by
  rw [← map_comp_rightUnit, specialize_map, Universal.specialize_curve, RingHom.comp_id]

variable (R) in
/-- *Homomorphisms out of $`\Gamma` classify arrows*: a ring homomorphism $`k` from $`\Gamma` to
$`R` corresponds to the pair of the source curve $`W` and the change of variables {name}`C` of the
arrow $`W \to C \cdot W` it classifies. -/
def arrowEquiv : (ArrowRing →+* R) ≃ WeierstrassCurve R × VariableChange R where
  toFun k := (WeierstrassCurve.map Universal.curve (k.comp (algebraMap _ ArrowRing)),
    (universalChange (MvPolynomial Coeff ℤ)).map k)
  invFun p := lift (p.1.specialize, p.2)
  left_inv k := ChangeRing.ringHom_ext (by simp) (by simp)
  right_inv p := by simp

@[simp]
theorem arrowEquiv_apply (k : ArrowRing →+* R) :
    arrowEquiv R k =
      (WeierstrassCurve.map Universal.curve (k.comp (algebraMap (MvPolynomial Coeff ℤ) ArrowRing)),
        (universalChange (MvPolynomial Coeff ℤ)).map k) :=
  (rfl)

@[simp]
theorem arrowEquiv_symm_apply (p : WeierstrassCurve R × VariableChange R) :
    (arrowEquiv R).symm p = lift (p.1.specialize, p.2) :=
  (rfl)

/-! ### The counit -/

/-- The *counit* $`\varepsilon`, a ring homomorphism from $`\Gamma` to
$`\mathbb{Z}[a_1, \cdots, a_6]`, classifying the identity arrows. -/
def counit : ArrowRing →+* MvPolynomial Coeff ℤ :=
  lift (RingHom.id _, 1)

/-- $`\varepsilon \eta_L = id`: the source of an identity arrow $`W \to W` is $`W`. -/
@[simp]
theorem counit_comp_algebraMap :
    counit.comp (algebraMap (MvPolynomial Coeff ℤ) ArrowRing) = RingHom.id _ :=
  lift_comp_algebraMap _

/-- The counit classifies the identity change of variables. -/
@[simp]
theorem universalChange_map_counit : (universalChange (MvPolynomial Coeff ℤ)).map counit = 1 :=
  map_lift _

/-- $`\varepsilon \eta_R = id`: the target of an identity arrow $`W \to W` is $`W`. -/
@[simp]
theorem counit_comp_rightUnit : counit.comp rightUnit = RingHom.id _ :=
  Universal.map_curve_injective (by simp [map_comp_rightUnit])

/-- The counit is a left inverse of the left unit. -/
@[simp]
theorem counit_algebraMap (a : MvPolynomial Coeff ℤ) :
    counit (algebraMap (MvPolynomial Coeff ℤ) ArrowRing a) = a :=
  RingHom.congr_fun counit_comp_algebraMap a

/-- The counit is a left inverse of the right unit. -/
@[simp]
theorem counit_rightUnit (a : MvPolynomial Coeff ℤ) : counit (rightUnit a) = a :=
  RingHom.congr_fun counit_comp_rightUnit a

/-! ### The coproduct -/

/-- The *coproduct* $`\Delta`, a ring homomorphism from $`\Gamma` to
$`\Gamma \otimes_A \Gamma = \Gamma[u, u^{-1}, r, s, t]`, classifying the composite $`C_2 \cdot C_1`
of the universal composable pair $`W \to C_1 \cdot W \to C_2 \cdot (C_1 \cdot W)`: $`W` and $`C_1`
come from the left factor {name}`algebraMap` and $`C_2` from the right factor
$`\operatorname{map}(\eta_R)`. -/
def coproduct : ArrowRing →+* ChangeRing ArrowRing :=
  lift ((algebraMap ArrowRing _).comp (algebraMap (MvPolynomial Coeff ℤ) ArrowRing),
    universalChange ArrowRing *
      (universalChange (MvPolynomial Coeff ℤ)).map (algebraMap ArrowRing _))

/-- $`\Delta \eta_L = (\eta_L \otimes 1) \eta_L`: the source of a composite is the source of its
first factor. -/
@[simp]
theorem coproduct_comp_algebraMap :
    coproduct.comp (algebraMap (MvPolynomial Coeff ℤ) ArrowRing) =
      (algebraMap ArrowRing _).comp (algebraMap (MvPolynomial Coeff ℤ) ArrowRing) :=
  lift_comp_algebraMap _

/-- The coproduct sends the universal change of variables to the composite $`C_2 \cdot C_1` of the
universal changes $`C_1` of the left factor and $`C_2` of the right factor. -/
@[simp]
theorem universalChange_map_coproduct :
    (universalChange (MvPolynomial Coeff ℤ)).map coproduct =
      universalChange ArrowRing *
        (universalChange (MvPolynomial Coeff ℤ)).map (algebraMap ArrowRing _) :=
  map_lift _

/-- $`\Delta \eta_R = (1 \otimes \eta_R) \eta_R`: the target of a composite is the target of its
second factor. -/
@[simp]
theorem coproduct_comp_rightUnit :
    coproduct.comp rightUnit = (ChangeRing.map rightUnit).comp rightUnit := by
  refine Universal.map_curve_injective ?_
  simp [map_comp_rightUnit, mul_smul]

/-- The coproduct agrees with the left factor on $`\mathbb{Z}[a_1, \cdots, a_6]`. -/
@[simp]
theorem coproduct_algebraMap (a : MvPolynomial Coeff ℤ) :
    coproduct (algebraMap (MvPolynomial Coeff ℤ) ArrowRing a) =
      algebraMap ArrowRing _ (algebraMap (MvPolynomial Coeff ℤ) ArrowRing a) :=
  RingHom.congr_fun coproduct_comp_algebraMap a

/-- The coproduct agrees with the right factor on the image of the right unit. -/
@[simp]
theorem coproduct_rightUnit (a : MvPolynomial Coeff ℤ) :
    coproduct (rightUnit a) = ChangeRing.map rightUnit (rightUnit a) :=
  RingHom.congr_fun coproduct_comp_rightUnit a

/-! The coproduct in coordinates. Write $`u, r, s, t` for the coefficients of the universal change
of variables over $`\Gamma`, $`u_1, r_1, s_1, t_1` for their images under the left factor
{name}`algebraMap` and $`u_2, r_2, s_2, t_2` for their images under the right factor
$`\operatorname{map}(\eta_R)`. -/

/-- $`\Delta u = u_1 u_2`. -/
theorem coproduct_u :
    coproduct (universalChange (MvPolynomial Coeff ℤ)).u =
      algebraMap ArrowRing _ (universalChange (MvPolynomial Coeff ℤ)).u *
        ChangeRing.map rightUnit (universalChange (MvPolynomial Coeff ℤ)).u := by
  simp [coproduct, VariableChange.mul_def]
  ring

/-- $`\Delta r = r_1 + u_1^2 r_2`. -/
theorem coproduct_r :
    coproduct (universalChange (MvPolynomial Coeff ℤ)).r =
      algebraMap ArrowRing _ (universalChange (MvPolynomial Coeff ℤ)).r +
        algebraMap ArrowRing _ (universalChange (MvPolynomial Coeff ℤ)).u ^ 2 *
          ChangeRing.map rightUnit (universalChange (MvPolynomial Coeff ℤ)).r := by
  simp [coproduct, VariableChange.mul_def]
  ring

/-- $`\Delta s = s_1 + u_1 s_2`. -/
theorem coproduct_s :
    coproduct (universalChange (MvPolynomial Coeff ℤ)).s =
      algebraMap ArrowRing _ (universalChange (MvPolynomial Coeff ℤ)).s +
        algebraMap ArrowRing _ (universalChange (MvPolynomial Coeff ℤ)).u *
          ChangeRing.map rightUnit (universalChange (MvPolynomial Coeff ℤ)).s := by
  simp [coproduct, VariableChange.mul_def]
  ring

/-- $`\Delta t = t_1 + u_1^3 t_2 + s_1 u_1^2 r_2`. -/
theorem coproduct_t :
    coproduct (universalChange (MvPolynomial Coeff ℤ)).t =
      algebraMap ArrowRing _ (universalChange (MvPolynomial Coeff ℤ)).t +
        algebraMap ArrowRing _ (universalChange (MvPolynomial Coeff ℤ)).u ^ 3 *
          ChangeRing.map rightUnit (universalChange (MvPolynomial Coeff ℤ)).t +
        algebraMap ArrowRing _ (universalChange (MvPolynomial Coeff ℤ)).s *
          algebraMap ArrowRing _ (universalChange (MvPolynomial Coeff ℤ)).u ^ 2 *
            ChangeRing.map rightUnit (universalChange (MvPolynomial Coeff ℤ)).r := by
  simp [coproduct, VariableChange.mul_def]
  ring

/-- If a ring homomorphism $`k` from $`\Gamma \otimes_A \Gamma` to $`R` classifies the composable
pair $`W \to C_1 \cdot W \to C_2 \cdot (C_1 \cdot W)`, then $`k \circ \Delta` classifies the
composite $`C_2 \cdot C_1`. -/
theorem universalChange_map_comp_coproduct (k : ChangeRing ArrowRing →+* R) :
    (universalChange (MvPolynomial Coeff ℤ)).map (k.comp coproduct) =
      (universalChange (MvPolynomial Coeff ℤ)).map (k.comp (ChangeRing.map rightUnit)) *
        (universalChange (MvPolynomial Coeff ℤ)).map (k.comp (algebraMap ArrowRing _)) := by
  simp [← VariableChange.map_map]

/-- The source of the composite classified by $`k \circ \Delta` is the source classified by the left
factor of {lean}`k`. -/
theorem comp_coproduct_comp_algebraMap (k : ChangeRing ArrowRing →+* R) :
    (k.comp coproduct).comp (algebraMap (MvPolynomial Coeff ℤ) ArrowRing) =
      (k.comp (algebraMap ArrowRing _)).comp (algebraMap (MvPolynomial Coeff ℤ) ArrowRing) := by
  rw [RingHom.comp_assoc, coproduct_comp_algebraMap, RingHom.comp_assoc]

/-- *The left counit law* $`(\varepsilon \otimes id) \Delta = id`: composing with an identity on the
left does nothing. Here $`\varepsilon \otimes id` is
$`\operatorname{pushoutLift}(\eta_L(\varepsilon), id)`. -/
theorem pushoutLift_counit_id_comp_coproduct :
    (pushoutLift rightUnit
        ⟨((algebraMap (MvPolynomial Coeff ℤ) ArrowRing).comp counit, RingHom.id _), by
          rw [RingHom.comp_assoc, counit_comp_rightUnit, RingHom.comp_id, RingHom.id_comp]⟩).comp
          coproduct =
      RingHom.id ArrowRing := by
  refine ChangeRing.ringHom_ext (RingHom.ext fun a ↦ by simp) ?_
  rw [universalChange_map_comp_coproduct]
  simp [← VariableChange.map_map]

/-- *The right counit law* $`(id \otimes \varepsilon) \Delta = id`: composing with an identity on
the right does nothing. Here $`id \otimes \varepsilon` is
$`\operatorname{pushoutLift}(id, \eta_R(\varepsilon))`. -/
theorem pushoutLift_id_counit_comp_coproduct :
    (pushoutLift rightUnit
        ⟨(RingHom.id ArrowRing, rightUnit.comp counit), by
          rw [RingHom.comp_assoc, counit_comp_algebraMap, RingHom.comp_id, RingHom.id_comp]⟩).comp
          coproduct =
      RingHom.id ArrowRing := by
  refine ChangeRing.ringHom_ext (RingHom.ext fun a ↦ by simp) ?_
  rw [universalChange_map_comp_coproduct]
  simp [← VariableChange.map_map]

/-- The map $`\Delta \otimes id` into the triple tensor product, composing the first two arrows. -/
def coproductLeft : ChangeRing ArrowRing →+* ChangeRing (ChangeRing ArrowRing) :=
  pushoutLift rightUnit
    ⟨((algebraMap (ChangeRing ArrowRing) _).comp coproduct,
      ChangeRing.map ((ChangeRing.map rightUnit).comp rightUnit)), by
      dsimp only
      rw [RingHom.comp_assoc, coproduct_comp_rightUnit, map_comp_algebraMap]⟩

/-- Restricting $`\Delta \otimes id` to the first factor gives the coproduct. -/
@[simp]
theorem coproductLeft_comp_algebraMap :
    coproductLeft.comp (algebraMap ArrowRing _) =
      (algebraMap (ChangeRing ArrowRing) _).comp coproduct :=
  pushoutLift_comp_algebraMap _ _

/-- Restricting $`\Delta \otimes id` to the second factor gives the last arrow. -/
@[simp]
theorem coproductLeft_comp_map :
    coproductLeft.comp (ChangeRing.map rightUnit) =
      ChangeRing.map ((ChangeRing.map rightUnit).comp rightUnit) :=
  pushoutLift_comp_map _ _

/-- *Coassociativity* $`(\Delta \otimes id) \Delta = (id \otimes \Delta) \Delta` of the coproduct:
composition of changes of variables is associative. Both sides take values in the triple tensor
product $`\Gamma \otimes_A \Gamma \otimes_A \Gamma = (\Gamma \otimes_A \Gamma)[u, u^{-1}, r, s, t]`,
the pushout of $`\Gamma \otimes_A \Gamma` along the target
$`\rho = \operatorname{map}(\eta_R) \circ \eta_R` of its universal composable pair and of $`\Gamma`
along $`\eta_L`. In it, $`\Delta \otimes id` is
$`\operatorname{pushoutLift}(\operatorname{algebraMap} \circ \Delta, \operatorname{map}(\rho))`, and
$`id \otimes \Delta` is
$`\operatorname{pushoutLift}(\operatorname{algebraMap} \circ \operatorname{algebraMap}, \operatorname{map}(\operatorname{map}(\eta_R)) \circ \Delta)`,
where $`\operatorname{map}(\operatorname{map}(\eta_R))` is the inclusion of the last two factors. -/
theorem coproduct_coassoc :
    coproductLeft.comp coproduct =
      (pushoutLift rightUnit
        ⟨((algebraMap (ChangeRing ArrowRing) _).comp (algebraMap ArrowRing _),
          (ChangeRing.map (ChangeRing.map rightUnit)).comp coproduct),
          RingHom.ext fun x ↦ by
            simp only [RingHom.comp_apply, coproduct_algebraMap, map_algebraMap]⟩).comp
        coproduct := by
  simp only [coproductLeft]
  refine ChangeRing.ringHom_ext ?_ ?_
  · exact RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, coproduct_algebraMap, pushoutLift_algebraMap]
  · -- Both sides are the triple composite `C₃ * C₂ * C₁` of the changes of variables of the
    -- three factors.
    simp only [universalChange_map_comp_coproduct, pushoutLift_comp_map,
      pushoutLift_comp_algebraMap]
    simp only [map_comp_algebraMap, ← VariableChange.map_map, universalChange_map_map, mul_assoc]

/-! ### The conjugation -/

/-- The *conjugation* $`c`, a ring homomorphism from $`\Gamma` to $`\Gamma`, classifying the inverse
$`C^{-1} : C \cdot W \to W` of the universal arrow $`W \to C \cdot W`. -/
def conjugation : ArrowRing →+* ArrowRing :=
  lift (rightUnit, (universalChange (MvPolynomial Coeff ℤ))⁻¹)

/-- $`c \eta_L = \eta_R`: the source of the inverse is the target. -/
@[simp]
theorem conjugation_comp_algebraMap :
    conjugation.comp (algebraMap (MvPolynomial Coeff ℤ) ArrowRing) = rightUnit :=
  lift_comp_algebraMap _

/-- The conjugation agrees with the right unit on $`\mathbb{Z}[a_1, \cdots, a_6]`. -/
@[simp]
theorem conjugation_algebraMap (a : MvPolynomial Coeff ℤ) :
    conjugation (algebraMap (MvPolynomial Coeff ℤ) ArrowRing a) = rightUnit a :=
  lift_algebraMap _ a

/-- The conjugation sends the universal change of variables to its inverse. -/
@[simp]
theorem universalChange_map_conjugation :
    (universalChange (MvPolynomial Coeff ℤ)).map conjugation =
      (universalChange (MvPolynomial Coeff ℤ))⁻¹ :=
  map_lift _

/-- $`c \eta_R = \eta_L`: the target of the inverse is the source. -/
@[simp]
theorem conjugation_comp_rightUnit :
    conjugation.comp rightUnit = algebraMap (MvPolynomial Coeff ℤ) ArrowRing :=
  Universal.map_curve_injective (by
    -- Beta-reduce the goal produced by `Function.Injective`.
    dsimp only
    rw [map_comp_rightUnit, universalChange_map_conjugation, conjugation_comp_algebraMap,
      map_rightUnit, inv_smul_smul])

/-- The conjugation agrees with the left unit on the image of the right unit. -/
@[simp]
theorem conjugation_rightUnit (a : MvPolynomial Coeff ℤ) :
    conjugation (rightUnit a) = algebraMap (MvPolynomial Coeff ℤ) ArrowRing a :=
  RingHom.congr_fun conjugation_comp_rightUnit a

/-- $`c c = id`: the inverse of the inverse is the original arrow. -/
@[simp]
theorem conjugation_comp_conjugation : conjugation.comp conjugation = RingHom.id ArrowRing := by
  refine ChangeRing.ringHom_ext (RingHom.ext fun a ↦ by simp) ?_
  simp [← VariableChange.map_map]

/-- The conjugation is an involution. -/
@[simp]
theorem conjugation_conjugation (x : ArrowRing) : conjugation (conjugation x) = x :=
  RingHom.congr_fun conjugation_comp_conjugation x

/-- $`\varepsilon c = \varepsilon`: the inverse of an identity arrow is an identity arrow. -/
@[simp]
theorem counit_comp_conjugation : counit.comp conjugation = counit := by
  refine ChangeRing.ringHom_ext (RingHom.ext fun a ↦ by simp) ?_
  simp [← VariableChange.map_map]

/-- The counit is invariant under the conjugation. -/
@[simp]
theorem counit_conjugation (x : ArrowRing) : counit (conjugation x) = counit x :=
  RingHom.congr_fun counit_comp_conjugation x

/-- *The left antipode equation* $`\mu (c \otimes id) \Delta = \eta_R \varepsilon`: composing the
inverse of an arrow with it gives the identity of its target. Here $`\mu (c \otimes id)` is
$`\operatorname{pushoutLift}(c, \operatorname{id})`. -/
theorem pushoutLift_conjugation_id_comp_coproduct :
    (pushoutLift rightUnit ⟨(conjugation, RingHom.id ArrowRing), by
        rw [conjugation_comp_rightUnit, RingHom.id_comp]⟩).comp coproduct =
      rightUnit.comp counit := by
  refine ChangeRing.ringHom_ext (RingHom.ext fun a ↦ by simp) ?_
  rw [universalChange_map_comp_coproduct]
  simp [← VariableChange.map_map]

/-- *The right antipode equation* $`\mu (id \otimes c) \Delta = \eta_L \varepsilon`: composing an
arrow with its inverse gives the identity of its source. Here $`\mu (id \otimes c)` is
$`\operatorname{pushoutLift}(\operatorname{id}, c)`. -/
theorem pushoutLift_id_conjugation_comp_coproduct :
    (pushoutLift rightUnit ⟨(RingHom.id ArrowRing, conjugation), by
        rw [conjugation_comp_algebraMap, RingHom.id_comp]⟩).comp coproduct =
      (algebraMap (MvPolynomial Coeff ℤ) ArrowRing).comp counit := by
  refine ChangeRing.ringHom_ext (RingHom.ext fun a ↦ by simp) ?_
  rw [universalChange_map_comp_coproduct]
  simp [← VariableChange.map_map]

end TauCeti.WeierstrassHopfAlgebroid

namespace WeierstrassCurve

open TauCeti.WeierstrassChange TauCeti.WeierstrassHopfAlgebroid
open TauCeti.WeierstrassChange.ChangeRing

variable {R : Type*} [CommRing R]

/-- *The right unit after base change along a curve.* Extending the coefficients of $`\Gamma` along
the classifying map of a Weierstrass curve {lean}`W` over {lean}`R` turns $`\eta_R` into the
classifying map of the target $`C \cdot W` of the universal change of variables $`C` over
$`R[u, u^{-1}, r, s, t]`. Geometrically, this is the projection to the Weierstrass atlas of the
scheme of changes of variables out of {lean}`W`. -/
theorem map_specialize_comp_rightUnit (W : WeierstrassCurve R) :
    (ChangeRing.map W.specialize).comp rightUnit =
      (universalChange R • W.baseChange (ChangeRing R)).specialize := by
  rw [comp_rightUnit, universalChange_map_map, map_comp_algebraMap, ← WeierstrassCurve.map_map]
  simp only [map_specialize, baseChange]

/-! ### Integral modular forms as invariants -/

/-- *Integral modular forms are the invariants of the Weierstrass Hopf algebroid*: {lean}`f` is an
integral modular form of weight {lean}`k` exactly when $`\eta_R f = u^{-k} \eta_L f` in $`\Gamma`.
-/
theorem isIntegralModularForm_iff_rightUnit {k : ℕ} {f : MvPolynomial Coeff ℤ} :
    IsIntegralModularForm k f ↔
      rightUnit f = ↑(universalChange (MvPolynomial Coeff ℤ)).u⁻¹ ^ k *
        algebraMap (MvPolynomial Coeff ℤ) ArrowRing f := by
  refine ⟨fun hf ↦ ?_, fun h ↦ isIntegralModularForm_def.2 fun R _ W C ↦ ?_⟩
  · rw [rightUnit, hf.specialize_smul, specialize_map, Universal.specialize_curve, RingHom.comp_id]
  · -- Specialize the identity in `Γ` along the homomorphism classifying the arrow `W → C • W`.
    have hk := congrArg (lift (W.specialize, C)) h
    rw [← RingHom.comp_apply, comp_rightUnit] at hk
    simpa using hk

/-- Specializing an integral modular form gives a rule of the same weight on Weierstrass
curves over a commutative ring in any universe. -/
lemma IsIntegralModularForm.hasWeight_specialize
    {k : ℕ} {f : MvPolynomial Coeff ℤ} (hf : IsIntegralModularForm k f) {R : Type*} [CommRing R] :
    TauCeti.WeierstrassCurve.HasWeight (k : ℤ) (fun W : WeierstrassCurve R ↦ W.specialize f) := by
  refine TauCeti.WeierstrassCurve.hasWeight_iff.mpr fun C W ↦ ?_
  have h := congrArg (lift (W.specialize, C)) (isIntegralModularForm_iff_rightUnit.mp hf)
  rw [← RingHom.comp_apply, comp_rightUnit] at h
  simpa using h

end WeierstrassCurve
