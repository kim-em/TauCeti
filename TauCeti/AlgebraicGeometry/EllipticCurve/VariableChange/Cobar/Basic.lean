/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.HopfAlgebroid
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Nerve
import scripts.DocRoles

set_option doc.verso true

/-!
# The cobar construction of the Weierstrass Hopf algebroid

Let $`A = \mathbb{Z}[a_1, a_2, a_3, a_4, a_6]` and $`\Gamma = A[u, u^{-1}, r, s, t]` be the rings of
objects and arrows of the Weierstrass Hopf algebroid. Its cobar construction is the cosimplicial
commutative ring $`[n] \mapsto \Gamma^{\otimes_A n}`, whose alternating coface complex is the cobar
complex computing $`\operatorname{Ext}_{\Gamma}(A, A)`. This file constructs it and compares it with
the groupoid of Weierstrass curves.

The $`n`-fold tensor power $`\Gamma \otimes_A \cdots \otimes_A \Gamma` is the ring
{forward_lean (ns := TauCeti.WeierstrassHopfAlgebroid)}`cobarRing n`, obtained from $`A` by
adjoining $`n` times the coordinates $`u, u^{-1}, r, s, t` of a change of variables
({name}`TauCeti.WeierstrassChange.ChangeRing`). A homomorphism from
{forward_lean (ns := TauCeti.WeierstrassHopfAlgebroid)}`cobarRing n` to $`R` is therefore a
Weierstrass curve $`W` over $`R` together with $`n` changes of variables $`C_0, \ldots, C_{n-1}`
over $`R` ({forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarRingEquiv)}`cobarRingEquiv`),
that is, a string $`W \to C_0 \cdot W \to C_1 \cdot C_0 \cdot W \to \cdots` of $`n` composable
arrows of the action groupoid of {name (full := WeierstrassCurve.VariableChange)}`VariableChange`
over $`R` on {forward_lean}`WeierstrassCurve R`
({forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarNerveEquiv)}`cobarNerveEquiv`). These are
the $`n`-simplices of the nerve of that groupoid. The structure maps
{forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarMap)}`cobarMap` of the cosimplicial ring
{forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarObject)}`cobarObject` are defined so that
this identification is natural in $`[n]`
({forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarNerveEquiv_comp_cobarMap)}`cobarNerveEquiv_comp_cobarMap`)
and in $`R`
({forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarNerveEquiv_comp)}`cobarNerveEquiv_comp`):
the cobar construction corepresents the nerve of the Weierstrass groupoid, as a functor of the
coefficient ring. Every coefficient ring is allowed, including rings with nilpotents and the zero
ring.

In every degree the structure maps are given by explicit formulas: the last coface is the inclusion
{name}`algebraMap` of the first factors, the last codegeneracy is the counit on the last factor, the
coface merging the last two arrows is a coproduct on the last two factors, and the other cofaces and
codegeneracies are {name (full := TauCeti.WeierstrassChange.ChangeRing.map)}`ChangeRing.map` of
those one degree lower. In low degrees these are the structure maps of the Hopf algebroid: the two
cofaces $`A \to \Gamma` are the right unit $`\eta_R` and the left unit $`\eta_L`, the codegeneracy
$`\Gamma \to A` is the counit $`\varepsilon`, and the three cofaces
$`\Gamma \to \Gamma \otimes_A \Gamma` are the inclusion
{lean}`TauCeti.WeierstrassChange.ChangeRing.map TauCeti.WeierstrassHopfAlgebroid.rightUnit` of the
second factor, the coproduct $`\Delta` and the inclusion {name}`algebraMap` of the first factor.
These are the cofaces of the unnormalised cobar complex of $`(A, \Gamma)` with coefficients in
$`A`, whose $`n`-cochains are $`\Gamma^{\otimes_A n}`; here every coface is the one dual to the
corresponding face of the nerve. The alternating coface complex is
{forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarComplex)}`cobarComplex`, with differential
$`\sum_i (-1)^i \delta^i`. Its differential in degree $`0` is $`\eta_R - \eta_L`, and its degree
$`0` cocycles are the integral modular forms of weight $`0`.

The file also constructs the first two weighted cobar differentials, with coefficients in the
weight-$`k` character $`\chi = u^{-k}` for every integer $`k`, including negative tensor powers of
the Hodge line. An arrow goes from $`W` to $`C \cdot W`; in the ring of composable pairs the left
factor is the first arrow and the right factor is the second. With this order,

* $`d_0(f) = \eta_R(f) - \chi \eta_L(f)`;
* $`d_1(a) = \operatorname{right}(a) - \Delta(a) + \operatorname{right}(\chi) \operatorname{left}(a)`.

We prove $`d_1 d_0 = 0` and package these maps as a short complex of abelian groups. Its degree-zero
kernel, in nonnegative weight, is exactly the module of integral modular forms. Every degree-one
cocycle vanishes on identity arrows, so the unnormalized and normalized degree-one cocycle
conditions agree. At weight $`0` these are the formulas of the differentials of
{forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarComplex)}`cobarComplex` in degrees $`0` and
$`1`.

These differentials extend to the cobar complex of weight $`k` in every degree. A cochain is read as
a section of $`\omega^k` trivialized at the last curve of a string, so the weight-$`k` structure map
of $`f : [m] \longrightarrow [n]` is
{forward_lean (ns := TauCeti.WeierstrassHopfAlgebroid)}`cobarMap f` followed by multiplication with
the character $`u^{-k}` of the change of variables from the curve $`W_{f m}` to the last curve
$`W_n` ({forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarWeight)}`cobarWeight`). These
weights form a cocycle because the character is multiplicative under the coproduct, so the
weight-$`k` structure maps form a cosimplicial abelian group
{forward_lean (ns := TauCeti.WeierstrassHopfAlgebroid)}`weightedCobarObject k`, with alternating
coface complex {forward_lean (ns := TauCeti.WeierstrassHopfAlgebroid)}`weightedCobarComplex k`. Its
differentials in degrees $`0` and $`1` are
{forward_lean (ns := TauCeti.WeierstrassHopfAlgebroid)}`cobarD₀ k` and
{forward_lean (ns := TauCeti.WeierstrassHopfAlgebroid)}`cobarD₁ k`. In weight $`0` its structure
maps are those of {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarObject)}`cobarObject`, so
{forward_lean (ns := TauCeti.WeierstrassHopfAlgebroid)}`weightedCobarComplex 0` is
{forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarComplex)}`cobarComplex`, and the
differentials and degree $`0` cocycles of
{forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarComplex)}`cobarComplex` in low degrees are
the weight-$`0` cases of those of
{forward_lean (ns := TauCeti.WeierstrassHopfAlgebroid)}`weightedCobarComplex k`.

## Main definitions

* {forward}`TauCeti.WeierstrassHopfAlgebroid.cobarRing`: the ring $`\Gamma^{\otimes_A n}`.
* {forward}`TauCeti.WeierstrassHopfAlgebroid.cobarNerveEquiv`: homomorphisms of rings
  $`\Gamma^{\otimes_A n} \to R` classify strings of $`n` composable arrows of Weierstrass curves
  over $`R`.
* {forward}`TauCeti.WeierstrassHopfAlgebroid.cobarObject`: the cosimplicial commutative ring
  $`[n] \mapsto \Gamma^{\otimes_A n}`, with structure maps
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarMap)}`cobarMap`.
* {forward}`TauCeti.WeierstrassHopfAlgebroid.cobarComplex`: its alternating coface complex.
* {forward}`TauCeti.WeierstrassHopfAlgebroid.weightCharacter`: the weight-$`k` character $`u^{-k}`
  on arrows.
* {forward}`TauCeti.WeierstrassHopfAlgebroid.cobarD₀`,
  {forward}`TauCeti.WeierstrassHopfAlgebroid.cobarD₁`,
  {forward}`TauCeti.WeierstrassHopfAlgebroid.cobarShortComplex`: the first two weighted cobar
  differentials and their short complex.
* {forward}`TauCeti.WeierstrassHopfAlgebroid.weightedCobarObject`,
  {forward}`TauCeti.WeierstrassHopfAlgebroid.weightedCobarComplex`: the weight-$`k` cosimplicial
  abelian group $`[n] \mapsto \Gamma^{\otimes_A n}`, with structure maps
  {forward_lean (ns := TauCeti.WeierstrassHopfAlgebroid)}`weightedCobarMap k`, and its cobar
  complex.

## Main results

* {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarNerveEquiv_comp_cobarMap)}`cobarNerveEquiv_comp_cobarMap`:
  precomposition with the structure map of $`f : [m] \longrightarrow [n]` is the simplicial operator
  of $`f` on the nerve of the Weierstrass groupoid;
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarRingEquiv_comp_cobarMap)}`cobarRingEquiv_comp_cobarMap`
  is the same statement in coordinates.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarMap_δ_last)}`cobarMap_δ_last`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarMap_δ_castSucc_castSucc)}`cobarMap_δ_castSucc_castSucc`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarMap_δ_castSucc_last)}`cobarMap_δ_castSucc_last`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarMap_σ_last)}`cobarMap_σ_last`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarMap_σ_castSucc)}`cobarMap_σ_castSucc`: the
  cofaces and codegeneracies in every degree.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarMap_δ_zero_eq_rightUnit)}`cobarMap_δ_zero_eq_rightUnit`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarMap_δ_one_eq_algebraMap)}`cobarMap_δ_one_eq_algebraMap`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarMap_σ_zero_eq_counit)}`cobarMap_σ_zero_eq_counit`:
  the cofaces $`A \to \Gamma` are $`\eta_R` and $`\eta_L`, and the codegeneracy $`\Gamma \to A` is
  $`\varepsilon`.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarMap_δ_zero_eq_map_rightUnit)}`cobarMap_δ_zero_eq_map_rightUnit`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarMap_δ_one_eq_coproduct)}`cobarMap_δ_one_eq_coproduct`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarMap_δ_two_eq_algebraMap)}`cobarMap_δ_two_eq_algebraMap`:
  the cofaces $`\Gamma \to \Gamma \otimes_A \Gamma` are the inclusion of the second factor, the
  coproduct $`\Delta` and the inclusion of the first factor.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarComplex_d_hom_apply)}`cobarComplex_d_hom_apply`:
  the differential of the cobar complex is $`\sum_i (-1)^i \delta^i`;
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarComplex_d_zero_one_hom_apply)}`cobarComplex_d_zero_one_hom_apply`
  and
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarComplex_d_one_two_hom_apply)}`cobarComplex_d_one_two_hom_apply`
  make it explicit in degrees $`0` and $`1`, where it is $`\eta_R - \eta_L` and
  $`x \mapsto 1 \otimes x - \Delta x + x \otimes 1`.
* {forward}`WeierstrassCurve.isIntegralModularForm_zero_iff_cobarComplex_d_zero_one_hom_apply_eq_zero`:
  the degree $`0` cocycles of the cobar complex are the integral modular forms of weight $`0`.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarD₁_cobarD₀)}`cobarD₁_cobarD₀`: the two
  weighted cobar differentials compose to zero;
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarD₀_specialize)}`cobarD₀_specialize` and
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarD₁_specialize)}`cobarD₁_specialize`
  evaluate them on curves and changes of variables.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.ker_cobarD₀_natCast)}`ker_cobarD₀_natCast`: in
  weight $`k \ge 0`, the degree-zero weighted cocycles are the integral modular forms of weight
  $`k`.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.counit_eq_zero_of_cobarD₁_eq_zero)}`counit_eq_zero_of_cobarD₁_eq_zero`:
  every degree-one weighted cocycle is normalized.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarWeight_comp)}`cobarWeight_comp`: the
  weights of the structure maps are a cocycle, so
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.weightedCobarMap_comp)}`weightedCobarMap_comp`
  holds and {forward_lean (ns := TauCeti.WeierstrassHopfAlgebroid)}`weightedCobarObject k` is a
  cosimplicial object.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarWeight_δ_one_eq_weightCharacter)}`cobarWeight_δ_one_eq_weightCharacter`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarWeight_δ_two_eq_map_weightCharacter)}`cobarWeight_δ_two_eq_map_weightCharacter`:
  the nontrivial weights of the cofaces in degrees $`0` and $`1`.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.weightedCobarComplex_d_hom_apply)}`weightedCobarComplex_d_hom_apply`:
  the differential of the weight-$`k` cobar complex is $`\sum_i (-1)^i \delta^i`;
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.weightedCobarComplex_d_zero_one_hom_apply)}`weightedCobarComplex_d_zero_one_hom_apply`
  and
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.weightedCobarComplex_d_one_two_hom_apply)}`weightedCobarComplex_d_one_two_hom_apply`
  identify it in degrees $`0` and $`1` with
  {forward_lean (ns := TauCeti.WeierstrassHopfAlgebroid)}`cobarD₀ k` and
  {forward_lean (ns := TauCeti.WeierstrassHopfAlgebroid)}`cobarD₁ k`.
* {forward}`WeierstrassCurve.isIntegralModularForm_iff_weightedCobarComplex_d_zero_one_hom_apply_eq_zero`:
  for $`k \ge 0`, the degree $`0` cocycles of the weight-$`k` cobar complex are the integral modular
  forms of weight $`k`.
* {forward (full := TauCeti.WeierstrassHopfAlgebroid.weightedCobarObject_zero)}`weightedCobarObject_zero`,
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.weightedCobarComplex_zero)}`weightedCobarComplex_zero`:
  in weight $`0` the weighted cobar construction and its complex are
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarObject)}`cobarObject` and
  {forward (full := TauCeti.WeierstrassHopfAlgebroid.cobarComplex)}`cobarComplex`.

## References

* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Appendix A1.2
  (the cobar complex of a Hopf algebroid, Definition A1.2.11).
* T. Bauer, _Computation of the homotopy of the spectrum tmf_, in *Groups, homotopy and
  configuration spaces*, Geom. Topol. Monogr. 13 (2008), §3 (the Weierstrass Hopf algebroid and
  its cobar complex).
-/

public section

noncomputable section

universe u

/-! ### The first weighted cobar differentials -/

namespace TauCeti.WeierstrassHopfAlgebroid

open MvPolynomial _root_.WeierstrassCurve WeierstrassChange WeierstrassChange.ChangeRing

/-- The weight-{lean}`k` character on arrows, with the inverse-power convention $`u^{-k}`. -/
def weightCharacter (k : ℤ) : ArrowRingˣ :=
  (universalChange (MvPolynomial Coeff ℤ)).u ^ (-k)

/-- The value of the character is an inverse power of the universal scaling unit. -/
theorem weightCharacter_def (k : ℤ) :
    weightCharacter k = (universalChange (MvPolynomial Coeff ℤ)).u ^ (-k) := (rfl)

@[simp]
theorem weightCharacter_zero : weightCharacter 0 = 1 := by
  simp [weightCharacter]

/-- Tensoring weights multiplies their characters. -/
theorem weightCharacter_add (k l : ℤ) :
    weightCharacter (k + l) = weightCharacter k * weightCharacter l := by
  simp only [weightCharacter, neg_add, zpow_add]

/-- On identity arrows the weight character is trivial. -/
@[simp]
theorem counit_weightCharacter (k : ℤ) : counit (weightCharacter k) = 1 := by
  have h : Units.map counit.toMonoidHom
      (universalChange (MvPolynomial Coeff ℤ)).u = 1 :=
    congrArg VariableChange.u universalChange_map_counit
  have h' : Units.map counit.toMonoidHom (weightCharacter k) = 1 := by
    rw [weightCharacter, map_zpow, h, one_zpow]
  exact congrArg Units.val h'

/-- The character of a composite is the product of the characters of its two arrows. -/
theorem coproduct_weightCharacter (k : ℤ) :
    coproduct (weightCharacter k) =
      ChangeRing.map rightUnit (weightCharacter k) *
        algebraMap ArrowRing (ChangeRing ArrowRing) (weightCharacter k) := by
  have h : Units.map coproduct.toMonoidHom
      (universalChange (MvPolynomial Coeff ℤ)).u =
        (universalChange ArrowRing).u *
          Units.map (algebraMap ArrowRing (ChangeRing ArrowRing)).toMonoidHom
            (universalChange (MvPolynomial Coeff ℤ)).u :=
    congrArg VariableChange.u universalChange_map_coproduct
  have hr : Units.map (ChangeRing.map rightUnit).toMonoidHom
      (universalChange (MvPolynomial Coeff ℤ)).u = (universalChange ArrowRing).u :=
    congrArg VariableChange.u (universalChange_map_map rightUnit)
  have h' : Units.map coproduct.toMonoidHom (weightCharacter k) =
      Units.map (ChangeRing.map rightUnit).toMonoidHom (weightCharacter k) *
        Units.map (algebraMap ArrowRing (ChangeRing ArrowRing)).toMonoidHom
          (weightCharacter k) := by
    simp only [weightCharacter, map_zpow, h, hr, mul_zpow]
  exact congrArg Units.val h'

/-- Specialization of the weight character on an arbitrary arrow. -/
@[simp]
theorem weightCharacter_specialize (k : ℤ) {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (C : VariableChange R) :
    lift (W.specialize, C) (weightCharacter k) = (C.u ^ (-k) : Rˣ) := by
  have h : Units.map (lift (W.specialize, C)).toMonoidHom
      (universalChange (MvPolynomial Coeff ℤ)).u = C.u :=
    congrArg VariableChange.u (map_lift (W.specialize, C))
  have h' : Units.map (lift (W.specialize, C)).toMonoidHom (weightCharacter k) =
      C.u ^ (-k) := by rw [weightCharacter, map_zpow, h]
  exact congrArg Units.val h'

/-- The first cobar differential for the weight-{lean}`k` coefficient line. -/
def cobarD₀ (k : ℤ) : MvPolynomial Coeff ℤ →ₗ[ℤ] ArrowRing :=
  rightUnit.toAddMonoidHom.toIntLinearMap -
    (LinearMap.mulLeft ℤ (weightCharacter k : ArrowRing)).comp
      (algebraMap (MvPolynomial Coeff ℤ) ArrowRing).toAddMonoidHom.toIntLinearMap

/-- The degree-zero cobar differential is the defect of the transformation law. -/
@[simp]
theorem cobarD₀_apply (k : ℤ) (f : MvPolynomial Coeff ℤ) :
    cobarD₀ k f = rightUnit f - weightCharacter k *
      algebraMap (MvPolynomial Coeff ℤ) ArrowRing f := (rfl)

/-- The second cobar differential, with the right factor representing the second arrow. -/
def cobarD₁ (k : ℤ) : ArrowRing →ₗ[ℤ] ChangeRing ArrowRing :=
  (ChangeRing.map rightUnit).toAddMonoidHom.toIntLinearMap -
    coproduct.toAddMonoidHom.toIntLinearMap +
    (LinearMap.mulLeft ℤ (ChangeRing.map rightUnit (weightCharacter k))).comp
      (algebraMap ArrowRing (ChangeRing ArrowRing)).toAddMonoidHom.toIntLinearMap

/-- A degree-one cocycle obeys the twisted additive composition law. -/
@[simp]
theorem cobarD₁_apply (k : ℤ) (a : ArrowRing) :
    cobarD₁ k a = ChangeRing.map rightUnit a - coproduct a +
      ChangeRing.map rightUnit (weightCharacter k) *
        algebraMap ArrowRing (ChangeRing ArrowRing) a := (rfl)

/-- On a curve and a change of variables, the first differential evaluates to the
failure of the weight transformation law. -/
theorem cobarD₀_specialize (k : ℤ) {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (C : VariableChange R) (f : MvPolynomial Coeff ℤ) :
    lift (W.specialize, C) (cobarD₀ k f) =
      (C • W).specialize f - (C.u ^ (-k) : Rˣ) * W.specialize f := by
  have hright : (lift (W.specialize, C)).comp rightUnit = (C • W).specialize := by
    simpa only [map_lift, lift_comp_algebraMap, map_specialize] using
      comp_rightUnit (lift (W.specialize, C))
  simp only [cobarD₀_apply, map_sub, map_mul, weightCharacter_specialize, lift_algebraMap]
  rw [← RingHom.comp_apply, hright]

/-- Evaluation on two successive coordinate changes pins the arrow order and the twist
in the degree-one cocycle equation. -/
theorem cobarD₁_specialize (k : ℤ) {R : Type*} [CommRing R]
    (W : WeierstrassCurve R) (C₁ C₂ : VariableChange R) (a : ArrowRing) :
    lift (lift (W.specialize, C₁), C₂) (cobarD₁ k a) =
      lift ((C₁ • W).specialize, C₂) a - lift (W.specialize, C₂ * C₁) a +
        (C₂.u ^ (-k) : Rˣ) * lift (W.specialize, C₁) a := by
  let e := lift (lift (W.specialize, C₁), C₂)
  have hright : e.comp (ChangeRing.map rightUnit) = lift ((C₁ • W).specialize, C₂) := by
    refine ringHom_ext ?_ ?_
    · rw [RingHom.comp_assoc, map_comp_algebraMap, ← RingHom.comp_assoc]
      simp only [e, lift_comp_algebraMap]
      simpa only [map_lift, lift_comp_algebraMap, map_specialize] using
        comp_rightUnit (lift (W.specialize, C₁))
    · simp [e, ← VariableChange.map_map]
  have hcomp : e.comp coproduct = lift (W.specialize, C₂ * C₁) := by
    refine ringHom_ext (RingHom.ext fun f ↦ by simp [e]) ?_
    rw [universalChange_map_comp_coproduct, hright]
    simp [e]
  have hr (x : ArrowRing) : e (ChangeRing.map rightUnit x) =
      lift ((C₁ • W).specialize, C₂) x := RingHom.congr_fun hright x
  have hc (x : ArrowRing) : e (coproduct x) = lift (W.specialize, C₂ * C₁) x :=
    RingHom.congr_fun hcomp x
  simp only [cobarD₁_apply, map_add, map_sub, map_mul, hr, hc,
    weightCharacter_specialize, e, lift_algebraMap]

/-- The two successive weighted cobar differentials compose to zero. -/
@[simp↓]
theorem cobarD₁_cobarD₀ (k : ℤ) (f : MvPolynomial Coeff ℤ) :
    cobarD₁ k (cobarD₀ k f) = 0 := by
  simp only [cobarD₁_apply, cobarD₀_apply, map_sub, map_mul,
    coproduct_rightUnit, coproduct_algebraMap, coproduct_weightCharacter,
    map_algebraMap]
  ring

/-- The weighted cobar sequence in degrees zero, one and two. Its native short-complex
homology is the degree-one cobar cohomology; no truncation claim in higher degrees is made.
This is an abbreviation so its three module carriers reduce when forming cocycles. -/
abbrev cobarShortComplex (k : ℤ) : CategoryTheory.ShortComplex (ModuleCat ℤ) :=
  CategoryTheory.ShortComplex.moduleCatMk (cobarD₀ k) (cobarD₁ k)
    (LinearMap.ext (cobarD₁_cobarD₀ k))

/-- The degree-zero cocycle condition is precisely the weight transformation law. -/
theorem cobarD₀_natCast_eq_zero_iff (k : ℕ) (f : MvPolynomial Coeff ℤ) :
    cobarD₀ (k : ℤ) f = 0 ↔ IsIntegralModularForm k f := by
  rw [isIntegralModularForm_iff_rightUnit, cobarD₀_apply, sub_eq_zero]
  simp [weightCharacter, zpow_neg, zpow_natCast]

/-- The degree-zero kernel is the module of integral modular forms of the specified weight. -/
theorem ker_cobarD₀_natCast (k : ℕ) :
    LinearMap.ker (cobarD₀ (k : ℤ)) =
      TauCeti.WeierstrassCurve.integralModularFormSubmodule k := by
  ext f
  simpa only [LinearMap.mem_ker,
    TauCeti.WeierstrassCurve.mem_integralModularFormSubmodule] using
    cobarD₀_natCast_eq_zero_iff k f

/-- Every degree-one cocycle is normalized: it vanishes on identity arrows. -/
theorem counit_eq_zero_of_cobarD₁_eq_zero {k : ℤ} {a : ArrowRing}
    (ha : cobarD₁ k a = 0) : counit a = 0 := by
  have h := cobarD₁_specialize k Universal.curve 1 1 a
  rw [ha, map_zero] at h
  have hc : lift (RingHom.id (MvPolynomial Coeff ℤ), 1) = counit :=
    ringHom_ext (by simp) (by simp)
  simpa [Universal.specialize_curve, hc] using h.symm

end TauCeti.WeierstrassHopfAlgebroid

open CategoryTheory MvPolynomial Simplicial

namespace TauCeti.WeierstrassHopfAlgebroid

open _root_.WeierstrassCurve TauCeti.WeierstrassChange TauCeti.WeierstrassChange.ChangeRing
  TauCeti.ActionGroupoid

/-! ### The rings $`\Gamma^{\otimes_A n}` -/

/-- The ring $`\Gamma^{\otimes_A n} = \Gamma \otimes_A \cdots \otimes_A \Gamma` of strings of $`n`
composable arrows of the Weierstrass Hopf algebroid: $`A = \mathbb{Z}[a_1, \cdots, a_6]` for
$`n = 0`, and {forward_lean}`cobarRing n` with the coordinates $`u, u^{-1}, r, s, t` of one more
change of variables adjoined for $`n + 1`. The adjoined coordinates are those of the last arrow. So
{lean}`cobarRing 1` is {name}`ArrowRing` and {lean}`cobarRing 2` is {lean}`ChangeRing ArrowRing`,
the ring $`\Gamma \otimes_A \Gamma` of the coproduct. -/
abbrev cobarRing : ℕ → CommRingCat.{0}
  | 0 => CommRingCat.of (MvPolynomial Coeff ℤ)
  | n + 1 => CommRingCat.of (ChangeRing (cobarRing n))

variable (R : Type u) [CommRing R]

/-- Homomorphisms of rings $`\Gamma^{\otimes_A n} \to R` classify a Weierstrass curve $`W` over
{lean}`R` with {lean}`n` changes of variables $`C_0, \ldots, C_{n-1}` over {lean}`R`: the string of
composable arrows $`W \to C_0 \cdot W \to C_1 \cdot C_0 \cdot W \to \cdots`. -/
def cobarRingEquiv : (n : ℕ) → (cobarRing n →+* R) ≃ WeierstrassCurve R × (Fin n → VariableChange R)
  | 0 =>
    { toFun k := (WeierstrassCurve.map Universal.curve k, Fin.elim0)
      invFun p := p.1.specialize
      left_inv k := by
        -- Beta-reduce the goal produced by `Function.LeftInverse`.
        beta_reduce
        rw [specialize_map, Universal.specialize_curve, RingHom.comp_id]
      right_inv p := Prod.ext (map_specialize p.1) (funext fun i ↦ i.elim0) }
  | n + 1 => lift.symm.trans <| ((cobarRingEquiv n).prodCongr (Equiv.refl _)).trans <|
      (Equiv.prodAssoc _ _ _).trans <| Equiv.prodCongr (Equiv.refl _) <|
        (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ ↦ VariableChange R)

/-- A homomorphism {lean}`k` from $`A` to {lean}`R` classifies the specialization of the universal
curve along {lean}`k`, with no arrows. -/
theorem cobarRingEquiv_zero_apply (k : cobarRing 0 →+* R) :
    cobarRingEquiv R 0 k = (WeierstrassCurve.map Universal.curve k, Fin.elim0) :=
  (rfl)

/-- The homomorphism from $`A` to {lean}`R` classifying a curve $`W` is the specialization
{name}`WeierstrassCurve.specialize` of $`W`. -/
theorem cobarRingEquiv_zero_symm_apply (p : WeierstrassCurve R × (Fin 0 → VariableChange R)) :
    (cobarRingEquiv R 0).symm p = p.1.specialize :=
  (rfl)

/-- The string classified by {lean}`(k : cobarRing (n + 1) →+* R)` consists of the string
classified by the restriction of {lean}`k` to the first {lean}`n` factors, followed by the change
of variables classified by {lean}`k` on the last factor. -/
theorem cobarRingEquiv_succ_apply (n : ℕ) (k : cobarRing (n + 1) →+* R) :
    cobarRingEquiv R (n + 1) k =
      ((cobarRingEquiv R n (k.comp (algebraMap (cobarRing n) (cobarRing (n + 1))))).1,
        Fin.snoc (cobarRingEquiv R n (k.comp (algebraMap (cobarRing n) (cobarRing (n + 1))))).2
          ((universalChange (cobarRing n)).map k)) := by
  simp [cobarRingEquiv]

/-- The homomorphism from $`\Gamma^{\otimes_A (n + 1)}` to {lean}`R` classifying a string of
$`n + 1` arrows restricts on the first {lean}`n` factors to the homomorphism classifying its first
{lean}`n` arrows, and classifies its last change of variables on the last factor. -/
theorem cobarRingEquiv_succ_symm_apply (n : ℕ)
    (p : WeierstrassCurve R × (Fin (n + 1) → VariableChange R)) :
    (cobarRingEquiv R (n + 1)).symm p =
      lift ((cobarRingEquiv R n).symm (p.1, Fin.init p.2), p.2 (Fin.last n)) :=
  (rfl)

variable {R} in
/-- The classification of {name}`cobarRingEquiv` is natural in the coefficient ring: composing with
{lean}`φ : R →+* S` base changes the curve and every change of variables along {lean}`φ`. -/
theorem cobarRingEquiv_comp {S : Type*} [CommRing S] (φ : R →+* S) :
    ∀ (n : ℕ) (k : cobarRing n →+* R), cobarRingEquiv S n (φ.comp k) =
      ((cobarRingEquiv R n k).1.map φ, fun i ↦ ((cobarRingEquiv R n k).2 i).map φ)
  | 0, k => Prod.ext (WeierstrassCurve.map_map Universal.curve k φ).symm (funext fun i ↦ i.elim0)
  | n + 1, k => by
    rw [cobarRingEquiv_succ_apply, cobarRingEquiv_succ_apply, RingHom.comp_assoc,
      cobarRingEquiv_comp φ n, ← VariableChange.map_map]
    exact Prod.ext rfl (Fin.comp_snoc (fun C : VariableChange R ↦ C.map φ) _ _).symm

/-- The curve classified by {lean}`(k : cobarRing (n + 1) →+* R)` is the curve classified by the
restriction of {lean}`k` to the first {lean}`n` factors. -/
@[simp]
theorem cobarRingEquiv_succ_apply_fst (n : ℕ) (k : cobarRing (n + 1) →+* R) :
    (cobarRingEquiv R (n + 1) k).1 =
      (cobarRingEquiv R n (k.comp (algebraMap (cobarRing n) (cobarRing (n + 1))))).1 := by
  rw [cobarRingEquiv_succ_apply]

/-- The first {lean}`n` changes of variables classified by {lean}`(k : cobarRing (n + 1) →+* R)`
are those classified by the restriction of {lean}`k` to the first {lean}`n` factors. -/
@[simp]
theorem cobarRingEquiv_succ_apply_snd_castSucc (n : ℕ) (k : cobarRing (n + 1) →+* R)
    (i : Fin n) :
    (cobarRingEquiv R (n + 1) k).2 i.castSucc =
      (cobarRingEquiv R n (k.comp (algebraMap (cobarRing n) (cobarRing (n + 1))))).2 i := by
  rw [cobarRingEquiv_succ_apply]
  exact Fin.snoc_castSucc (α := fun _ ↦ VariableChange R) _ _ _

/-- The last change of variables classified by {lean}`(k : cobarRing (n + 1) →+* R)` is the image
of the universal change of variables of the last factor. -/
@[simp]
theorem cobarRingEquiv_succ_apply_snd_last (n : ℕ) (k : cobarRing (n + 1) →+* R) :
    (cobarRingEquiv R (n + 1) k).2 (Fin.last n) = (universalChange (cobarRing n)).map k := by
  rw [cobarRingEquiv_succ_apply]
  exact Fin.snoc_last (α := fun _ ↦ VariableChange R) _ _

/-! ### Strings of composable arrows -/

/-- *The cobar rings corepresent the nerve of the Weierstrass groupoid*: homomorphisms of rings
$`\Gamma^{\otimes_A n} \to R` classify strings of {lean}`n` composable arrows of the action groupoid
of the changes of variables over {lean}`R` on the Weierstrass curves over {lean}`R`, the
{lean}`n`-simplices of its nerve. -/
def cobarNerveEquiv (n : ℕ) : (cobarRing n →+* R) ≃
    ComposableArrows (ActionCategory (VariableChange R) (WeierstrassCurve R)) n :=
  (cobarRingEquiv R n).trans (nerveEquiv _ _ n).symm

/-- The string classified by {lean}`k` is the string with the curve and the changes of variables
classified by {lean}`k` under {name}`cobarRingEquiv`. -/
theorem cobarNerveEquiv_apply (n : ℕ) (k : cobarRing n →+* R) :
    cobarNerveEquiv R n k = (nerveEquiv _ _ n).symm (cobarRingEquiv R n k) :=
  (rfl)

/-- The homomorphism classifying a string is the one classifying its first curve and its
consecutive changes of variables under {name}`cobarRingEquiv`. -/
theorem cobarNerveEquiv_symm_apply (n : ℕ)
    (F : ComposableArrows (ActionCategory (VariableChange R) (WeierstrassCurve R)) n) :
    (cobarNerveEquiv R n).symm F = (cobarRingEquiv R n).symm (nerveEquiv _ _ n F) :=
  (rfl)

/-- In the coordinates of {name}`TauCeti.ActionGroupoid.nerveEquiv`, the string classified by
{lean}`k` has the curve and the changes of variables classified by {lean}`k` under
{name}`cobarRingEquiv`. -/
theorem nerveEquiv_cobarNerveEquiv (n : ℕ) (k : cobarRing n →+* R) :
    nerveEquiv _ _ n (cobarNerveEquiv R n k) = cobarRingEquiv R n k :=
  (nerveEquiv _ _ n).apply_symm_apply _

variable {R} in
/-- The classification of {name}`cobarNerveEquiv` is natural in the coefficient ring: composing with
{lean}`φ : R →+* S` applies the functor induced by base change along {lean}`φ`. -/
theorem cobarNerveEquiv_comp {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ)
    (k : cobarRing n →+* R) :
    cobarNerveEquiv S n (φ.comp k) =
      ((ActionCategory.map (VariableChange.mapHom φ) (mapMulActionHom φ)).mapComposableArrows
        n).obj (cobarNerveEquiv R n k) := by
  apply (nerveEquiv _ _ n).injective
  simp only [nerveEquiv_cobarNerveEquiv, nerveEquiv_mapComposableArrows_obj, cobarRingEquiv_comp,
    mapMulActionHom_apply, VariableChange.mapHom_apply]

variable {R} in
/-- The homomorphism classifying the base change of a string along {lean}`φ : R →+* S` is the
composite of {lean}`φ` with the homomorphism classifying the string. -/
theorem cobarNerveEquiv_symm_mapComposableArrows_obj {S : Type*} [CommRing S] (φ : R →+* S)
    (n : ℕ) (F : ComposableArrows (ActionCategory (VariableChange R) (WeierstrassCurve R)) n) :
    (cobarNerveEquiv S n).symm
        (((ActionCategory.map (VariableChange.mapHom φ) (mapMulActionHom φ)).mapComposableArrows
          n).obj F) =
      φ.comp ((cobarNerveEquiv R n).symm F) := by
  rw [Equiv.symm_apply_eq, cobarNerveEquiv_comp, Equiv.apply_symm_apply]

/-! ### The cosimplicial ring -/

/-- The structure map $`\Gamma^{\otimes_A m} \to \Gamma^{\otimes_A n}` (a ring homomorphism) of
$`f : [m] \longrightarrow [n]` of the cobar construction. It classifies the image of the universal
string of {lean}`n` composable arrows under the simplicial operator of {lean}`f` on the nerve
({forward}`cobarNerveEquiv_cobarMap`). -/
def cobarMap {m n : SimplexCategory} (f : m ⟶ n) : cobarRing m.len →+* cobarRing n.len :=
  (cobarNerveEquiv _ m.len).symm
    ((nerve _).map f.op (cobarNerveEquiv _ n.len (RingHom.id (cobarRing n.len))))

/-- The structure map {lean}`cobarMap f` classifies the image of the universal string under the
simplicial operator of $`f : [m] \longrightarrow [n]` on the nerve of the Weierstrass groupoid. -/
theorem cobarNerveEquiv_cobarMap {m n : SimplexCategory} (f : m ⟶ n) :
    cobarNerveEquiv _ m.len (cobarMap f) =
      (nerve _).map f.op (cobarNerveEquiv _ n.len (RingHom.id (cobarRing n.len))) :=
  Equiv.apply_symm_apply _ _

/-- Precomposing with {lean}`cobarMap f` acts on strings of composable arrows by the simplicial
operator of $`f : [m] \longrightarrow [n]` on the nerve of the Weierstrass groupoid. -/
theorem cobarNerveEquiv_comp_cobarMap {m n : SimplexCategory} (f : m ⟶ n)
    (k : cobarRing n.len →+* R) :
    cobarNerveEquiv R m.len (k.comp (cobarMap f)) =
      (nerve _).map f.op (cobarNerveEquiv R n.len k) := by
  have hk : cobarNerveEquiv R n.len k =
      ((ActionCategory.map (VariableChange.mapHom k) (mapMulActionHom k)).mapComposableArrows
        n.len).obj (cobarNerveEquiv _ n.len (RingHom.id (cobarRing n.len))) := by
    rw [← cobarNerveEquiv_comp, RingHom.comp_id]
  rw [cobarNerveEquiv_comp, cobarNerveEquiv_cobarMap, hk]
  -- The functor induced by `k` commutes with the simplicial operators of the nerve.
  exact Functor.assoc _ _ _

/-- The homomorphism classifying the image of a string under the simplicial operator of
$`f : [m] \longrightarrow [n]` is the composite of {lean}`cobarMap f` with the homomorphism
classifying the string. -/
theorem cobarNerveEquiv_symm_nerve_map {m n : SimplexCategory} (f : m ⟶ n)
    (F : ComposableArrows (ActionCategory (VariableChange R) (WeierstrassCurve R)) n.len) :
    (cobarNerveEquiv R m.len).symm ((nerve _).map f.op F) =
      ((cobarNerveEquiv R n.len).symm F).comp (cobarMap f) :=
  (Equiv.symm_apply_eq _).mpr <| by rw [cobarNerveEquiv_comp_cobarMap, Equiv.apply_symm_apply]

/-- The structure map of the identity is the identity. -/
@[simp]
theorem cobarMap_id (n : SimplexCategory) : cobarMap (𝟙 n) = RingHom.id (cobarRing n.len) := by
  apply (cobarNerveEquiv _ n.len).injective
  rw [cobarNerveEquiv_cobarMap, op_id]
  exact (nerve _).map_id_apply _ _

/-- The structure maps compose contravariantly to the simplicial operators. -/
@[simp]
theorem cobarMap_comp {l m n : SimplexCategory} (f : l ⟶ m) (g : m ⟶ n) :
    cobarMap (f ≫ g) = (cobarMap g).comp (cobarMap f) := by
  apply (cobarNerveEquiv _ l.len).injective
  rw [cobarNerveEquiv_comp_cobarMap, cobarNerveEquiv_cobarMap, cobarNerveEquiv_cobarMap, op_comp]
  exact (nerve _).map_comp_apply _ _ _

/-- *The cobar construction of the Weierstrass Hopf algebroid*: the cosimplicial commutative
ring $`[n] \mapsto \Gamma^{\otimes_A n}`, with structure maps {name}`cobarMap`. -/
@[expose]
def cobarObject : CosimplicialObject CommRingCat.{0} where
  obj n := cobarRing n.len
  map f := CommRingCat.ofHom (cobarMap f)
  map_id n := by
    ext1
    rw [CommRingCat.hom_ofHom, cobarMap_id, CommRingCat.hom_id]
  map_comp f g := by
    ext1
    rw [CommRingCat.hom_ofHom, cobarMap_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      CommRingCat.hom_ofHom]

/-- The objects of {name}`cobarObject` are the rings $`\Gamma^{\otimes_A n}`. -/
theorem cobarObject_obj (n : SimplexCategory) : cobarObject.obj n = cobarRing n.len :=
  (rfl)

/-- The structure maps of {name}`cobarObject` are the homomorphisms {name}`cobarMap`. -/
@[simp]
theorem cobarObject_map_hom {m n : SimplexCategory} (f : m ⟶ n) :
    (cobarObject.map f).hom = cobarMap f :=
  (rfl)

/-- The cofaces of {name}`cobarObject` are the homomorphisms {lean}`cobarMap (SimplexCategory.δ i)`.
-/
@[simp]
theorem cobarObject_δ_hom {n : ℕ} (i : Fin (n + 2)) :
    (cobarObject.δ i).hom = cobarMap (SimplexCategory.δ i) :=
  (rfl)

/-- The codegeneracies of {name}`cobarObject` are the homomorphisms
{lean}`cobarMap (SimplexCategory.σ i)`. -/
@[simp]
theorem cobarObject_σ_hom {n : ℕ} (i : Fin (n + 1)) :
    (cobarObject.σ i).hom = cobarMap (SimplexCategory.σ i) :=
  (rfl)

/-- *The structure maps in coordinates.* Let {lean}`(k : cobarRing n.len →+* R)` classify the string
$`W \to C_0 \cdot W \to C_1 \cdot C_0 \cdot W \to \cdots` and write $`D_j = C_{j-1} \cdots C_0` for
the composite change of variables from the first to the {name}`j`-th curve. Then
{lean}`k ∘ cobarMap f` classifies the string with first curve $`D_{f 0} \cdot W` and changes of
variables $`D_{f (i + 1)} D_{f i}^{-1}`. -/
theorem cobarRingEquiv_comp_cobarMap {m n : SimplexCategory} (f : m ⟶ n)
    (k : cobarRing n.len →+* R) :
    cobarRingEquiv R m.len (k.comp (cobarMap f)) =
      ((Fin.partialProd (fun i ↦ MulOpposite.op ((cobarRingEquiv R n.len k).2 i))
          (f.toOrderHom 0)).unop • (cobarRingEquiv R n.len k).1,
        fun i ↦ (Fin.partialProd (fun i ↦ MulOpposite.op ((cobarRingEquiv R n.len k).2 i))
            (f.toOrderHom i.succ)).unop *
          (Fin.partialProd (fun i ↦ MulOpposite.op ((cobarRingEquiv R n.len k).2 i))
            (f.toOrderHom i.castSucc)).unop⁻¹) := by
  rw [← nerveEquiv_cobarNerveEquiv, cobarNerveEquiv_comp_cobarMap, cobarNerveEquiv_apply,
    nerveEquiv_nerve_map_nerveEquiv_symm]

/-- {name}`cobarRingEquiv_comp_cobarMap` for the universal string: {lean}`cobarMap f` classifies the
string with first curve $`D_{f 0} \cdot W` and changes of variables $`D_{f (i + 1)} D_{f i}^{-1}`,
where $`W` and $`D_j` are the universal curve and composite changes of variables over
$`\Gamma^{\otimes_A n}`.
-/
theorem cobarRingEquiv_cobarMap {m n : SimplexCategory} (f : m ⟶ n) :
    cobarRingEquiv _ m.len (cobarMap f) =
      ((Fin.partialProd (fun i ↦ MulOpposite.op ((cobarRingEquiv _ n.len (RingHom.id _)).2 i))
          (f.toOrderHom 0)).unop • (cobarRingEquiv _ n.len (RingHom.id (cobarRing n.len))).1,
        fun i ↦ (Fin.partialProd
            (fun i ↦ MulOpposite.op ((cobarRingEquiv _ n.len (RingHom.id _)).2 i))
            (f.toOrderHom i.succ)).unop *
          (Fin.partialProd (fun i ↦ MulOpposite.op ((cobarRingEquiv _ n.len (RingHom.id _)).2 i))
            (f.toOrderHom i.castSucc)).unop⁻¹) := by
  rw [← cobarRingEquiv_comp_cobarMap, RingHom.id_comp]

/-! ### The cofaces and codegeneracies -/

/-- The last coface $`\delta^{n+1} : \Gamma^{\otimes_A n} \to \Gamma^{\otimes_A (n + 1)}` is the
inclusion {name}`algebraMap` of the first {lean}`n` factors, classifying the first {lean}`n` arrows
of a string of $`n + 1` composable arrows. -/
@[simp]
theorem cobarMap_δ_last (n : ℕ) :
    cobarMap (SimplexCategory.δ (Fin.last (n + 1))) =
      algebraMap (cobarRing n) (cobarRing (n + 1)) := by
  apply (cobarRingEquiv _ n).injective
  rw [cobarRingEquiv_cobarMap]
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
      OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply, Fin.succAbove_last,
      Fin.castSucc_zero, Fin.partialProd_zero, MulOpposite.unop_one, one_smul]
    exact cobarRingEquiv_succ_apply_fst _ n (RingHom.id _)
  · simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
      OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply, Fin.succAbove_last,
      Fin.castSucc_succ, Fin.partialProd_succ, MulOpposite.unop_mul, MulOpposite.unop_op,
      mul_inv_cancel_right]
    exact cobarRingEquiv_succ_apply_snd_castSucc _ n (RingHom.id _) i

/-- A coface $`\delta^i : \Gamma^{\otimes_A (n + 1)} \to \Gamma^{\otimes_A (n + 2)}` with $`i \le n`
is {name}`ChangeRing.map` of the coface
$`\delta^i : \Gamma^{\otimes_A n} \to \Gamma^{\otimes_A (n + 1)}`: it does not involve the last
arrow. -/
@[simp]
theorem cobarMap_δ_castSucc_castSucc (n : ℕ) (i : Fin (n + 1)) :
    cobarMap (SimplexCategory.δ i.castSucc.castSucc) =
      ChangeRing.map (cobarMap (SimplexCategory.δ i.castSucc)) := by
  refine ChangeRing.ringHom_ext ?_ ?_
  · have h := congrArg cobarMap (SimplexCategory.δ_comp_δ (Fin.le_last i.castSucc)).symm
    simp only [cobarMap_comp, Fin.succ_last, cobarMap_δ_last] at h
    rw [ChangeRing.map_comp_algebraMap]
    exact h
  · rw [universalChange_map_map, ← cobarRingEquiv_succ_apply_snd_last, cobarRingEquiv_cobarMap]
    simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
      Fin.succ_last, OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply,
      Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _), Fin.castSucc_succAbove_castSucc]
    rw [← Fin.succ_last (n + 1), Fin.partialProd_succ, MulOpposite.unop_mul, MulOpposite.unop_op,
      mul_inv_cancel_right, cobarRingEquiv_succ_apply_snd_last, VariableChange.map_id]

/-- The coface $`\delta^{n+1} : \Gamma^{\otimes_A (n + 1)} \to \Gamma^{\otimes_A (n + 2)}`
multiplies the last two arrows: it classifies the string whose first {lean}`n` arrows come from the
first {lean}`n` factors and whose last change of variables is the composite of the last two. -/
@[simp]
theorem cobarMap_δ_castSucc_last (n : ℕ) :
    cobarMap (SimplexCategory.δ (Fin.last (n + 1)).castSucc) =
      lift ((algebraMap (cobarRing (n + 1)) (cobarRing (n + 2))).comp
          (algebraMap (cobarRing n) (cobarRing (n + 1))),
        universalChange (cobarRing (n + 1)) *
          (universalChange (cobarRing n)).map
            (algebraMap (cobarRing (n + 1)) (cobarRing (n + 2)))) := by
  refine ChangeRing.ringHom_ext ?_ ?_
  · have h := congrArg cobarMap (SimplexCategory.δ_comp_δ_self (i := Fin.last (n + 1)))
    simp only [cobarMap_comp, Fin.succ_last, cobarMap_δ_last] at h
    rw [lift_comp_algebraMap]
    exact h
  · rw [map_lift, ← cobarRingEquiv_succ_apply_snd_last, cobarRingEquiv_cobarMap]
    simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
      Fin.succ_last, OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply,
      Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _), Fin.castSucc_succAbove_castSucc,
      Fin.succAbove_last]
    rw [← Fin.succ_last (n + 1), Fin.partialProd_succ, ← Fin.succ_last n, ← Fin.succ_castSucc,
      Fin.partialProd_succ, MulOpposite.unop_mul, MulOpposite.unop_mul, MulOpposite.unop_op,
      MulOpposite.unop_op, mul_assoc, mul_inv_cancel_right, Fin.succ_last,
      cobarRingEquiv_succ_apply_snd_last, cobarRingEquiv_succ_apply_snd_castSucc,
      cobarRingEquiv_succ_apply_snd_last, VariableChange.map_id, RingHom.id_comp]

/-- The last codegeneracy $`\sigma^n : \Gamma^{\otimes_A (n + 1)} \to \Gamma^{\otimes_A n}` is the
identity on the first {lean}`n` factors and the counit on the last: it classifies the string
extended by an identity arrow. -/
@[simp]
theorem cobarMap_σ_last (n : ℕ) :
    cobarMap (SimplexCategory.σ (Fin.last n)) = lift (RingHom.id (cobarRing n), 1) := by
  refine ChangeRing.ringHom_ext ?_ ?_
  · have h := congrArg cobarMap (SimplexCategory.δ_comp_σ_succ (i := Fin.last n))
    simp only [cobarMap_comp, cobarMap_id, Fin.succ_last, cobarMap_δ_last] at h
    rw [lift_comp_algebraMap]
    exact h
  · rw [map_lift, ← cobarRingEquiv_succ_apply_snd_last, cobarRingEquiv_cobarMap]
    simp [SimplexCategory.σ]

/-- A codegeneracy $`\sigma^i : \Gamma^{\otimes_A (n + 2)} \to \Gamma^{\otimes_A (n + 1)}` with
$`i \le n` is {name}`ChangeRing.map` of the codegeneracy
$`\sigma^i : \Gamma^{\otimes_A (n + 1)} \to \Gamma^{\otimes_A n}`: it does not involve the last
arrow. -/
@[simp]
theorem cobarMap_σ_castSucc (n : ℕ) (i : Fin (n + 1)) :
    cobarMap (SimplexCategory.σ i.castSucc) = ChangeRing.map (cobarMap (SimplexCategory.σ i)) := by
  refine ChangeRing.ringHom_ext ?_ ?_
  · have h := congrArg cobarMap (SimplexCategory.δ_comp_σ_of_gt (Fin.castSucc_lt_last i))
    simp only [cobarMap_comp, Fin.succ_last, cobarMap_δ_last] at h
    rw [ChangeRing.map_comp_algebraMap]
    exact h
  · rw [universalChange_map_map, ← cobarRingEquiv_succ_apply_snd_last, cobarRingEquiv_cobarMap]
    simp only [SimplexCategory.σ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
      Fin.succ_last, Fin.predAboveOrderHom_coe, Fin.predAbove_right_last,
      Fin.castSucc_predAbove_castSucc]
    rw [← Fin.succ_last n, Fin.partialProd_succ, MulOpposite.unop_mul, MulOpposite.unop_op,
      mul_inv_cancel_right, cobarRingEquiv_succ_apply_snd_last, VariableChange.map_id]

/-! ### Comparison with the Hopf algebroid structure maps -/

/-- A homomorphism {lean}`(k : ArrowRing →+* R)` classifies the string consisting of the single
arrow {lean}`arrowEquiv R k`. -/
theorem cobarRingEquiv_one_apply (k : ArrowRing →+* R) :
    cobarRingEquiv R 1 k = ((arrowEquiv R k).1, fun _ ↦ (arrowEquiv R k).2) := by
  rw [cobarRingEquiv_succ_apply, cobarRingEquiv_zero_apply, arrowEquiv_apply]
  exact Prod.ext rfl (funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl)

/-- The coface $`\delta^0 : A \to \Gamma` of the cobar construction is the right unit $`\eta_R`,
classifying the target of an arrow. -/
@[simp]
theorem cobarMap_δ_zero_eq_rightUnit : cobarMap (SimplexCategory.δ (n := 0) 0) = rightUnit := by
  apply (cobarRingEquiv _ 0).injective
  rw [cobarRingEquiv_cobarMap, cobarRingEquiv_one_apply, cobarRingEquiv_zero_apply]
  refine Prod.ext ?_ (funext fun i ↦ i.elim0)
  simp [SimplexCategory.δ, Fin.partialProd, List.ofFn_succ, map_rightUnit]

/-- The coface $`\delta^1 : A \to \Gamma` of the cobar construction is the left unit
$`\eta_L` = {name}`algebraMap`, classifying the source of an arrow. -/
@[simp]
theorem cobarMap_δ_one_eq_algebraMap :
    cobarMap (SimplexCategory.δ (n := 0) 1) = algebraMap (MvPolynomial Coeff ℤ) ArrowRing :=
  cobarMap_δ_last 0

/-- The codegeneracy $`\sigma^0 : \Gamma \to A` of the cobar construction is the counit
$`\varepsilon`, classifying the identity arrows. -/
@[simp]
theorem cobarMap_σ_zero_eq_counit : cobarMap (SimplexCategory.σ (n := 0) 0) = counit := by
  refine (cobarMap_σ_last 0).trans (ringHom_ext ?_ ?_)
  · rw [lift_comp_algebraMap, counit_comp_algebraMap]
  · rw [map_lift, universalChange_map_counit]

/-- The coface $`\delta^0 : \Gamma \to \Gamma \otimes_A \Gamma` of the cobar construction is the
inclusion {lean}`ChangeRing.map rightUnit` of the second factor, classifying the second arrow of a
composable pair. -/
@[simp]
theorem cobarMap_δ_zero_eq_map_rightUnit :
    cobarMap (SimplexCategory.δ (n := 1) 0) = ChangeRing.map rightUnit :=
  (cobarMap_δ_castSucc_castSucc 0 0).trans (congrArg ChangeRing.map cobarMap_δ_zero_eq_rightUnit)

/-- The coface $`\delta^1 : \Gamma \to \Gamma \otimes_A \Gamma` of the cobar construction is the
coproduct {name}`Δ`, classifying the composite of a composable pair. -/
@[simp]
theorem cobarMap_δ_one_eq_coproduct : cobarMap (SimplexCategory.δ (n := 1) 1) = coproduct := by
  refine (cobarMap_δ_castSucc_last 0).trans (ringHom_ext ?_ ?_)
  · rw [lift_comp_algebraMap, coproduct_comp_algebraMap]
  · rw [map_lift, universalChange_map_coproduct]

/-- The coface $`\delta^2 : \Gamma \to \Gamma \otimes_A \Gamma` of the cobar construction is the
inclusion {name}`algebraMap` of the first factor, classifying the first arrow of a composable pair.
-/
@[simp]
theorem cobarMap_δ_two_eq_algebraMap :
    cobarMap (SimplexCategory.δ (n := 1) 2) = algebraMap ArrowRing (ChangeRing ArrowRing) :=
  cobarMap_δ_last 1

/-! ### The cobar complex -/

/-- *The cobar complex* of the Weierstrass Hopf algebroid with coefficients in
$`A = \mathbb{Z}[a_1, \cdots, a_6]`: the alternating coface complex of {name}`cobarObject`, with
$`n`-cochains $`\Gamma^{\otimes_A n}` and differential $`\sum_i (-1)^i \delta^i`. -/
@[expose]
def cobarComplex : CochainComplex AddCommGrpCat.{0} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat).obj
    (cobarObject ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)

/-- The {lean}`n`-cochains of the cobar complex are the additive group of $`\Gamma^{\otimes_A n}`.
-/
theorem cobarComplex_X (n : ℕ) : cobarComplex.X n = AddCommGrpCat.of (cobarRing n) :=
  (rfl)

/-- The differential $`\Gamma^{\otimes_A n} \to \Gamma^{\otimes_A (n + 1)}` of the cobar complex is
the alternating sum $`\sum_i (-1)^i \delta^i` of the cofaces. -/
theorem cobarComplex_d_hom_apply (n : ℕ) (x : cobarRing n) :
    (cobarComplex.d n (n + 1)).hom x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • cobarMap (SimplexCategory.δ i) x :=
  -- The forgetful functors to additive groups keep the underlying functions of the cofaces.
  AlgebraicTopology.AlternatingCofaceMapComplex.obj_d_hom_apply
    (cobarObject ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat) n x

/-! ### The weighted cobar complex -/

/-- The twist of the weight-{lean}`k` structure map of $`f : [m] \longrightarrow [n]`: the
weight-{lean}`k` character $`u^{-k}` of the composite change of variables from the curve $`W_{f m}`
to the last curve $`W_n` of the universal string over $`\Gamma^{\otimes_A n}`. A cochain is read as
a section of $`\omega^k` trivialized at the last curve of a string, and this factor transports it
from $`W_{f m}` to $`W_n`. -/
def cobarWeight (k : ℤ) {m n : SimplexCategory} (f : m ⟶ n) : cobarRing n.len :=
  cobarMap (SimplexCategory.mkOfLe (f.toOrderHom (Fin.last m.len)) (Fin.last n.len)
    (Fin.le_last _)) (weightCharacter k : ArrowRing)

/-- The weight of $`f : [m] \longrightarrow [n]` is the structure map of the edge from $`f(m)` to
{lean}`n` applied to the weight-{lean}`k` character. -/
theorem cobarWeight_def (k : ℤ) {m n : SimplexCategory} (f : m ⟶ n) :
    cobarWeight k f = cobarMap (SimplexCategory.mkOfLe (f.toOrderHom (Fin.last m.len))
      (Fin.last n.len) (Fin.le_last _)) (weightCharacter k : ArrowRing) :=
  (rfl)

/-- A map $`f : [m] \longrightarrow [n]` keeping the last vertex has trivial weight. -/
theorem cobarWeight_eq_one (k : ℤ) {m n : SimplexCategory} {f : m ⟶ n}
    (hf : f.toOrderHom (Fin.last m.len) = Fin.last n.len) : cobarWeight k f = 1 := by
  -- The edge from the last vertex to itself factors through `[0]` by the codegeneracy `σ⁰`.
  have h : SimplexCategory.mkOfLe (f.toOrderHom (Fin.last m.len)) (Fin.last n.len)
      (Fin.le_last _) =
        SimplexCategory.σ (n := 0) 0 ≫ SimplexCategory.const ⦋0⦌ n (Fin.last n.len) :=
    SimplexCategory.Hom.ext_one_left _ _ hf
  rw [cobarWeight_def, h, cobarMap_comp, RingHom.comp_apply, cobarMap_σ_zero_eq_counit,
    counit_weightCharacter, map_one]

@[simp]
theorem cobarWeight_id (k : ℤ) (n : SimplexCategory) : cobarWeight k (𝟙 n) = 1 :=
  cobarWeight_eq_one k rfl

/-- In weight $`0` every weight is trivial. -/
@[simp]
theorem cobarWeight_zero {m n : SimplexCategory} (f : m ⟶ n) : cobarWeight 0 f = 1 := by
  rw [cobarWeight_def, weightCharacter_zero, Units.val_one, map_one]

/-- The coface $`\delta^1 : [0] \longrightarrow [1]` keeps the first vertex, so its weight is the
weight-{lean}`k` character of the universal arrow. -/
@[simp]
theorem cobarWeight_δ_one_eq_weightCharacter (k : ℤ) :
    cobarWeight k (SimplexCategory.δ (n := 0) 1) = weightCharacter k := by
  rw [cobarWeight_def, show SimplexCategory.mkOfLe _ _ _ = 𝟙 ⦋1⦌ from
    SimplexCategory.Hom.ext_one_left _ _, cobarMap_id, RingHom.id_apply]

/-- The coface $`\delta^2 : [1] \longrightarrow [2]` forgets the second arrow, so its weight is the
weight-{lean}`k` character of the second arrow. -/
@[simp]
theorem cobarWeight_δ_two_eq_map_weightCharacter (k : ℤ) :
    cobarWeight k (SimplexCategory.δ (n := 1) 2) =
      ChangeRing.map rightUnit (weightCharacter k : ArrowRing) := by
  rw [cobarWeight_def, show SimplexCategory.mkOfLe _ _ _ = SimplexCategory.δ (n := 1) 0 from
    SimplexCategory.Hom.ext_one_left _ _, cobarMap_δ_zero_eq_map_rightUnit]

/-- *The weights are a cocycle*: transporting from $`W_{g(f(l))}` to $`W_{g m}` and then to $`W_n`
is transporting from $`W_{g(f(l))}` to $`W_n`. This is the multiplicativity of the weight character
under the coproduct, {name}`coproduct_weightCharacter`. -/
theorem cobarWeight_comp (k : ℤ) {l m n : SimplexCategory} (f : l ⟶ m) (g : m ⟶ n) :
    cobarWeight k (f ≫ g) = cobarMap g (cobarWeight k f) * cobarWeight k g := by
  -- The three edges between `g (f l)`, `g m` and `n` are the faces of one `2`-simplex `T`.
  let T := SimplexCategory.mkOfLeComp (g.toOrderHom (f.toOrderHom (Fin.last l.len)))
    (g.toOrderHom (Fin.last m.len)) (Fin.last n.len)
    (g.toOrderHom.monotone (Fin.le_last _)) (Fin.le_last _)
  have h₀ : SimplexCategory.mkOfLe (g.toOrderHom (Fin.last m.len)) (Fin.last n.len)
      (Fin.le_last _) = SimplexCategory.δ (n := 1) 0 ≫ T :=
    SimplexCategory.Hom.ext_one_left _ _
  have h₁ : SimplexCategory.mkOfLe ((f ≫ g).toOrderHom (Fin.last l.len)) (Fin.last n.len)
      (Fin.le_last _) = SimplexCategory.δ (n := 1) 1 ≫ T :=
    SimplexCategory.Hom.ext_one_left _ _
  have h₂ : SimplexCategory.mkOfLe (f.toOrderHom (Fin.last l.len)) (Fin.last m.len)
      (Fin.le_last _) ≫ g = SimplexCategory.δ (n := 1) 2 ≫ T :=
    SimplexCategory.Hom.ext_one_left _ _
  rw [cobarWeight_def, cobarWeight_def, cobarWeight_def, ← RingHom.comp_apply, ← cobarMap_comp,
    h₀, h₁, h₂]
  simp only [cobarMap_comp, RingHom.comp_apply, cobarMap_δ_zero_eq_map_rightUnit,
    cobarMap_δ_one_eq_coproduct, cobarMap_δ_two_eq_algebraMap, coproduct_weightCharacter, map_mul]
  exact mul_comm _ _

/-- The weight-{lean}`k` structure map $`\Gamma^{\otimes_A m} \to \Gamma^{\otimes_A n}` of
$`f : [m] \longrightarrow [n]`: the structure map {lean}`cobarMap f` followed by multiplication with
the weight {lean}`cobarWeight k f`. -/
def weightedCobarMap (k : ℤ) {m n : SimplexCategory} (f : m ⟶ n) :
    cobarRing m.len →+ cobarRing n.len :=
  (AddMonoidHom.mulLeft (cobarWeight k f)).comp (cobarMap f).toAddMonoidHom

@[simp]
theorem weightedCobarMap_apply (k : ℤ) {m n : SimplexCategory} (f : m ⟶ n)
    (x : cobarRing m.len) : weightedCobarMap k f x = cobarWeight k f * cobarMap f x :=
  (rfl)

@[simp]
theorem weightedCobarMap_id (k : ℤ) (n : SimplexCategory) :
    weightedCobarMap k (𝟙 n) = AddMonoidHom.id (cobarRing n.len) := by
  ext x
  rw [weightedCobarMap_apply, cobarWeight_id, cobarMap_id, one_mul, RingHom.id_apply,
    AddMonoidHom.id_apply]

/-- The weight-{lean}`k` structure maps compose contravariantly to the simplicial operators. -/
@[simp]
theorem weightedCobarMap_comp (k : ℤ) {l m n : SimplexCategory} (f : l ⟶ m) (g : m ⟶ n) :
    weightedCobarMap k (f ≫ g) = (weightedCobarMap k g).comp (weightedCobarMap k f) := by
  ext x
  rw [AddMonoidHom.comp_apply, weightedCobarMap_apply, weightedCobarMap_apply,
    weightedCobarMap_apply, cobarWeight_comp, cobarMap_comp, RingHom.comp_apply, map_mul]
  ring

/-- In weight $`0` the weighted structure maps are the structure maps {name}`cobarMap`. -/
theorem weightedCobarMap_zero {m n : SimplexCategory} (f : m ⟶ n) :
    weightedCobarMap 0 f = (cobarMap f).toAddMonoidHom := by
  ext x
  rw [weightedCobarMap_apply, cobarWeight_zero, one_mul, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass]

/-- *The weight-{lean}`k` cobar construction* of the Weierstrass Hopf algebroid: the cosimplicial
abelian group $`[n] \mapsto \Gamma^{\otimes_A n}` of cochains with coefficients in $`\omega^k`, with
structure maps {lean}`weightedCobarMap k`. In weight $`0` these are the structure maps of
{name}`cobarObject`. -/
@[expose]
def weightedCobarObject (k : ℤ) : CosimplicialObject AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of (cobarRing n.len)
  map f := AddCommGrpCat.ofHom (weightedCobarMap k f)
  map_id n := by
    ext1
    rw [AddCommGrpCat.hom_ofHom, weightedCobarMap_id, AddCommGrpCat.hom_id]
  map_comp f g := by
    ext1
    rw [AddCommGrpCat.hom_ofHom, weightedCobarMap_comp, AddCommGrpCat.hom_comp,
      AddCommGrpCat.hom_ofHom, AddCommGrpCat.hom_ofHom]

/-- The objects of {lean}`weightedCobarObject k` are the additive groups of the rings
$`\Gamma^{\otimes_A n}`.
-/
theorem weightedCobarObject_obj (k : ℤ) (n : SimplexCategory) :
    (weightedCobarObject k).obj n = AddCommGrpCat.of (cobarRing n.len) :=
  (rfl)

/-- The structure maps of {lean}`weightedCobarObject k` are the weight-{lean}`k` structure maps. -/
@[simp]
theorem weightedCobarObject_map_hom (k : ℤ) {m n : SimplexCategory} (f : m ⟶ n) :
    ((weightedCobarObject k).map f).hom = weightedCobarMap k f :=
  (rfl)

/-- The cofaces of {lean}`weightedCobarObject k` are the weight-{lean}`k` structure maps of the
$`\delta i`. -/
@[simp]
theorem weightedCobarObject_δ_hom (k : ℤ) {n : ℕ} (i : Fin (n + 2)) :
    ((weightedCobarObject k).δ i).hom = weightedCobarMap k (SimplexCategory.δ i) :=
  (rfl)

/-- The codegeneracies of {lean}`weightedCobarObject k` are the weight-{lean}`k` structure maps of
the $`\sigma i`. -/
@[simp]
theorem weightedCobarObject_σ_hom (k : ℤ) {n : ℕ} (i : Fin (n + 1)) :
    ((weightedCobarObject k).σ i).hom = weightedCobarMap k (SimplexCategory.σ i) :=
  (rfl)

/-- *The cobar complex of weight {lean}`k`* of the Weierstrass Hopf algebroid, with coefficients in
the {lean}`k`-th power $`\omega^k` of the Hodge line: the alternating coface complex of
{lean}`weightedCobarObject k`, with $`n`-cochains $`\Gamma^{\otimes_A n}` and differential
$`\sum_i (-1)^i \delta^i` of the weight-{lean}`k` cofaces. In degrees $`0` and $`1` its
differentials are {lean}`cobarD₀ k` and {lean}`cobarD₁ k`. -/
@[expose]
def weightedCobarComplex (k : ℤ) : CochainComplex AddCommGrpCat.{0} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat).obj (weightedCobarObject k)

/-- The {lean}`n`-cochains of the weight-{lean}`k` cobar complex are the additive group of
$`\Gamma^{\otimes_A n}`. -/
theorem weightedCobarComplex_X (k : ℤ) (n : ℕ) :
    (weightedCobarComplex k).X n = AddCommGrpCat.of (cobarRing n) :=
  (rfl)

/-- The differential $`\Gamma^{\otimes_A n} \to \Gamma^{\otimes_A (n + 1)}` of the weight-{lean}`k`
cobar complex is the alternating sum $`\sum_i (-1)^i \delta^i` of the weight-{lean}`k` cofaces. -/
theorem weightedCobarComplex_d_hom_apply (k : ℤ) (n : ℕ) (x : cobarRing n) :
    ((weightedCobarComplex k).d n (n + 1)).hom x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • weightedCobarMap k (SimplexCategory.δ i) x :=
  -- The cofaces of `weightedCobarObject k` are the maps `weightedCobarMap k (δ i)`.
  AlgebraicTopology.AlternatingCofaceMapComplex.obj_d_hom_apply (weightedCobarObject k) n x

/-- The differential $`A \to \Gamma` of the weight-{lean}`k` cobar complex in degree $`0` is the
first weighted cobar differential $`f \mapsto \eta_R(f) - u^{-k} \eta_L(f)`. -/
theorem weightedCobarComplex_d_zero_one_hom_apply (k : ℤ) (x : MvPolynomial Coeff ℤ) :
    ((weightedCobarComplex k).d 0 1).hom x = cobarD₀ k x := by
  have h₀ : cobarWeight k (SimplexCategory.δ (n := 0) 0) = 1 := cobarWeight_eq_one k rfl
  rw [weightedCobarComplex_d_hom_apply, Fin.sum_univ_two, weightedCobarMap_apply,
    weightedCobarMap_apply, h₀, cobarWeight_δ_one_eq_weightCharacter,
    cobarMap_δ_zero_eq_rightUnit, cobarMap_δ_one_eq_algebraMap, cobarD₀_apply]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, one_mul,
    ← sub_eq_add_neg]
  -- The two sides differ only in spelling `Γ` as `cobarRing 1` or `ArrowRing`.
  rfl

/-- The differential $`\Gamma \to \Gamma \otimes_A \Gamma` of the weight-{lean}`k` cobar complex in
degree $`1` is the second weighted cobar differential
$`a \mapsto 1 \otimes a - \Delta a + (1 \otimes u^{-k})(a \otimes 1)`. -/
theorem weightedCobarComplex_d_one_two_hom_apply (k : ℤ) (x : ArrowRing) :
    ((weightedCobarComplex k).d 1 2).hom x = cobarD₁ k x := by
  have h₀ : cobarWeight k (SimplexCategory.δ (n := 1) 0) = 1 := cobarWeight_eq_one k rfl
  have h₁ : cobarWeight k (SimplexCategory.δ (n := 1) 1) = 1 := cobarWeight_eq_one k rfl
  rw [weightedCobarComplex_d_hom_apply, Fin.sum_univ_three, weightedCobarMap_apply,
    weightedCobarMap_apply, weightedCobarMap_apply, h₀, h₁,
    cobarWeight_δ_two_eq_map_weightCharacter, cobarMap_δ_zero_eq_map_rightUnit,
    cobarMap_δ_one_eq_coproduct, cobarMap_δ_two_eq_algebraMap, cobarD₁_apply]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    neg_one_sq, one_mul, ← sub_eq_add_neg]
  -- The two sides differ only in spelling `Γ ⊗_A Γ` as `cobarRing 2` or `ChangeRing ArrowRing`.
  rfl

/-! ### The cobar complex as the cobar complex of weight $`0` -/

/-- In weight $`0` the weight-$`k` cobar construction is the cobar construction {name}`cobarObject`,
viewed as a cosimplicial abelian group. -/
theorem weightedCobarObject_zero :
    weightedCobarObject 0 =
      cobarObject ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ by
    ext x
    -- The objects agree definitionally, so both `eqToHom`s are identities, and the forgetful
    -- functors to additive groups keep the underlying function of `cobarMap f`.
    exact DFunLike.congr_fun (weightedCobarMap_zero f) x

/-- In weight $`0` the weight-$`k` cobar complex is the cobar complex. -/
theorem weightedCobarComplex_zero : weightedCobarComplex 0 = cobarComplex :=
  congrArg (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat).obj
    weightedCobarObject_zero

/-- The differentials of the weight-$`0` cobar complex are those of the cobar complex. -/
theorem weightedCobarComplex_zero_d (i j : ℕ) :
    (weightedCobarComplex 0).d i j = cobarComplex.d i j := by
  have h := (eqToHom weightedCobarComplex_zero).comm i j
  -- The two complexes have the same cochains, so the components of `eqToHom` are identities.
  have h₁ (n : ℕ) (e : (weightedCobarComplex 0).X n = cobarComplex.X n) : eqToHom e = 𝟙 _ := rfl
  rw [HomologicalComplex.eqToHom_f, HomologicalComplex.eqToHom_f, h₁, h₁] at h
  exact (Category.comp_id _).symm.trans (h.symm.trans (Category.id_comp _))

/-- The differential $`A \to \Gamma` of the cobar complex in degree $`0` is $`\eta_R - \eta_L`, the
first weighted cobar differential {lean}`cobarD₀ 0`. -/
theorem cobarComplex_d_zero_one_hom_apply (x : MvPolynomial Coeff ℤ) :
    (cobarComplex.d 0 1).hom x = rightUnit x - algebraMap (MvPolynomial Coeff ℤ) ArrowRing x := by
  refine (congrArg (·.hom x) (weightedCobarComplex_zero_d 0 1)).symm.trans ?_
  rw [weightedCobarComplex_d_zero_one_hom_apply, cobarD₀_apply, weightCharacter_zero,
    Units.val_one, one_mul]

/-- The differential $`\Gamma \to \Gamma \otimes_A \Gamma` of the cobar complex in degree $`1` is
$`x \mapsto 1 \otimes x - \Delta x + x \otimes 1`, the second weighted cobar differential
{lean}`cobarD₁ 0`. -/
theorem cobarComplex_d_one_two_hom_apply (x : ArrowRing) :
    (cobarComplex.d 1 2).hom x =
      ChangeRing.map rightUnit x - coproduct x + algebraMap ArrowRing (ChangeRing ArrowRing) x := by
  refine (congrArg (·.hom x) (weightedCobarComplex_zero_d 1 2)).symm.trans ?_
  rw [weightedCobarComplex_d_one_two_hom_apply, cobarD₁_apply, weightCharacter_zero,
    Units.val_one, map_one, one_mul]

end TauCeti.WeierstrassHopfAlgebroid

namespace WeierstrassCurve

open TauCeti.WeierstrassHopfAlgebroid

/-- *The degree $`0` cocycles of the weight-{lean}`k` cobar complex are the integral modular forms
of weight {lean}`k`*, for $`k \ge 0`. -/
theorem isIntegralModularForm_iff_weightedCobarComplex_d_zero_one_hom_apply_eq_zero (k : ℕ)
    (f : MvPolynomial Coeff ℤ) :
    IsIntegralModularForm k f ↔ ((weightedCobarComplex k).d 0 1).hom f = 0 := by
  rw [weightedCobarComplex_d_zero_one_hom_apply]
  exact (cobarD₀_natCast_eq_zero_iff k f).symm

/-- The degree $`0` cocycles of the cobar complex of the Weierstrass Hopf algebroid are the
integral modular forms of weight $`0`. -/
theorem isIntegralModularForm_zero_iff_cobarComplex_d_zero_one_hom_apply_eq_zero
    (f : MvPolynomial Coeff ℤ) :
    IsIntegralModularForm 0 f ↔ (cobarComplex.d 0 1).hom f = 0 := by
  rw [isIntegralModularForm_iff_weightedCobarComplex_d_zero_one_hom_apply_eq_zero, Nat.cast_zero,
    weightedCobarComplex_zero_d]
  -- The two sides differ only in spelling the cochains of `cobarComplex`.
  exact Iff.rfl

end WeierstrassCurve
