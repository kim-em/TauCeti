/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Tower
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Automorphism
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
public import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model
public import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Automorphisms of elliptic function fields

Let $`F / k` be an elliptic function field: genus one, a divisor of degree one, and exact constant
field $`k`. Its degree-zero divisor class group $`\operatorname{Cl}^0(F)` is infinite exactly when
there are infinitely many places of degree one
({name}`TauCeti.IsEllipticFunctionField.infinite_degreeClass_ker_iff`), as happens over an
algebraically closed field ({name}`TauCeti.infinite_degreeClass_ker_of_genus_eq_one`).

Over a perfect constant field $`F` is the function field of an elliptic curve $`E`
({name}`TauCeti.IsEllipticFunctionField.exists_isWeierstrassCoordinates_isElliptic`). The
translations of $`E` by its points act faithfully on $`F`, form a normal subgroup of
$`\operatorname{Aut}(F / k)` of finite index, and the points of $`E` are the classes of
$`\operatorname{Cl}^0(F)` ({name}`WeierstrassCurve.Affine.normal_range_translationHom`,
{name}`WeierstrassCurve.Affine.finiteIndex_range_translationHom`,
{name}`WeierstrassCurve.Affine.pointEquivDegreeZeroDivisorClass`). Transporting these facts along
the identification of $`F` with the function field of $`E` shows that *$`\operatorname{Cl}^0(F)`
embeds into $`\operatorname{Aut}(F / k)` as a normal subgroup of finite index* (Stichtenoth,
Exercise 6.14), for any elliptic function field over a perfect field. The embedding attached to
Weierstrass coordinates moves each place $`Q` of degree one by the class it translates by: the
automorphism $`\sigma_c` attached to $`c \in \operatorname{Cl}^0(F)` satisfies
$`[Q - \sigma_c(Q)] = c`.

Consequently $`\operatorname{Aut}(F / k)` is infinite as soon as $`F` has infinitely many places of
degree one, in particular over an algebraically closed field. So the hypothesis $`g \ge 2` in the
finiteness of the automorphism group over an algebraically closed field
({name (scope := "TauCeti.FieldTheory.FunctionField.Automorphism.HigherGenus")}`TauCeti.finite_algEquiv_of_two_le_genus`)
cannot be weakened to $`g \ge 1`. The genus-zero counterpart is
{name (scope := "TauCeti.FieldTheory.RatFunc.Mobius")}`TauCeti.RatFunc.infinite_algEquiv`.

Although the full automorphism group can be infinite, the stabilizer of a rational place is
finite over a perfect constant field. More generally, an elliptic Weierstrass model suffices,
with no perfectness assumption: translations act freely on rational places, so a stabilizer
meets the finite-index translation subgroup trivially. Consequently a subgroup is finite exactly
when a rational place has finite orbit (Rosenlicht, §3, p. 5).

## Main definitions

* {forward}`TauCeti.Place.IsWeierstrassCoordinates.translationHom`: the translations (a monoid
  homomorphism from $`\operatorname{Cl}^0(F)` to $`\operatorname{Aut}(F / k)`) read through
  Weierstrass coordinates at a place of degree one.

## Main results

* {forward}`TauCeti.Place.IsWeierstrassCoordinates.translationHom_injective`,
  {forward}`TauCeti.Place.IsWeierstrassCoordinates.normal_range_translationHom` and
  {forward}`TauCeti.Place.IsWeierstrassCoordinates.finiteIndex_range_translationHom`: the
  translations act faithfully and form a normal subgroup of finite index.
* {forward}`TauCeti.Place.IsWeierstrassCoordinates.divisorClass_pointDifference_translationHom_smul`:
  the translation by $`c` moves a place $`Q` of degree one to the place $`\sigma_c(Q)` with
  $`[Q - \sigma_c(Q)] = c`.
* {forward}`TauCeti.Place.IsWeierstrassCoordinates.translationHom_smul_eq_self_iff`: only the
  identity translation fixes a place of degree one.
* {forward}`TauCeti.Place.IsWeierstrassCoordinates.finite_stabilizer`: an elliptic Weierstrass model
  implies finiteness of every rational-place stabilizer, even over imperfect constants.
* {forward}`TauCeti.Place.IsWeierstrassCoordinates.finite_iff_finite_orbit`: with an elliptic
  Weierstrass model, a subgroup is finite exactly when a rational place has finite orbit.
* {forward}`TauCeti.Place.finite_stabilizer_of_genus_eq_one`: over a perfect field, a rational-place
  stabilizer in a genus-one function field is finite.
* {forward}`TauCeti.Place.finite_iff_finite_orbit_of_genus_eq_one`: a subgroup is finite exactly
  when a rational place has finite orbit, over a perfect field in genus one.
* {forward}`TauCeti.IsEllipticFunctionField.exists_injective_monoidHom_degreeClass_ker`: over a
  perfect field, $`\operatorname{Cl}^0(F)` embeds into $`\operatorname{Aut}(F / k)` as a normal
  subgroup of finite index.
* {forward}`TauCeti.IsEllipticFunctionField.infinite_algEquiv`: over a perfect field, an elliptic
  function field with infinitely many places of degree one has infinitely many automorphisms.
* {forward}`TauCeti.infinite_algEquiv_of_genus_eq_one`: over an algebraically closed field, a
  function field of genus one has infinitely many automorphisms.

## References

* M. Rosenlicht, _Automorphisms of function fields_, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §3, p. 5: the genus-one place-stabilizer argument.
* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Proposition 6.1.7 and Exercise 6.14.
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], III.3 and III.10.
-/

public section

namespace TauCeti

open AlgebraicGeometry WeierstrassCurve _root_.MulAction

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### Translations -/

namespace Place.IsWeierstrassCoordinates

variable {P : Place k F} {W : WeierstrassCurve k} [W.IsElliptic] {x y : F}

/-- Weierstrass coordinates at a place of degree one identify the function field of the
Weierstrass model with {lean}`F`. -/
private noncomputable def functionFieldEquiv (hF : IsFunctionField k F) (hP : P.degree = 1)
    (h : P.IsWeierstrassCoordinates W x y) : W.toAffine.FunctionField ≃ₐ[k] F :=
  W.toAffine.functionFieldEquivOfAdjoinEqTop h.equation h.transcendental_x (h.adjoin_eq_top hF hP)

/-- The degree-zero divisor class group $`\operatorname{Cl}^0(F)` is the point group of the
Weierstrass model. -/
private noncomputable def degreeZeroClassGroupEquivPoint [DecidableEq k]
    (hF : IsFunctionField k F) (hP : P.degree = 1) (h : P.IsWeierstrassCoordinates W x y) :
    (Divisor.degreeClass hF).ker ≃+ W.toAffine.Point :=
  (Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl k)
    (functionFieldEquiv hF hP h).symm.toRingEquiv
      (functionFieldEquiv hF hP h).symm.toRingEquiv_algebraMap_of_tower hF
      W.toAffine.isFunctionField).trans W.toAffine.pointEquivDegreeZeroDivisorClass.symm

/-- The point attached to a class {lean}`c` has as its class the transport of {lean}`c` to the
model. -/
private theorem pointEquivDegreeZeroDivisorClass_degreeZeroClassGroupEquivPoint [DecidableEq k]
    (hF : IsFunctionField k F) (hP : P.degree = 1) (h : P.IsWeierstrassCoordinates W x y)
    (c : (Divisor.degreeClass hF).ker) :
    W.toAffine.pointEquivDegreeZeroDivisorClass (degreeZeroClassGroupEquivPoint hF hP h c) =
      Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl k)
        (functionFieldEquiv hF hP h).symm.toRingEquiv
        (functionFieldEquiv hF hP h).symm.toRingEquiv_algebraMap_of_tower hF
        W.toAffine.isFunctionField c := by
  simp [degreeZeroClassGroupEquivPoint]

/-- *The translations of an elliptic function field* (Stichtenoth, Exercise 6.14), read through
Weierstrass coordinates $`(x, y)` at a place {lean}`P` of degree one: the model identifies
$`\operatorname{Cl}^0(F)` with the points of the elliptic curve {lean}`W`, and a point goes to the
pullback of functions along the translation by that point, transported to {lean}`F`.

The automorphism attached to a class $`c` moves every place $`Q` of degree one so that
$`[Q - \sigma_c(Q)] = c`
({forward}`TauCeti.Place.IsWeierstrassCoordinates.divisorClass_pointDifference_translationHom_smul`).
-/
noncomputable def translationHom [DecidableEq k] (hF : IsFunctionField k F) (hP : P.degree = 1)
    (h : P.IsWeierstrassCoordinates W x y) :
    Multiplicative (Divisor.degreeClass hF).ker →* (F ≃ₐ[k] F) :=
  (AlgEquiv.autCongr (functionFieldEquiv hF hP h)).toMonoidHom.comp
    ((Affine.translationHom W.toAffine).comp (AddEquiv.toMultiplicative
      ((degreeZeroClassGroupEquivPoint hF hP h).trans
        (Affine.Point.equivBaseChangeSelf W.toAffine))).toMonoidHom)

variable [DecidableEq k] (hF : IsFunctionField k F) (hP : P.degree = 1)
  (h : P.IsWeierstrassCoordinates W x y)

/-- The unfolding of {name}`translationHom`: the class {lean}`c` acts through the translation by its
point, transported to {lean}`F`. -/
private theorem translationHom_apply (c : Multiplicative (Divisor.degreeClass hF).ker) :
    h.translationHom hF hP c = AlgEquiv.autCongr (functionFieldEquiv hF hP h)
      (Affine.translation W.toAffine (Affine.Point.equivBaseChangeSelf W.toAffine
        (degreeZeroClassGroupEquivPoint hF hP h (Multiplicative.toAdd c)))) := by
  simp [translationHom, Affine.translationHom_apply]

/-- The translations of an elliptic function field act faithfully. -/
theorem translationHom_injective : Function.Injective (h.translationHom hF hP) :=
  (AlgEquiv.autCongr _).injective.comp
    ((Affine.translationHom_injective W.toAffine).comp (AddEquiv.toMultiplicative _).injective)

/-- The range of {name}`translationHom` is the image of the translations of the Weierstrass model.
-/
private theorem range_translationHom :
    (h.translationHom hF hP).range =
      (Affine.translationHom W.toAffine).range.map
        (AlgEquiv.autCongr (functionFieldEquiv hF hP h)).toMonoidHom := by
  rw [translationHom, MonoidHom.range_comp, MonoidHom.range_comp,
    MonoidHom.range_eq_top_of_surjective _ (AddEquiv.toMultiplicative _).surjective,
    ← MonoidHom.range_eq_map]

/-- The translations of an elliptic function field form a normal subgroup of
$`\operatorname{Aut}(F / k)`. -/
theorem normal_range_translationHom : (h.translationHom hF hP).range.Normal := by
  rw [range_translationHom]
  exact (Affine.normal_range_translationHom W.toAffine).map _ (AlgEquiv.autCongr _).surjective

/-- The translations of an elliptic function field have finite index in
$`\operatorname{Aut}(F / k)`. -/
theorem finiteIndex_range_translationHom : (h.translationHom hF hP).range.FiniteIndex := by
  rw [range_translationHom]
  exact .map_of_surjective _ (AlgEquiv.autCongr _).surjective

/-- *A translation moves each place of degree one by its class*: the automorphism attached to
$`c \in \operatorname{Cl}^0(F)` sends a place {lean}`Q` of degree one to the place $`\sigma_c(Q)`
with $`[Q - \sigma_c(Q)] = c`. In genus one a place of degree one is determined by this class
({name}`TauCeti.Place.eq_of_linearlyEquivalent_ofPoint_of_genus_pos`), so the action on the places
of degree one depends on {lean}`c` only, not on the Weierstrass coordinates. -/
theorem divisorClass_pointDifference_translationHom_smul
    (c : Multiplicative (Divisor.degreeClass hF).ker) {Q : Place k F} (hQ : Q.degree = 1) :
    (Place.orderSystem hF).divisorClass
        (WeilDivisor.pointDifference Q (h.translationHom hF hP c • Q)) =
      ((Multiplicative.toAdd c : (Divisor.degreeClass hF).ker) :
        (Place.orderSystem hF).ClassGroup) := by
  set e := functionFieldEquiv hF hP h
  set T := Place.equivOfRingEquiv (RingEquiv.refl k) e.symm.toRingEquiv
    e.symm.toRingEquiv_algebraMap_of_tower
  set Pt := degreeZeroClassGroupEquivPoint hF hP h (Multiplicative.toAdd c) with hPt
  -- `Q` is the transport of the place of a point `R` of the model
  set R := (W.toAffine.pointEquivDegreeOnePlace).symm
    ⟨T Q, (Place.degree_equivOfRingEquiv _ _ _ Q).trans hQ⟩
  have hR : (W.toAffine.pointEquivDegreeOnePlace R).val = T Q := by
    rw [Equiv.apply_symm_apply]
  have hσ : T (h.translationHom hF hP c • Q) =
      (W.toAffine.pointEquivDegreeOnePlace (R - Pt)).val := by
    rw [translationHom_apply, Place.equivOfRingEquiv_autCongr_smul, ← hR]
    exact Affine.translation_smul_pointEquivDegreeOnePlace W.toAffine Pt R
  -- compare both sides in the class group of the model
  apply (Divisor.classGroupEquivOfRingEquiv (RingEquiv.refl k) e.symm.toRingEquiv
    e.symm.toRingEquiv_algebraMap_of_tower hF W.toAffine.isFunctionField).injective
  -- the class of `Pt = R - (R - Pt)` is the class of `(R) - (R - Pt)` on the model
  rw [Divisor.classGroupEquivOfRingEquiv_divisorClass,
    ← Divisor.coe_degreeZeroClassGroupEquivOfRingEquiv_apply,
    ← pointEquivDegreeZeroDivisorClass_degreeZeroClassGroupEquivPoint, ← hPt, ← sub_sub_cancel R Pt,
    Affine.val_pointEquivDegreeZeroDivisorClass_sub, ← hσ, hR]
  simp only [T, WeilDivisor.pointDifference, map_sub, WeilDivisor.domCongr_ofPoint]

/-- A translation of an elliptic function field fixes a rational place exactly when its
degree-zero divisor class is zero, written multiplicatively as $`1`. -/
@[simp]
theorem translationHom_smul_eq_self_iff {Q : Place k F} (hQ : Q.degree = 1)
    (c : Multiplicative (Divisor.degreeClass hF).ker) :
    h.translationHom hF hP c • Q = Q ↔ c = 1 := by
  constructor
  · intro hc
    have heq := h.divisorClass_pointDifference_translationHom_smul hF hP c hQ
    rw [hc, WeilDivisor.pointDifference_self, map_zero] at heq
    refine toAdd_eq_zero.mp (Subtype.ext ?_)
    rw [← heq, ZeroMemClass.coe_zero]
  · rintro rfl
    simp

omit [DecidableEq k] in
/-- For a function field with an elliptic Weierstrass model, the stabilizer of every rational
place is finite, even over an imperfect constant field. -/
theorem finite_stabilizer (h : P.IsWeierstrassCoordinates W x y)
    (hF : IsFunctionField k F) (hP : P.degree = 1)
    {Q : Place k F} (hQ : Q.degree = 1) : Finite (stabilizer (F ≃ₐ[k] F) Q) := by
  classical
  let S := stabilizer (F ≃ₐ[k] F) Q
  let T := (h.translationHom hF hP).range
  have : T.FiniteIndex := h.finiteIndex_range_translationHom hF hP
  have hbot : T.comap S.subtype = ⊥ := by
    rw [Subgroup.comap_subtype, Subgroup.subgroupOf_eq_bot, Subgroup.disjoint_def]
    intro σ hσT hσ
    obtain ⟨c, rfl⟩ := MonoidHom.mem_range.mp hσT
    rw [(h.translationHom_smul_eq_self_iff hF hP hQ c).mp (mem_stabilizer_iff.mp hσ), map_one]
  have : (T.comap S.subtype).FiniteIndex := inferInstance
  rw [hbot] at this
  exact Subgroup.finiteIndex_bot_iff.mp this

omit [DecidableEq k] in
/-- For a function field with an elliptic Weierstrass model, a subgroup of automorphisms is finite
exactly when the orbit of a rational place is finite, even over an imperfect constant field. -/
theorem finite_iff_finite_orbit (h : P.IsWeierstrassCoordinates W x y)
    (hF : IsFunctionField k F) (hP : P.degree = 1) {Q : Place k F} (hQ : Q.degree = 1)
    (H : Subgroup (F ≃ₐ[k] F)) : Finite H ↔ (orbit H Q).Finite := by
  have := h.finite_stabilizer hF hP hQ
  exact H.finite_iff_finite_orbit_of_finite_stabilizer

end Place.IsWeierstrassCoordinates

/-- *The translations of an elliptic function field* (Stichtenoth, Exercise 6.14): over a perfect
field, the degree-zero divisor class group $`\operatorname{Cl}^0(F)` of an elliptic function field
with exact constants embeds into $`\operatorname{Aut}(F / k)` as a normal subgroup of finite index.

The embedding is {name}`TauCeti.Place.IsWeierstrassCoordinates.translationHom` for a Weierstrass
model of {lean}`F`. -/
theorem IsEllipticFunctionField.exists_injective_monoidHom_degreeClass_ker [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (he : IsEllipticFunctionField k F) :
    ∃ φ : Multiplicative (Divisor.degreeClass hF).ker →* (F ≃ₐ[k] F),
      Function.Injective φ ∧ φ.range.Normal ∧ φ.range.FiniteIndex := by
  classical
  obtain ⟨P, W, x, y, hP, hW, h⟩ := he.exists_isWeierstrassCoordinates_isElliptic hF hex
  exact ⟨h.translationHom hF hP, h.translationHom_injective hF hP,
    h.normal_range_translationHom hF hP, h.finiteIndex_range_translationHom hF hP⟩

/-- *An elliptic function field with infinitely many places of degree one has infinitely many
automorphisms*, over a perfect field: the group $`\operatorname{Cl}^0(F)` of translations is then
infinite. -/
theorem IsEllipticFunctionField.infinite_algEquiv [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (he : IsEllipticFunctionField k F)
    (hinf : {P : Place k F | P.degree = 1}.Infinite) : Infinite (F ≃ₐ[k] F) := by
  obtain ⟨φ, hφ, -⟩ := he.exists_injective_monoidHom_degreeClass_ker hF hex
  have := (he.infinite_degreeClass_ker_iff hF hex).mpr hinf
  exact Infinite.of_injective φ hφ

/-- *Over an algebraically closed field, a function field of genus one has infinitely many
automorphisms*: the translations by the points of its elliptic curve. So the genus hypothesis of
{name (scope := "TauCeti.FieldTheory.FunctionField.Automorphism.HigherGenus")}`TauCeti.finite_algEquiv_of_two_le_genus`
cannot be weakened to genus one. -/
theorem infinite_algEquiv_of_genus_eq_one [IsAlgClosed k] (hF : IsFunctionField k F)
    (hg : genus k F = 1) : Infinite (F ≃ₐ[k] F) :=
  (isEllipticFunctionField_of_genus_eq_one hF hg).infinite_algEquiv hF
    isIntegrallyClosedIn_of_isAlgClosed (Place.infinite_setOf_degree_eq_one hF)

namespace Place

/-- The subgroup fixing a rational place of a genus-one function field over a perfect field is
finite. The rational place already implies exactness of the constants. -/
theorem finite_stabilizer_of_genus_eq_one [PerfectField k] (P : Place k F)
    (hF : IsFunctionField k F) (hg : genus k F = 1) (hP : P.degree = 1) :
    Finite (stabilizer (F ≃ₐ[k] F) P) := by
  obtain ⟨W, x, y, hW, h⟩ := P.exists_isWeierstrassCoordinates_isElliptic_of_genus_eq_one
    hF (P.isIntegrallyClosedIn_of_degree_eq_one hP) hg hP
  exact h.finite_stabilizer hF hP hP

/-- A subgroup of automorphisms of a genus-one function field over a perfect field is finite
exactly when the orbit of a rational place is finite. -/
theorem finite_iff_finite_orbit_of_genus_eq_one [PerfectField k] (P : Place k F)
    (hF : IsFunctionField k F) (hg : genus k F = 1) (hP : P.degree = 1)
    (H : Subgroup (F ≃ₐ[k] F)) : Finite H ↔ (orbit H P).Finite := by
  have := P.finite_stabilizer_of_genus_eq_one hF hg hP
  exact H.finite_iff_finite_orbit_of_finite_stabilizer

end Place

end TauCeti
