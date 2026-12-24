/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Filtration
public import TauCeti.FieldTheory.FunctionField.Place.Map
public import TauCeti.RingTheory.Valuation.Discrete.Normalize
-- Proof-only: modules over a field are torsion-free.
import Mathlib.Algebra.Module.Torsion.Field
-- Proof-only: nontriviality survives restriction along an algebraic extension.
import TauCeti.RingTheory.Valuation.NontrivialComap
-- Proof-only: a surjective valuation is nontrivial.
import TauCeti.RingTheory.Valuation.Surjective
import scripts.DocRoles

set_option doc.verso true

/-!
# Extensions of places: restriction, the ramification index, and the local model

Let $`F' / k'` be a field extension lying over $`F / k`, with $`F'` algebraic over $`F`. Restricting
the valuation of a place $`P'` of $`F' / k'` to $`F` gives a valuation of $`F` that is trivial on
the constants and — because $`F'` is algebraic over $`F`, so that a valuation ring of $`F'`
containing $`F` would be all of $`F'` — nontrivial. Normalizing it produces a place $`P` =
{forward}`TauCeti.Place.restrict` $`k` $`F` applied to $`P'` of $`F / k`, the place of $`F` that
$`P'` _lies over_, and the index divided out in the normalization is the *ramification index*
$`e(P' \mid P)`.

The constant field may grow along with $`F`: if $`k'` is integral over $`k` then a valuation of
$`F'` is trivial on $`k` exactly when it is trivial on $`k'`, so the places of $`F' / k` and of
$`F' / k'` are literally the same objects. That is {forward}`TauCeti.Place.constantsEquiv`, which
lets a place of $`F' / k'` be produced from data that only sees the smaller constant field $`k`.

The file also records the action of the valuation ring $`\mathcal{O}_P` of a place $`P` of $`F / k`
on any $`F`-algebra $`F'`, through $`F`. That action is not a global instance — for $`F' = F` it
would compete with the action of a valuation subring on its own field — so it, and the scalar tower
it sits in, are provided to be reinstalled by consumers with
{lit}`attribute [local instance 10]`. For a finite extension, it also records the standard local
integral-closure model $`\mathcal{O}_P \subseteq \mathcal{O}'_P`: $`F'` is the fraction
field and the localization of $`\mathcal{O}'_P` at $`(\mathcal{O}_P)^0`; for a separable
extension, $`\mathcal{O}'_P` is Dedekind and module-finite over $`\mathcal{O}_P`, and separability
transports to the canonical fraction fields used by Mathlib's different API.

The induced extension of residue fields and the relative degree $`f(P' \mid P)` live in
{module -checked}`TauCeti.FieldTheory.FunctionField.Place.Extension.ResidueField`, and linear
independence at a place together with the single-place bound
$`e(P' \mid P) \cdot f(P' \mid P) \le [F' : F]` live in
{module -checked}`TauCeti.FieldTheory.FunctionField.Place.Extension.Independence`.

## Main definitions

* {forward}`TauCeti.Place.constantsEquiv`: the places of $`F' / k` are the places of $`F' / k'`, for
  $`k'` integral over $`k`; enlarging the constants by an algebraic extension changes nothing.
* {forward}`TauCeti.Place.algebraIntegersExtension` and
  {forward}`TauCeti.Place.isScalarTowerIntegersExtension`: the action of the valuation ring of a
  place of $`F / k` on an $`F`-algebra $`F'`, to be installed with
  {lit}`attribute [local instance 10]`.
* {forward}`TauCeti.Place.restrict`: the place of $`F / k` that a place of $`F' / k'` lies over.
* {forward}`TauCeti.Place.ramificationIdx`: the ramification index $`e(P' \mid P)`.
* {forward}`TauCeti.Place.ramificationIdxIn`: the ramification index of a place $`P` of the base in
  an algebraic extension, computed at an arbitrary chosen place above $`P` and zero when there is
  none. Without the Galois hypothesis the places above $`P` need not share one ramification index;
  in a finite Galois extension they do
  ({name (scope := "TauCeti.FieldTheory.FunctionField.Place.Extension.Galois")}`TauCeti.Place.ramificationIdxIn_eq_ramificationIdx`).

## Main results

* {forward}`TauCeti.Place.ord_algebraMap_restrict`: the defining property
  $`\operatorname{ord}_{P'} = e \cdot \operatorname{ord}_P` on $`F`,
  {forward}`TauCeti.Place.ramificationIdx_pos_and_ord_algebraMap_eq_of_integers_comap_eq` and
  {forward}`TauCeti.Place.ord_smul_of_integers_comap_eq` for the order scaling and
  $`\operatorname{ord}_{Q'} (c \cdot z) = e(Q' \mid Q) \cdot \operatorname{ord}_Q c + \operatorname{ord}_{Q'} z`
  (for $`c \ne 0` in $`F` and $`z \ne 0` in $`F'`) at any contracting place without assuming
  $`F' / F` integral or compatible constants, and {forward}`TauCeti.Place.ord_smul_of_restrict_eq`
  for the restriction case.
* {forward}`TauCeti.Place.ramificationIdx_eq_of_ringEquiv`: the ramification index is unchanged when
  the field below is replaced by an isomorphic copy with the same image in $`F'`.
* {forward}`TauCeti.Place.ramificationIdx_pos`: $`0 < e(P' \mid P)`.
* {forward}`TauCeti.Place.integers_comap_restrict`: the valuation ring of $`P'` contracts along
  $`F \to F'` to the valuation ring of {forward}`TauCeti.Place.restrict` $`k` $`F` applied to $`P'`.
* {forward}`TauCeti.Place.restrict_eq_iff_integers_le`,
  {forward}`TauCeti.Place.restrict_eq_iff_forall_ord_pos` and
  {forward}`TauCeti.Place.restrict_eq_iff_exists_ord_eq`: the three characterizations of
  $`P' \mid P` (Stichtenoth, Proposition 3.1.4), by the containment of valuation rings, by the
  containment of maximal ideals, and by the scaling of the order functions. Together with
  {forward}`TauCeti.Place.restrict` they say that every place of $`F'` lies over exactly one place
  of $`F`.
* {forward}`TauCeti.Place.restrict_eq_iff_isEquiv_comap`: $`P' \mid P` exactly when the restricted
  valuation is equivalent to that of $`P`.
* {forward}`TauCeti.Place.restrict_map_restrictScalars`: transport along an isomorphism over $`F`
  preserves the place below.
* {forward}`TauCeti.Place.restrict_self` and {forward}`TauCeti.Place.ramificationIdx_self`: along
  the identity extension, a place restricts to itself with ramification index $`1`.
* {forward}`TauCeti.Place.isFractionRing_integralClosure`,
  {forward}`TauCeti.Place.isLocalization_integralClosure`,
  {forward}`TauCeti.Place.isDedekindDomain_integralClosure`,
  {forward}`TauCeti.Place.moduleFinite_integralClosure`, and
  {forward}`TauCeti.Place.isSeparable_fractionRing_integralClosure`: the fraction-field,
  localization, Dedekind, finiteness, and separability properties of the local integral closure
  $`\mathcal{O}'_P`.
* {forward}`TauCeti.Place.isIntegral_algebraMap_iff_mem_integers`: the local integral closure
  $`\mathcal{O}'_P` contracts to $`\mathcal{O}_P`.
* {forward}`TauCeti.Place.algebraMap_mem_integralClosure` and
  {forward}`TauCeti.Place.algebraConstantsIntegralClosure`: for $`k' / k` integral, the constants
  $`k'` lie in $`\mathcal{O}'_P`, which makes $`\mathcal{O}'_P` a $`k'`-algebra.

## References

* H. Stichtenoth, _Algebraic Function Fields and Codes_, 2nd ed., GTM 254, Springer, 2009,
  Section III.1.
-/

public section

open IsDedekindDomain

open scoped WithZero
open scoped nonZeroDivisors

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace TauCeti

namespace Place

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Algebra k F]

section LocalModel

variable (F') (P : Place k F)

section

variable [Semiring F'] [Algebra F F']

/-- *The valuation ring of a place of $`F / k` acts on any {lean}`F`-algebra {lean}`F'`*, through
{lean}`F`.

This is not a global instance: for $`F' = F` it would compete with the action of a valuation subring
on its own field. Install it, together with {forward}`TauCeti.Place.isScalarTowerIntegersExtension`,
with {lit}`attribute [local instance 10]` in any file that works with the local model of the
extension at {lean}`P` — at low priority, so that the case $`F' = F` still resolves to the
valuation subring's own action, as the fraction-field instances expect. -/
@[instance_reducible]
noncomputable def algebraIntegersExtension : Algebra (P.integers) F' :=
  Algebra.compHom F' (algebraMap (P.integers) F)

attribute [local instance 10] algebraIntegersExtension

/-- The action of {name}`TauCeti.Place.algebraIntegersExtension` on {lean}`F'` factors through
{lean}`F`. -/
theorem isScalarTowerIntegersExtension : IsScalarTower (P.integers) F F' :=
  .of_compHom (P.integers) F F'

attribute [local instance 10] isScalarTowerIntegersExtension

/-- An {lean}`F`-algebra is torsion-free over the valuation ring of a place of $`F / k`. -/
instance isTorsionFree_integersExtension : Module.IsTorsionFree (P.integers) F' :=
  Module.IsTorsionFree.trans F

theorem algebraMap_integersExtension_injective [Nontrivial F'] :
    Function.Injective (algebraMap (P.integers) F') := by
  rw [IsScalarTower.algebraMap_eq (P.integers) F F', RingHom.coe_comp]
  exact (algebraMap F F').injective.comp (FaithfulSMul.algebraMap_injective (P.integers) F)

end

variable [Ring F'] [Algebra F F'] [Nontrivial F']

attribute [local instance 10] algebraIntegersExtension isScalarTowerIntegersExtension

/-- *Integrality of functions of {lean}`F` is reflected by a nontrivial ring algebra {lean}`F'`*:
the image of a function of {lean}`F` is integral over $`\mathcal{O}_P` exactly when it is regular at
{lean}`P`. In particular, the local integral closure in a field extension contracts to
$`\mathcal{O}_P`. -/
@[simp]
theorem isIntegral_algebraMap_iff_mem_integers {x : F} :
    IsIntegral ↥P.integers (algebraMap F F' x) ↔ x ∈ P.integers :=
  (isIntegral_algHom_iff (IsScalarTower.toAlgHom ↥P.integers F F')
      (algebraMap F F').injective (x := x)).trans
    ⟨fun hx ↦ P.mem_integers_of_isIntegral (fun r ↦ r.property) hx,
      fun hx ↦ isIntegral_algebraMap (x := (⟨x, hx⟩ : P.integers))⟩

end LocalModel

variable [Field k'] [Field F']
variable [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

section LocalIntegralClosure

variable (F') (P : Place k F)

attribute [local instance 10] algebraIntegersExtension isScalarTowerIntegersExtension

variable [FiniteDimensional F F']

omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
/-- The local model $`\mathcal{O}'_P` — the integral closure of $`\mathcal{O}_P` in {lean}`F'` — has
fraction field {lean}`F'`. -/
instance isFractionRing_integralClosure :
    IsFractionRing (integralClosure (P.integers) F') F' :=
  IsIntegralClosure.isFractionRing_of_finite_extension (P.integers) F F' _

omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
/-- More precisely, {lean}`F'` is the localization of the local model $`\mathcal{O}'_P` at the
nonzero divisors of $`\mathcal{O}_P`. -/
theorem isLocalization_integralClosure :
    IsLocalization
      (Algebra.algebraMapSubmonoid (integralClosure (P.integers) F') (P.integers)⁰) F' :=
  IsIntegralClosure.isLocalization (P.integers) F F' _

variable [Algebra.IsSeparable F F']

omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
/-- The local model $`\mathcal{O}'_P` is a Dedekind domain. -/
instance isDedekindDomain_integralClosure :
    IsDedekindDomain (integralClosure (P.integers) F') :=
  integralClosure.isDedekindDomain (A := P.integers) (K := F) (L := F')

omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
/-- The local model $`\mathcal{O}'_P` is module-finite over $`\mathcal{O}_P`. -/
instance moduleFinite_integralClosure :
    Module.Finite (P.integers) (integralClosure (P.integers) F') :=
  IsIntegralClosure.finite (A := P.integers) (K := F) (L := F') _

omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
/-- Separability of $`F' / F`, transported to the canonical fraction fields used by the
integral-closure API. -/
instance isSeparable_fractionRing_integralClosure :
    Algebra.IsSeparable (FractionRing (P.integers))
      (FractionRing (integralClosure (P.integers) F')) := by
  refine Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv (P.integers) F).symm.toRingEquiv
    (FractionRing.algEquiv (integralClosure (P.integers) F') F').symm.toRingEquiv ?_
  apply IsLocalization.ringHom_ext (P.integers)⁰
  ext a
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv,
    AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  rw [IsScalarTower.algebraMap_apply (P.integers) (integralClosure (P.integers) F') F',
    AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

end LocalIntegralClosure

section IntegralConstants

variable (P : Place k F) [Algebra.IsIntegral k k']

attribute [local instance 10] algebraIntegersExtension isScalarTowerIntegersExtension

/-- *The constants {lean}`k'` lie in the local model* $`\mathcal{O}'_P`, the integral closure of
$`\mathcal{O}_P` in {lean}`F'`: they are integral over $`k \subseteq \mathcal{O}_P`. -/
theorem algebraMap_mem_integralClosure (c : k') :
    algebraMap k' F' c ∈ integralClosure P.integers F' :=
  -- The scalar tower `k → 𝒪_P → F'` under `TauCeti.Place.algebraIntegersExtension`.
  have : IsScalarTower k P.integers F' := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply P.integers F F',
      ← IsScalarTower.algebraMap_apply k P.integers F, ← IsScalarTower.algebraMap_apply k F F']
  (IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := k) c)).tower_top

/-- The constants {lean}`k'` act on the local model $`\mathcal{O}'_P`, through {lean}`F'`.

This is not a global instance. Install it where the {lean}`k'`-structure of $`\mathcal{O}'_P` is
needed, together with {forward}`TauCeti.Place.isScalarTower_constants_integralClosure`. -/
@[instance_reducible]
noncomputable def algebraConstantsIntegralClosure :
    Algebra k' (integralClosure P.integers F') :=
  ((algebraMap k' F').codRestrict _ (algebraMap_mem_integralClosure P)).toAlgebra

/-- The action {name}`TauCeti.Place.algebraConstantsIntegralClosure` of {lean}`k'` on
$`\mathcal{O}'_P` is compatible with the inclusion into {lean}`F'`. -/
theorem isScalarTower_constants_integralClosure :
    letI := algebraConstantsIntegralClosure (k' := k') (F' := F') P
    IsScalarTower k' (integralClosure P.integers F') F' :=
  letI := algebraConstantsIntegralClosure (k' := k') (F' := F') P
  .of_algebraMap_eq fun _ ↦ by
    rw [Subalgebra.algebraMap_apply, RingHom.algebraMap_toAlgebra, RingHom.codRestrict_apply]

end IntegralConstants

section Constants

variable (k k' F') [Algebra.IsIntegral k k']

/-- *Enlarging an algebraic constant field does not change the places*: a valuation of {lean}`F'` is
trivial on {lean}`k` exactly when it is trivial on {lean}`k'`, because every nonzero element of
{lean}`k'` is algebraic over {lean}`k` and every nonzero element of {lean}`k` is one of {lean}`k'`.
So the places of $`F' / k` and the places of $`F' / k'` are the same, with the same valuations. -/
def constantsEquiv : Place k F' ≃ Place k' F' where
  toFun Q :=
    { valuation := Q.valuation
      valuation_surjective := Q.valuation_surjective
      isTrivialOn := ⟨fun c hc ↦ Q.valuation_eq_one_of_isAlgebraic
        (IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := k) c)).isAlgebraic
        fun h ↦ hc ((algebraMap k' F').injective (by rw [h, map_zero]))⟩ }
  invFun Q :=
    { valuation := Q.valuation
      valuation_surjective := Q.valuation_surjective
      isTrivialOn := ⟨fun c hc ↦ by
        rw [IsScalarTower.algebraMap_apply k k' F']
        exact Q.isTrivialOn.eq_one _ fun h ↦
          hc ((algebraMap k k').injective (by rw [h, map_zero]))⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

variable {k k' F'}

@[simp]
theorem valuation_constantsEquiv (Q : Place k F') :
    (constantsEquiv k k' F' Q).valuation = Q.valuation := (rfl)

@[simp]
theorem valuation_constantsEquiv_symm (Q : Place k' F') :
    ((constantsEquiv k k' F').symm Q).valuation = Q.valuation := (rfl)

@[simp]
theorem integers_constantsEquiv (Q : Place k F') :
    (constantsEquiv k k' F' Q).integers = Q.integers :=
  SetLike.ext fun x ↦ by rw [mem_integers_iff, mem_integers_iff, valuation_constantsEquiv]

@[simp]
theorem integers_constantsEquiv_symm (Q : Place k' F') :
    ((constantsEquiv k k' F').symm Q).integers = Q.integers :=
  SetLike.ext fun x ↦ by rw [mem_integers_iff, mem_integers_iff, valuation_constantsEquiv_symm]

end Constants

section Restrict

variable (k F) (P' : Place k' F')

/-- The valuation of {lean}`P'` restricted to {lean}`F` is nontrivial: an algebraic extension of a
field contained in a valuation ring is contained in that valuation ring, so a place of {lean}`F'`
trivial on {lean}`F` would have all of {lean}`F'` as its valuation ring. -/
private theorem ordIndex_comap_ne_zero [Algebra.IsIntegral F F'] :
    Valuation.ordIndex (P'.valuation.comap (algebraMap F F')) ≠ 0 :=
  haveI := Valuation.isNontrivial_of_surjective P'.valuation_surjective
  haveI := Valuation.isNontrivial_comap_algebraMap (K := F) P'.valuation
  Valuation.ordIndex_ne_zero_of_isNontrivial _

variable [Algebra.IsIntegral F F']

/-- *The place of $`F / k` that a place of $`F' / k'` lies over*: the normalization of the
restriction of its valuation to {lean}`F` (Stichtenoth, Definition 3.1.2). Every place of {lean}`F'`
lies over exactly one place of {lean}`F`; which place is characterized in
{forward}`TauCeti.Place.restrict_eq_iff_integers_le`. -/
noncomputable def restrict : Place k F where
  valuation := (P'.valuation.comap (algebraMap F F')).normalization
  valuation_surjective :=
    Valuation.normalization_surjective _ (ordIndex_comap_ne_zero F P')
  isTrivialOn := by
    have : P'.valuation.IsTrivialOn k := ⟨fun c hc ↦ by
      rw [IsScalarTower.algebraMap_apply k k' F']
      exact P'.isTrivialOn.eq_one _ ((map_ne_zero (algebraMap k k')).mpr hc)⟩
    have : (P'.valuation.comap (algebraMap F F')).IsTrivialOn k :=
      Valuation.IsTrivialOn.comap P'.valuation (IsScalarTower.toAlgHom k F F')
    exact Valuation.IsTrivialOn.normalization _

/-- *The ramification index* $`e(P' \mid P)` of a place {lean}`P'` of $`F' / k'` over the place $`P`
of $`F / k` it lies over: the factor by which the order function at {lean}`P'` scales the order
function at $`P` (Stichtenoth, Definition 3.1.5). -/
noncomputable def ramificationIdx : ℕ :=
  Valuation.ordIndex (P'.valuation.comap (algebraMap F F'))

omit [Algebra.IsIntegral F F'] in
/-- The ramification index is the order index of the restricted valuation. -/
lemma ramificationIdx_def :
    ramificationIdx F P' = Valuation.ordIndex (P'.valuation.comap (algebraMap F F')) := by
  rw [ramificationIdx]

omit [Algebra.IsIntegral F F'] in
/-- *The ramification index does not depend on how the field below is presented*: if
{lean}`σ : F₀ ≃+* F` is compatible with the two maps into {lean}`F'`, then {lean}`P'` has the same
ramification index over {lean}`F₀` as over {lean}`F`. -/
theorem ramificationIdx_eq_of_ringEquiv {F₀ : Type*} [Field F₀] [Algebra F₀ F'] (σ : F₀ ≃+* F)
    (hσ : ∀ c, algebraMap F F' (σ c) = algebraMap F₀ F' c) :
    ramificationIdx F₀ P' = ramificationIdx F P' := by
  have h : algebraMap F₀ F' = (algebraMap F F').comp σ.toRingHom :=
    RingHom.ext fun c ↦ (hσ c).symm
  rw [ramificationIdx_def, ramificationIdx_def, h, Valuation.comap_comp,
    Valuation.ordIndex_comap_of_surjective _ σ.surjective]

/-- The ramification index of a restricted place is positive. -/
theorem ramificationIdx_pos : 0 < ramificationIdx F P' :=
  Nat.pos_of_ne_zero (ordIndex_comap_ne_zero F P')

private theorem valuation_restrict :
    (P'.restrict k F).valuation = (P'.valuation.comap (algebraMap F F')).normalization := (rfl)

/-- *The defining property of the ramification index* (Stichtenoth, Definition 3.1.5): on {lean}`F`
the order function at {lean}`P'` is $`e(P' \mid P)` times the order function at $`P`. -/
theorem ord_algebraMap_restrict (f : F) :
    P'.ord (algebraMap F F' f) = ramificationIdx F P' * (P'.restrict k F).ord f := by
  simpa only [Valuation.ord_comap, ← valuation_restrict k F P', ord_valuation,
    ramificationIdx_def, mul_comm] using
    (Valuation.ord_normalization_mul_ordIndex (P'.valuation.comap (algebraMap F F')) f).symm

variable {k F} in
omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
  [Algebra.IsIntegral F F'] in
/-- A place {lean}`Q'` of $`F' / k'` whose valuation ring contracts to that of a place {lean}`Q` of
$`F / k` has positive ramification index over {lean}`F` scaling {lean}`Q.ord`, with no integrality
assumption on $`F' / F`. -/
theorem ramificationIdx_pos_and_ord_algebraMap_eq_of_integers_comap_eq
    {Q : Place k F} {Q' : Place k' F'} (hQ' : Q'.integers.comap (algebraMap F F') = Q.integers) :
    0 < Q'.ramificationIdx F ∧
      ∀ f : F, Q'.ord (algebraMap F F' f) = Q'.ramificationIdx F * Q.ord f := by
  set w := Q'.valuation.comap (algebraMap F F')
  have hw : w.IsEquiv Q.valuation := (Valuation.isEquiv_iff_valuationSubring _ _).mpr <| by
    ext f; rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, ← Q'.mem_integers_iff,
      ← ValuationSubring.mem_comap, hQ', Q.mem_integers_iff, Valuation.mem_valuationSubring_iff]
  obtain ⟨t, ht⟩ := Q.ord_surjective 1
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hwt : w t < 1 := (Valuation.isEquiv_iff_val_lt_one.mp hw).mpr
    (by rw [Q.valuation_eq_exp_neg_ord ht0, ht]; simp)
  have : w.IsNontrivial := ⟨t, w.ne_zero_iff.mpr ht0, hwt.ne⟩
  have hpos : 0 < Valuation.ordIndex w :=
    Nat.pos_of_ne_zero (Valuation.ordIndex_ne_zero_of_isNontrivial w)
  have hkt : w.IsTrivialOn k :=
    ⟨fun c hc ↦ (Valuation.isEquiv_iff_val_eq_one.mp hw).mpr (Q.isTrivialOn.eq_one c hc)⟩
  let Q₀ : Place k F := ⟨w.normalization, Valuation.normalization_surjective w hpos.ne',
    Valuation.IsTrivialOn.normalization w⟩
  have hQ₀ : w.normalization = Q.valuation :=
    congrArg Place.valuation (eq_of_isEquiv ((Valuation.isEquiv_normalization w).trans hw) : Q₀ = Q)
  refine ⟨by rwa [ramificationIdx_def], fun f ↦ ?_⟩
  have hord := Valuation.ord_normalization_mul_ordIndex w f
  rw [hQ₀, Q.ord_valuation, mul_comm, ← ramificationIdx_def, Valuation.ord_comap,
    Q'.ord_valuation] at hord
  exact hord.symm

variable {k F} in
omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
  [Algebra.IsIntegral F F'] in
/-- The order of $`c \cdot z` at a place {lean}`Q'` of $`F' / k'` whose valuation ring contracts to
that of {lean}`Q` of $`F / k`, for nonzero $`c \in F` and nonzero $`z \in F'`, with no integrality
or constant-field compatibility assumption:
$`\operatorname{ord}_{Q'} (c \cdot z) = e(Q' \mid Q) \cdot \operatorname{ord}_Q c + \operatorname{ord}_{Q'} z`.
-/
theorem ord_smul_of_integers_comap_eq {Q : Place k F} {Q' : Place k' F'}
    (hQ' : Q'.integers.comap (algebraMap F F') = Q.integers) {c : F} (hc : c ≠ 0)
    {z : F'} (hz : z ≠ 0) :
    Q'.ord (c • z) = ramificationIdx F Q' * Q.ord c + Q'.ord z := by
  rw [Algebra.smul_def, Q'.ord_mul ((map_ne_zero _).mpr hc) hz,
    (ramificationIdx_pos_and_ord_algebraMap_eq_of_integers_comap_eq hQ').2 c]

/-- The order at {lean}`P'` of the term $`c y^i` of a polynomial evaluated at {lean}`y`, for
$`c \ne 0 \ne y`: $`e(P' \mid P) \cdot \operatorname{ord}_P c + i \cdot \operatorname{ord}_{P'} y`.
-/
theorem ord_algebraMap_mul_pow {y : F'} (hy0 : y ≠ 0) {c : F} (hc : c ≠ 0) (i : ℕ) :
    P'.ord (algebraMap F F' c * y ^ i) =
      ramificationIdx F P' * (P'.restrict k F).ord c + i * P'.ord y := by
  rw [P'.ord_mul (by simpa using hc) (pow_ne_zero i hy0), P'.ord_pow,
    ord_algebraMap_restrict k F P']

/-- A function of {lean}`F` has a zero at a place of {lean}`F'` exactly when it has a zero at the
restriction of that place, because the ramification index is a positive factor. -/
theorem ord_algebraMap_pos_iff (f : F) :
    0 < P'.ord (algebraMap F F' f) ↔ 0 < (P'.restrict k F).ord f := by
  have he : (0 : ℤ) < ramificationIdx F P' := mod_cast ramificationIdx_pos F P'
  rw [ord_algebraMap_restrict k F P' f]
  exact mul_pos_iff_of_pos_left he

/-- Restriction scales the multiplicative valuation by the ramification index. -/
theorem valuation_algebraMap_restrict (f : F) :
    P'.valuation (algebraMap F F' f) =
      (P'.restrict k F).valuation f ^ ramificationIdx F P' := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [(ramificationIdx_pos F P').ne']
  rw [P'.valuation_eq_exp_neg_ord ((map_ne_zero (algebraMap F F')).mpr hf),
    (P'.restrict k F).valuation_eq_exp_neg_ord hf, ord_algebraMap_restrict k F P' f,
    ← WithZero.exp_nsmul, Int.nsmul_eq_mul, mul_neg]

/-- An element of {lean}`F` is integral at the restriction exactly when it is integral at
{lean}`P'`. -/
theorem mem_integers_restrict_iff (f : F) :
    f ∈ (P'.restrict k F).integers ↔ algebraMap F F' f ∈ P'.integers := by
  rw [mem_integers_iff_ord_nonneg, mem_integers_iff_ord_nonneg, ord_algebraMap_restrict k F P' f]
  exact ⟨fun h ↦ mul_nonneg (by positivity) h,
    fun h ↦ nonneg_of_mul_nonneg_right h (by exact_mod_cast ramificationIdx_pos F P')⟩

/-- The valuation ring of {lean}`P'` contracts along $`F \to F'` to the valuation ring of its
restriction {lean}`P'.restrict k F`. -/
theorem integers_comap_restrict :
    P'.integers.comap (algebraMap F F') = (P'.restrict k F).integers :=
  SetLike.ext fun f ↦ (mem_integers_restrict_iff k F P' f).symm

variable {k F} in
/-- The order of $`c \cdot z` at a place {lean}`Q'` of $`F' / k'` over the place {lean}`Q` of
$`F / k`, for nonzero $`c \in F` and nonzero $`z \in F'`:
$`\operatorname{ord}_{Q'} (c \cdot z) = e(Q' \mid Q) \cdot \operatorname{ord}_Q c + \operatorname{ord}_{Q'} z`.
-/
theorem ord_smul_of_restrict_eq {Q : Place k F} {Q' : Place k' F'}
    (hQ' : Q'.restrict k F = Q) {c : F} (hc : c ≠ 0) {z : F'} (hz : z ≠ 0) :
    Q'.ord (c • z) = ramificationIdx F Q' * Q.ord c + Q'.ord z :=
  ord_smul_of_integers_comap_eq (hQ' ▸ integers_comap_restrict k F Q') hc hz


/-- *$`P' \mid P` by valuation rings* (Stichtenoth, Proposition 3.1.4): the place of $`F / k` that
{lean}`P'` lies over is the unique place whose valuation ring is carried into the valuation ring of
{lean}`P'`. -/
theorem restrict_eq_iff_integers_le (P : Place k F) :
    P'.restrict k F = P ↔ ∀ f ∈ P.integers, algebraMap F F' f ∈ P'.integers := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl f hf
    exact (mem_integers_restrict_iff k F P' f).mp hf
  · refine (eq_of_integers_le (IsMemLE.le_iff_mem_imp_mem.mpr fun f hf ↦ ?_)).symm
    exact (mem_integers_restrict_iff k F P' f).mpr (h f hf)

/-- *$`P' \mid P` by valuations*: {lean}`P'` lies over {lean}`P` exactly when the restriction of its
valuation to {lean}`F` is equivalent to the valuation of {lean}`P`. The restriction need not be
normalized, so an equivalence, not an equality, is the right statement. -/
theorem restrict_eq_iff_isEquiv_comap (P : Place k F) :
    P'.restrict k F = P ↔ (P'.valuation.comap (algebraMap F F')).IsEquiv P.valuation := by
  rw [← valuation_isEquiv_iff, valuation_restrict]
  exact ⟨(Valuation.isEquiv_normalization _).symm.trans,
    (Valuation.isEquiv_normalization _).trans⟩

/-- *$`P' \mid P` by maximal ideals* (Stichtenoth, Proposition 3.1.4): it is enough that the
functions vanishing at {lean}`P` vanish at {lean}`P'`. -/
theorem restrict_eq_iff_forall_ord_pos (P : Place k F) :
    P'.restrict k F = P ↔ ∀ f : F, 0 < P.ord f → 0 < P'.ord (algebraMap F F' f) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl f hf
    rw [ord_algebraMap_restrict k F P' f]
    exact mul_pos (by exact_mod_cast ramificationIdx_pos F P') hf
  rw [restrict_eq_iff_integers_le]
  intro f hf
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  rw [P.isUniformizer_iff_ord_eq_one] at ht
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hb : 0 < P'.ord (algebraMap F F' t) := h t (by omega)
  have hmap0 : algebraMap F F' f ≠ 0 := by simpa using hf0
  have hmapt0 : algebraMap F F' t ≠ 0 := by simpa using ht0
  refine P'.mem_integers_iff_ord_nonneg.mpr ?_
  by_contra hneg
  rw [not_le] at hneg
  set m := (P'.ord (algebraMap F F' t)).toNat
  have hpos := h (f ^ m * t) (by
    rw [P.ord_mul (pow_ne_zero _ hf0) ht0, P.ord_pow, ht]
    have := P.mem_integers_iff_ord_nonneg.mp hf
    positivity)
  rw [map_mul, map_pow, P'.ord_mul (pow_ne_zero _ hmap0) hmapt0, P'.ord_pow] at hpos
  have hle : (m : ℤ) * P'.ord (algebraMap F F' f) ≤ -(m : ℤ) := by
    have : P'.ord (algebraMap F F' f) ≤ -1 := by omega
    nlinarith [Int.natCast_nonneg m]
  omega

/-- *$`P' \mid P` by the scaling of orders* (Stichtenoth, Proposition 3.1.4): the place {lean}`P'`
lies over {lean}`P` exactly when the order function at {lean}`P'` is a positive multiple of the
order function at {lean}`P` along {lean}`F`, and the multiple is then the ramification index. -/
theorem restrict_eq_iff_exists_ord_eq (P : Place k F) :
    P'.restrict k F = P ↔
      ∃ e : ℕ, 0 < e ∧ ∀ f : F, P'.ord (algebraMap F F' f) = e * P.ord f := by
  refine ⟨fun h ↦ ⟨ramificationIdx F P', ramificationIdx_pos F P', fun f ↦ ?_⟩, ?_⟩
  · rw [ord_algebraMap_restrict k F P' f, h]
  · rintro ⟨e, he, h⟩
    rw [restrict_eq_iff_forall_ord_pos]
    intro f hf
    rw [h f]
    exact mul_pos (by exact_mod_cast he) hf

/-- The ramification index is the only positive scaling factor between the two order
functions. -/
theorem ramificationIdx_eq_of_forall_ord_eq {e : ℕ}
    (h : ∀ f : F, P'.ord (algebraMap F F' f) = e * (P'.restrict k F).ord f) :
    ramificationIdx F P' = e := by
  obtain ⟨f, hf⟩ := (P'.restrict k F).ord_surjective 1
  have h1 := h f
  rw [ord_algebraMap_restrict k F P' f, hf] at h1
  exact_mod_cast by omega

/-- *The local model $`\mathcal{O}'_P` of $`F' / k'` at {lean}`P'` consists of functions regular at
{lean}`P'`*: its elements are integral over $`\mathcal{O}_P`, whose functions are regular at
{lean}`P'`. -/
theorem algebraMap_mem_integers_of_mem_integralClosure
    (b : integralClosure ((P'.restrict k F).integers) F') :
    algebraMap (integralClosure ((P'.restrict k F).integers) F') F' b ∈ P'.integers := by
  rw [Subalgebra.algebraMap_eq]
  exact P'.mem_integers_of_isIntegral (R := ((P'.restrict k F).integers))
    (fun a ↦ (mem_integers_restrict_iff k F P' (a : F)).mp a.property) b.property

variable {k F} in
/-- An element of the local model $`\mathcal{O}'_P` times one vanishing to order {lean}`a` at a
place {lean}`Q'` over {lean}`P` vanishes to order {lean}`a` at {lean}`Q'`. -/
theorem mul_mem_filtration_of_mem_integralClosure
    {P : Place k F} {Q' : Place k' F'} (hQ' : Q'.restrict k F = P) {a : ℤ} {y : F'}
    (hy : y ∈ Q'.filtration a) (s : integralClosure P.integers F') :
    y * s ∈ Q'.filtration a := by
  subst hQ'
  simpa using Q'.mul_mem_filtration hy
    (Q'.mem_filtration_zero_iff.mpr (algebraMap_mem_integers_of_mem_integralClosure k F Q' s))

/-- A function of {lean}`F` that vanishes to order {lean}`m` at the place below {lean}`P'` does so
at {lean}`P'`, since the ramification index $`e(P' \mid P)` is positive. -/
theorem algebraMap_mem_filtration {r : F} {m : ℕ}
    (hr : r ∈ (P'.restrict k F).filtration m) : algebraMap F F' r ∈ P'.filtration m := by
  rcases eq_or_ne r 0 with rfl | h0
  · simp
  rw [mem_filtration_iff_le_ord _ h0] at hr
  rw [mem_filtration_iff_le_ord _ ((map_ne_zero _).mpr h0), ord_algebraMap_restrict k F P']
  have he : (1 : ℤ) ≤ ramificationIdx F P' := mod_cast ramificationIdx_pos F P'
  nlinarith

end Restrict

section RestrictMap

variable [Algebra.IsIntegral F F']

/-- *Transport along an isomorphism over {lean}`F` preserves the place below*: for
$`e : F' \simeq F''` over {lean}`F`, the place {lean}`P.map (e.restrictScalars k)` of {lean}`F''`
lies over the same place of $`F / k` as {lean}`P` does, because {lean}`e` fixes {lean}`F` pointwise.
-/
@[simp]
theorem restrict_map_restrictScalars {F'' : Type*} [Field F''] [Algebra k F''] [Algebra F F'']
    [IsScalarTower k F F''] [Algebra.IsIntegral F F''] (P : Place k F') (e : F' ≃ₐ[F] F'') :
    (P.map (e.restrictScalars k)).restrict k F = P.restrict k F := by
  apply integers_injective
  ext x
  rw [mem_integers_restrict_iff, mem_integers_restrict_iff, mem_integers_map_iff]
  exact Iff.of_eq (congrArg (· ∈ P.integers) (e.symm.commutes x))

end RestrictMap

section Self

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

/-- *A place restricts to itself along the identity extension.* Restriction normalizes the valuation
pulled back along {lean}`algebraMap F F`, which is the identity, and a place's valuation is already
surjective, hence already normalized. -/
@[simp]
theorem restrict_self : restrict k F P = P := by
  refine Place.ext ?_
  rw [valuation_restrict, Algebra.algebraMap_self, Valuation.comap_id,
    Valuation.normalization_eq_self_of_surjective _ P.valuation_surjective]

/-- *The identity extension is unramified*: $`e(P \mid P) = 1`. -/
@[simp]
theorem ramificationIdx_self : ramificationIdx F P = 1 := by
  rw [ramificationIdx_def, Algebra.algebraMap_self, Valuation.comap_id,
    Valuation.ordIndex_eq_one_of_surjective _ P.valuation_surjective]

end Self

section RamificationIdxIn

variable [Algebra.IsIntegral F F']

open scoped Classical in
/-- *The ramification index of a place of the base in an algebraic extension*: the ramification
index $`e(P' \mid P)` of a place $`P'` of {lean}`F'` over {lean}`P`, where $`P'` is an arbitrary
choice among the places over {lean}`P`. It is $`0` when no place of {lean}`F'` lies over {lean}`P`,
which does not happen for an extension of function fields
({name (scope := "TauCeti.FieldTheory.FunctionField.Place.Extension.Existence")}`TauCeti.Place.ramificationIdxIn_pos`).
Without the Galois hypothesis the places over {lean}`P` may have different ramification indices, so
this value need not be common to them; for a finite Galois extension it is
({name (scope := "TauCeti.FieldTheory.FunctionField.Place.Extension.Galois")}`TauCeti.Place.ramificationIdxIn_eq_ramificationIdx`).
This is the analogue for places of Mathlib's
{name (scope := "Mathlib.NumberTheory.RamificationInertia.Galois")}`Ideal.ramificationIdxIn`. -/
noncomputable def ramificationIdxIn (P : Place k F) (F' : Type v') [Field F'] [Algebra F F']
    [Algebra k F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F'] : ℕ :=
  if h : ∃ P' : Place k F', P'.restrict k F = P then ramificationIdx F h.choose else 0

/-- If some place of {lean}`F'` lies over {lean}`P`, the ramification index of {lean}`P` in
{lean}`F'` is that of the chosen such place. -/
theorem ramificationIdxIn_of_exists {P : Place k F} (h : ∃ P' : Place k F', P'.restrict k F = P) :
    P.ramificationIdxIn F' = ramificationIdx F h.choose :=
  dite_eq_left h

/-- The ramification index of a place of the base vanishes exactly when no place lies above it. -/
@[simp]
theorem ramificationIdxIn_eq_zero_iff {P : Place k F} :
    P.ramificationIdxIn F' = 0 ↔ ∀ P' : Place k F', P'.restrict k F ≠ P := by
  constructor
  · intro h P' hP'
    rw [ramificationIdxIn, dite_eq_left ⟨P', hP'⟩] at h
    exact absurd h (ramificationIdx_pos F _).ne'
  · intro h
    rw [ramificationIdxIn, dite_eq_right]
    exact fun ⟨P', hP'⟩ ↦ h P' hP'

end RamificationIdxIn

end Place

end TauCeti
