/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Topology.Algebra.Valued.DiscreteValuationRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The valuative relation on an adic completion

Let $`R` be a Dedekind domain with fraction field $`K` and let $`v` be a height-one prime of $`R`.
The completion $`K_v` already carries the adic valuation {name}`Valued.v`, with values in
$`\mathbb{Z}^{m0}`. This file equips $`K_v` with the valuative relation that valuation induces
(Mathlib's instance
{name}`IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsValuativeTopology` says that its
existing topology is the valuative topology), checks that the relation is nontrivial, and identifies
the ring of integers and the residue field of the valuative relation with the ones $`K_v` already
has. When $`K_v` is a nonarchimedean local field, the steps of its unit filtration are read off from
{name}`Valued.v`.

## Main results

* {forward}`IsDedekindDomain.HeightOneSpectrum.not_isSquare_adicCompletion_of_valuation_eq_exp_of_not_even`:
  an element of odd order of vanishing at $`v` is a nonsquare in the completion, which is the form a
  prime of a prescribed modulus supplies; the value of an element in the multiplicative value group
  of the adic valuation is read off through
  {name (scope := "TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic")}`IsDedekindDomain.HeightOneSpectrum.neg_log_valuation_eq_one_iff`
  in {module -checked}`TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic`.

* {forward}`IsDedekindDomain.HeightOneSpectrum.integer_eq_adicCompletionIntegers`: the ring of
  integers of the valuative relation is $`\mathcal{O}_v`;
  {forward (full := IsDedekindDomain.HeightOneSpectrum.coe_adicCompletionIntegers_eq_integer)}`coe_adicCompletionIntegers_eq_integer`
  is the set form and
  {forward (full := IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers_iff_valuation_le_one)}`mem_adicCompletionIntegers_iff_valuation_le_one`
  is the membership form,
  {forward (full := IsDedekindDomain.HeightOneSpectrum.isDiscreteValuationRing_integer_adicCompletion)}`isDiscreteValuationRing_integer_adicCompletion`
  records its unconditional discrete valuation ring structure,
  {forward (full := IsDedekindDomain.HeightOneSpectrum.valuation_integers_adicCompletionIntegers)}`valuation_integers_adicCompletionIntegers`
  packages it as {name}`Valuation.Integers`, and
  {forward (full := IsDedekindDomain.HeightOneSpectrum.mem_maximalIdeal_integer_pow_iff)}`mem_maximalIdeal_integer_pow_iff`
  reads the powers of its maximal ideal as valuation bounds.
  {forward (full := IsDedekindDomain.HeightOneSpectrum.isUnit_natCast_integer_adicCompletion_iff)}`isUnit_natCast_integer_adicCompletion_iff`
  says a natural number is a unit of that ring exactly when it lies outside $`v`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletion`: the residue field
  of the valuative relation is $`R / v`;
  {forward (full := IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletion_apply_mk)}`residueFieldEquivAdicCompletion_apply_mk`
  describes it on a quotient representative.
* {forward}`IsDedekindDomain.HeightOneSpectrum.ringChar_residueField_adicCompletion_dvd_iff`: the
  residue characteristic of $`K_v` divides $`n` exactly when $`n \in v`;
  {forward (full := IsDedekindDomain.HeightOneSpectrum.natCast_residueField_adicCompletion_eq_zero_iff)}`natCast_residueField_adicCompletion_eq_zero_iff`
  states $`(n : \mathcal{k}[K_v]) = 0 \iff (n : R) \in v`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm`: the
  {name}`Nat.card` of that residue field is $`\operatorname{absNorm}(v)`, both being $`0` when the
  residue field is infinite.
* {forward}`IsDedekindDomain.HeightOneSpectrum.isNonarchimedeanLocalField_adicCompletion`: an adic
  completion with finite residue field is a nonarchimedean local field.
* {forward}`IsDedekindDomain.HeightOneSpectrum.normalizedValuationWithZero_adicCompletion`: the
  zero-preserving normalized valuation of such a completion is the inverse of its adic valuation;
  consequently a unit of $`K_v` is a uniformizer exactly when its adic valuation is $`\exp (-1)`
  ({forward (full := IsDedekindDomain.HeightOneSpectrum.isUniformizer_iff_valued_eq_exp_neg_one)}`isUniformizer_iff_valued_eq_exp_neg_one`),
  {name (full := IsDedekindDomain.HeightOneSpectrum.adicCompletionCongr)}`adicCompletionCongr`
  preserves uniformizers
  ({forward (full := IsDedekindDomain.HeightOneSpectrum.isUniformizer_unitsMap_adicCompletionCongr_iff)}`isUniformizer_unitsMap_adicCompletionCongr_iff`),
  and the fractional ideal $`\mathcal{m}^m` of the valuative relation is the ball
  $`v(x) \le \exp(-m)` for {name}`Valued.v`
  ({forward (full := IsDedekindDomain.HeightOneSpectrum.valuation_le_uniformizer_zpow_iff_valued_le)}`valuation_le_uniformizer_zpow_iff_valued_le`).
* {forward}`IsDedekindDomain.HeightOneSpectrum.compactSpace_adicCompletionIntegers`: the local
  integer ring of an adic completion carrying a nonarchimedean local-field structure is compact.
* {forward}`IsDedekindDomain.HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff`: the unit
  filtration $`U(K_v, n)` consists of the units $`u` of $`\mathcal{O}_v` with
  $`v(u - 1) \le \exp(-n)`; its depth-zero step is $`v(u) = 1`
  ({forward (full := IsDedekindDomain.HeightOneSpectrum.mem_unitFiltration_zero_adicCompletion_iff)}`mem_unitFiltration_zero_adicCompletion_iff`),
  which
  {forward (full := IsDedekindDomain.HeightOneSpectrum.unitsMap_algebraMap_mem_unitFiltration_zero_iff)}`unitsMap_algebraMap_mem_unitFiltration_zero_iff`
  reads on the units of $`K`, and it is the subgroup of units of $`\mathcal{O}_v`
  ({forward (full := IsDedekindDomain.HeightOneSpectrum.units_adicCompletionIntegers_eq_unitFiltration_zero)}`units_adicCompletionIntegers_eq_unitFiltration_zero`).
* {forward}`IsDedekindDomain.HeightOneSpectrum.coe_normalizedValuation_unitsMap_algebraMap`: on the
  units of $`K`, the normalized valuation of $`K_v` is the inverse of the $`v`-adic valuation.
* {forward}`IsDedekindDomain.HeightOneSpectrum.normalizedAbsoluteValue_adicCompletion_eq_nnnorm`:
  when $`R` has finite quotients, the normalized absolute value of $`K_v` coincides with its pinned
  {name}`nnNorm`.

## Implementation notes

The valuative relation is the one induced by {name}`Valued.v`, so {name}`Valued.v` is
{name}`Valuation.Compatible` with it and the generic comparison lemmas {name}`Valuation.vle_iff_le`
and {name}`Valuation.vle_one_iff` translate between the two languages; no comparison API specific to
$`K_v` is introduced.

The residue-field comparison rests on
{name (full := IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletionIntegers)}`residueFieldEquivAdicCompletionIntegers`,
which compares $`R / v` with the residue field of $`\mathcal{O}_v`; only the passage from
$`\mathcal{O}_v` to the ring of integers of the valuative relation is added here.
-/

public section
noncomputable section

open ValuativeRel Valued.integer

open scoped WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The valuative relation on an adic completion induced by its canonical adic valuation. -/
noncomputable instance instValuativeRelAdicCompletion : ValuativeRel (v.adicCompletion K) :=
  .ofValuation Valued.v

/-- The canonical adic valuation is compatible with the valuative relation it induces. -/
instance instCompatibleValuedAdicCompletion :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).Compatible :=
  .ofValuation _

/-- The canonical valuative relation on an adic completion is nontrivial. -/
instance isNontrivialAdicCompletion : ValuativeRel.IsNontrivial (v.adicCompletion K) :=
  ValuativeRel.isNontrivial_iff_isNontrivial
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) |>.mpr inferInstance

/-- The ring of integers of the valuative relation is the canonical ring of integers
$`\mathcal{O}_v`. -/
theorem integer_eq_adicCompletionIntegers :
    𝒪[v.adicCompletion K] = (v.adicCompletionIntegers K).toSubring := by
  ext x
  rw [ValuationSubring.mem_toSubring, mem_adicCompletionIntegers, Valuation.mem_integer_iff]
  exact (Valuation.vle_one_iff (ValuativeRel.valuation (v.adicCompletion K))).symm.trans
    (Valuation.vle_one_iff (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰))

/-- The canonical ring of integers $`\mathcal{O}_v`, as a set, is the ring of integers of the
valuative relation; this is the set form of {name}`integer_eq_adicCompletionIntegers`. -/
theorem coe_adicCompletionIntegers_eq_integer :
    (v.adicCompletionIntegers K : Set (v.adicCompletion K)) = 𝒪[v.adicCompletion K] :=
  Set.ext fun x ↦ by
    rw [SetLike.mem_coe, SetLike.mem_coe, integer_eq_adicCompletionIntegers,
      ValuationSubring.mem_toSubring]

/-- The ring of integers of the valuative relation of $`K_v` is the canonical ring of integers
$`\mathcal{O}_v`, as a ring isomorphism: the two are the same subring of $`K_v`, carrying different
instances. The codomain is written as {lean}`v.adicCompletionIntegers K` and not as its
{name (full := ValuationSubring.toSubring)}`toSubring`, whose coercion is the same type but carries
no {name}`IsLocalRing` instance. -/
def integerEquivAdicCompletionIntegers :
    𝒪[v.adicCompletion K] ≃+* v.adicCompletionIntegers K :=
  RingEquiv.subringCongr (integer_eq_adicCompletionIntegers v)

/-- The identification of the two rings of integers is the identity on elements of $`K_v`. -/
@[simp]
theorem coe_integerEquivAdicCompletionIntegers (x : 𝒪[v.adicCompletion K]) :
    (v.integerEquivAdicCompletionIntegers (K := K) x : v.adicCompletion K) =
      (x : v.adicCompletion K) := (rfl)

/-- The inverse identification of the two rings of integers is the identity on elements of
$`K_v`. -/
@[simp]
theorem coe_integerEquivAdicCompletionIntegers_symm (x : v.adicCompletionIntegers K) :
    ((v.integerEquivAdicCompletionIntegers (K := K)).symm x : v.adicCompletion K) =
      (x : v.adicCompletion K) := (rfl)

/-- The ring of integers of the valuative relation on $`K_v` is unconditionally a discrete valuation
ring, via {name}`integerEquivAdicCompletionIntegers` and the discrete valuation ring structure on
{lean}`v.adicCompletionIntegers K`. -/
instance isDiscreteValuationRing_integer_adicCompletion :
    IsDiscreteValuationRing 𝒪[v.adicCompletion K] :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (v.integerEquivAdicCompletionIntegers (K := K)).symm

/-- An element of the ring of integers of the valuative relation on $`K_v` lies in the {lean}`n`-th
power of its maximal ideal exactly when its valuation is at most $`\exp (-n)`. This is
{name}`mem_maximalIdeal_pow_iff`, read through {name}`integerEquivAdicCompletionIntegers`. -/
theorem mem_maximalIdeal_integer_pow_iff {x : 𝒪[v.adicCompletion K]} {n : ℕ} :
    x ∈ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion K] ^ n ↔
      Valued.v (x : v.adicCompletion K) ≤ WithZero.exp (-(n : ℤ)) := by
  let e := v.integerEquivAdicCompletionIntegers (K := K)
  rw [← coe_integerEquivAdicCompletionIntegers v x, ← mem_maximalIdeal_pow_iff,
    ← IsLocalRing.map_ringEquiv_maximalIdeal e, ← Ideal.map_pow, ← RingHom.coe_coe,
    ← Ideal.mem_comap, Ideal.comap_map_of_bijective (RingHomClass.toRingHom e) e.bijective]

/-- An element of $`K_v` lies in $`\mathcal{O}_v` exactly when the valuation of the valuative
relation is at most $`1`. This is Mathlib's {name}`mem_adicCompletionIntegers`, which is stated for
the adic valuation {name}`Valued.v`, read through the valuative relation. -/
-- This is intentionally not a simp lemma: it would make the theorem
-- `adicCompletionExtension_mem_adicCompletionIntegers` fail the simp-normal-form linter.
theorem mem_adicCompletionIntegers_iff_valuation_le_one (x : v.adicCompletion K) :
    x ∈ v.adicCompletionIntegers K ↔
      ValuativeRel.valuation (v.adicCompletion K) x ≤ 1 := by
  rw [← Valuation.mem_integer_iff, integer_eq_adicCompletionIntegers,
    ValuationSubring.mem_toSubring]

/-- *$`\mathcal{O}_v` is a ring of integers of $`K_v`.* The canonical ring of integers satisfies
{name}`Valuation.Integers` for the valuation of the valuative relation of $`K_v`, which is the form
in which the theory of local fields consumes a ring of integers. -/
theorem valuation_integers_adicCompletionIntegers :
    (ValuativeRel.valuation (v.adicCompletion K)).Integers (v.adicCompletionIntegers K) where
  hom_inj := Subtype.val_injective
  map_le_one x := (v.mem_adicCompletionIntegers_iff_valuation_le_one (K := K) x.val).mp x.property
  exists_of_le_one {r} hr :=
    ⟨⟨r, (v.mem_adicCompletionIntegers_iff_valuation_le_one (K := K) r).mpr hr⟩, rfl⟩

/-- An element of {lean}`R` lands in the ring of integers of the valuative relation on $`K_v`. -/
theorem algebraMap_mem_integer_adicCompletion (a : R) :
    algebraMap R (v.adicCompletion K) a ∈ 𝒪[v.adicCompletion K] := by
  rw [integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]
  exact coe_mem_adicCompletionIntegers v a

/-- A natural number is a unit in the ring of integers of $`K_v` exactly when it lies outside
{lean}`v`. -/
theorem isUnit_natCast_integer_adicCompletion_iff (n : ℕ) :
    IsUnit (n : 𝒪[v.adicCompletion K]) ↔ (n : R) ∉ v.asIdeal := by
  rw [← MulEquiv.isUnit_map
    (f := (v.integerEquivAdicCompletionIntegers (K := K)).toMulEquiv)]
  simpa only [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, map_natCast] using
    v.isUnit_natCast_adicCompletionIntegers_iff (K := K) n

/-- The residue field of the valuative relation on $`K_v` is the residue field $`R / v` of
{lean}`v`. -/
noncomputable def residueFieldEquivAdicCompletion :
    (R ⧸ v.asIdeal) ≃+* 𝓀[v.adicCompletion K] :=
  (v.residueFieldEquivAdicCompletionIntegers (K := K)).trans
    (IsLocalRing.ResidueField.mapEquiv
      (v.integerEquivAdicCompletionIntegers (K := K)).symm)

/-- *The residue-field equivalence on a quotient representative.* This is the characterization
consumers should use; the construction of the equivalence is an implementation detail and should
not be unfolded. -/
@[simp]
theorem residueFieldEquivAdicCompletion_apply_mk (a : R) :
    v.residueFieldEquivAdicCompletion (K := K) (Ideal.Quotient.mk v.asIdeal a) =
      IsLocalRing.residue _ (⟨algebraMap R (v.adicCompletion K) a,
        v.algebraMap_mem_integer_adicCompletion (K := K) a⟩ : 𝒪[v.adicCompletion K]) := by
  let e : v.adicCompletionIntegers K ≃+* 𝒪[v.adicCompletion K] :=
    (v.integerEquivAdicCompletionIntegers (K := K)).symm
  have hcomp : v.residueFieldEquivAdicCompletion (K := K)
      (Ideal.Quotient.mk v.asIdeal a) =
      IsLocalRing.ResidueField.mapEquiv e
        (v.residueFieldEquivAdicCompletionIntegers (K := K)
          (Ideal.Quotient.mk v.asIdeal a)) :=
    RingEquiv.trans_apply _ _ _
  have hx : v.residueFieldEquivAdicCompletionIntegers (K := K)
      (Ideal.Quotient.mk v.asIdeal a) =
      IsLocalRing.residue _ (algebraMap R (v.adicCompletionIntegers K) a) :=
    v.residueFieldEquivAdicCompletionIntegers_apply_mk (K := K) a
  rw [hcomp, hx, IsLocalRing.ResidueField.mapEquiv_apply,
    IsLocalRing.ResidueField.map_residue]
  apply congrArg (IsLocalRing.residue _)
  apply Subtype.ext
  dsimp only [e]
  calc
    _ = ↑(algebraMap R (v.adicCompletionIntegers K) a) :=
      RingEquiv.coe_subringCongr_apply
        (integer_eq_adicCompletionIntegers v).symm _
    _ = _ := IsScalarTower.algebraMap_apply R (v.adicCompletionIntegers K)
      (v.adicCompletion K) a

/-- *The residue characteristic of $`K_v`.* The characteristic of the residue field of $`K_v`
divides {lean}`n` exactly when {lean}`n` lies in {lean}`v`. -/
theorem ringChar_residueField_adicCompletion_dvd_iff {n : ℕ} :
    ringChar 𝓀[v.adicCompletion K] ∣ n ↔ (n : R) ∈ v.asIdeal := by
  rw [← ringChar.spec 𝓀[v.adicCompletion K],
    ← map_natCast (v.residueFieldEquivAdicCompletion (K := K)),
    map_eq_zero_iff _ (RingEquiv.injective _), ← map_natCast (Ideal.Quotient.mk v.asIdeal),
    Ideal.Quotient.eq_zero_iff_mem]

/-- A natural number vanishes in the residue field of $`K_v` if and only if it lies in {lean}`v`. -/
theorem natCast_residueField_adicCompletion_eq_zero_iff {n : ℕ} :
    (n : 𝓀[v.adicCompletion K]) = 0 ↔ (n : R) ∈ v.asIdeal := by
  rw [ringChar.spec, ringChar_residueField_adicCompletion_dvd_iff]

/-- The residue field of $`K_v` has {name}`Nat.card` the absolute norm of {lean}`v`; both sides are
$`0` when the residue field is infinite. -/
theorem natCard_residueField_adicCompletion_eq_absNorm :
    Nat.card 𝓀[v.adicCompletion K] = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
  exact (Nat.card_congr (residueFieldEquivAdicCompletion v).toEquiv).symm

/-- An adic completion with finite residue field is a nonarchimedean local field. -/
instance isNonarchimedeanLocalField_adicCompletion [Finite (R ⧸ v.asIdeal)] :
    IsNonarchimedeanLocalField (v.adicCompletion K) := by
  -- The residue field of `𝒪_v` is `R ⧸ v`, which is finite.
  have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  -- `Valued.integer (v.adicCompletion K)` unfolds to `v.adicCompletionIntegers K`, so the
  -- finiteness input of the local compactness criterion is supplied by `inferInstanceAs`.
  have : LocallyCompactSpace (v.adicCompletion K) :=
    have : Finite (IsLocalRing.ResidueField (Valued.integer (v.adicCompletion K))) :=
      inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
    Valued.integer.locallyCompactSpace_of_finite_residueField
  exact ⟨⟩

/-- The zero-preserving normalized valuation of the completion $`K_v` is the inverse of its adic
valuation {name}`Valued.v`. -/
@[simp]
theorem normalizedValuationWithZero_adicCompletion [Finite (R ⧸ v.asIdeal)]
    (x : v.adicCompletion K) :
    TauCeti.normalizedValuationWithZero (v.adicCompletion K) x = (Valued.v x)⁻¹ :=
  Valuation.normalizedValuationWithZero_eq_inv_of_surjective _
    (v.valuedAdicCompletion_surjective K) x

/-- A unit of the completion $`K_v` is a uniformizer exactly when its adic valuation
{name}`Valued.v` is $`\exp (-1)`. -/
theorem isUniformizer_iff_valued_eq_exp_neg_one [Finite (R ⧸ v.asIdeal)]
    {π : (v.adicCompletion K)ˣ} :
    TauCeti.IsUniformizer (v.adicCompletion K) π ↔
      Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) := by
  -- The normalized valuation of `π` is the inverse of its adic valuation.
  have hπ : (TauCeti.normalizedValuation (v.adicCompletion K) π : ℤᵐ⁰) =
      (Valued.v (π : v.adicCompletion K))⁻¹ := by
    rw [← TauCeti.normalizedValuationWithZero_coe, normalizedValuationWithZero_adicCompletion]
  -- What remains is a normalization of `ℤᵐ⁰` values.
  rw [TauCeti.isUniformizer_def, ← WithZero.coe_inj, hπ]
  simp [inv_eq_iff_eq_inv, ← WithZero.exp_eq_coe_ofAdd]

/-- {name}`adicCompletionCongr` preserves uniformizers. -/
theorem isUniformizer_unitsMap_adicCompletionCongr_iff
    {R' K' : Type*} [CommRing R'] [IsDedekindDomain R'] [Field K']
    [Algebra R' K'] [IsFractionRing R' K']
    (w : HeightOneSpectrum R') [Finite (R ⧸ v.asIdeal)] [Finite (R' ⧸ w.asIdeal)]
    (σ : K ≃+* K') (hσ : ∀ x, w.valuation K' (σ x) = v.valuation K x)
    {π : (v.adicCompletion K)ˣ} :
    TauCeti.IsUniformizer (w.adicCompletion K')
        (Units.map (adicCompletionCongr v w σ hσ).toMonoidHom π) ↔
      TauCeti.IsUniformizer (v.adicCompletion K) π := by
  rw [isUniformizer_iff_valued_eq_exp_neg_one, isUniformizer_iff_valued_eq_exp_neg_one]
  simp [valued_adicCompletionCongr]

/-- *The fractional ideals of $`K_v` in terms of the adic valuation.* In the completion $`K_v` with
finite residue field, {lean}`x` lies in the fractional ideal $`\mathcal{m}^m`, the closed ball of
radius {lean}`ValuativeRel.uniformizer (v.adicCompletion K) ^ m` for the valuative relation, exactly
when {lean}`Valued.v x ≤ WithZero.exp (-m)`. -/
theorem valuation_le_uniformizer_zpow_iff_valued_le [Finite (R ⧸ v.asIdeal)]
    (x : v.adicCompletion K) (m : ℤ) :
    ValuativeRel.valuation (v.adicCompletion K) x ≤
        ValuativeRel.uniformizer (v.adicCompletion K) ^ m ↔
      Valued.v x ≤ WithZero.exp (-m) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  lift x to (v.adicCompletion K)ˣ using isUnit_iff_ne_zero.2 hx
  have hv : Valued.v (x : v.adicCompletion K) =
      WithZero.exp (-(TauCeti.normalizedValuation (v.adicCompletion K) x).toAdd) := by
    rw [← inv_inv (Valued.v (x : v.adicCompletion K)), ← normalizedValuationWithZero_adicCompletion,
      TauCeti.normalizedValuationWithZero_coe, WithZero.exp_neg, WithZero.exp_eq_coe_ofAdd,
      ofAdd_toAdd]
  rw [TauCeti.valuation_le_uniformizer_zpow_iff, hv, WithZero.exp_le_exp, neg_le_neg_iff]

/-- The ring of integers in an adic completion that is a nonarchimedean local field is compact. -/
instance compactSpace_adicCompletionIntegers
    [IsNonarchimedeanLocalField (v.adicCompletion K)] :
    CompactSpace (v.adicCompletionIntegers K) := by
  -- `integer_eq_adicCompletionIntegers` is stated at `toSubring`, so restate the goal there
  -- first: the coercions to a type of a valuation subring and of its `toSubring` agree by
  -- unfolding.
  change CompactSpace ↥(v.adicCompletionIntegers K).toSubring
  rw [← v.integer_eq_adicCompletionIntegers]
  infer_instance

/-- *The unit filtration of $`K_v` in terms of the adic valuation.* A unit {lean}`u` of $`K_v` lies
in the {lean}`n`-th step $`U(K_v, n)` of the unit filtration exactly when it is a unit of
$`\mathcal{O}_v` and $`u \equiv 1` to level {lean}`n`, that is,
{lean}`Valued.v (u : v.adicCompletion K) = 1` and
{lean}`Valued.v ((u : v.adicCompletion K) - 1) ≤ WithZero.exp (-(n : ℤ))`. -/
theorem mem_unitFiltration_adicCompletion_iff [IsNonarchimedeanLocalField (v.adicCompletion K)]
    {n : ℕ} {u : (v.adicCompletion K)ˣ} :
    u ∈ TauCeti.unitFiltration (v.adicCompletion K) n ↔
      Valued.v (u : v.adicCompletion K) = 1 ∧
        Valued.v ((u : v.adicCompletion K) - 1) ≤ WithZero.exp (-(n : ℤ)) := by
  have hequiv := ValuativeRel.isEquiv (ValuativeRel.valuation (v.adicCompletion K))
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
  rw [TauCeti.mem_unitFiltration_iff_exists]
  constructor
  · rintro ⟨w, hw, hwu⟩
    rw [← hwu]
    refine ⟨hequiv.eq_one_iff_eq_one.mp
      ((Valuation.integer.integers (ValuativeRel.valuation _)).valuation_unit w), ?_⟩
    simpa using (mem_maximalIdeal_integer_pow_iff v).mp hw
  · rintro ⟨h1, h2⟩
    have h1' := hequiv.eq_one_iff_eq_one.mpr h1
    have hu : IsUnit (⟨u, (Valuation.mem_integer_iff _ _).mpr h1'.le⟩ : 𝒪[v.adicCompletion K]) :=
      (Valuation.integer.integers (ValuativeRel.valuation _)).isUnit_of_one' h1'
    refine ⟨hu.unit, (mem_maximalIdeal_integer_pow_iff v).mpr ?_, by rw [hu.unit_spec]⟩
    simpa [hu.unit_spec] using h2

/-- *The units of $`\mathcal{O}_v` in terms of the adic valuation.* A unit {lean}`u` of $`K_v` lies
in the depth-zero step $`U(K_v, 0)` of the unit filtration exactly when
{lean}`Valued.v (u : v.adicCompletion K) = 1`. -/
theorem mem_unitFiltration_zero_adicCompletion_iff
    [IsNonarchimedeanLocalField (v.adicCompletion K)] {u : (v.adicCompletion K)ˣ} :
    u ∈ TauCeti.unitFiltration (v.adicCompletion K) 0 ↔ Valued.v (u : v.adicCompletion K) = 1 := by
  rw [mem_unitFiltration_adicCompletion_iff, Nat.cast_zero, neg_zero, WithZero.exp_zero]
  refine ⟨And.left, fun hu ↦ ⟨hu, (Valuation.map_sub _ _ _).trans ?_⟩⟩
  rw [hu, map_one, max_self]

/-- *The units of $`\mathcal{O}_v` are the depth-zero unit group.* The units of the ring of integers
$`\mathcal{O}_v`, as a subgroup of $`K_v^x`, are the depth-zero step $`U(K_v,0)` of the unit
filtration of the nonarchimedean local field $`K_v`. -/
theorem units_adicCompletionIntegers_eq_unitFiltration_zero
    [IsNonarchimedeanLocalField (v.adicCompletion K)] :
    (Submonoid.ofClass (v.adicCompletionIntegers K)).units =
      TauCeti.unitFiltration (v.adicCompletion K) 0 := by
  ext u
  rw [mem_unitFiltration_zero_adicCompletion_iff]
  exact adicCompletionIntegers.mem_units_iff_valued_eq_one

/-- Regard a unit in any step of the local unit filtration as a unit of the completed
valuation subring. -/
def unitGroupOfMemUnitFiltration [IsNonarchimedeanLocalField (v.adicCompletion K)]
    {n : ℕ} {u : (v.adicCompletion K)ˣ} (hu : u ∈ TauCeti.unitFiltration (v.adicCompletion K) n) :
    (v.adicCompletionIntegers K).unitGroup :=
  ⟨u, (Valuation.mem_unitGroup_iff _ Valued.v _).mpr
    (v.mem_unitFiltration_zero_adicCompletion_iff.mp
      (TauCeti.unitFiltration_antitone (Nat.zero_le n) hu))⟩

/-- Passing from the local unit filtration to the completed valuation subring preserves the
underlying unit. -/
@[simp]
theorem coe_unitGroupOfMemUnitFiltration [IsNonarchimedeanLocalField (v.adicCompletion K)]
    {n : ℕ} {u : (v.adicCompletion K)ˣ} (hu : u ∈ TauCeti.unitFiltration (v.adicCompletion K) n) :
    (v.unitGroupOfMemUnitFiltration hu).val = u := by
  rfl

/-- *Units of {lean}`K` of valuation one in the completion.* The image in $`K_v` of a unit {lean}`a`
of {lean}`K` lies in the depth-zero step $`U(K_v, 0)` of the unit filtration exactly when {lean}`a`
has {lean}`v`-adic valuation one. -/
theorem unitsMap_algebraMap_mem_unitFiltration_zero_iff
    [IsNonarchimedeanLocalField (v.adicCompletion K)] (a : Kˣ) :
    Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a ∈
        TauCeti.unitFiltration (v.adicCompletion K) 0 ↔
      v.valuation K a = 1 := by
  rw [mem_unitFiltration_zero_adicCompletion_iff, Units.coe_map, MonoidHom.coe_ofClass,
    algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
    Algebra.algebraMap_self_apply]

/-- *Elements of {lean}`R` congruent to $`1` in the completion.* Let {lean}`a` be the image in
$`K^x` of an element {lean}`r` of {lean}`R`. The image of {lean}`a` in $`K_v` lies in the step
$`U(K_v, n)` of the unit filtration exactly when $`r \notin v` and $`r \equiv 1` modulo $`v^n`. -/
theorem unitsMap_algebraMap_mem_unitFiltration_iff
    [IsNonarchimedeanLocalField (v.adicCompletion K)] {a : Kˣ} {r : R}
    (hr : algebraMap R K r = a) {n : ℕ} :
    Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a ∈
        TauCeti.unitFiltration (v.adicCompletion K) n ↔
      r ∉ v.asIdeal ∧ r - 1 ∈ v.asIdeal ^ n := by
  rw [mem_unitFiltration_adicCompletion_iff, Units.coe_map, MonoidHom.coe_ofClass, ← hr,
    ← IsScalarTower.algebraMap_apply, notMem_asIdeal_iff_valued_algebraMap_eq_one (K := K),
    mem_asIdeal_pow_iff_valued_algebraMap_le (K := K), map_sub (algebraMap R _), map_one]

/-- *The normalized valuation of $`K_v` on the units of {lean}`K`.* The normalized valuation of the
image in $`K_v` of a unit {lean}`a` of {lean}`K` is the inverse of its {lean}`v`-adic valuation. -/
theorem coe_normalizedValuation_unitsMap_algebraMap [Finite (R ⧸ v.asIdeal)] (a : Kˣ) :
    (TauCeti.normalizedValuation (v.adicCompletion K)
        (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a) : ℤᵐ⁰) =
      (v.valuation K a)⁻¹ := by
  rw [← TauCeti.normalizedValuationWithZero_coe, normalizedValuationWithZero_adicCompletion,
    Units.coe_map, MonoidHom.coe_ofClass, algebraMap_adicCompletion, Function.comp_apply,
    valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply]

/-- When {lean}`R` has finite quotients, the normalized absolute value of {lean}`v.adicCompletion K`
coincides with its pinned {name}`nnNorm` $`\|\cdot\|_+`. -/
@[simp, grind =]
theorem normalizedAbsoluteValue_adicCompletion_eq_nnnorm [Ring.HasFiniteQuotients R]
    (x : v.adicCompletion K) :
    (TauCeti.normalizedAbsoluteValue (v.adicCompletion K) x : NNReal) = ‖x‖₊ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hv : Valued.v x = WithZero.exp
      (-(TauCeti.normalizedValuation (v.adicCompletion K) (Units.mk0 x hx)).toAdd) := by
    have h := v.normalizedValuationWithZero_adicCompletion (K := K) (Units.mk0 x hx)
    rw [TauCeti.normalizedValuationWithZero_coe, Units.val_mk0] at h
    rw [← inv_inv (Valued.v x), ← h, WithZero.exp_neg, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
  apply NNReal.coe_injective
  rw [coe_nnNorm, TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx,
    NumberField.FinitePlace.norm_def, hv,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp,
    v.natCard_residueField_adicCompletion_eq_absNorm]
  simp

/-- *An element of odd order of vanishing at {lean}`v` is a nonsquare in the completion $`K_v`.*

The hypothesis {lean}`v.valuation K a = WithZero.exp n` with {lean}`¬ Even n` says that the
valuation exponent of {lean}`a` at {lean}`v` is {lean}`n`, that is, that its order of vanishing is
the odd integer $`-n`. This is the nonsquare criterion a finite place of a prescribed set needs: an
element that vanishes there to odd order remains a nonsquare in the completion.

The value group of {name}`HeightOneSpectrum.valuation` is {lean}`WithZero (Multiplicative ℤ)`, whose
multiplicative identity $`1` is the value zero, that is, order of vanishing zero, so an order of
vanishing $`1` is written {lean}`WithZero.exp (-1)`, the value of an element of {lean}`v`-adic order
$`1` (a uniformizer at {lean}`v`; {lean}`v.asIdeal` need not be principal); the passage between the
two conventions is
{name (scope := "TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic")}`IsDedekindDomain.HeightOneSpectrum.neg_log_valuation_eq_one_iff`
in {module -checked}`TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic`. -/
theorem not_isSquare_adicCompletion_of_valuation_eq_exp_of_not_even
    (a : K) (n : ℤ) (hn : ¬ Even n) (ha : v.valuation K a = WithZero.exp n) :
    ¬IsSquare (algebraMap K (v.adicCompletion K) a) := by
  intro hsq
  have hval : Valued.v (algebraMap K (v.adicCompletion K) a) = WithZero.exp n := by
    rw [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation']
    exact ha
  -- The adic value of a square is a square in `ℤᵐ⁰`, hence has even logarithm.
  have hsq' : IsSquare (WithZero.exp n) := hval ▸ hsq.map Valued.v
  have h2 := TauCeti.two_dvd_log_iff.mpr ((isSquare_iff_exists_sq _).1 hsq')
  rw [WithZero.log_exp] at h2
  exact hn (even_iff_two_dvd.mpr h2)

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

/-- An integral lift of an element of {lean}`K` to an adic completion is a unit exactly when that
element has valuation one. -/
theorem isUnit_integer_adicCompletion_iff_valuation_eq_one
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R)
    {x : K} {y : 𝒪[v.adicCompletion K]}
    (hy : algebraMap 𝒪[v.adicCompletion K] (v.adicCompletion K) y =
      algebraMap K (v.adicCompletion K) x) :
    IsUnit y ↔ v.valuation K x = 1 := by
  rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one,
    (ValuativeRel.isEquiv (ValuativeRel.valuation (v.adicCompletion K))
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)).eq_one_iff_eq_one, hy]
  simp only [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion,
    Function.comp_apply, Algebra.algebraMap_self_apply,
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

end TauCeti

end
