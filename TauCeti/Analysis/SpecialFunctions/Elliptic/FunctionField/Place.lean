/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.PointPlace
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place
public import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Place
import TauCeti.FieldTheory.FunctionField.Place.Adic
import TauCeti.FieldTheory.FunctionField.Place.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Analytic orders are the valuations of the elliptic function field

Let $`L` be a period pair, $`E_L` its Weierstrass curve and $`P : \mathbb{C} \to E_L(\mathbb{C})`
the point map $`z \mapsto (\mathcal{P}(z), \mathcal{P}'(z) / 2)`, which sends the lattice to the
point at infinity ({name}`PeriodPair.weierstrassPoint`). The points of $`E_L` are the degree-one
places of its function field $`\mathbb{C}(E_L)`
({name}`WeierstrassCurve.Affine.pointEquivDegreeOnePlace`). The points of the torus
$`\mathbb{C} / L` are the places of its field $`M(\mathbb{C} / L)` of meromorphic functions, the
place at $`x` being the order $`\operatorname{ord}_x`
({name}`TauCeti.RiemannSurface.MeromorphicFunction.place`). This file shows that the
$`\mathbb{C}`-algebra isomorphism $`\mathbb{C}(E_L) \simeq M(\mathbb{C} / L)`
({name}`PeriodPair.functionFieldEquiv`) matches the two: it carries the place of
$`P(z)` to the place at the class of $`z`
({forward}`PeriodPair.map_pointEquivDegreeOnePlace_weierstrassPoint`). Through the uniformization
$`\mathbb{C} / L \simeq_{+} E_L(\mathbb{C})` ({name}`PeriodPair.weierstrassPointEquiv`), it carries
the place of the point of $`x \in \mathbb{C} / L` to the place at $`x`
({forward}`PeriodPair.map_pointEquivDegreeOnePlace_weierstrassPointEquiv`). So the order of a
rational function on $`E_L` at $`P(z)` is the analytic order at the class of $`z` of the
corresponding elliptic function
({forward}`PeriodPair.ord_pointEquivDegreeOnePlace_weierstrassPoint`). Read in {lean}`WithTop ℤ`
through the additive valuation, the two orders agree at every point of $`\mathbb{C} / L`, with the
value {lean}`(⊤ : WithTop ℤ)` at $`f = 0`
({forward}`PeriodPair.addVal_valuation_pointEquivDegreeOnePlace_weierstrassPointEquiv`).

A place of $`\mathbb{C}(E_L)` is determined by the coordinates: it is the place at infinity if $`x`
has a pole there, and otherwise the place of the point $`(a, b)` at which $`x - a` and $`y - b`
vanish. The place at the class of $`z` sees $`x` as {forward_lean}`℘`, which has a pole exactly at
the class of $`0`. For $`z \notin L` it sees $`x - \mathcal{P}(z)` and $`y - \mathcal{P}'(z) / 2` as
meromorphic functions vanishing at the class of $`z`.

## Main results

* {forward}`PeriodPair.map_pointEquivDegreeOnePlace_weierstrassPoint`:
  {name}`PeriodPair.functionFieldEquiv` carries the place of $`P(z)` to the place at the class of
  $`z`.
* {forward}`PeriodPair.map_pointEquivDegreeOnePlace_weierstrassPointEquiv`: it carries the place of
  the point of $`x \in \mathbb{C} / L` under the uniformization
  $`\mathbb{C} / L \simeq_{+} E_L(\mathbb{C})` to the place at $`x`.
* {forward}`PeriodPair.valuation_pointEquivDegreeOnePlace_weierstrassPoint_le_one_iff`,
  {forward}`PeriodPair.valuation_pointEquivDegreeOnePlace_weierstrassPoint_lt_one_iff`: a rational
  function on $`E_L` is regular, or vanishes, at $`P(z)` exactly when the corresponding meromorphic
  function on $`\mathbb{C} / L` is finite, or vanishes, at the class of $`z`.
* {forward}`PeriodPair.ord_pointEquivDegreeOnePlace_weierstrassPoint`,
  {forward}`PeriodPair.coe_ord_pointEquivDegreeOnePlace_weierstrassPoint`: the order of a rational
  function on $`E_L` at $`P(z)` is the order at the class of $`z` of the corresponding meromorphic
  function on $`\mathbb{C} / L`.
* {forward}`PeriodPair.addVal_valuation_pointEquivDegreeOnePlace_weierstrassPointEquiv`: the
  additive valuation of a rational function on $`E_L` at the point of $`x \in \mathbb{C} / L` is the
  order at $`x` of the corresponding meromorphic function on $`\mathbb{C} / L`, with no hypothesis
  on the function.
* {forward}`PeriodPair.ord_pointEquivDegreeOnePlace_weierstrassPoint_eq_meromorphicOrderAt`: it is
  the order at $`z` of the pullback of that function to $`\mathbb{C}`, an elliptic function.

## References

* J. H. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VI.3.
-/

public section

open OnePoint Polynomial TauCeti TauCeti.RiemannSurface WeierstrassCurve.Affine

namespace PeriodPair

variable (L : PeriodPair)

/-- The orbit projection `ℂ → ℂ / L`. -/
local notation "mk" => Quotient.mk (AddAction.orbitRel L.lattice ℂ)

/-- Read on the function field of $`E_L`, the place at the class of {lean}`z` sees the coordinate
$`x` as {forward_lean}`℘`, which has a pole there exactly when $`z \in L`. -/
private theorem valuation_map_place_X_le_one_iff (z : ℂ) :
    ((MeromorphicFunction.place (mk z)).map L.functionFieldEquiv.symm).valuation
        (algebraMap ℂ[X] L.weierstrassCurve.toAffine.FunctionField X) ≤ 1 ↔ z ∉ L.lattice := by
  rw [← Place.mem_integers_iff, Place.mem_integers_map_iff, ← genericX_eq_algebraMap]
  simp only [AlgEquiv.symm_symm, functionFieldEquiv_genericX]
  rw [MeromorphicFunction.mem_integers_place_iff, Ne, weierstrassPMeromorphicFunction_eq_infty_iff,
    Submodule.orbitRelQuotient_mk_eq_zero_iff]

/-- If the prime {lean}`𝔭` of the coordinate ring of $`E_L` gives the place at the class of
{lean}`z`, then {lean}`𝔭` contains every {lean}`a` that is $`u - c` in the function field, for a
rational function {lean}`u` whose meromorphic function on $`\mathbb{C} / L` takes the value
{lean}`c` at the class of {lean}`z`. -/
private theorem mem_asIdeal_of_functionFieldEquiv_apply_eq {z : ℂ}
    {𝔭 : IsDedekindDomain.HeightOneSpectrum L.weierstrassCurve.toAffine.CoordinateRing}
    (h𝔭 : Place.ofPrime ℂ L.weierstrassCurve.toAffine.FunctionField 𝔭 =
      (MeromorphicFunction.place (mk z)).map L.functionFieldEquiv.symm)
    {a : L.weierstrassCurve.toAffine.CoordinateRing}
    {u : L.weierstrassCurve.toAffine.FunctionField} {c : ℂ}
    (ha : algebraMap _ L.weierstrassCurve.toAffine.FunctionField a = u - algebraMap ℂ _ c)
    (hu : L.functionFieldEquiv u (mk z) = (c : OnePoint ℂ)) : a ∈ 𝔭.asIdeal := by
  rw [← Place.valuation_ofPrime_algebraMap_lt_one_iff ℂ L.weierstrassCurve.toAffine.FunctionField,
    h𝔭, ha, Place.valuation_map, MeromorphicFunction.valuation_place_lt_one_iff]
  simpa using MeromorphicFunction.sub_algebraMap_apply_eq_zero hu

/-- *The isomorphism $`\mathbb{C}(E_L) \simeq_{\mathbb{C}\text{-alg}} M(\mathbb{C} / L)` matches
points with places*: it carries the place of the point
$`P(z) = (\mathcal{P}(z), \mathcal{P}'(z) / 2)` of $`E_L` to the place at the class of {lean}`z` in
$`\mathbb{C} / L`. -/
@[simp]
theorem map_pointEquivDegreeOnePlace_weierstrassPoint (z : ℂ) :
    (L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace (L.weierstrassPoint z)).val.map
      L.functionFieldEquiv = MeromorphicFunction.place (mk z) := by
  set Q := (MeromorphicFunction.place (mk z)).map L.functionFieldEquiv.symm with hQ
  suffices h : (L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace
      (L.weierstrassPoint z)).val = Q by
    rw [h, hQ, Place.map_map_symm]
  by_cases hz : z ∈ L.lattice
  · -- at a lattice point `x = ℘` has a pole, so the place is the place at infinity
    rw [L.weierstrassPoint_of_mem hz, Point.zero_def, coe_pointEquivDegreeOnePlace_zero]
    refine ((Place.eq_infinity_or_existsUnique_eq_ofPrime Q).resolve_right ?_).symm
    rintro ⟨𝔭, h𝔭, -⟩
    exact (L.valuation_map_place_X_le_one_iff z).1
      ((Place.exists_eq_ofPrime_iff_valuation_X_le_one Q).1 ⟨𝔭, h𝔭⟩) hz
  -- otherwise the place is affine, and `x - ℘(z)` and `y - ℘'(z) / 2` vanish there
  rw [L.weierstrassPoint_of_notMem hz, coe_pointEquivDegreeOnePlace_some]
  obtain ⟨𝔭, h𝔭⟩ := (Place.exists_eq_ofPrime_iff_valuation_X_le_one Q).2
    ((L.valuation_map_place_X_le_one_iff z).2 hz)
  have hX : CoordinateRing.XClass L.weierstrassCurve.toAffine (℘[L] z) ∈ 𝔭.asIdeal :=
    L.mem_asIdeal_of_functionFieldEquiv_apply_eq (h𝔭.trans hQ) (algebraMap_XClass _ _) <| by
      rw [functionFieldEquiv_genericX, L.weierstrassPMeromorphicFunction_apply_mk hz]
  have hY : CoordinateRing.YClass L.weierstrassCurve.toAffine (C (℘'[L] z / 2)) ∈ 𝔭.asIdeal :=
    L.mem_asIdeal_of_functionFieldEquiv_apply_eq (h𝔭.trans hQ) (algebraMap_YClass _ _) <| by
      rw [functionFieldEquiv_genericY, L.derivWeierstrassPMeromorphicFunction_div_two_apply_mk hz]
  rw [← h𝔭, CoordinateRing.eq_pointPlace_of_mem_asIdeal (L.nonsingular_weierstrassP hz).left hX hY]

/-- *The isomorphism $`\mathbb{C}(E_L) \simeq_{\mathbb{C}\text{-alg}} M(\mathbb{C} / L)` matches
points with places, at every point of the torus*: it carries the place of the point of $`E_L` that
corresponds to $`x \in \mathbb{C} / L` under the uniformization
$`\mathbb{C} / L \simeq_{+} E_L(\mathbb{C})` to the place at {lean}`x`. -/
@[simp]
theorem map_pointEquivDegreeOnePlace_weierstrassPointEquiv
    (x : AddAction.orbitRel.Quotient L.lattice ℂ) :
    (L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace
        (L.weierstrassPointEquiv (L.lattice.orbitRelQuotientAddEquiv x))).val.map
      L.functionFieldEquiv = MeromorphicFunction.place x := by
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  rw [Submodule.orbitRelQuotientAddEquiv_mk, ← Submodule.Quotient.quotientAddGroupMk_eq_mk,
    weierstrassPointEquiv_mk, map_pointEquivDegreeOnePlace_weierstrassPoint]

/-- The valuation of a rational function on $`E_L` at the place of $`P(z)` is the valuation at the
class of {lean}`z` of the corresponding meromorphic function on $`\mathbb{C} / L`. -/
@[simp]
theorem valuation_pointEquivDegreeOnePlace_weierstrassPoint (z : ℂ)
    (f : L.weierstrassCurve.toAffine.FunctionField) :
    (L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace (L.weierstrassPoint z)).val.valuation f =
      (MeromorphicFunction.place (mk z)).valuation (L.functionFieldEquiv f) := by
  rw [← L.map_pointEquivDegreeOnePlace_weierstrassPoint z, Place.valuation_map_apply]

/-- A rational function {lean}`f` on $`E_L` is regular at $`P(z)` exactly when the corresponding
meromorphic function on $`\mathbb{C} / L` is finite at the class of {lean}`z`. -/
theorem valuation_pointEquivDegreeOnePlace_weierstrassPoint_le_one_iff (z : ℂ)
    (f : L.weierstrassCurve.toAffine.FunctionField) :
    (L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace (L.weierstrassPoint z)).val.valuation f ≤
      1 ↔ L.functionFieldEquiv f (mk z) ≠ ∞ := by
  rw [L.valuation_pointEquivDegreeOnePlace_weierstrassPoint, ← Place.mem_integers_iff,
    MeromorphicFunction.mem_integers_place_iff]

/-- A rational function {lean}`f` on $`E_L` vanishes at $`P(z)` exactly when the corresponding
meromorphic function on $`\mathbb{C} / L` vanishes at the class of {lean}`z`; this includes
$`f = 0`. -/
theorem valuation_pointEquivDegreeOnePlace_weierstrassPoint_lt_one_iff (z : ℂ)
    (f : L.weierstrassCurve.toAffine.FunctionField) :
    (L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace (L.weierstrassPoint z)).val.valuation f <
      1 ↔ L.functionFieldEquiv f (mk z) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [L.valuation_pointEquivDegreeOnePlace_weierstrassPoint,
    MeromorphicFunction.valuation_place_lt_one_iff]

/-- *Analytic orders are the valuations of the function field*: the order of a rational function
{lean}`f` on $`E_L` at the point $`P(z)` is the order at the class of {lean}`z` of the corresponding
meromorphic function on $`\mathbb{C} / L`, read in $`\mathbb{Z}` with the junk value $`0` at
$`f = 0`. -/
theorem ord_pointEquivDegreeOnePlace_weierstrassPoint (z : ℂ)
    (f : L.weierstrassCurve.toAffine.FunctionField) :
    (L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace (L.weierstrassPoint z)).val.ord f =
      (MeromorphicFunction.order (mk z) (L.functionFieldEquiv f)).untopD 0 := by
  rw [← MeromorphicFunction.ord_place, ← L.map_pointEquivDegreeOnePlace_weierstrassPoint z,
    Place.ord_map_apply]

/-- For a nonzero rational function {lean}`f` on $`E_L`, the order of {lean}`f` at $`P(z)` is the
order at the class of {lean}`z` of the corresponding meromorphic function on $`\mathbb{C} / L`. -/
theorem coe_ord_pointEquivDegreeOnePlace_weierstrassPoint (z : ℂ)
    {f : L.weierstrassCurve.toAffine.FunctionField} (hf : f ≠ 0) :
    ((L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace (L.weierstrassPoint z)).val.ord f :
        WithTop ℤ) = MeromorphicFunction.order (mk z) (L.functionFieldEquiv f) := by
  rw [← MeromorphicFunction.coe_ord_place _ ((map_ne_zero L.functionFieldEquiv).2 hf),
    ← L.map_pointEquivDegreeOnePlace_weierstrassPoint z, Place.ord_map_apply]

/-- *Analytic orders are the additive valuations of the function field, at every point of the
torus*: the additive valuation of a rational function {lean}`f` on $`E_L` at the point of $`E_L`
that corresponds to $`x \in \mathbb{C} / L` is the order at {lean}`x` of the corresponding
meromorphic function on $`\mathbb{C} / L`. Both sides are {lean}`(⊤ : WithTop ℤ)` at $`f = 0`. -/
theorem addVal_valuation_pointEquivDegreeOnePlace_weierstrassPointEquiv
    (x : AddAction.orbitRel.Quotient L.lattice ℂ) (f : L.weierstrassCurve.toAffine.FunctionField) :
    (L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace
        (L.weierstrassPointEquiv (L.lattice.orbitRelQuotientAddEquiv x))).val.valuation.addVal f =
      MeromorphicFunction.order x (L.functionFieldEquiv f) := by
  rw [Valuation.addVal_apply, ← Place.valuation_map_apply (e := L.functionFieldEquiv),
    L.map_pointEquivDegreeOnePlace_weierstrassPointEquiv, MeromorphicFunction.valuation_place,
    ← Valuation.addVal_apply, AddValuation.addVal_expNeg]

/-- *Orders on $`\mathbb{C}` are the valuations of the function field*: the order of a rational
function {lean}`f` on $`E_L` at the point $`P(z)` is the order at {lean}`z` of the pullback to
$`\mathbb{C}` of the corresponding meromorphic function on $`\mathbb{C} / L`, an elliptic function,
read in $`\mathbb{Z}` with the junk value $`0` at $`f = 0`. -/
theorem ord_pointEquivDegreeOnePlace_weierstrassPoint_eq_meromorphicOrderAt (z : ℂ)
    (f : L.weierstrassCurve.toAffine.FunctionField) :
    (L.weierstrassCurve.toAffine.pointEquivDegreeOnePlace (L.weierstrassPoint z)).val.ord f =
      (_root_.meromorphicOrderAt ((L.functionFieldEquiv f).finitePart ∘ mk) z).untopD 0 := by
  rw [L.ord_pointEquivDegreeOnePlace_weierstrassPoint,
    ← (isEllipticFunction_finitePart_comp_mk _).order_toMeromorphicFunction_mk,
    toMeromorphicFunction_finitePart_comp_mk]

end PeriodPair
