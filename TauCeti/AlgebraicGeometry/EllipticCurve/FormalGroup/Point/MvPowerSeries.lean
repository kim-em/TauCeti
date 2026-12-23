/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Weierstrass
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.FormalPoint
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors
import TauCeti.RingTheory.MvPowerSeries.Rename
import scripts.DocRoles

set_option doc.verso true

/-!
# The formal-point homomorphism over multivariate power series

Let $`W` be a Weierstrass curve over a commutative ring $`R`, with $`w`-expansion
$`w = \operatorname{formalW}(W)` and formal group law $`\operatorname{formalGroup}(W)`. Over any
field $`KK` equipped with a compatible {forward_lean}`MvPowerSeries σ R`-algebra structure such that
the base change {name}`WeierstrassCurve.baseChange` of $`W` to $`KK` is elliptic, sending a
formal-group point $`q` in {forward_lean (ns := WeierstrassCurve)}`(formalGroup W).Point σ` to the
affine point represented by the homogeneous triple $`[q : -1 : w(q)]` defines a group homomorphism
{forward}`WeierstrassCurve.mvPowerSeriesPointHom` from
{forward_lean (ns := WeierstrassCurve)}`(formalGroup W).Point σ` to
{name}`WeierstrassCurve.Affine.Point` of {name}`WeierstrassCurve.toAffine` of the base change
{name}`WeierstrassCurve.baseChange` of $`W` to $`KK`.

Unlike
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Hom")}`WeierstrassCurve.formalPointHom`
for adic ideals, additivity holds without auxiliary-point or distinctness hypotheses: specializing
the universal Bosma–Lenstra formal-point identities {name}`WeierstrassCurve.isUnit_dblAddY_formalW`
and {name}`WeierstrassCurve.dblAddXYZ_formalW_eq_smul` along
{forward_lean}`MvPowerSeries.pairSubstitution q₁ q₂` shows that
{name (full := WeierstrassCurve.Projective.dblAddXYZ)}`dblAddXYZ` has invertible $`Y`-coordinate at
every pair of formal-group points and represents $`(\operatorname{formalGroup}(W))(q_1, q_2)` up to
that unit scalar. When {forward_lean}`MvPowerSeries σ R` embeds faithfully into $`KK`,
{forward (full := WeierstrassCurve.mvPowerSeriesPointHom)}`mvPowerSeriesPointHom` is injective
({forward}`WeierstrassCurve.mvPowerSeriesPointHom_injective`) and exposes explicit affine
coordinates at nonzero formal points ({forward}`WeierstrassCurve.xCoord_mvPowerSeriesPointHom`,
{forward}`WeierstrassCurve.yCoord_mvPowerSeriesPointHom`). Over a ground field $`K`, any
$`K`-algebra map from $`K(W)` to $`KK` over $`K` expanding $`-x / y` to $`q` and $`-1 / y` to
$`w(q)` carries the generic point
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic")}`WeierstrassCurve.Affine.genericPoint`
of $`W` to the image of $`q` under
{forward (full := WeierstrassCurve.mvPowerSeriesPointHom)}`mvPowerSeriesPointHom`
({forward}`WeierstrassCurve.map_genericPoint_eq_mvPowerSeriesPointHom`).

## Main definitions

* {forward}`WeierstrassCurve.mvPowerSeriesPointHom`: the additive homomorphism from
  {forward_lean (ns := WeierstrassCurve)}`(formalGroup W).Point σ` to the affine points of the base
  change of $`W` to $`KK` sending $`q` to $`[q : -1 : w(q)]`.

## Main results

* {forward}`WeierstrassCurve.isUnit_dblAddY_subst_formalW` and
  {forward}`WeierstrassCurve.dblAddXYZ_subst_formalW_eq_smul`: the Bosma–Lenstra addition law
  {name (full := WeierstrassCurve.Projective.dblAddXYZ)}`dblAddXYZ` evaluated at
  $`[q_1 : -1 : w(q_1)]` and $`[q_2 : -1 : w(q_2)]` over {forward_lean}`MvPowerSeries σ R`.
* {forward}`WeierstrassCurve.xCoord_mvPowerSeriesPointHom`,
  {forward}`WeierstrassCurve.yCoord_mvPowerSeriesPointHom`, and
  {forward}`WeierstrassCurve.mvPowerSeriesPointHom_injective`: coordinates at nonzero formal points
  and injectivity of
  {forward (full := WeierstrassCurve.mvPowerSeriesPointHom)}`mvPowerSeriesPointHom` when
  {name}`FaithfulSMul` holds for {forward_lean}`MvPowerSeries σ R` acting on $`KK`.
* {forward}`WeierstrassCurve.map_genericPoint_eq_mvPowerSeriesPointHom`: evaluating the generic
  point
  {name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Basic")}`WeierstrassCurve.Affine.genericPoint`
  of $`W` along an expansion from $`K(W)` to $`KK` over $`K` at a formal point $`q` gives the image
  of $`q` under {forward}`WeierstrassCurve.mvPowerSeriesPointHom` for $`W`, $`\sigma` and $`KK`.

## References

* W. Bosma and H. W. Lenstra, Jr., _Complete systems of two addition laws for elliptic curves_,
  J. Number Theory 53 (1995), 229–240.
* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], IV.1 and IV.4.
-/

public section

open MvPowerSeries WeierstrassCurve.Affine

namespace WeierstrassCurve

section PairSubst

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) {σ : Type*}
  {q₁ q₂ : MvPowerSeries σ R}

private theorem substAlgHom_pair_comp_formalVec (hq₁ : PowerSeries.HasSubst q₁)
    (hq₂ : PowerSeries.HasSubst q₂) (z : MvPowerSeries (Unit ⊕ Unit) R)
    (hz : PowerSeries.HasSubst z) :
    (MvPowerSeries.substAlgHom (R := R) (hasSubst_pair_of_hasSubst hq₁ hq₂) :
        MvPowerSeries (Unit ⊕ Unit) R →+* MvPowerSeries σ R) ∘
      ![z, -1, PowerSeries.subst z W.formalW] =
    ![MvPowerSeries.subst (pairSubstitution q₁ q₂) z, -1,
      PowerSeries.subst (MvPowerSeries.subst (pairSubstitution q₁ q₂) z) W.formalW] := by
  set s : MvPowerSeries (Unit ⊕ Unit) R →ₐ[R] MvPowerSeries σ R :=
    MvPowerSeries.substAlgHom (hasSubst_pair_of_hasSubst hq₁ hq₂)
  funext k
  fin_cases k
  · simp [s, coe_substAlgHom]
  · simp
  · simp only [Function.comp_apply, AlgHom.coe_toRingHom, s, coe_substAlgHom]
    exact subst_powerSeriesSubst (hasSubst_pair_of_hasSubst hq₁ hq₂) hz W.formalW

private theorem map_substAlgHom_pair (hq₁ : PowerSeries.HasSubst q₁)
    (hq₂ : PowerSeries.HasSubst q₂) :
    (W.toProjective.map (algebraMap R (MvPowerSeries (Unit ⊕ Unit) R))).map
        (MvPowerSeries.substAlgHom (R := R) (hasSubst_pair_of_hasSubst hq₁ hq₂) :
          MvPowerSeries (Unit ⊕ Unit) R →+* MvPowerSeries σ R) =
      W.toProjective.map (algebraMap R (MvPowerSeries σ R)) :=
  W.map_baseChange (MvPowerSeries.substAlgHom (R := R) (hasSubst_pair_of_hasSubst hq₁ hq₂))

private theorem substAlgHom_pair_dblAddY (hq₁ : PowerSeries.HasSubst q₁)
    (hq₂ : PowerSeries.HasSubst q₂) :
    (MvPowerSeries.substAlgHom (R := R) (hasSubst_pair_of_hasSubst hq₁ hq₂) :
        MvPowerSeries (Unit ⊕ Unit) R →+* MvPowerSeries σ R)
      (Projective.dblAddY (W.toProjective.map (algebraMap R (MvPowerSeries (Unit ⊕ Unit) R)))
        ![X (Sum.inl ()), -1, PowerSeries.subst (X (Sum.inl ())) W.formalW]
        ![X (Sum.inr ()), -1, PowerSeries.subst (X (Sum.inr ())) W.formalW]) =
      Projective.dblAddY (W.toProjective.map (algebraMap R (MvPowerSeries σ R)))
        ![q₁, -1, PowerSeries.subst q₁ W.formalW]
        ![q₂, -1, PowerSeries.subst q₂ W.formalW] := by
  have hpair := hasSubst_pair_of_hasSubst hq₁ hq₂
  have hv₁ := W.substAlgHom_pair_comp_formalVec hq₁ hq₂ (X (Sum.inl ()))
    (PowerSeries.HasSubst.X _)
  have hv₂ := W.substAlgHom_pair_comp_formalVec hq₁ hq₂ (X (Sum.inr ()))
    (PowerSeries.HasSubst.X _)
  simp only [subst_X hpair, pairSubstitution, Sum.elim_inl, Sum.elim_inr] at hv₁ hv₂
  rw [← Projective.map_dblAddY, W.map_substAlgHom_pair hq₁ hq₂, hv₁, hv₂]

/-- *The $`Y`-coordinate of {name (full := WeierstrassCurve.Projective.dblAddXYZ)}`dblAddXYZ` at
$`[q_1 : -1 : w(q_1)]` and $`[q_2 : -1 : w(q_2)]` is a unit* in {lean}`MvPowerSeries σ R` for any
substitutable parameters $`q_1, q_2`, without smoothness or domain hypotheses on {lean}`W` or
{lean}`R`. -/
theorem isUnit_dblAddY_subst_formalW (hq₁ : PowerSeries.HasSubst q₁)
    (hq₂ : PowerSeries.HasSubst q₂) :
    IsUnit (Projective.dblAddY (W.toProjective.map (algebraMap R (MvPowerSeries σ R)))
      ![q₁, -1, PowerSeries.subst q₁ W.formalW]
      ![q₂, -1, PowerSeries.subst q₂ W.formalW]) := by
  rw [← W.substAlgHom_pair_dblAddY hq₁ hq₂]
  exact W.isUnit_dblAddY_formalW.map _

/-- *The Bosma–Lenstra addition law
{name (full := WeierstrassCurve.Projective.dblAddXYZ)}`dblAddXYZ` at $`[q_1 : -1 : w(q_1)]` and
$`[q_2 : -1 : w(q_2)]`* is the negative of
{name (full := WeierstrassCurve.Projective.dblAddY)}`dblAddY` times
$`[(\operatorname{formalGroup}(W))(q_1, q_2) : -1 : w((\operatorname{formalGroup}(W))(q_1, q_2))]`
for any substitutable parameters {lean}`q₁` and {lean}`q₂` in {lean}`MvPowerSeries σ R`, without
smoothness or domain hypotheses on {lean}`W` or {lean}`R`. -/
theorem dblAddXYZ_subst_formalW_eq_smul (hq₁ : PowerSeries.HasSubst q₁)
    (hq₂ : PowerSeries.HasSubst q₂) :
    Projective.dblAddXYZ (W.toProjective.map (algebraMap R (MvPowerSeries σ R)))
        ![q₁, -1, PowerSeries.subst q₁ W.formalW]
        ![q₂, -1, PowerSeries.subst q₂ W.formalW] =
      -Projective.dblAddY (W.toProjective.map (algebraMap R (MvPowerSeries σ R)))
        ![q₁, -1, PowerSeries.subst q₁ W.formalW]
        ![q₂, -1, PowerSeries.subst q₂ W.formalW] •
        ![MvPowerSeries.subst ![q₁, q₂] (formalGroup W).toPowerSeries, -1,
          PowerSeries.subst (MvPowerSeries.subst ![q₁, q₂] (formalGroup W).toPowerSeries)
            W.formalW] := by
  have hpair := hasSubst_pair_of_hasSubst hq₁ hq₂
  let s : MvPowerSeries (Unit ⊕ Unit) R →ₐ[R] MvPowerSeries σ R := MvPowerSeries.substAlgHom hpair
  have hv₁ := W.substAlgHom_pair_comp_formalVec hq₁ hq₂ (X (Sum.inl ()))
    (PowerSeries.HasSubst.X _)
  have hv₂ := W.substAlgHom_pair_comp_formalVec hq₁ hq₂ (X (Sum.inr ()))
    (PowerSeries.HasSubst.X _)
  have hvF := W.substAlgHom_pair_comp_formalVec hq₁ hq₂ (formalAdd W)
    (.of_constantCoeff_zero (constantCoeff_formalAdd W))
  simp only [subst_X hpair, pairSubstitution, Sum.elim_inl, Sum.elim_inr] at hv₁ hv₂
  have hsF : MvPowerSeries.subst (pairSubstitution q₁ q₂) (formalAdd W) =
      MvPowerSeries.subst ![q₁, q₂] (formalGroup W).toPowerSeries := by
    have hcomp : (![q₁, q₂] : Fin 2 → MvPowerSeries σ R) ∘ TauCeti.unitSumUnitEquivFinTwo =
        pairSubstitution q₁ q₂ := by
      funext i
      rcases i with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> simp [pairSubstitution]
    rw [formalGroup_toPowerSeries,
      MvPowerSeries.subst_rename TauCeti.unitSumUnitEquivFinTwo _ (hasSubst_finTwo hq₁ hq₂), hcomp]
  rw [hsF] at hvF
  have key := congrArg (fun v ↦ (s : MvPowerSeries (Unit ⊕ Unit) R →+* MvPowerSeries σ R) ∘ v)
    W.dblAddXYZ_formalW_eq_smul
  rw [← Projective.map_dblAddXYZ, W.map_substAlgHom_pair hq₁ hq₂, hv₁, hv₂] at key
  rw [key]
  funext k
  have hk := congrFun hvF k
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_neg] at hk ⊢
  rw [W.substAlgHom_pair_dblAddY hq₁ hq₂, hk]

end PairSubst

section PointHom

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (σ : Type*) (KK : Type*)
  [Field KK] [Algebra R KK] [Algebra (MvPowerSeries σ R) KK]
  [IsScalarTower R (MvPowerSeries σ R) KK]

private theorem nonsingular_formalPointVec [(W.baseChange KK).IsElliptic]
    (q : (formalGroup W).Point σ) :
    (W.baseChange KK).toProjective.Nonsingular
      (algebraMap (MvPowerSeries σ R) KK ∘ ![q.val, -1, PowerSeries.subst q.val W.formalW]) := by
  have hΔ : (W.baseChange KK).toProjective.Δ ≠ 0 := (W.baseChange KK).isUnit_Δ.ne_zero
  refine (Projective.equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero hΔ
    fun h ↦ by simpa using congrFun h 1).mp ?_
  rw [← congrArg WeierstrassCurve.toProjective
    (W.map_baseChange (IsScalarTower.toAlgHom R (MvPowerSeries σ R) KK))]
  exact ((W.toProjective.equation_neg_one_iff_wEquation q.val _).mpr
    (W.subst_formalW_wEquation q.prop)).map _

variable [DecidableEq KK] [(W.baseChange KK).IsElliptic]

/-- *Sending a formal-group point $`q` in
{forward_lean (ns := WeierstrassCurve)}`(formalGroup W).Point σ` to the affine point with
homogeneous coordinates $`[q : -1 : w(q)]` in {lean}`(W.baseChange KK).toAffine.Point` is an
additive homomorphism*, whenever {lean}`W.baseChange KK` is elliptic. -/
noncomputable def mvPowerSeriesPointHom :
    (formalGroup W).Point σ →+ (W.baseChange KK).toAffine.Point where
  toFun q := Projective.Point.toAffine (W.baseChange KK).toProjective
    (algebraMap (MvPowerSeries σ R) KK ∘ ![q.val, -1, PowerSeries.subst q.val W.formalW])
  map_zero' := by
    refine Projective.Point.toAffine_of_Z_eq_zero ?_
    simp [PowerSeries.subst_zero_of_constantCoeff_zero W.constantCoeff_formalW]
  map_add' q₁ q₂ := by
    -- Push `dblAddXYZ_subst_formalW_eq_smul` and `isUnit_dblAddY_subst_formalW` along `ρ`.
    set ρ := algebraMap (MvPowerSeries σ R) KK
    set P₁ := ρ ∘ ![q₁.val, -1, PowerSeries.subst q₁.val W.formalW]
    set P₂ := ρ ∘ ![q₂.val, -1, PowerSeries.subst q₂.val W.formalW]
    set P₁₂ := ρ ∘ ![(q₁ + q₂).val, -1, PowerSeries.subst (q₁ + q₂).val W.formalW]
    set u : KK := ρ (-Projective.dblAddY
      (W.toProjective.map (algebraMap R (MvPowerSeries σ R)))
      ![q₁.val, -1, PowerSeries.subst q₁.val W.formalW]
      ![q₂.val, -1, PowerSeries.subst q₂.val W.formalW])
    have hu : IsUnit u := ((W.isUnit_dblAddY_subst_formalW q₁.prop q₂.prop).neg).map ρ
    have keyKK : (W.baseChange KK).toProjective.dblAddXYZ P₁ P₂ = u • P₁₂ := by
      rw [WeierstrassCurve.baseChange, IsScalarTower.algebraMap_eq R (MvPowerSeries σ R) KK,
        ← WeierstrassCurve.map_map, Projective.map_dblAddXYZ,
        W.dblAddXYZ_subst_formalW_eq_smul q₁.prop q₂.prop]
      funext k
      simp only [P₁₂, u, ρ, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_neg,
        FormalGroup.add_apply]
    have hD0 : (W.baseChange KK).toProjective.dblAddXYZ P₁ P₂ ≠ 0 := by
      rw [keyKK]
      intro h0
      have h1 := congrFun h0 1
      simp [P₁₂, hu.ne_zero] at h1
    have hN₁ := nonsingular_formalPointVec W σ KK q₁
    have hN₂ := nonsingular_formalPointVec W σ KK q₂
    symm
    rw [← Projective.Point.toAffine_add hN₁ hN₂,
      ← Projective.Point.toAffine_of_equiv (Projective.dblAddXYZ_equiv_add hN₁ hN₂ hD0), keyKK]
    exact Projective.Point.toAffine_of_equiv
      ⟨hu.unit, by simp only [Units.smul_def, IsUnit.unit_spec]⟩

/-- The defining projective-to-affine formula for {name}`mvPowerSeriesPointHom`. -/
theorem mvPowerSeriesPointHom_apply (q : (formalGroup W).Point σ) :
    W.mvPowerSeriesPointHom σ KK q = Projective.Point.toAffine (W.baseChange KK).toProjective
      (algebraMap (MvPowerSeries σ R) KK ∘ ![q.val, -1, PowerSeries.subst q.val W.formalW]) :=
  (rfl)

/-- *The $`x`-coordinate of {lean}`W.mvPowerSeriesPointHom σ KK q`* at a nonzero formal point
{lean}`q` is $`q / w(q)` in {lean}`KK`. -/
@[simp]
theorem xCoord_mvPowerSeriesPointHom [FaithfulSMul (MvPowerSeries σ R) KK]
    {q : (formalGroup W).Point σ} (hq : q.val ≠ 0) :
    (W.mvPowerSeriesPointHom σ KK q).xCoord =
      algebraMap (MvPowerSeries σ R) KK q.val /
        algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q.val W.formalW) := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ R) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := R)
  have hz : (algebraMap (MvPowerSeries σ R) KK ∘
      ![q.val, -1, PowerSeries.subst q.val W.formalW]) 2 ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero (KK := KK) q.prop.eq_zero hq
  rw [mvPowerSeriesPointHom_apply,
    Projective.Point.toAffine_of_Z_ne_zero (nonsingular_formalPointVec W σ KK q) hz,
    Affine.Point.xCoord_some]
  rfl

/-- *The $`y`-coordinate of {lean}`W.mvPowerSeriesPointHom σ KK q`* at a nonzero formal point
{lean}`q` is $`-w(q)^{-1}` in {lean}`KK`. -/
@[simp]
theorem yCoord_mvPowerSeriesPointHom [FaithfulSMul (MvPowerSeries σ R) KK]
    {q : (formalGroup W).Point σ} (hq : q.val ≠ 0) :
    (W.mvPowerSeriesPointHom σ KK q).yCoord =
      -(algebraMap (MvPowerSeries σ R) KK (PowerSeries.subst q.val W.formalW))⁻¹ := by
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ R) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := R)
  have hz : (algebraMap (MvPowerSeries σ R) KK ∘
      ![q.val, -1, PowerSeries.subst q.val W.formalW]) 2 ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero (KK := KK) q.prop.eq_zero hq
  rw [mvPowerSeriesPointHom_apply,
    Projective.Point.toAffine_of_Z_ne_zero (nonsingular_formalPointVec W σ KK q) hz,
    Affine.Point.yCoord_some]
  simp [neg_div, one_div]

/-- *When {lean}`MvPowerSeries σ R` embeds faithfully into {lean}`KK` and {lean}`W.baseChange KK` is
elliptic, {name}`mvPowerSeriesPointHom` is injective.* -/
theorem mvPowerSeriesPointHom_injective [FaithfulSMul (MvPowerSeries σ R) KK] :
    Function.Injective (W.mvPowerSeriesPointHom σ KK) := by
  -- At any nonzero `q` the `y`-coordinate is `-w(q)⁻¹ ≠ 0`, so the point is nonzero.
  refine (injective_iff_map_eq_zero _).mpr fun q hq0 ↦ ?_
  by_contra hq
  have hval : q.val ≠ 0 := fun h ↦ hq (Subtype.ext h)
  have := IsDomain.of_faithfulSMul (MvPowerSeries σ R) KK
  have := MvPowerSeries.isDomain_of_isDomain (σ := σ) (R := R)
  have hy := congrArg Affine.Point.yCoord hq0
  rw [W.yCoord_mvPowerSeriesPointHom σ KK hval, Affine.Point.yCoord_zero, neg_eq_zero,
    inv_eq_zero] at hy
  exact W.algebraMap_subst_formalW_ne_zero (KK := KK) q.prop.eq_zero hval hy

/-- Under {lean}`[FaithfulSMul (MvPowerSeries σ R) KK]`, two formal points have the same image under
{name}`mvPowerSeriesPointHom` if and only if they are equal. -/
@[simp]
theorem mvPowerSeriesPointHom_inj [FaithfulSMul (MvPowerSeries σ R) KK]
    {q₁ q₂ : (formalGroup W).Point σ} :
    W.mvPowerSeriesPointHom σ KK q₁ = W.mvPowerSeriesPointHom σ KK q₂ ↔ q₁ = q₂ :=
  (W.mvPowerSeriesPointHom_injective σ KK).eq_iff

/-- Under {lean}`[FaithfulSMul (MvPowerSeries σ R) KK]`, {name}`mvPowerSeriesPointHom` vanishes only
at $`0`. -/
@[simp]
theorem mvPowerSeriesPointHom_eq_zero_iff [FaithfulSMul (MvPowerSeries σ R) KK]
    {q : (formalGroup W).Point σ} :
    W.mvPowerSeriesPointHom σ KK q = 0 ↔ q = 0 :=
  map_eq_zero_iff _ (W.mvPowerSeriesPointHom_injective σ KK)

end PointHom

section GenericPoint

variable {K : Type*} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] (σ : Type*) (KK : Type*)
  [Field KK] [DecidableEq KK] [Algebra K KK] [Algebra (MvPowerSeries σ K) KK]
  [IsScalarTower K (MvPowerSeries σ K) KK]

/-- *Any {lean}`K`-algebra homomorphism $`A` from $`K(W)` to $`KK` sending $`-x / y` to {lean}`q`
and $`-1 / y` to $`w(q)` at a formal point {lean}`q` carries {lean}`W.toAffine.genericPoint` to
{lean}`W.mvPowerSeriesPointHom σ KK q`* for an elliptic curve {lean}`W`. -/
theorem map_genericPoint_eq_mvPowerSeriesPointHom
    (A : W.toAffine.FunctionField →ₐ[K] KK) {q : (formalGroup W).Point σ}
    (hparam : A (-W.toAffine.genericX / W.toAffine.genericY) =
      algebraMap (MvPowerSeries σ K) KK q.val)
    (hw : A (-W.toAffine.genericY⁻¹) =
      algebraMap (MvPowerSeries σ K) KK (PowerSeries.subst q.val W.formalW)) :
    Point.map A W.toAffine.genericPoint = W.mvPowerSeriesPointHom σ KK q := by
  let ρ := algebraMap (MvPowerSeries σ K) KK
  let w := ρ (PowerSeries.subst q.val W.formalW)
  have hw0 : w ≠ 0 := by
    dsimp only [w, ρ]
    rw [← hw]
    exact (map_ne_zero_iff A A.injective).mpr
      (neg_ne_zero.mpr (inv_ne_zero W.toAffine.genericY_ne_zero))
  have hAy : A W.toAffine.genericY = -1 / w := by
    rw [map_neg, map_inv₀] at hw
    have h1 : (A W.toAffine.genericY)⁻¹ = -w := neg_eq_iff_eq_neg.mp hw
    rw [← inv_inv (A W.toAffine.genericY), h1, neg_div, one_div, inv_neg]
  have hAx : A W.toAffine.genericX = ρ q.val / w := by
    rw [map_div₀, map_neg, hAy] at hparam
    field_simp [hw0] at hparam
    exact eq_div_of_mul_eq hw0 hparam
  have hz : (ρ ∘ ![q.val, -1, PowerSeries.subst q.val W.formalW]) 2 ≠ 0 := hw0
  rw [mvPowerSeriesPointHom_apply,
    Projective.Point.toAffine_of_Z_ne_zero (nonsingular_formalPointVec W σ KK q) hz]
  refine Point.eq_of_coords ?_ (Affine.Point.some_ne_zero _) ?_ ?_
  · rw [genericPoint_eq_some, Point.map_some]
    exact Affine.Point.some_ne_zero _
  · rw [Point.xCoord_map, xCoord_genericPoint, Point.xCoord_some]
    exact hAx
  · rw [Point.yCoord_map, yCoord_genericPoint, Point.yCoord_some]
    simpa [w] using hAy

end GenericPoint

end WeierstrassCurve

end
