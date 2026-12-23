/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Series
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.Points
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FormalPoint
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Assoc
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.PairSubst
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.Point
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import scripts.DocRoles

set_option doc.verso true

/-!
# The addition morphism at the formal point

Let $`W` be a Weierstrass curve over a commutative ring $`R`, let $`E = \operatorname{projModel}(W)`
be its projective model, and let $`z_1` and $`z_2` be the two variables of
$`R[\![z_1, z_2]\!] = \operatorname{MvPowerSeries}(\operatorname{Unit} \oplus \operatorname{Unit}, R)`.
In the parameter $`z = -X / Y` at the zero section, the formal point of $`E`
({name}`WeierstrassCurve.projModelFormalPoint`) reparametrised by $`X \mapsto z_i` has homogeneous
coordinates $`[z_i : -1 : w(z_i)]`, where $`w` is the $`w`-expansion $`\operatorname{formalW}(W)`.
This file proves that the Bosma–Lenstra addition morphism
$`E \times_{\operatorname{Spec} R} E \to E` sends this pair of points to the formal point
reparametrised by $`X \mapsto F(z_1, z_2)`, where $`F = \operatorname{formalAdd}(W)` is the addition
series of the chord construction
({forward}`WeierstrassCurve.lift_projModelFormalPoint_additionMorphism`). In other words, the group
law of $`E`, written in the formal parameter along the zero section, is the formal group law $`F`
(packaged as Mathlib's
{name (scope := "Mathlib.RingTheory.FormalGroup.Basic")}`FormalGroup` in
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic")}`WeierstrassCurve.formalGroup`).
It is the input for reading statements about closed subschemes of $`E` supported on the zero
section, such as the divisors $`n[0]` being subgroup schemes, as statements about $`F`.

The computation is algebraic. The $`Y`-coordinate of the addition law
{name (full := WeierstrassCurve.Projective.dblAddXYZ)}`dblAddXYZ`, attached to the line $`Y = 0`, is
a unit at the two points ({forward}`WeierstrassCurve.isUnit_dblAddY_formalW`): both points restrict
to $`[0 : -1 : 0]` at $`z_1 = z_2 = 0`, where the law takes the value $`[0 : 1 : 0]`. So the
addition morphism is computed by that law, and its value is a unit multiple of
$`(F(z_1, z_2), -1, w(F(z_1, z_2)))` ({forward}`WeierstrassCurve.dblAddXYZ_formalW_eq_smul`). That
identity is first proved over a domain with nonzero discriminant, in particular for the universal
curve over $`\mathbb{Z}[A_1, \cdots, A_6]`. There, over a fraction field of the power series ring,
{name (full := WeierstrassCurve.Projective.dblAddXYZ)}`dblAddXYZ` represents the sum of the two
points in the group law of the curve ({name}`WeierstrassCurve.Projective.dblAddXYZ_equiv_add`), and
that sum is the point with parameter $`F`
({name}`WeierstrassCurve.thetaPoint_add_of_subst_separates`). Base change along
{name}`WeierstrassCurve.specialize` then gives it for every $`W`. No hypothesis is placed on $`R`;
in particular $`R` need not be reduced.

## Main results

* {forward}`WeierstrassCurve.isUnit_dblAddY_formalW`: the $`Y`-coordinate of
  {name (full := WeierstrassCurve.Projective.dblAddXYZ)}`dblAddXYZ` at the points
  $`[z_1 : -1 : w(z_1)]` and $`[z_2 : -1 : w(z_2)]` is a unit of $`R[\![z_1, z_2]\!]`.
* {forward}`WeierstrassCurve.dblAddXYZ_formalW_eq_smul`: the value of
  {name (full := WeierstrassCurve.Projective.dblAddXYZ)}`dblAddXYZ` at these points is a unit
  multiple of $`(F(z_1, z_2), -1, w(F(z_1, z_2)))`.
* {forward}`WeierstrassCurve.lift_projModelFormalPoint_additionMorphism`: the addition morphism
  sends the pair of formal points reparametrised by $`X \mapsto z_1` and $`X \mapsto z_2` to the
  formal point reparametrised by $`X \mapsto F(z_1, z_2)`.

## References

* W. Bosma and H. W. Lenstra, Jr., _Complete systems of two addition laws for elliptic curves_,
  J. Number Theory 53 (1995), 229–240.
* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], IV.1.
* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Annals of Mathematics Studies
  108, Princeton University Press, 1985, §5.3, where the formal group law of an elliptic curve in a
  parameter along the zero section is used to study subgroup schemes supported on the zero section.
-/

public section

open CategoryTheory Limits AlgebraicGeometry MvPowerSeries

namespace WeierstrassCurve

section Algebra

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- The $`Y`-coordinate of the Bosma–Lenstra addition law
{name (full := WeierstrassCurve.Projective.dblAddXYZ)}`dblAddXYZ` at the points
$`[z_1 : -1 : w(z_1)]` and $`[z_2 : -1 : w(z_2)]` with parameters the two variables of
$`R[\![z_1, z_2]\!]` is a unit: at $`z_1 = z_2 = 0` it is the value $`1` of the law at the point at
infinity, taken twice. -/
theorem isUnit_dblAddY_formalW :
    IsUnit ((W.toProjective.map (algebraMap R (MvPowerSeries (Unit ⊕ Unit) R))).dblAddY
      ![X (Sum.inl ()), -1, PowerSeries.subst (X (Sum.inl ())) W.formalW]
      ![X (Sum.inr ()), -1, PowerSeries.subst (X (Sum.inr ())) W.formalW]) := by
  have hc (q : MvPowerSeries (Unit ⊕ Unit) R) (hq : constantCoeff q = 0) :
      constantCoeff ∘ ![q, -1, PowerSeries.subst q W.formalW] = ![0, -1, 0] := by
    funext k
    fin_cases k
    · simpa using hq
    · simp
    · simpa using PowerSeries.constantCoeff_subst_eq_zero hq _ W.constantCoeff_formalW
  rw [isUnit_iff_constantCoeff, ← Projective.map_dblAddY, hc _ (constantCoeff_X _),
    hc _ (constantCoeff_X _)]
  simp [Projective.dblAddY]

section FractionField

variable {O : Type*} [CommRing O] (W : WeierstrassCurve O) {σ : Type*}
  {KK : Type*} [Field KK] [Algebra (MvPowerSeries σ O) KK] [IsFractionRing (MvPowerSeries σ O) KK]

omit [IsFractionRing (MvPowerSeries σ O) KK] in
-- The point `[q : -1 : w(q)]`, read in `KK`, is a nonsingular point of `W` over `KK`.
private theorem nonsingular_algebraMap_comp (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q : MvPowerSeries σ O} (hq : constantCoeff q = 0) :
    (fracCurve W σ KK).toProjective.Nonsingular
      (algebraMap (MvPowerSeries σ O) KK ∘ ![q, -1, PowerSeries.subst q W.formalW]) := by
  refine (Projective.equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero hΔ
    fun h ↦ by simpa using congrFun h 1).mp ?_
  rw [fracCurve_def, ← map_map]
  exact ((W.toProjective.equation_neg_one_iff_wEquation q _).mpr
    (W.subst_formalW_wEquation (PowerSeries.HasSubst.of_constantCoeff_zero hq))).map _

-- The point `[q : -1 : w(q)]`, read in `KK`, is the parametrized point `θ(q)`.
private theorem toAffine_algebraMap_comp_eq_thetaPoint (hΔ : (fracCurve W σ KK).Δ ≠ 0)
    {q : MvPowerSeries σ O} (hq : constantCoeff q = 0) (hq0 : q ≠ 0) :
    Projective.Point.toAffine (fracCurve W σ KK).toProjective
      (algebraMap (MvPowerSeries σ O) KK ∘ ![q, -1, PowerSeries.subst q W.formalW]) =
        W.thetaPoint hΔ hq hq0 := by
  have hz : (algebraMap (MvPowerSeries σ O) KK ∘ ![q, -1, PowerSeries.subst q W.formalW]) 2 ≠ 0 :=
    W.algebraMap_subst_formalW_ne_zero hq hq0
  have hN := W.nonsingular_algebraMap_comp hΔ hq
  rw [Projective.Point.toAffine_of_Z_ne_zero hN hz, W.thetaPoint_eq_some hΔ hq hq0
    (by simpa using (Projective.nonsingular_of_Z_ne_zero hz).mp hN)]
  simp

end FractionField

-- Over a domain, with nonzero discriminant, the identity is read off the group law of the curve
-- over a fraction field `KK` of `O⟦z₁, z₂⟧`, where `dblAddXYZ` represents the sum of the two
-- points, which is the point with parameter `F`.
private theorem dblAddXYZ_formalW_eq_smul_of_Δ_ne_zero {O : Type*} [CommRing O] [IsDomain O]
    (W : WeierstrassCurve O) (hΔ : W.Δ ≠ 0) :
    (W.toProjective.map (algebraMap O (MvPowerSeries (Unit ⊕ Unit) O))).dblAddXYZ
        ![X (Sum.inl ()), -1, PowerSeries.subst (X (Sum.inl ())) W.formalW]
        ![X (Sum.inr ()), -1, PowerSeries.subst (X (Sum.inr ())) W.formalW] =
      -(W.toProjective.map (algebraMap O (MvPowerSeries (Unit ⊕ Unit) O))).dblAddY
        ![X (Sum.inl ()), -1, PowerSeries.subst (X (Sum.inl ())) W.formalW]
        ![X (Sum.inr ()), -1, PowerSeries.subst (X (Sum.inr ())) W.formalW] •
        ![formalAdd W, -1, PowerSeries.subst (formalAdd W) W.formalW] := by
  classical
  let KK := FractionRing (MvPowerSeries (Unit ⊕ Unit) O)
  set ρ := algebraMap (MvPowerSeries (Unit ⊕ Unit) O) KK
  set z₁ : MvPowerSeries (Unit ⊕ Unit) O := X (Sum.inl ())
  set z₂ : MvPowerSeries (Unit ⊕ Unit) O := X (Sum.inr ())
  set D := (W.toProjective.map (algebraMap O (MvPowerSeries (Unit ⊕ Unit) O))).dblAddXYZ
    ![z₁, -1, PowerSeries.subst z₁ W.formalW] ![z₂, -1, PowerSeries.subst z₂ W.formalW] with hDdef
  set F := subst (pairSubstitution z₁ z₂) (formalAdd W)
  have hF : F = formalAdd W := by
    have h : pairSubstitution z₁ z₂ = X := funext fun i ↦ by rcases i with ⟨⟩ | ⟨⟩ <;> rfl
    simp only [F, h, subst_self, id_eq]
  have hΔ' := W.fracCurve_Δ_ne_zero (σ := Unit ⊕ Unit) (KK := KK) hΔ
  set W' := fracCurve W (Unit ⊕ Unit) KK with hW'
  have hz₁ : constantCoeff z₁ = 0 := constantCoeff_X _
  have hz₂ : constantCoeff z₂ = 0 := constantCoeff_X _
  have hz₁0 : z₁ ≠ 0 := nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
  have hz₂0 : z₂ ≠ 0 := nonZeroDivisors.ne_zero X_mem_nonZeroDivisors
  -- the specialization `z₁ ↦ X`, `z₂ ↦ 0` separates the two parameters
  have hχ := hasSubst_coordSpecialize (O := O) (Sum.inl () : Unit ⊕ Unit)
  have hχ₁ : subst (coordSpecialize (Sum.inl ())) z₁ = PowerSeries.X :=
    subst_coordSpecialize_X_self _
  have hχ₂ : subst (coordSpecialize (Sum.inl ())) z₂ = 0 :=
    subst_coordSpecialize_X_of_ne (by simp)
  have hFc : constantCoeff F = 0 := constantCoeff_subst_pair_formalAdd W hz₁ hz₂
  have hF0 : F ≠ 0 := W.subst_pair_formalAdd_ne_zero hχ hz₁ hz₂ hχ₁ hχ₂
  -- read in `KK`, the law `dblAddXYZ` is nonzero, since its `Y`-coordinate is a unit, so it
  -- represents the sum of the two points, which is the parametrized point `θ(F)`
  have hN₁ := W.nonsingular_algebraMap_comp hΔ' hz₁
  have hN₂ := W.nonsingular_algebraMap_comp hΔ' hz₂
  have hD : W'.toProjective.dblAddXYZ (ρ ∘ ![z₁, -1, PowerSeries.subst z₁ W.formalW])
      (ρ ∘ ![z₂, -1, PowerSeries.subst z₂ W.formalW]) = ρ ∘ D := by
    rw [hW', fracCurve_def, ← map_map]
    exact Projective.map_dblAddXYZ ..
  have hDu : IsUnit (D 1) := by simpa [D] using W.isUnit_dblAddY_formalW
  have hD0 : ρ ∘ D ≠ 0 := fun h ↦ (hDu.map ρ).ne_zero (congrFun h 1)
  have hsum : Projective.Point.toAffine W'.toProjective (ρ ∘ D) =
      Projective.Point.toAffine W'.toProjective (ρ ∘ ![F, -1, PowerSeries.subst F W.formalW]) := by
    rw [← hD,
      Projective.Point.toAffine_of_equiv (Projective.dblAddXYZ_equiv_add hN₁ hN₂ (hD ▸ hD0)),
      Projective.Point.toAffine_add hN₁ hN₂, W.toAffine_algebraMap_comp_eq_thetaPoint hΔ' hz₁ hz₁0,
      W.toAffine_algebraMap_comp_eq_thetaPoint hΔ' hz₂ hz₂0,
      W.toAffine_algebraMap_comp_eq_thetaPoint hΔ' hFc hF0]
    exact W.thetaPoint_add_of_subst_separates hΔ' hχ hz₁ hz₂ hz₁0 hz₂0 hχ₁ hχ₂ hFc hF0
  have hDN : W'.toProjective.Nonsingular (ρ ∘ D) :=
    (Projective.equation_iff_nonsingular_of_Δ_ne_zero_of_ne_zero hΔ' hD0).mp
      (hD ▸ hN₁.left.dblAddXYZ hN₂.left)
  -- equal affine points are projectively equivalent: `ρ ∘ D = u • ρ ∘ (F, -1, w(F))`
  obtain ⟨u, hu⟩ := (Projective.Point.toAffine_eq_toAffine_iff hDN
    (W.nonsingular_algebraMap_comp hΔ' hFc)).mp hsum
  have h₁ : ρ (D 1) = -u := by simpa [Units.smul_def] using (congrFun hu 1).symm
  rw [← hF, ← Projective.dblAddXYZ_Y, ← hDdef]
  clear_value D
  funext k
  refine IsFractionRing.injective _ KK ?_
  have hk : ρ (D k) = u * ρ (![F, -1, PowerSeries.subst F W.formalW] k) := by
    simpa [Units.smul_def] using (congrFun hu k).symm
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_neg]
  linear_combination hk + ρ (![F, -1, PowerSeries.subst F W.formalW] k) * h₁

/-- *The Bosma–Lenstra addition law at the formal points.* Let $`z_1` and $`z_2` be the two
variables of $`R[\![z_1, z_2]\!]`. At the points $`[z_1 : -1 : w(z_1)]` and $`[z_2 : -1 : w(z_2)]`,
where $`w` is the $`w`-expansion of {lean}`W`, the addition law
{name (full := WeierstrassCurve.Projective.dblAddXYZ)}`dblAddXYZ` attached to the line $`Y = 0` is
$`-Y` times $`(F, -1, w(F))`, where $`Y` is its $`Y`-coordinate, a unit
({name}`isUnit_dblAddY_formalW`), and $`F = \operatorname{formalAdd}(W)` is the addition series of
the chord construction. No hypothesis is placed on {lean}`W` or on {lean}`R`. -/
theorem dblAddXYZ_formalW_eq_smul :
    (W.toProjective.map (algebraMap R (MvPowerSeries (Unit ⊕ Unit) R))).dblAddXYZ
        ![X (Sum.inl ()), -1, PowerSeries.subst (X (Sum.inl ())) W.formalW]
        ![X (Sum.inr ()), -1, PowerSeries.subst (X (Sum.inr ())) W.formalW] =
      -(W.toProjective.map (algebraMap R (MvPowerSeries (Unit ⊕ Unit) R))).dblAddY
        ![X (Sum.inl ()), -1, PowerSeries.subst (X (Sum.inl ())) W.formalW]
        ![X (Sum.inr ()), -1, PowerSeries.subst (X (Sum.inr ())) W.formalW] •
        ![formalAdd W, -1, PowerSeries.subst (formalAdd W) W.formalW] := by
  -- specialize the identity for the universal curve, whose base `ℤ[A₁, ⋯, A₆]` is a domain
  have key := dblAddXYZ_formalW_eq_smul_of_Δ_ne_zero Universal.curve Universal.curve_Δ_ne_zero
  set φ := MvPowerSeries.map (σ := Unit ⊕ Unit) W.specialize
  have hcurve : (Universal.curve.toProjective.map (algebraMap (MvPolynomial Coeff ℤ)
      (MvPowerSeries (Unit ⊕ Unit) (MvPolynomial Coeff ℤ)))).map φ =
        W.toProjective.map (algebraMap R (MvPowerSeries (Unit ⊕ Unit) R)) := by
    have h : φ.comp (algebraMap (MvPolynomial Coeff ℤ) _) =
        (algebraMap R (MvPowerSeries (Unit ⊕ Unit) R)).comp W.specialize :=
      RingHom.ext fun a ↦ by simp [φ, ← c_eq_algebraMap]
    refine (Universal.curve.map_map _ _).trans ?_
    rw [h, ← map_map]
    exact congrArg (fun V : WeierstrassCurve R ↦ V.map _) W.map_specialize
  have hpt (q : MvPowerSeries (Unit ⊕ Unit) (MvPolynomial Coeff ℤ)) (hq : constantCoeff q = 0) :
      φ ∘ ![q, -1, PowerSeries.subst q Universal.curve.formalW] =
        ![φ q, -1, PowerSeries.subst (φ q) W.formalW] := by
    funext k
    fin_cases k
    · rfl
    · simp
    · simp [φ, PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero hq),
        ← map_formalW]
  have h₁ := hpt (X (Sum.inl ())) (constantCoeff_X _)
  have h₂ := hpt (X (Sum.inr ())) (constantCoeff_X _)
  have hF := hpt _ (constantCoeff_formalAdd Universal.curve)
  simp only [φ, map_X, ← map_formalAdd, map_specialize] at h₁ h₂ hF
  rw [← h₁, ← h₂, ← hF, ← hcurve, Projective.map_dblAddXYZ, Projective.map_dblAddY, key]
  funext k
  fin_cases k <;> simp [φ]

end Algebra

universe u

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- *The addition morphism at the formal point.* Let $`z_1` and $`z_2` be the two variables of
$`R[\![z_1, z_2]\!]`. The Bosma–Lenstra addition morphism
$`E \times_{\operatorname{Spec} R} E \to E` of the projective model
$`E = \operatorname{projModel}(W)` sends the pair of formal points reparametrised by
$`X \mapsto z_1` and by $`X \mapsto z_2` to the formal point reparametrised by
$`X \mapsto F(z_1, z_2)`, where $`F = \operatorname{formalAdd}(W)` is the addition series of the
chord construction. That is, the group law of $`E`, written in the parameter $`z = -X / Y` at the
zero section, is the formal group law $`F`. -/
theorem lift_projModelFormalPoint_additionMorphism [W.IsElliptic] :
    pullback.lift
        (Spec.map (CommRingCat.ofHom (PowerSeries.substAlgHom
          (PowerSeries.HasSubst.X (S := R) (Sum.inl () : Unit ⊕ Unit))).toRingHom) ≫
            W.projModelFormalPoint)
        (Spec.map (CommRingCat.ofHom (PowerSeries.substAlgHom
          (PowerSeries.HasSubst.X (S := R) (Sum.inr () : Unit ⊕ Unit))).toRingHom) ≫
            W.projModelFormalPoint)
        (by simp only [Category.assoc, projModelFormalPoint_projModelOver, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]) ≫
          W.additionMorphism =
      Spec.map (CommRingCat.ofHom (PowerSeries.substAlgHom
        (PowerSeries.HasSubst.of_constantCoeff_zero W.constantCoeff_formalAdd)).toRingHom) ≫
          W.projModelFormalPoint := by
  simp only [SpecMap_substAlgHom_projModelFormalPoint]
  -- the `Y`-coordinate of `dblAddXYZ` is a unit, so the addition morphism is computed by that law,
  -- whose value is a unit multiple of `(F, -1, w(F))`
  have hY := W.isUnit_dblAddY_formalW
  rw [W.lift_projModelPoint_additionMorphism_of_isUnit_dblAddXYZ (m := 1) _ _
    (by simpa using hY), projModelPoint_eq_projModelPoint_iff]
  exact ⟨rfl, -hY.unit, by rw [dblAddXYZ_formalW_eq_smul, Units.smul_def, Units.val_neg,
    IsUnit.unit_spec]⟩

end WeierstrassCurve
