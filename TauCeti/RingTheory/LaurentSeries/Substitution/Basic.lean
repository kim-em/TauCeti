/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Derivative
public import TauCeti.RingTheory.LaurentSeries.Rescale
public import TauCeti.RingTheory.LaurentSeries.Substitution.Coordinate
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
public import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.LaurentSeries.Substitution.Order
import TauCeti.RingTheory.MvPowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# Substitution into formal Laurent series

Let $`K` be a field and $`\varphi \in K[[X]]` a nonzero power series with zero constant coefficient.
Mathlib's {name}`PowerSeries.subst` substitutes $`\varphi` into power series,
$`f \mapsto f (\varphi)`. Since $`\varphi` is nonzero, this is injective
({name}`PowerSeries.subst_eq_zero_iff`), and so it extends uniquely to a $`K`-algebra map
$`f \mapsto f (\varphi)` of the fraction field $`K((X))`. This file constructs that extension and
computes its effect on orders, valuations and coefficients.

Writing a Laurent series as $`f = X^N \cdot f_+` with $`N \in \mathbb{Z}` and $`f_+ \in K[[X]]`, the
substitution is $`f(\varphi) = \varphi^N \cdot f_+(\varphi)`, for every such representation
({forward}`TauCeti.LaurentSeries.substAlgHom_single_mul_coe`). If $`\varphi` has order $`e \ge 1`,
then $`\operatorname{ord}(f(\varphi)) = e \cdot \operatorname{ord} f`, so the valuation is raised to
the power $`e`. In particular the substitution is injective and continuous for the valuation
topology. Substitutions compose as power series do: substituting $`\varphi` and then $`\psi` is
substituting $`\varphi (\psi)`. The ramified substitution $`X \mapsto X^e` is the exponent embedding
$`n \mapsto e \cdot n` of Hahn series. Formal differentiation obeys the chain rule
$`D(f(\varphi)) = (Df)(\varphi)\, D\varphi`, and the residue obeys the finite-map formula
$`\operatorname{Res}(f(\varphi)\, D\varphi\, dX) = \operatorname{ord} \varphi \cdot \operatorname{Res}(f\, dX)`
in all characteristics (in particular, coordinate changes of order $`1` preserve the residue). For a
formal coordinate $`\varphi = u X + \cdots`, $`u \ne 0`, the substitution is the automorphism
$`\operatorname{substAlgEquiv}(\varphi)`, which
{module}`TauCeti.RingTheory.LaurentSeries.Substitution.Coordinate` constructs over every commutative
ring. Substitution is natural in the coefficient field: a field embedding $`K \to L`, applied to
every coefficient, carries $`f (\varphi)` to the substitution of the image of $`\varphi` into the
image of $`f`.

## Main definitions

* {forward}`TauCeti.LaurentSeries.substAlgHom`: the substitution $`f \mapsto f (\varphi)` as a
  $`K`-algebra map from $`K((X))` to $`K((X))`.
* {forward}`TauCeti.LaurentSeries.mvSubstAlgHom`: the multivariate substitution $`f \mapsto f (q)`
  as a $`K`-algebra map from $`K((X))` to $`KK` into any field extension $`KK` of
  {forward_lean}`MvPowerSeries σ K`.

## Main results

* {forward}`TauCeti.LaurentSeries.substAlgHom_coe` and
  {forward}`TauCeti.LaurentSeries.mvSubstAlgHom_coe`: on power series they evaluate
  {name}`PowerSeries.subst`.
* {forward}`TauCeti.LaurentSeries.substAlgHom_single_mul_coe`:
  $`(X^N \cdot f_+)(\varphi) = \varphi^N \cdot f_+(\varphi)`.
* {forward}`TauCeti.LaurentSeries.orderTop_substAlgHom`:
  $`\operatorname{ord}(f(\varphi)) = \operatorname{ord} \varphi \cdot \operatorname{ord} f`.
* {forward}`TauCeti.LaurentSeries.valuation_substAlgHom`:
  $`v(f(\varphi)) = v(f)^{\operatorname{ord} \varphi}`.
* {forward}`TauCeti.LaurentSeries.continuous_substAlgHom`: the substitution is continuous.
* {forward}`TauCeti.LaurentSeries.derivative_substAlgHom`: the chain rule for Laurent substitution.
* {forward}`TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative_eq_nsmul`: the finite-map
  residue formula
  $`\operatorname{Res}(f(\varphi)\, D\varphi\, dX) = \operatorname{ord} \varphi \cdot \operatorname{Res}(f\, dX)`,
  with coordinate-change invariance
  {forward}`TauCeti.LaurentSeries.coeff_neg_one_substAlgHom_mul_derivative` when
  $`\operatorname{ord} \varphi = 1`.
* {forward}`TauCeti.LaurentSeries.substAlgHom_comp_substAlgHom`:
  $`(f (\varphi)) (\psi) = f (\varphi (\psi))`.
* {forward}`TauCeti.LaurentSeries.coe_substAlgEquiv`: for a formal coordinate, the substitution
  automorphism $`\operatorname{substAlgEquiv}(\varphi)` is
  {forward (full := TauCeti.LaurentSeries.substAlgHom)}`substAlgHom`.
* {forward}`TauCeti.LaurentSeries.substOfIsUnit_eq_substAlgHom`: over a field, the substitution
  {name}`TauCeti.LaurentSeries.substOfIsUnit` of a unit of $`K((X))` is
  {forward (full := TauCeti.LaurentSeries.substAlgHom)}`substAlgHom`.
* {forward}`TauCeti.LaurentSeries.mapRingHom_substAlgHom`: naturality of substitution under
  coefficient-field embeddings.
* {forward}`TauCeti.LaurentSeries.substAlgHom_X_pow`: the substitution $`X \mapsto X^e` is
  {name}`HahnSeries.embDomainRingHom` along $`n \mapsto e \cdot n`, with coefficient formulas
  {forward}`TauCeti.LaurentSeries.coeff_substAlgHom_X_pow_mul` and
  {forward}`TauCeti.LaurentSeries.coeff_substAlgHom_X_pow_of_not_dvd`.
* {forward}`TauCeti.LaurentSeries.substAlgHom_X_pow_eq_expand`: for $`d > 0`, the substitution
  $`X \mapsto X^d` is the expansion {name}`LaurentSeries.expand` applied to $`K` and $`d`.
* {forward}`TauCeti.LaurentSeries.rescale_toAlgHom`: unit rescaling agrees with substitution
  $`X \mapsto a X`.
* {forward}`TauCeti.LaurentSeries.coeff_substAlgHom_C_mul_X`: the substitution $`X \mapsto a X`
  multiplies the coefficient of $`X^n` by $`a^n`, for every integer $`n`.
* {forward}`TauCeti.LaurentSeries.eq_zero_of_subst_X_single_smul_X`: a two-variable power series
  over a commutative ring $`R` whose substitution at $`(X, T X)` in $`R((T))[[X]]` vanishes is zero.
-/

public section

open scoped LaurentSeries PowerSeries
open HahnSeries PowerSeries WithZero

namespace TauCeti.LaurentSeries

variable {K : Type*} [Field K]

section MvSubst

variable {σ : Type*} (KK : Type*) [Field KK] [Algebra K KK]
  [Algebra (MvPowerSeries σ K) KK] [IsScalarTower K (MvPowerSeries σ K) KK]
  [FaithfulSMul (MvPowerSeries σ K) KK] {q : MvPowerSeries σ K}

/-- Substitution $`f \mapsto f (q)` of a nonzero multivariate power series
{lean}`q : MvPowerSeries σ K` of zero constant coefficient into Laurent series, valued in any field
extension {lean}`KK` of {lean}`MvPowerSeries σ K`. -/
noncomputable def mvSubstAlgHom (hq : MvPowerSeries.constantCoeff q = 0) (hq₀ : q ≠ 0) :
    K⸨X⸩ →ₐ[K] KK :=
  have hinj : Function.Injective ((IsScalarTower.toAlgHom K (MvPowerSeries σ K) KK).comp
      (PowerSeries.substAlgHom (R := K) (HasSubst.of_constantCoeff_zero hq))) := by
    rw [AlgHom.coe_comp]
    exact (FaithfulSMul.algebraMap_injective (MvPowerSeries σ K) KK).comp
      (PowerSeries.substAlgHom_injective (.of_constantCoeff_zero hq) hq₀)
  IsFractionRing.liftAlgHom hinj

/-- On power series, {name}`mvSubstAlgHom` evaluates {name}`PowerSeries.subst` at $`q` inside
{lean}`KK`. -/
@[simp]
theorem mvSubstAlgHom_coe (hq : MvPowerSeries.constantCoeff q = 0) (hq₀ : q ≠ 0) (f : K⟦X⟧) :
    mvSubstAlgHom KK hq hq₀ (f : K⸨X⸩) = algebraMap (MvPowerSeries σ K) KK (f.subst q) := by
  rw [mvSubstAlgHom, IsFractionRing.coe_liftAlgHom, ← _root_.LaurentSeries.coe_algebraMap,
    IsFractionRing.lift_algebraMap]
  simp [coe_substAlgHom]

/-- Multivariate substitution sends the variable $`X` = {lean}`(single 1 1 : K⸨X⸩)` to {lean}`q`. -/
theorem mvSubstAlgHom_single_one (hq : MvPowerSeries.constantCoeff q = 0) (hq₀ : q ≠ 0) :
    mvSubstAlgHom KK hq hq₀ (single 1 1) = algebraMap (MvPowerSeries σ K) KK q := by
  rw [← PowerSeries.coe_X, mvSubstAlgHom_coe, subst_X (.of_constantCoeff_zero hq)]

/-- Multivariate substitution sends the monomial $`a X^n`, for every integer {lean}`n`, to $`a q^n`.
-/
@[simp]
theorem mvSubstAlgHom_single (hq : MvPowerSeries.constantCoeff q = 0) (hq₀ : q ≠ 0)
    (n : ℤ) (a : K) :
    mvSubstAlgHom KK hq hq₀ (single n a) =
      algebraMap K KK a * (algebraMap (MvPowerSeries σ K) KK q) ^ n := by
  rw [← mul_one a, ← zero_add n, ← single_mul_single, mul_one, zero_add, map_mul,
    RatFunc.single_zpow, map_zpow₀, mvSubstAlgHom_single_one, ← HahnSeries.C_apply,
    ← _root_.LaurentSeries.algebraMap_apply, AlgHom.commutes]

/-- Writing a Laurent series as $`X^N \cdot f_+` with $`f_+` a power series, its multivariate
substitution is $`q^N \cdot f_+(q)`. -/
theorem mvSubstAlgHom_single_mul_coe (hq : MvPowerSeries.constantCoeff q = 0) (hq₀ : q ≠ 0)
    (N : ℤ) (f : K⟦X⟧) :
    mvSubstAlgHom KK hq hq₀ (single N 1 * (f : K⸨X⸩)) =
      (algebraMap (MvPowerSeries σ K) KK q) ^ N *
        algebraMap (MvPowerSeries σ K) KK (f.subst q) := by
  rw [map_mul, mvSubstAlgHom_single, mvSubstAlgHom_coe, map_one, one_mul]

end MvSubst

variable {φ : K⟦X⟧} (hφ : constantCoeff φ = 0) (hφ₀ : φ ≠ 0)

/-- Substitution $`f \mapsto f (\varphi)` of a nonzero power series {lean}`φ` with zero constant
coefficient into Laurent series, as a {lean}`K`-algebra map. It is the unique extension of
{name}`PowerSeries.subst` to the fraction field {lean}`K⸨X⸩` of {lean}`K⟦X⟧`. -/
noncomputable def substAlgHom : K⸨X⸩ →ₐ[K] K⸨X⸩ :=
  mvSubstAlgHom K⸨X⸩ hφ hφ₀

/-- On power series, substitution into Laurent series is {name}`PowerSeries.subst`. -/
@[simp]
theorem substAlgHom_coe (f : K⟦X⟧) :
    substAlgHom hφ hφ₀ (f : K⸨X⸩) = ((f.subst φ : K⟦X⟧) : K⸨X⸩) :=
  (mvSubstAlgHom_coe K⸨X⸩ hφ hφ₀ f).trans <| by rw [_root_.LaurentSeries.coe_algebraMap]

/-- Substitution sends the variable $`X` = {lean}`(single 1 1 : K⸨X⸩)` to {lean}`φ`. -/
theorem substAlgHom_single_one : substAlgHom hφ hφ₀ (single 1 1) = (φ : K⸨X⸩) :=
  (mvSubstAlgHom_single_one K⸨X⸩ hφ hφ₀).trans <| by rw [_root_.LaurentSeries.coe_algebraMap]

/-- Substitution sends the monomial $`a X^n`, for every integer {lean}`n`, to $`a \varphi^n`. -/
@[simp]
theorem substAlgHom_single (n : ℤ) (a : K) :
    substAlgHom hφ hφ₀ (single n a) = HahnSeries.C a * (φ : K⸨X⸩) ^ n :=
  (mvSubstAlgHom_single K⸨X⸩ hφ hφ₀ n a).trans <| by
    rw [_root_.LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      _root_.LaurentSeries.coe_algebraMap]

/-- Writing a Laurent series as $`X^N \cdot f_+` with $`f_+` a power series, its substitution is
$`\varphi^N \cdot f_+(\varphi)`. Since {name}`substAlgHom` does not depend on the representation,
neither does this expression. -/
theorem substAlgHom_single_mul_coe (N : ℤ) (f : K⟦X⟧) :
    substAlgHom hφ hφ₀ (single N 1 * (f : K⸨X⸩)) =
      (φ : K⸨X⸩) ^ N * ((f.subst φ : K⟦X⟧) : K⸨X⸩) :=
  (mvSubstAlgHom_single_mul_coe K⸨X⸩ hφ hφ₀ N f).trans <| by
    rw [_root_.LaurentSeries.coe_algebraMap]

/-- Over a field, the substitution {name}`TauCeti.LaurentSeries.substOfIsUnit` of a power series
{lean}`f` that is a unit of {lean}`K⸨X⸩` is the substitution {name}`substAlgHom` of the nonzero
series {lean}`f` of zero constant coefficient. -/
theorem substOfIsUnit_eq_substAlgHom {f : K⟦X⟧} (hf : IsUnit (f : K⸨X⸩))
    (h₀ : constantCoeff f = 0) (hf₀ : f ≠ 0) (H : K⸨X⸩) :
    substOfIsUnit hf H = substAlgHom h₀ hf₀ H := by
  rw [← substOfIsUnitRingHom_apply hf (HasSubst.of_constantCoeff_zero' h₀),
    ← ringHom_eq_substOfIsUnitRingHom hf _ (substAlgHom h₀ hf₀ : K⸨X⸩ →+* K⸨X⸩) fun P ↦ by
      rw [RingHom.coe_coe, substAlgHom_coe], RingHom.coe_coe]

section MvSubstComp

variable {σ : Type*} (KK : Type*) [Field KK] [Algebra K KK]
  [Algebra (MvPowerSeries σ K) KK] [IsScalarTower K (MvPowerSeries σ K) KK]
  [FaithfulSMul (MvPowerSeries σ K) KK] {q : MvPowerSeries σ K}

/-- Substituting {lean}`φ : K⟦X⟧` and then {lean}`q : MvPowerSeries σ K` is substituting
$`\varphi (q)`. -/
theorem mvSubstAlgHom_comp_substAlgHom (hq : MvPowerSeries.constantCoeff q = 0) (hq₀ : q ≠ 0) :
    (mvSubstAlgHom KK hq hq₀).comp (substAlgHom hφ hφ₀) =
      mvSubstAlgHom KK (constantCoeff_subst_eq_zero hq φ hφ)
        ((subst_eq_zero_iff hq hq₀).not.mpr hφ₀) := by
  refine AlgHom.toRingHom_injective (IsFractionRing.ringHom_ext (A := K⟦X⟧) fun f ↦ ?_)
  rw [RingHom.coe_coe, RingHom.coe_coe, AlgHom.comp_apply, _root_.LaurentSeries.coe_algebraMap,
    substAlgHom_coe, mvSubstAlgHom_coe,
    subst_comp_subst_apply (.of_constantCoeff_zero' hφ) (.of_constantCoeff_zero hq)]
  exact (mvSubstAlgHom_coe KK _ _ f).symm

/-- Substituting {lean}`φ : K⟦X⟧` and then {lean}`q : MvPowerSeries σ K` is substituting
$`\varphi (q)`. -/
theorem mvSubstAlgHom_comp_substAlgHom_apply (hq : MvPowerSeries.constantCoeff q = 0)
    (hq₀ : q ≠ 0) (f : K⸨X⸩) :
    mvSubstAlgHom KK hq hq₀ (substAlgHom hφ hφ₀ f) =
      mvSubstAlgHom KK (constantCoeff_subst_eq_zero hq φ hφ)
        ((subst_eq_zero_iff hq hq₀).not.mpr hφ₀) f :=
  congr($(mvSubstAlgHom_comp_substAlgHom hφ hφ₀ KK hq hq₀) f)

end MvSubstComp

/-- Substitution into Laurent series is injective. -/
theorem substAlgHom_injective : Function.Injective (substAlgHom hφ hφ₀) :=
  (substAlgHom hφ hφ₀).toRingHom.injective

/-- Substituting {lean}`φ` raises the valuation to the power $`\operatorname{ord} \varphi`. -/
theorem valuation_substAlgHom (f : K⸨X⸩) :
    Valued.v (substAlgHom hφ hφ₀ f) = Valued.v f ^ φ.order.toNat := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero, map_zero, zero_pow (toNat_order_ne_zero hφ hφ₀)]
  -- `f = X ^ n * g` with `n = ord f` and `g` a unit, so `f (φ) = φ ^ n * g (φ)`
  have hg := (isUnit_powerSeriesPart hf).map (PowerSeries.substAlgHom (.of_constantCoeff_zero' hφ))
  rw [coe_substAlgHom] at hg
  nth_rw 1 [← f.single_order_mul_powerSeriesPart]
  rw [substAlgHom_single_mul_coe, map_mul, map_zpow₀, valuation_coe hφ₀,
    valuation_coe_of_isUnit hg, mul_one, valuation_eq_exp_neg_order hf, ← exp_zsmul,
    ← exp_nsmul, exp_inj, smul_neg, smul_neg, smul_eq_mul, nsmul_eq_mul, mul_comm]

/-- Substitution multiplies the order by $`\operatorname{ord} \varphi`, including the value
{lean}`(⊤ : WithTop ℤ)` of the zero series. -/
theorem orderTop_substAlgHom (f : K⸨X⸩) :
    (substAlgHom hφ hφ₀ f).orderTop = φ.order.toNat • f.orderTop := by
  let d : ℕ+ := ⟨φ.order.toNat, Nat.pos_of_ne_zero (toNat_order_ne_zero hφ hφ₀)⟩
  let u := Unit_of_divided_by_X_pow_order φ
  apply orderTop_map_of_subst_X_pow_mul d u (substAlgHom hφ hφ₀).toRingHom
  intro p
  simp [d, u, Unit_of_divided_by_X_pow_order_nonzero hφ₀, X_pow_order_mul_divXPowOrder,
    substAlgHom_coe]

/-- Substituting {lean}`φ` multiplies the order by $`\operatorname{ord} \varphi`. -/
theorem order_substAlgHom (f : K⸨X⸩) :
    (substAlgHom hφ hφ₀ f).order = φ.order.toNat * f.order := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have h := orderTop_substAlgHom hφ hφ₀ f
  rw [← order_eq_orderTop_of_ne_zero ((map_ne_zero _).mpr hf), ← order_eq_orderTop_of_ne_zero hf,
    ← WithTop.coe_nsmul, nsmul_eq_mul] at h
  exact WithTop.coe_eq_coe.mp h

/-- Substitution into Laurent series is continuous for the valuation topology. -/
theorem continuous_substAlgHom : Continuous (substAlgHom hφ hφ₀) := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero]
  -- the valuation ball of radius `min γ 1` is mapped into the ball of radius `γ`
  refine ((Valued.hasBasis_nhds_zero _ _).tendsto_iff (Valued.hasBasis_nhds_zero _ _)).mpr
    fun γ _ ↦ ⟨min γ 1, trivial, fun f hf ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Units.min_val, Units.val_one, lt_min_iff] at hf ⊢
  have h : Valued.v.restrict (substAlgHom hφ hφ₀ f) = Valued.v.restrict f ^ φ.order.toNat := by
    rw [← map_pow, Valuation.restrict_inj, map_pow, valuation_substAlgHom]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (toNat_order_ne_zero hφ hφ₀)
  rw [h, hm, pow_succ]
  exact (mul_le_of_le_one_left' (pow_le_one hf.2.le m)).trans_lt hf.1

/-- *Chain rule for Laurent series substitution.* The derivative of $`f (\varphi)` is
$`(Df)(\varphi) \cdot D\varphi`. -/
theorem derivative_substAlgHom (f : K⸨X⸩) :
    _root_.LaurentSeries.derivative K (substAlgHom hφ hφ₀ f) =
      substAlgHom hφ hφ₀ (_root_.LaurentSeries.derivative K f) *
        _root_.LaurentSeries.derivative K (φ : K⸨X⸩) := by
  have hpow :
      _root_.LaurentSeries.derivative K ((φ : K⸨X⸩) ^ f.order) =
        f.order • (φ : K⸨X⸩) ^ (f.order - 1) •
          _root_.LaurentSeries.derivative K (φ : K⸨X⸩) := by
    rw [← TauCeti.laurentSeriesDerivation_apply,
      (TauCeti.laurentSeriesDerivation K).leibniz_zpow,
      TauCeti.laurentSeriesDerivation_apply]
  have hseries :
      _root_.LaurentSeries.derivative K
          ((f.powerSeriesPart.subst φ : K⟦X⟧) : K⸨X⸩) =
        (((d⁄dX f.powerSeriesPart).subst φ : K⟦X⟧) : K⸨X⸩) *
          _root_.LaurentSeries.derivative K (φ : K⸨X⸩) := by
    rw [← PowerSeries.coe_derivative, PowerSeries.derivative_subst (.of_constantCoeff_zero' hφ),
      PowerSeries.coe_mul, PowerSeries.coe_derivative]
  rw [← f.single_order_mul_powerSeriesPart, substAlgHom_single_mul_coe,
    _root_.LaurentSeries.derivative_mul, hpow, hseries,
    _root_.LaurentSeries.derivative_single_mul_coe]
  simp only [map_add, map_mul, substAlgHom_single, substAlgHom_coe]
  simp only [HahnSeries.C_one, mul_one, smul_eq_mul, zsmul_eq_mul, map_intCast]
  ring

/-- *Finite-map residue formula for Laurent series substitution.* Substituting a nonzero power
series {lean}`φ` of zero constant coefficient multiplies the residue of $`f\, dX` by
{lean}`φ.order.toNat`, in all characteristics:
$`\operatorname{Res}(f(\varphi)\, D\varphi\, dX) = \operatorname{ord} \varphi \cdot \operatorname{Res}(f\, dX)`.
-/
theorem coeff_neg_one_substAlgHom_mul_derivative_eq_nsmul (f : K⸨X⸩) :
    (substAlgHom hφ hφ₀ f * _root_.LaurentSeries.derivative K (φ : K⸨X⸩)).coeff (-1) =
      φ.order.toNat • f.coeff (-1) := by
  refine _root_.LaurentSeries.coeff_neg_one_map_mul_derivative_eq_nsmul
    (substAlgHom hφ hφ₀).toRingHom ?_ ?_ (substAlgHom_single_one hφ hφ₀) f
  · intro c
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← _root_.LaurentSeries.algebraMap_apply, AlgHom.commutes]
  · intro g hg
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, valuation_substAlgHom]
    exact pow_le_one hg _

/-- *Coordinate-change invariance of the residue ($`\operatorname{ord} \varphi = 1`).* If {lean}`φ`
has order one, then $`\operatorname{Res}(f(\varphi)\, D\varphi\, dX) = \operatorname{Res}(f\, dX)`.
-/
theorem coeff_neg_one_substAlgHom_mul_derivative (hφ₁ : φ.order = 1) (f : K⸨X⸩) :
    (substAlgHom hφ hφ₀ f * _root_.LaurentSeries.derivative K (φ : K⸨X⸩)).coeff (-1) =
      f.coeff (-1) := by
  rw [coeff_neg_one_substAlgHom_mul_derivative_eq_nsmul, hφ₁, ENat.toNat_one, one_smul]

/-- Substituting {lean}`φ` and then {lean}`ψ` is substituting $`\varphi (\psi)`. The hypotheses on
$`\varphi (\psi)` follow from those on {lean}`φ` and {lean}`ψ`
({name}`PowerSeries.constantCoeff_subst_eq_zero`, {name}`PowerSeries.subst_eq_zero_iff`). -/
theorem substAlgHom_comp_substAlgHom {ψ : K⟦X⟧} (hψ : constantCoeff ψ = 0) (hψ₀ : ψ ≠ 0) :
    (substAlgHom hψ hψ₀).comp (substAlgHom hφ hφ₀) =
      substAlgHom (constantCoeff_subst_eq_zero hψ φ hφ)
        ((subst_eq_zero_iff hψ hψ₀).not.mpr hφ₀) :=
  mvSubstAlgHom_comp_substAlgHom hφ hφ₀ K⸨X⸩ hψ hψ₀

/-- Substituting {lean}`φ` and then {lean}`ψ` is substituting $`\varphi (\psi)`. -/
theorem substAlgHom_comp_substAlgHom_apply {ψ : K⟦X⟧} (hψ : constantCoeff ψ = 0) (hψ₀ : ψ ≠ 0)
    (f : K⸨X⸩) :
    substAlgHom hψ hψ₀ (substAlgHom hφ hφ₀ f) =
      substAlgHom (constantCoeff_subst_eq_zero hψ φ hφ)
        ((subst_eq_zero_iff hψ hψ₀).not.mpr hφ₀) f :=
  mvSubstAlgHom_comp_substAlgHom_apply hφ hφ₀ K⸨X⸩ hψ hψ₀ f

/-- Substituting {name}`X` is the identity. -/
@[simp]
theorem substAlgHom_X :
    substAlgHom (K := K) (φ := X) constantCoeff_X X_ne_zero = AlgHom.id K K⸨X⸩ := by
  refine AlgHom.toRingHom_injective (IsFractionRing.ringHom_ext (A := K⟦X⟧) fun f ↦ ?_)
  rw [RingHom.coe_coe, RingHom.coe_coe, _root_.LaurentSeries.coe_algebraMap, substAlgHom_coe,
    X_subst, AlgHom.id_apply]

/-- The ramified substitution $`X \mapsto X^e`, for $`e \ne 0`, multiplies all exponents by
{lean}`e`: it is the exponent embedding {name}`HahnSeries.embDomainRingHom` along
$`n \mapsto e \cdot n`. -/
theorem substAlgHom_X_pow {e : ℕ} (he : e ≠ 0) :
    (substAlgHom (K := K) (φ := X ^ e) (by simp [he]) (pow_ne_zero e X_ne_zero) :
        K⸨X⸩ →+* K⸨X⸩) =
      embDomainRingHom (AddMonoidHom.mulLeft (e : ℤ)) (mul_right_injective₀ (by exact_mod_cast he))
        (fun _ _ ↦ mul_le_mul_iff_right₀ (by omega)) := by
  refine IsFractionRing.ringHom_ext (A := K⟦X⟧) fun f ↦ ?_
  rw [RingHom.coe_coe, _root_.LaurentSeries.coe_algebraMap, substAlgHom_coe]
  ext n
  simp only [embDomainRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  by_cases hn : (e : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ : ∃ k, AddMonoidHom.mulLeft (e : ℤ) k = n := ⟨_, Int.mul_ediv_cancel' hn⟩
    refine Eq.trans ?_ (embDomain_coeff (a := k)).symm
    have he' : (0 : ℤ) < e := by omega
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, AddMonoidHom.coe_mulLeft,
      coeff_subst_X_pow he, Int.natAbs_mul, Int.natAbs_natCast,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero he), ite_eq_left (dvd_mul_right _ _),
      Algebra.algebraMap_self_apply]
    simp only [← not_le, mul_nonneg_iff_of_pos_left he']
  · -- off the multiples of `e`, both coefficients vanish
    refine Eq.trans ?_ (embDomain_of_notMem_range fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩).symm
    rw [PowerSeries.coeff_coe, ite_eq_left_iff, not_lt, coeff_subst_X_pow he, ite_eq_right]
    · exact fun _ ↦ rfl
    · exact fun h ↦ hn (Int.natCast_dvd.mpr h)

/-- The ramified substitution $`X \mapsto X^e` moves the coefficient of $`X^n` to $`X^{e \cdot n}`.
-/
@[simp]
theorem coeff_substAlgHom_X_pow_mul {e : ℕ} (he : e ≠ 0) (f : K⸨X⸩) (n : ℤ) :
    (substAlgHom (φ := X ^ e) (by simp [he]) (pow_ne_zero e X_ne_zero) f).coeff (e * n) =
      f.coeff n := by
  rw [← AlgHom.coe_toRingHom, substAlgHom_X_pow he]
  exact embDomain_coeff

/-- After the ramified substitution $`X \mapsto X^e`, only exponents divisible by {lean}`e` occur.
-/
theorem coeff_substAlgHom_X_pow_of_not_dvd {e : ℕ} (he : e ≠ 0) (f : K⸨X⸩) {n : ℤ}
    (hn : ¬(e : ℤ) ∣ n) :
    (substAlgHom (φ := X ^ e) (by simp [he]) (pow_ne_zero e X_ne_zero) f).coeff n = 0 := by
  rw [← AlgHom.coe_toRingHom, substAlgHom_X_pow he]
  exact embDomain_of_notMem_range fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩

/-- The ramified substitution $`X \mapsto X^d`, for $`d > 0`, is the expansion
{lean}`LaurentSeries.expand K d`. -/
theorem substAlgHom_X_pow_eq_expand (d : ℕ+) :
    substAlgHom (K := K) (φ := X ^ (d : ℕ)) (by simp) (pow_ne_zero _ X_ne_zero) =
      _root_.LaurentSeries.expand K d := by
  ext f n
  by_cases hn : (d : ℤ) ∣ n
  · obtain ⟨k, rfl⟩ := hn
    rw [_root_.LaurentSeries.coeff_expand_mul]
    exact coeff_substAlgHom_X_pow_mul d.ne_zero f k
  · rw [_root_.LaurentSeries.coeff_expand_of_not_dvd d f hn]
    exact coeff_substAlgHom_X_pow_of_not_dvd d.ne_zero f hn

/-- Rescaling by {lean}`a` is the substitution $`X \mapsto a X`, so it inherits, for instance,
continuity and the chain rule from {name}`substAlgHom`. -/
theorem rescale_toAlgHom (a : Kˣ) :
    ⇑(rescale a) = substAlgHom (φ := PowerSeries.C (a : K) * X) (by simp) (by simp) := by
  -- `rescale a` is linear for the coefficientwise `K`-action on `K⸨X⸩`, so it is compared with
  -- `substAlgHom` as a ring homomorphism.
  have h := IsFractionRing.ringHom_ext (A := K⟦X⟧) (f1 := (rescale a : K⸨X⸩ →+* K⸨X⸩))
    (f2 := (substAlgHom (φ := PowerSeries.C (a : K) * X) (by simp) (by simp) :
      K⸨X⸩ →+* K⸨X⸩)) fun f ↦ by
    simp [rescale_coe, substAlgHom_coe, ← smul_eq_C_mul, ← rescale_eq_subst]
  exact congr(⇑$h)

/-- Substituting $`X \mapsto a X`, for $`a \ne 0`, multiplies the coefficient of $`X^n` by $`a^n`,
for every integer {lean}`n`. -/
@[simp]
theorem coeff_substAlgHom_C_mul_X {a : K} (ha : a ≠ 0) (f : K⸨X⸩) (n : ℤ) :
    (substAlgHom (φ := C a * X) (by simp) (by simp [ha]) f).coeff n = a ^ n * f.coeff n := by
  obtain ⟨u, rfl⟩ : ∃ u : Kˣ, (u : K) = a := ⟨Units.mk0 a ha, rfl⟩
  rw [← rescale_toAlgHom u, coeff_rescale,
    Units.val_zpow_eq_zpow_val]

/-! ### Naturality in the coefficient field -/

section map

variable {L : Type*} [Field L] (σ : K →+* L)

/-- Substitution into Laurent series is natural in the coefficient field: applying a field embedding
{lean}`σ : K →+* L` to the coefficients of $`f (\varphi)` gives the substitution of the image
{lean}`ψ` of {lean}`φ` into the image of {lean}`f`. The image {lean}`ψ` is passed explicitly, with
its (automatic) side conditions, so that it can be given in normal form, such as $`X^e` for the
ramified substitution. -/
theorem mapRingHom_substAlgHom {ψ : L⟦X⟧} (hψ : constantCoeff ψ = 0) (hψ₀ : ψ ≠ 0)
    (h : PowerSeries.map σ φ = ψ) (f : K⸨X⸩) :
    mapRingHom σ (substAlgHom hφ hφ₀ f) = substAlgHom hψ hψ₀ (mapRingHom σ f) := by
  subst h
  have hφu : IsUnit (φ : K⸨X⸩) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ ofPowerSeries_injective).mpr hφ₀)
  have hψu : IsUnit ((PowerSeries.map σ φ : L⟦X⟧) : L⸨X⸩) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ ofPowerSeries_injective).mpr hψ₀)
  rw [← substOfIsUnit_eq_substAlgHom hφu, ← substOfIsUnit_eq_substAlgHom hψu, mapRingHom_apply,
    mapRingHom_apply, map_substOfIsUnit σ hφu (.of_constantCoeff_zero' hφ) hψu]

end map

/-! ### Substitution of formal coordinates -/

/-- Over a field, the substitution automorphism {lean}`TauCeti.LaurentSeries.substAlgEquiv φ` of a
formal coordinate, defined over any commutative ring, is the substitution {name}`substAlgHom` of the
nonzero series {lean}`φ` of zero constant coefficient. -/
theorem coe_substAlgEquiv (φ : FormalCoordinate K) :
    ⇑(substAlgEquiv φ) = substAlgHom φ.constantCoeff_toPowerSeries φ.toPowerSeries_ne_zero :=
  congr($((algHom_eq_substAlgEquiv φ _ fun f ↦ by
    rw [substAlgHom_coe, FormalCoordinate.substAlgEquiv_apply]).symm))

/-- A two-variable power series $`f \in R[[X_0, X_1]]` over a commutative ring {lean}`R` whose
substitution along $`(X, T X)` in $`R((T))[[X]]` (with {forward_lean}`T = HahnSeries.single 1 1`)
vanishes is zero. -/
theorem eq_zero_of_subst_X_single_smul_X {R : Type*} [CommRing R] {f : MvPowerSeries (Fin 2) R}
    (h : MvPowerSeries.subst
      ![(PowerSeries.X : R⸨X⸩⟦X⟧), (HahnSeries.single 1 (1 : R) : R⸨X⸩) • PowerSeries.X]
      (f.map (algebraMap R R⸨X⸩)) = 0) :
    f = 0 := by
  ext d
  rw [MvPowerSeries.coeff_zero]
  have hc := congrArg (fun g : R⸨X⸩⟦X⟧ ↦ (PowerSeries.coeff (d 0 + d 1) g).coeff (d 1)) h
  rw [MvPowerSeries.coeff_subst_X_smul_X, (PowerSeries.coeff (d 0 + d 1)).map_zero,
    HahnSeries.coeff_zero, HahnSeries.coeff_sum] at hc
  rw [Finset.sum_eq_single (d 1)] at hc
  · have hd : Finsupp.single (0 : Fin 2) (d 0 + d 1 - d 1) + Finsupp.single 1 (d 1) = d := by
      ext i
      fin_cases i <;> simp
    simpa only [hd, MvPowerSeries.coeff_map, HahnSeries.single_pow, nsmul_eq_mul, mul_one,
      one_pow, coeff_algebraMap_mul, HahnSeries.coeff_single_same] using hc
  · intro b _ hb_ne
    rw [MvPowerSeries.coeff_map, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
      coeff_algebraMap_mul, HahnSeries.coeff_single_of_ne (by exact_mod_cast hb_ne.symm),
      mul_zero]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

end TauCeti.LaurentSeries
