/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ArithmeticSubgroups
public import TauCeti.NumberTheory.ModularForms.Norm.Cusps
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.GroupAction.Period
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.NumberTheory.Modular.Stabilizer
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The projective valence formula

For a finite-index $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` the general-level valence formula
{name}`TauCeti.ModularForm.valence_formula_finiteIndex` is read on the *full* coset space: its
interior weights are $`2 / |\operatorname{Stab}_{\Gamma} P|`, its cusp terms are indexed by the
$`T`-orbits on $`\operatorname{SL}(2, \mathbb{Z}) / \Gamma`, and its total is
$`k \cdot [\operatorname{SL}(2, \mathbb{Z}) : \Gamma] / 12`. This file reads the same identity on
the effective quotient $`\pm\Gamma \backslash \mathbb{H}`, the quotient by the image of $`\Gamma` in
$`\operatorname{PSL}(2, \mathbb{Z})`:

$`\sum_{P \in \Gamma \backslash \mathbb{H}} \operatorname{ord}_P f / e_P + \sum_{\text{cusps } c \text{ of } \Gamma} \operatorname{ord}_c f = k \cdot [\operatorname{SL}(2, \mathbb{Z}) : \pm\Gamma] / 12`,

where $`e_P` is the effective elliptic order and $`\operatorname{ord}_c f` is the geometric order at
the cusp (Diamond–Shurman, §3.2 with the author errata for pp. 74–75, and §3.3).

The passage divides the whole native identity by $`\delta = [\pm\Gamma : \Gamma]`, which is $`1`
when $`-I \in \Gamma` and $`2` otherwise; no unconditional factor $`2` enters.

* *Interior.* The effective elliptic order $`e_P`
  ({name}`TauCeti.ModularGroup.ellipticOrderOnSubgroupOrbit`, defined in
  {module}`TauCeti.NumberTheory.Modular.Stabilizer`) is the order of the stabiliser of $`P` in the
  image of $`\Gamma` in $`\operatorname{PSL}(2, \mathbb{Z})`. The matrix stabiliser order is
  $`|\Gamma \cap \{\pm I\}| \cdot e_P`, and $`|\Gamma \cap \{\pm I\}| \cdot \delta = 2`, so the
  native weight $`2 / |\operatorname{Stab}_{\Gamma} P|` is $`\delta / e_P`.
* *Cusps.* The cusps of $`\Gamma` are indexed by the $`T`-orbits on the cosets of $`\pm\Gamma`, that
  is by the double cosets
  $`\langle \pm T \rangle \backslash \operatorname{SL}(2, \mathbb{Z}) / \Gamma`. At the cusp of a
  coset $`x (\pm\Gamma)`, of geometric width $`h` (the least $`h > 0` with
  $`x^{-1} T^h x \in \pm\Gamma`), the geometric order is
  $`\operatorname{orderAtCusp}(h, f \mid[k] x^{-1})`: half the exponent of the leading term of the
  expansion in $`q_{2h}`. At a regular cusp, where $`f \mid[k] x^{-1}` is $`h`-periodic, this is the
  exponent in $`q_h`; at an irregular cusp it is half an odd integer exactly when the weight is odd.
  It does not depend on the representative $`x`
  ({forward (full := TauCeti.ModularForm.geometricOrderAtCusp_mk)}`geometricOrderAtCusp_mk`). Every
  cusp translation orbit of $`\Gamma` over a cusp $`c` of $`\pm\Gamma` has width $`m \mid 2h`, and
  its native order is $`m / h` times the geometric order at $`c`; the widths over $`c` add up to
  $`\delta \cdot h`, so the native cusp terms over $`c` add up to
  $`\delta \cdot \operatorname{ord}_c f`.

## Main definitions

* {forward}`TauCeti.ModularForm.geometricOrderAtCusp`: the geometric order of a form at a cusp of
  $`\Gamma`.

## Main results

* {forward}`TauCeti.ModularForm.weightedOrderOfVanishingOnSubgroupOrbit_eq_relIndex_mul_div`: the
  native interior weight is $`[\pm\Gamma : \Gamma] \cdot \operatorname{ord}_P f / e_P`.
* {forward (full := TauCeti.ModularForm.cuspTranslationOrbitWidth_dvd_two_mul_cuspTranslationOrbitWidth_adjoinNegOne)}`cuspTranslationOrbitWidth_dvd_two_mul_cuspTranslationOrbitWidth_adjoinNegOne`
  (in the namespace TauCeti.ModularForm): a cusp translation orbit of $`\Gamma` has width dividing
  twice the width of the cusp below it.
* {forward}`TauCeti.SlashInvariantForm.isBoundedAtImInfty_quotientFunc_mk` and
  {forward}`TauCeti.SlashInvariantForm.analyticAt_cuspFunction_quotientFunc_mk`: at a cusp of
  positive width $`h` the coset factor of a modular form is bounded at $`i\infty`, and its cusp
  function in $`q_{2h}` is analytic at $`0`, for every
  $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`, of finite index or not.
* {forward}`TauCeti.ModularForm.geometricOrderAtCusp_mk`: the geometric order may be read at any
  representative of the cusp.
* {forward}`TauCeti.ModularForm.geometricOrderAtCusp_mk_of_periodic`: at a regular cusp the
  geometric order is the exponent in $`q_h`.
* {forward}`TauCeti.ModularForm.geometricOrderAtCusp_eq_add_of_coe_eq_mul` and
  {forward}`ModularForm.geometricOrderAtCusp_mul`: the geometric order is additive on products of
  nonzero forms, also at irregular cusps, where it is a halved exponent, and for every
  $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`, of finite index or not.
* {forward}`TauCeti.ModularForm.orderAtCuspTranslationOrbit_div_width_eq_geometricOrderAtCusp_div_width`:
  the native order at a cusp translation orbit of width $`m` is $`m / h` times the geometric order
  at the cusp of width $`h` below it.
* {forward}`TauCeti.ModularForm.sum_orderAtCuspTranslationOrbit_eq_relIndex_mul_sum_geometricOrderAtCusp`:
  the native cusp terms add up to $`[\pm\Gamma : \Gamma]` times the geometric ones.
* {forward}`TauCeti.ModularForm.valence_formula_projective`: *the projective valence formula*.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  §§3.2–3.3, and the author errata for pp. 74–75.
-/

public section

open UpperHalfPlane MulAction Function SlashInvariantForm

open scoped ModularForm MatrixGroups

namespace TauCeti

namespace ModularForm

variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]

/-! ### Interior weights -/

/-- *The native interior weight is $`[\pm\Gamma : \Gamma] / e_P`*: the weight
$`2 \cdot \operatorname{ord}_P f / |\operatorname{Stab}_{\Gamma} P|` of the general-level valence
formula is $`[\pm\Gamma : \Gamma] \cdot \operatorname{ord}_P f / e_P`. -/
theorem weightedOrderOfVanishingOnSubgroupOrbit_eq_relIndex_mul_div
    [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F)
    (o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ) :
    weightedOrderOfVanishingOnSubgroupOrbit f o =
      Γ.relIndex Γ.adjoinNegOne * (orderOfVanishingOnSubgroupOrbit f o : ℚ) /
        ModularGroup.ellipticOrderOnSubgroupOrbit o := by
  have he : (ModularGroup.ellipticOrderOnSubgroupOrbit o : ℚ) ≠ 0 := by
    exact_mod_cast (ModularGroup.ellipticOrderOnSubgroupOrbit_pos o).ne'
  have hc : (Nat.card ((Subgroup.center SL(2, ℤ)).subgroupOf Γ) : ℚ) *
      Γ.relIndex Γ.adjoinNegOne = 2 := by
    exact_mod_cast Γ.card_center_subgroupOf_mul_relIndex_adjoinNegOne
  have hc0 : (Nat.card ((Subgroup.center SL(2, ℤ)).subgroupOf Γ) : ℚ) ≠ 0 := by
    rintro h
    norm_num [h] at hc
  rw [weightedOrderOfVanishingOnSubgroupOrbit_def,
    ModularGroup.cardStabilizerOnOrbit_eq_card_center_mul_ellipticOrderOnSubgroupOrbit,
    Nat.cast_mul, div_eq_div_iff (mul_ne_zero hc0 he) he]
  linear_combination -(orderOfVanishingOnSubgroupOrbit f o : ℚ) *
    (ModularGroup.ellipticOrderOnSubgroupOrbit o : ℚ) * hc

/-! ### Geometric orders at the cusps -/

/-- *The geometric order of {lean}`f` at a cusp of {lean}`Γ`.* The cusps of {lean}`Γ` are indexed by
the cusp translation orbits of $`\pm\Gamma`, the $`T`-orbits on $`\mathcal{SL} / \pm\Gamma`. At the
orbit of the coset of $`x`, representing the cusp $`x^{-1} \infty` of geometric width $`h`, the
geometric order is $`\operatorname{orderAtCusp}(h, f \mid[k] x^{-1})`: half the exponent of the
expansion of $`f \mid[k] x^{-1}` in $`q_{2h}`, where $`f \mid[k] x^{-1}` is the factor
{lean}`quotientFunc f` of the coset of {lean}`Γ` of $`x`. This is the exponent in $`q_h` at a
regular cusp, and may be half an odd integer at an irregular cusp in odd weight. It may be read at
any representative ({forward}`geometricOrderAtCusp_mk`). -/
noncomputable def geometricOrderAtCusp [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]
    (f : F)
    (c : CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) : ℚ :=
  orderAtCusp (cuspTranslationOrbitWidth c)
    (quotientFunc f (QuotientGroup.mk c.out.out : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ))

/-- The geometric order is nonnegative. -/
theorem geometricOrderAtCusp_nonneg [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]
    (f : F) (c : CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) :
    0 ≤ geometricOrderAtCusp f c :=
  orderAtCusp_nonneg _ _

/-- *The width of a cusp translation orbit of {lean}`Γ` divides twice the width of the cusp
translation orbit of $`\pm\Gamma` below it*: if $`x^{-1} T^h x = \pm\gamma` with
$`\gamma \in \Gamma`, then $`x^{-1} T^{2h} x = \gamma^2`. -/
theorem cuspTranslationOrbitWidth_dvd_two_mul_cuspTranslationOrbitWidth_adjoinNegOne (x : 𝒮ℒ) :
    cuspTranslationOrbitWidth (⟦QuotientGroup.mk x⟧ :
        CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) ∣
      2 * cuspTranslationOrbitWidth (⟦QuotientGroup.mk x⟧ :
        CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) := by
  rw [cuspTranslationOrbitWidth_mk, cuspTranslationOrbitWidth_mk]
  set h := minimalPeriod (TSL • ·)
    (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)
  have hh := (minimalPeriod_TSL_dvd_iff (𝒢 := (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) x h).mp
    dvd_rfl
  rw [Subgroup.map_mapGL_adjoinNegOne, Subgroup.mem_adjoinNegOne_iff] at hh
  have hsq : (x⁻¹ * TSL ^ (2 * h) * x : 𝒮ℒ) = (x⁻¹ * TSL ^ h * x) ^ 2 := by
    rw [sq, two_mul, pow_add]
    group
  rw [minimalPeriod_TSL_dvd_iff, hsq, Subgroup.coe_pow]
  rcases hh with hh | hh
  · exact pow_mem hh 2
  · simpa only [neg_sq] using pow_mem hh 2

/-- {name}`cuspTranslationOrbitWidth_dvd_two_mul_cuspTranslationOrbitWidth_adjoinNegOne`, read on
the periods in $`\mathbb{R}`. -/
private lemma exists_two_mul_minimalPeriod_adjoinNegOne_eq_mul (x : 𝒮ℒ) :
    ∃ t : ℕ, 2 * (minimalPeriod (TSL • ·)
        (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) : ℝ) =
      t * minimalPeriod (TSL • ·)
        (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) := by
  obtain ⟨t, ht⟩ :=
    cuspTranslationOrbitWidth_dvd_two_mul_cuspTranslationOrbitWidth_adjoinNegOne (Γ := Γ) x
  rw [cuspTranslationOrbitWidth_mk, cuspTranslationOrbitWidth_mk] at ht
  exact ⟨t, by exact_mod_cast ht.trans (mul_comm _ _)⟩

/-- The coset factor of the coset of {lean}`x` is periodic with period $`2h`, for $`h` the period at
the coset of $`\pm\Gamma` of {lean}`x`, since the period at the coset of {lean}`Γ` divides $`2h`. -/
private lemma periodic_quotientFunc_two_mul_minimalPeriod_adjoinNegOne
    [SlashInvariantFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k] (f : F) (x : 𝒮ℒ) :
    Periodic (quotientFunc f (QuotientGroup.mk x :
        𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) ∘ ofComplex)
      ((2 * (minimalPeriod (TSL • ·) (QuotientGroup.mk x :
        𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) : ℝ) : ℝ) : ℂ) := by
  obtain ⟨t, ht⟩ := exists_two_mul_minimalPeriod_adjoinNegOne_eq_mul (Γ := Γ) x
  convert (periodic_quotientFunc f _).nat_mul t using 1
  rw [ht]
  push_cast
  ring

end ModularForm

namespace SlashInvariantForm

open TauCeti.ModularForm (TSL coe_inv_mul_TSL_pow_mul)

variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]
  [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]

open scoped Pointwise in
/-- *At a cusp of positive width the coset factor is bounded at $`i\infty`*: if the coset of
$`\pm\Gamma` of {lean}`x` has period $`h > 0`, then $`x^{-1} T^{2h} x \in \Gamma`, so $`2h` is a
strict period of $`x \Gamma x^{-1}` and $`x^{-1} \infty` is a cusp of {lean}`Γ`, at which {lean}`f`
is bounded. Unlike {name}`isBoundedAtImInfty_quotientFunc`, this needs no finite index, only the
positive width.
-/
theorem isBoundedAtImInfty_quotientFunc_mk (f : F) (x : 𝒮ℒ)
    (hx : 0 < minimalPeriod (TSL • ·) (QuotientGroup.mk x :
      𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)) :
    IsBoundedAtImInfty (quotientFunc f (QuotientGroup.mk x :
      𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)) := by
  set h := minimalPeriod (TSL • ·) (QuotientGroup.mk x :
    𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)
  have hmem : ((x⁻¹ * TSL ^ (2 * h) * x : 𝒮ℒ) : GL (Fin 2) ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)) := by
    have hd :=
      ModularForm.cuspTranslationOrbitWidth_dvd_two_mul_cuspTranslationOrbitWidth_adjoinNegOne
        (Γ := Γ) x
    rw [ModularForm.cuspTranslationOrbitWidth_mk, ModularForm.cuspTranslationOrbitWidth_mk] at hd
    exact (ModularForm.minimalPeriod_TSL_dvd_iff x _).mp hd
  have hper : ((2 * h : ℕ) : ℝ) ∈
      (ConjAct.toConjAct (x : GL (Fin 2) ℝ) • (Γ : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv, ← coe_inv_mul_TSL_pow_mul]
    exact hmem
  have hcusp : IsCusp ((x : GL (Fin 2) ℝ)⁻¹ • OnePoint.infty) (Γ : Subgroup (GL (Fin 2) ℝ)) := by
    have := (Subgroup.isCusp_of_mem_strictPeriods (by positivity) hper).smul (x : GL (Fin 2) ℝ)⁻¹
    rwa [ConjAct.toConjAct_inv, inv_smul_smul] at this
  rw [_root_.SlashInvariantForm.quotientFunc_mk]
  exact OnePoint.isBoundedAt_infty_iff.mp
    (OnePoint.IsBoundedAt.smul_iff.mp (ModularFormClass.bdd_at_cusps f hcusp))

/-- *At a cusp of positive width $`h` the coset factor is analytic at the cusp*: its cusp
function in $`q_{2h}` is analytic at $`0`. -/
theorem analyticAt_cuspFunction_quotientFunc_mk (f : F) (x : 𝒮ℒ)
    (hx : 0 < minimalPeriod (TSL • ·) (QuotientGroup.mk x :
      𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)) :
    AnalyticAt ℂ (cuspFunction (2 * (minimalPeriod (TSL • ·) (QuotientGroup.mk x :
        𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) : ℝ))
      (quotientFunc f (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)))
      0 :=
  analyticAt_cuspFunction_zero (mul_pos two_pos (Nat.cast_pos.mpr hx))
    (ModularForm.periodic_quotientFunc_two_mul_minimalPeriod_adjoinNegOne f x)
    (mdifferentiable_quotientFunc f _) (isBoundedAtImInfty_quotientFunc_mk f x hx)

end SlashInvariantForm

namespace ModularForm

variable {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {F : Type*} [FunLike F ℍ ℂ]

section Mul

variable [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]

/-- For a nonzero form, the cusp function of
{name}`TauCeti.SlashInvariantForm.analyticAt_cuspFunction_quotientFunc_mk` has finite order at $`0`.
-/
private lemma analyticOrderAt_cuspFunction_quotientFunc_mk_ne_top {f : F}
    (hf : (⇑f : ℍ → ℂ) ≠ 0) (x : 𝒮ℒ)
    (hx : 0 < minimalPeriod (TSL • ·) (QuotientGroup.mk x :
      𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)) :
    analyticOrderAt (cuspFunction (2 * (minimalPeriod (TSL • ·) (QuotientGroup.mk x :
        𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) : ℝ))
      (quotientFunc f (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)))
      0 ≠ ⊤ :=
  UpperHalfPlane.analyticOrderAt_cuspFunction_ne_top (mul_pos two_pos (Nat.cast_pos.mpr hx))
    (periodic_quotientFunc_two_mul_minimalPeriod_adjoinNegOne f x)
    (SlashInvariantForm.mdifferentiable_quotientFunc f _)
    (SlashInvariantForm.isBoundedAtImInfty_quotientFunc_mk f x hx)
    ((SlashInvariantForm.quotientFunc_eq_zero_iff _).not.mpr hf)

variable {F₁ F₂ F₃ : Type*} [FunLike F₁ ℍ ℂ] [FunLike F₂ ℍ ℂ] [FunLike F₃ ℍ ℂ] {k₁ k₂ : ℤ}

/-- *The geometric order is additive on products of nonzero forms*: if {lean}`fg`, of weight
$`k_1 + k_2`, agrees with the product of nonzero modular forms {lean}`f` and {lean}`g` of weights
{lean}`k₁` and {lean}`k₂`, then its geometric order at every cusp of {lean}`Γ` is the sum of theirs.
At an irregular cusp each order is half an exponent in $`q_{2h}`, which is odd for a factor of odd
weight. No finite index is needed: at a cusp translation orbit of width $`0` all three orders are
the junk value $`0`. -/
theorem geometricOrderAtCusp_eq_add_of_coe_eq_mul
    [ModularFormClass F₁ (Γ : Subgroup (GL (Fin 2) ℝ)) k₁]
    [ModularFormClass F₂ (Γ : Subgroup (GL (Fin 2) ℝ)) k₂]
    [SlashInvariantFormClass F₃ (Γ : Subgroup (GL (Fin 2) ℝ)) (k₁ + k₂)] {f : F₁} {g : F₂}
    {fg : F₃} (hfg : (⇑fg : ℍ → ℂ) = ⇑f * ⇑g) (hf : (⇑f : ℍ → ℂ) ≠ 0)
    (hg : (⇑g : ℍ → ℂ) ≠ 0) (c : CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) :
    geometricOrderAtCusp fg c = geometricOrderAtCusp f c + geometricOrderAtCusp g c := by
  have hw : (cuspTranslationOrbitWidth c : ℝ) = minimalPeriod (TSL • ·)
      (QuotientGroup.mk c.out.out :
        𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) := by
    rw [QuotientGroup.out_eq', ← cuspTranslationOrbitWidth_mk, Quotient.out_eq]
  have hmul : quotientFunc fg
      (QuotientGroup.mk c.out.out : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) =
        quotientFunc f (QuotientGroup.mk c.out.out) *
          quotientFunc g (QuotientGroup.mk c.out.out) := by
    rw [_root_.SlashInvariantForm.quotientFunc_mk, _root_.SlashInvariantForm.quotientFunc_mk,
      _root_.SlashInvariantForm.quotientFunc_mk, hfg, _root_.ModularForm.mul_slash,
      Subgroup.HasDetPlusMinusOne.abs_det (inv_mem c.out.out.property), one_smul]
  rw [geometricOrderAtCusp, geometricOrderAtCusp, geometricOrderAtCusp, hmul, hw]
  rcases Nat.eq_zero_or_pos (minimalPeriod (TSL • ·) (QuotientGroup.mk c.out.out :
      𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    simp [orderAtCusp_def]
  · exact orderAtCusp_mul (SlashInvariantForm.analyticAt_cuspFunction_quotientFunc_mk f _ hpos)
      (SlashInvariantForm.analyticAt_cuspFunction_quotientFunc_mk g _ hpos)
      (analyticOrderAt_cuspFunction_quotientFunc_mk_ne_top hf _ hpos)
      (analyticOrderAt_cuspFunction_quotientFunc_mk_ne_top hg _ hpos)

/-- *The geometric order is additive on products of nonzero modular forms*: the geometric order
of {lean}`f.mul g` at every cusp of {lean}`Γ` is the sum of those of {lean}`f` and {lean}`g`. -/
theorem _root_.ModularForm.geometricOrderAtCusp_mul
    (f : _root_.ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k₁)
    (g : _root_.ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k₂) (hf : f ≠ 0) (hg : g ≠ 0)
    (c : CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) :
    geometricOrderAtCusp (f.mul g) c = geometricOrderAtCusp f c + geometricOrderAtCusp g c :=
  geometricOrderAtCusp_eq_add_of_coe_eq_mul (_root_.ModularForm.coe_mul f g)
    (FunLike.coe_zero_iff.not.mpr hf) (FunLike.coe_zero_iff.not.mpr hg) c

end Mul

section Order

variable [Γ.FiniteIndex] [ModularFormClass F (Γ : Subgroup (GL (Fin 2) ℝ)) k]

/-- The order of the coset factor of a coset {lean}`q` of {lean}`Γ`, read in $`q_{2h}` for $`h` the
period at the coset of $`\pm\Gamma` below {lean}`q`. It is twice the geometric order at the cusp of
{lean}`q` ({forward}`TauCeti.ModularForm.doubleWidthOrder_eq_two_mul_geometricOrderAtCusp`). -/
private noncomputable def doubleWidthOrder (f : F)
    (q : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) : ℤ :=
  qExpansionOrderAtCusp
    (2 * (minimalPeriod (TSL • ·)
      (Subgroup.quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _) q) : ℝ))
    (quotientFunc f q)

/-- *Rescaling from the period of {lean}`q` to twice the period below it*: for $`m` the period at
{lean}`q` and $`h` the period at the coset of $`\pm\Gamma` below it, $`m \mid 2h`, so the order in
$`q_{2h}` is $`2h / m` times the order in $`q_m`. -/
private lemma natCast_minimalPeriod_mul_doubleWidthOrder (f : F)
    (q : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) :
    (minimalPeriod (TSL • ·) q : ℤ) * doubleWidthOrder f q =
      2 * minimalPeriod (TSL • ·)
          (Subgroup.quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _) q) *
        qExpansionOrderAtCusp (minimalPeriod (TSL • ·) q : ℝ) (quotientFunc f q) := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    obtain ⟨t, hw⟩ := exists_two_mul_minimalPeriod_adjoinNegOne_eq_mul (Γ := Γ) x
    have hpos : (0 : ℝ) < minimalPeriod (TSL • ·)
        (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) :=
      mod_cast Nat.pos_of_neZero _
    rw [doubleWidthOrder, Subgroup.quotientMapOfLE_apply_mk, hw,
      qExpansionOrderAtCusp_nat_mul hpos (periodic_quotientFunc f _)
        (SlashInvariantForm.isBoundedAtImInfty_quotientFunc f _)
        (SlashInvariantForm.mdifferentiable_quotientFunc f _)]
    have ht : (2 * minimalPeriod (TSL • ·) (QuotientGroup.mk x :
        𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) : ℤ) =
        t * minimalPeriod (TSL • ·)
          (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) := by
      exact_mod_cast hw
    rw [ht]
    ring

/-- {name}`doubleWidthOrder` is unchanged by translating the coset by a power of $`T`. -/
private lemma doubleWidthOrder_TSL_zpow_smul (f : F)
    (q : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) (j : ℤ) :
    doubleWidthOrder f (TSL ^ j • q) = doubleWidthOrder f q := by
  have hπ : Subgroup.quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _)
      (TSL ^ j • q) =
        TSL ^ j • Subgroup.quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _)
          q := by
    induction q using QuotientGroup.induction_on with
    | H x => rw [MulAction.Quotient.smul_mk, Subgroup.quotientMapOfLE_apply_mk,
        Subgroup.quotientMapOfLE_apply_mk, MulAction.Quotient.smul_mk]
  have hm := natCast_minimalPeriod_mul_doubleWidthOrder f (TSL ^ j • q)
  rw [hπ, minimalPeriod_zpow_smul, minimalPeriod_zpow_smul,
    qExpansionOrderAtCusp_quotientFunc_TSL_zpow_smul,
    ← natCast_minimalPeriod_mul_doubleWidthOrder f q] at hm
  exact mul_left_cancel₀ (mod_cast (Nat.pos_of_neZero _).ne') hm

/-- Left multiplication by $`-I` in {lean}`𝒮ℒ`, read in $`\operatorname{GL}(2, \mathbb{R})`, is
negation. -/
private lemma coe_rangeRestrict_neg_one_mul (x : 𝒮ℒ) :
    (((Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict (-1) * x : 𝒮ℒ) : GL (Fin 2) ℝ) =
      -(x : GL (Fin 2) ℝ) := by
  rw [Subgroup.coe_mul, MonoidHom.coe_rangeRestrict, Matrix.SpecialLinearGroup.mapGL_neg_one,
    neg_one_mul]

/-- {name}`doubleWidthOrder` is unchanged by replacing the representative {lean}`x` by $`-x`: the
coset factor changes by $`(-1)^k`. -/
private lemma doubleWidthOrder_neg_one_mul (f : F) (x : 𝒮ℒ) :
    doubleWidthOrder f
        (QuotientGroup.mk ((Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict (-1) * x) :
          𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) =
      doubleWidthOrder f
        (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) := by
  have hπ : (QuotientGroup.mk ((Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict (-1) * x) :
      𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) = QuotientGroup.mk x := by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.map_mapGL_adjoinNegOne]
    have : ((((Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict (-1) * x)⁻¹ * x : 𝒮ℒ) :
        GL (Fin 2) ℝ) = -1 := by
      rw [Subgroup.coe_mul, InvMemClass.coe_inv, coe_rangeRestrict_neg_one_mul, inv_neg, neg_mul,
        inv_mul_cancel]
    rw [this]
    exact Subgroup.neg_one_mem_adjoinNegOne _
  have hana := SlashInvariantForm.analyticAt_cuspFunction_quotientFunc_mk f x (Nat.pos_of_neZero _)
  rw [doubleWidthOrder, doubleWidthOrder, Subgroup.quotientMapOfLE_apply_mk,
    Subgroup.quotientMapOfLE_apply_mk, hπ]
  rw [_root_.SlashInvariantForm.quotientFunc_mk] at hana ⊢
  rw [_root_.SlashInvariantForm.quotientFunc_mk, coe_rangeRestrict_neg_one_mul, inv_neg,
    ModularForm.slash_neg]
  exact qExpansionOrderAtCusp_smul (zpow_ne_zero k (neg_ne_zero.mpr one_ne_zero)) hana

/-- {name}`doubleWidthOrder` depends only on the cusp below the coset. -/
private lemma doubleWidthOrder_eq_of_mk_eq (f : F)
    {q₁ q₂ : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ}
    (h : (⟦Subgroup.quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _) q₁⟧ :
        CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) =
      ⟦Subgroup.quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _) q₂⟧) :
    doubleWidthOrder f q₁ = doubleWidthOrder f q₂ := by
  induction q₁ using QuotientGroup.induction_on with
  | H x₁ =>
  induction q₂ using QuotientGroup.induction_on with
  | H x₂ =>
  obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact h
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  rw [Subgroup.quotientMapOfLE_apply_mk, Subgroup.quotientMapOfLE_apply_mk] at hgx
  dsimp only at hgx
  rw [Subgroup.mk_smul, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, Subgroup.map_mapGL_adjoinNegOne, Subgroup.mem_adjoinNegOne_iff] at hgx
  rcases hgx with hgx | hgx
  · -- `x₁` lies in the coset of `Γ` of `T ^ j x₂`
    have hq : (QuotientGroup.mk x₁ : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) =
        TSL ^ j • QuotientGroup.mk x₂ := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, eq_comm, QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      exact hgx
    rw [hq, doubleWidthOrder_TSL_zpow_smul]
  · -- `x₁` lies in the coset of `Γ` of `T ^ j (-x₂)`
    have hq : (QuotientGroup.mk x₁ : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) =
        TSL ^ j •
          QuotientGroup.mk ((Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict (-1) * x₂) := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, eq_comm, QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      rw [Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.coe_mul] at hgx
      rwa [Subgroup.coe_mul, InvMemClass.coe_inv, Subgroup.coe_mul, coe_rangeRestrict_neg_one_mul,
        mul_neg, inv_neg, neg_mul]
    rw [hq, doubleWidthOrder_TSL_zpow_smul, doubleWidthOrder_neg_one_mul]

/-- {name}`doubleWidthOrder` is twice the geometric order at the cusp below the coset. -/
private lemma doubleWidthOrder_eq_two_mul_geometricOrderAtCusp (f : F)
    (q : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) :
    (doubleWidthOrder f q : ℚ) =
      2 * geometricOrderAtCusp f
        ⟦Subgroup.quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _) q⟧ := by
  set c : CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)) :=
    ⟦Subgroup.quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _) q⟧
  have hout : Subgroup.quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _)
      (QuotientGroup.mk c.out.out : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) = c.out := by
    rw [Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.out_eq']
  have hq : doubleWidthOrder f q = doubleWidthOrder f (QuotientGroup.mk c.out.out) :=
    doubleWidthOrder_eq_of_mk_eq f (by rw [hout, Quotient.out_eq])
  have hw : minimalPeriod (TSL • ·) c.out = cuspTranslationOrbitWidth c := by
    rw [← cuspTranslationOrbitWidth_mk, Quotient.out_eq]
  rw [hq, doubleWidthOrder, hout, hw, geometricOrderAtCusp, orderAtCusp_def]
  ring

/-- *The geometric order may be read at any representative*: at the cusp of the coset of {lean}`x`,
it is $`\operatorname{orderAtCusp}(h, f \mid[k] x^{-1})` for $`h` the period of that coset of
$`\pm\Gamma`. -/
@[simp]
theorem geometricOrderAtCusp_mk (f : F) (x : 𝒮ℒ) :
    geometricOrderAtCusp f
        (⟦(QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)⟧ :
          CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) =
      orderAtCusp (minimalPeriod (TSL • ·)
          (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ))
        ((⇑f : ℍ → ℂ) ∣[k] (x : GL (Fin 2) ℝ)⁻¹) := by
  have h := doubleWidthOrder_eq_two_mul_geometricOrderAtCusp f
    (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)
  rw [doubleWidthOrder, Subgroup.quotientMapOfLE_apply_mk,
    _root_.SlashInvariantForm.quotientFunc_mk] at h
  rw [orderAtCusp_def, h]
  ring

/-- *At a regular cusp the geometric order is the exponent in $`q_h`*: if $`f \mid[k] x^{-1}` is
$`h`-periodic, for $`h` the period of the coset of $`\pm\Gamma` of {lean}`x`, then the geometric
order at the cusp of that coset is the order of $`f \mid[k] x^{-1}` in $`q_h`. -/
theorem geometricOrderAtCusp_mk_of_periodic (f : F) (x : 𝒮ℒ)
    (hper : Periodic (((⇑f : ℍ → ℂ) ∣[k] (x : GL (Fin 2) ℝ)⁻¹) ∘ ofComplex)
      (minimalPeriod (TSL • ·)
        (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ))) :
    geometricOrderAtCusp f
        (⟦(QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)⟧ :
          CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) =
      qExpansionOrderAtCusp (minimalPeriod (TSL • ·)
          (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ))
        ((⇑f : ℍ → ℂ) ∣[k] (x : GL (Fin 2) ℝ)⁻¹) := by
  have hbdd := SlashInvariantForm.isBoundedAtImInfty_quotientFunc f
    (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)
  have hmdiff := SlashInvariantForm.mdifferentiable_quotientFunc f
    (QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)
  rw [_root_.SlashInvariantForm.quotientFunc_mk] at hbdd hmdiff
  rw [geometricOrderAtCusp_mk,
    orderAtCusp_eq_qExpansionOrderAtCusp (mod_cast Nat.pos_of_neZero _) hper hbdd hmdiff]

/-- Per unit of width, the order at a cusp translation orbit of {lean}`Γ` is the geometric order at
the cusp below it, read at a coset {lean}`q` of {lean}`Γ`
({forward}`orderAtCuspTranslationOrbit_div_width_eq_geometricOrderAtCusp_div_width` reads it at a
representative). -/
private lemma orderAtCuspTranslationOrbit_div_eq (f : F)
    (q : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) :
    (orderAtCuspTranslationOrbit f (⟦q⟧ : CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) :
        ℚ) / cuspTranslationOrbitWidth (⟦q⟧ : CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) =
      geometricOrderAtCusp f
          ⟦Subgroup.quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _) q⟧ /
        cuspTranslationOrbitWidth
          (⟦Subgroup.quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _) q⟧ :
          CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) := by
  have hm : (0 : ℚ) < minimalPeriod (TSL • ·) q := mod_cast Nat.pos_of_neZero _
  have hh : (0 : ℚ) < minimalPeriod (TSL • ·)
      (Subgroup.quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _) q) :=
    mod_cast Nat.pos_of_neZero _
  have hscale : ((minimalPeriod (TSL • ·) q : ℤ) * doubleWidthOrder f q : ℚ) =
      ((2 * minimalPeriod (TSL • ·)
          (Subgroup.quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _) q) *
        qExpansionOrderAtCusp (minimalPeriod (TSL • ·) q : ℝ) (quotientFunc f q) : ℤ) : ℚ) :=
    mod_cast natCast_minimalPeriod_mul_doubleWidthOrder f q
  push_cast at hscale
  rw [doubleWidthOrder_eq_two_mul_geometricOrderAtCusp] at hscale
  rw [orderAtCuspTranslationOrbit_mk, cuspTranslationOrbitWidth_mk, cuspTranslationOrbitWidth_mk,
    div_eq_div_iff hm.ne' hh.ne']
  linear_combination -hscale / 2

/-- *The native order at a cusp translation orbit of {lean}`Γ`, per unit of width, is the geometric
order at the cusp below it, per unit of width*: at the orbit of the coset of {lean}`Γ` of {lean}`x`,
of width $`m`, lying over the cusp of the coset of $`\pm\Gamma` of {lean}`x`, of width $`h`, the
native order is $`m / h` times the geometric order. -/
theorem orderAtCuspTranslationOrbit_div_width_eq_geometricOrderAtCusp_div_width (f : F)
    (x : 𝒮ℒ) :
    (orderAtCuspTranslationOrbit f
        (⟦(QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)⟧ :
          CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) : ℚ) /
        cuspTranslationOrbitWidth
          (⟦(QuotientGroup.mk x : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)⟧ :
            CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) =
      geometricOrderAtCusp f
          (⟦(QuotientGroup.mk x :
              𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)⟧ :
            CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) /
        cuspTranslationOrbitWidth
          (⟦(QuotientGroup.mk x :
              𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)⟧ :
            CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ))) := by
  rw [orderAtCuspTranslationOrbit_div_eq, Subgroup.quotientMapOfLE_apply_mk]

/-- *The native cusp terms are $`[\pm\Gamma : \Gamma]` times the geometric ones*: the orders of
{lean}`f` at the cusp translation orbits of {lean}`Γ`, which the general-level valence formula sums,
add up to $`[\pm\Gamma : \Gamma]` times the sum of the geometric orders at the cusps of {lean}`Γ`.
-/
theorem sum_orderAtCuspTranslationOrbit_eq_relIndex_mul_sum_geometricOrderAtCusp (f : F) :
    ∑ c : CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ)),
        (orderAtCuspTranslationOrbit f c : ℚ) =
      Γ.relIndex Γ.adjoinNegOne *
        ∑ c : CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)),
          geometricOrderAtCusp f c := by
  classical
  let _ : Fintype (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) := Fintype.ofFinite _
  let _ : Fintype (𝒮ℒ ⧸ (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) :=
    Fintype.ofFinite _
  have hrel : ((Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ).relIndex
      ((Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) = Γ.relIndex Γ.adjoinNegOne := by
    rw [Subgroup.relIndex_subgroupOf (Subgroup.map_le_range _ _),
      Subgroup.relIndex_map_map_of_injective _ _ Matrix.SpecialLinearGroup.mapGL_injective]
  rw [← sum_div_cuspTranslationOrbitWidth, ← sum_div_cuspTranslationOrbitWidth]
  simp_rw [orderAtCuspTranslationOrbit_div_eq f]
  rw [Subgroup.sum_comp_quotientMapOfLE (Γ.map_subgroupOf_le_map_adjoinNegOne_subgroupOf _ _)
    (fun q ↦ geometricOrderAtCusp f ⟦q⟧ / cuspTranslationOrbitWidth
      (⟦q⟧ : CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)))), hrel, nsmul_eq_mul]

/-- *The projective valence formula* (Diamond–Shurman, §§3.2–3.3): for a nonzero weight-{lean}`k`
form {lean}`f` on a finite-index $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`, the orders of
{lean}`f` on the effective quotient, divided by the effective elliptic orders $`e_P`, together with
the geometric orders at the cusps of {lean}`Γ`, add up to
$`k \cdot [\operatorname{SL}(2, \mathbb{Z}) : \pm\Gamma] / 12`. -/
theorem valence_formula_projective (f : F) (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    (∑ᶠ o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ,
          (orderOfVanishingOnSubgroupOrbit f o : ℚ) / ModularGroup.ellipticOrderOnSubgroupOrbit o) +
        ∑ c : CuspTranslationOrbit (Γ.adjoinNegOne : Subgroup (GL (Fin 2) ℝ)),
          geometricOrderAtCusp f c =
      (k : ℚ) * Γ.projectiveIndex / 12 := by
  have hδ : (Γ.relIndex Γ.adjoinNegOne : ℚ) ≠ 0 := mod_cast Γ.relIndex_adjoinNegOne_ne_zero
  have hint : ∑ᶠ o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ,
      weightedOrderOfVanishingOnSubgroupOrbit f o =
        Γ.relIndex Γ.adjoinNegOne * ∑ᶠ o : orbitRel.Quotient (Γ : Subgroup (GL (Fin 2) ℝ)) ℍ,
          (orderOfVanishingOnSubgroupOrbit f o : ℚ) /
            ModularGroup.ellipticOrderOnSubgroupOrbit o := by
    rw [mul_finsum]
    exact finsum_congr fun o ↦ by
      rw [weightedOrderOfVanishingOnSubgroupOrbit_eq_relIndex_mul_div, mul_div_assoc]
  have hnative := valence_formula_finiteIndex f hf
  rw [hint, sum_orderAtCuspTranslationOrbit_eq_relIndex_mul_sum_geometricOrderAtCusp,
    Subgroup.card_quotient_mapGL_eq_index, ← Subgroup.relIndex_mul_index Γ.le_adjoinNegOne,
    ← Subgroup.projectiveIndex_def] at hnative
  refine mul_left_cancel₀ hδ ?_
  push_cast at hnative
  linear_combination hnative

end Order

end ModularForm

end TauCeti
