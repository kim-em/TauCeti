/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.RootLattice
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.RealModel
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Nebentypus
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic
import TauCeti.NumberTheory.ModularForms.SturmBound
import scripts.DocRoles

set_option doc.verso true

/-!
# The theta series of D₄

The root lattice
{forward_lean (ns := TauCeti.IntegralLattice)}`D₄ = IntegralLattice.checkerboardLattice 4` has rank
$`4`, level $`2`, and square signed discriminant $`4 = 2^2`. Its nebentypus is therefore trivial, so
{name}`ZLattice.thetaFormGamma0` bundles the theta series of its real model as a weight-two modular
form
{forward (full := TauCeti.IntegralLattice.thetaFormRealModelCheckerboardLatticeFour)}`thetaFormRealModelCheckerboardLatticeFour`
on $`\Gamma_0(2)`.

By the Sturm bound on $`\Gamma_0(2)` (weight two and index three, so $`\lfloor6 / 12\rfloor = 0` and
only the constant coefficient enters), this modular form equals
{forward_lean (ns := TauCeti.IntegralLattice)}`-EisensteinSeries.correctedE2 2`, namely
$`2 E_2(2\tau) - E_2(\tau)`. In particular no enumeration of roots enters the identity. Its Fourier
coefficients give the representation numbers $`r_{D_4}(2m) = 24 \sum_{d \mid m,\ d \text{ odd}} d`
of the rational lattice and the convergent $`q`-series expansion of $`\Theta_{D_4}`.

## Main definitions

* {forward}`TauCeti.IntegralLattice.thetaFormRealModelCheckerboardLatticeFour`: the theta series of
  the real model of $`D_4`, bundled as a weight-two modular form on $`\Gamma_0(2)`.

## Main statements

* {forward}`TauCeti.IntegralLattice.nebentypus_realModel_checkerboardLattice_four`: the nebentypus
  of the real model of $`D_4` is trivial.
* {forward}`TauCeti.IntegralLattice.thetaSeries_realModel_checkerboardLattice_four_slash_of_mem_Gamma0`:
  $`\Theta_{D_4} \mid[2] A = \Theta_{D_4}` for every $`A \in \Gamma_0(2)`.
* {forward}`TauCeti.IntegralLattice.thetaFormRealModelCheckerboardLatticeFour_eq_neg_correctedE2`,
  {forward}`TauCeti.IntegralLattice.thetaSeries_realModel_checkerboardLattice_four`,
  {forward}`TauCeti.IntegralLattice.thetaSeries_realModel_checkerboardLattice_four_apply`: equality
  of $`\Theta_{D_4}` with
  {forward_lean (ns := TauCeti.IntegralLattice)}`-EisensteinSeries.correctedE2 2`
  ($`2 E_2(2\tau) - E_2(\tau)`), as modular forms in $`M_2(\Gamma_0(2))`, as functions on
  $`\mathbb{H}`, and pointwise at $`\tau \in \mathbb{H}`.
* {forward}`TauCeti.IntegralLattice.representationNumber_checkerboardLattice_four_two_mul`,
  {forward}`TauCeti.IntegralLattice.representationNumber_checkerboardLattice_four_two`:
  $`r_{D_4}(2m) = 24 \sum_{d \mid m,\ d \text{ odd}} d` for $`m \ne 0`, and $`r_{D_4}(2) = 24`.
* {forward}`TauCeti.IntegralLattice.thetaSeries_realModel_checkerboardLattice_four_eq_tsum`: the
  convergent expansion
  $`\Theta_{D_4}(\tau) = 1 + 24 \sum_{m \ge 1} \left(\sum_{d \mid m,\ d \text{ odd}} d\right) q^m`.

## References

* W. Ebeling, _Lattices and Codes_, third edition, Chapter 3.
* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 2, §2.3.
-/

public section

open Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups ArithmeticFunction.sigma

namespace TauCeti.IntegralLattice

/-- The nebentypus of the real model of $`D_4` is trivial, since its signed discriminant $`4` is a
square. -/
@[simp]
theorem nebentypus_realModel_checkerboardLattice_four (R : Type*) [CommRing R] [NeZero (2 : R)] :
    ((isEven_realModel_iff _ (isPosDef_checkerboardLattice 4)).mpr
      (isEven_checkerboardLattice 4)).nebentypus R ⟨2, by simp [finrank_carrier]⟩ = 1 :=
  (ZLattice.IsEven.nebentypus_eq_one_iff_isSquare _ _).mpr
    ⟨2, by rw [signedDiscr_realModel_checkerboardLattice_four]; norm_num⟩

/-- *Modularity of $`\Theta_{D_4}` on $`\Gamma_0(2)`*: the theta series of the real model of $`D_4`,
bundled as a weight-two modular form on $`\Gamma_0(2)` via {name}`ZLattice.thetaFormGamma0` from the
lattice invariants $`\operatorname{level}(D_4) = 2` and
$`\operatorname{signedDiscr}(D_4) = 4 = 2^2`. -/
noncomputable def thetaFormRealModelCheckerboardLatticeFour :
    ModularForm ((Gamma0 2).map (mapGL ℝ)) 2 :=
  (ZLattice.thetaFormGamma0
    ((isEven_realModel_iff _ (isPosDef_checkerboardLattice 4)).mpr (isEven_checkerboardLattice 4))
    (k := 2) (by simp [finrank_carrier])
    (nebentypus_realModel_checkerboardLattice_four ℂ)).mcast rfl
    (by rw [level_realModel_checkerboardLattice_four])

/-- The underlying function of the bundled $`D_4` theta form is the lattice theta series. -/
@[simp]
theorem coe_thetaFormRealModelCheckerboardLatticeFour :
    ⇑thetaFormRealModelCheckerboardLatticeFour =
      ZLattice.thetaSeries
        ((checkerboardLattice 4).realModel (isPosDef_checkerboardLattice 4)) := by
  dsimp only [thetaFormRealModelCheckerboardLatticeFour, ModularForm.coe_mcast]
  exact ZLattice.coe_thetaFormGamma0 _ _ _

/-- The theta series of the real model of $`D_4` is invariant in weight two under every matrix
$`A \in \Gamma_0(2)`. -/
theorem thetaSeries_realModel_checkerboardLattice_four_slash_of_mem_Gamma0 {A : SL(2, ℤ)}
    (hA : A ∈ Gamma0 2) :
    ZLattice.thetaSeries ((checkerboardLattice 4).realModel (isPosDef_checkerboardLattice 4))
        ∣[(2 : ℤ)] A =
      ZLattice.thetaSeries
        ((checkerboardLattice 4).realModel (isPosDef_checkerboardLattice 4)) := by
  rw [← coe_thetaFormRealModelCheckerboardLatticeFour, ModularForm.SL_slash,
    Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  exact thetaFormRealModelCheckerboardLatticeFour.slash_action_eq' _
    (Subgroup.mem_map_of_mem _ hA)

/-- As weight-two modular forms on $`\Gamma_0(2)`, the theta form of the real model of $`D_4` equals
{lean}`-EisensteinSeries.correctedE2 2`, namely $`2 E_2(2\tau) - E_2(\tau)`. -/
theorem thetaFormRealModelCheckerboardLatticeFour_eq_neg_correctedE2 :
    thetaFormRealModelCheckerboardLatticeFour = -EisensteinSeries.correctedE2 2 := by
  have hi : Nat.card (𝒮ℒ ⧸ ((Gamma0 2).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = 3 := by
    rw [Subgroup.card_quotient_mapGL_eq_index, Gamma0_prime_index 2 Nat.prime_two]
  apply ModularForm.eq_of_sturm_bound
  intro i hi'
  rw [hi] at hi'
  have hi0 : i = 0 := by norm_num at hi'; omega
  subst i
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0, coe_thetaFormRealModelCheckerboardLatticeFour,
    ((isEven_realModel_iff _ _).mpr (isEven_checkerboardLattice 4)).qExpansion_thetaSeries_coeff,
    FunLike.coe_neg, ModularForm.qExpansion_neg one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 2),
    map_neg, EisensteinSeries.qExpansion_coeff_correctedE2]
  norm_num

/-- The theta series of the real D₄ lattice is $`2 E_2(2\tau) - E_2(\tau)`. -/
@[simp]
theorem thetaSeries_realModel_checkerboardLattice_four :
    ZLattice.thetaSeries ((checkerboardLattice 4).realModel (isPosDef_checkerboardLattice 4)) =
      ⇑(-EisensteinSeries.correctedE2 2) := by
  rw [← coe_thetaFormRealModelCheckerboardLatticeFour,
    thetaFormRealModelCheckerboardLatticeFour_eq_neg_correctedE2]

/-- Pointwise on the upper half-plane, $`\Theta_{D_4}(\tau) = 2 E_2(2\tau) - E_2(\tau)`. -/
theorem thetaSeries_realModel_checkerboardLattice_four_apply (τ : ℍ) :
    ZLattice.thetaSeries ((checkerboardLattice 4).realModel (isPosDef_checkerboardLattice 4)) τ =
      2 * _root_.EisensteinSeries.E2 (scaleGL 2 • τ) - _root_.EisensteinSeries.E2 τ := by
  rw [thetaSeries_realModel_checkerboardLattice_four, FunLike.coe_neg, Pi.neg_apply,
    EisensteinSeries.correctedE2_apply]
  push_cast
  ring

/-- For $`m \ne 0`, the number of vectors of norm $`2m` in $`D_4` is $`24` times the sum of the
odd divisors of {lean}`m`. -/
theorem representationNumber_checkerboardLattice_four_two_mul {m : ℕ} (hm : m ≠ 0) :
    (checkerboardLattice 4).representationNumber (2 * m) =
      24 * ∑ d ∈ m.divisors with Odd d, d := by
  classical
  have hc := (isEven_checkerboardLattice 4).qExpansion_thetaSeries_realModel_coeff
    (isPosDef_checkerboardLattice 4) m
  rw [thetaSeries_realModel_checkerboardLattice_four, FunLike.coe_neg,
    ModularForm.qExpansion_neg one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2),
    map_neg, EisensteinSeries.qExpansion_coeff_correctedE2, ite_eq_right hm] at hc
  have hsplit := ArithmeticFunction.sigma_one_eq_sum_odd_divisors_add m
  have hs : (σ 1 m : ℂ) = (∑ d ∈ m.divisors with Odd d, d : ℕ) +
      if 2 ∣ m then 2 * (σ 1 (m / 2) : ℂ) else 0 := by exact_mod_cast hsplit
  apply Nat.cast_injective (R := ℂ)
  push_cast at hs ⊢
  linear_combination -hc + 24 * hs

/-- $`D_4` has $`24` vectors of norm $`2` (its minimal vectors). -/
theorem representationNumber_checkerboardLattice_four_two :
    (checkerboardLattice 4).representationNumber 2 = 24 := by
  have h := representationNumber_checkerboardLattice_four_two_mul (m := 1) one_ne_zero
  norm_num [Finset.sum_filter] at h ⊢
  exact h

/-- The classical expansion
$`\Theta_{D_4}(\tau) = 1 + 24 \sum_{m \ge 1} \left(\sum_{d \mid m,\ d \text{ odd}} d\right) q^m`,
where $`q = \exp(2 \pi i \tau)`. -/
theorem thetaSeries_realModel_checkerboardLattice_four_eq_tsum (τ : ℍ) :
    ZLattice.thetaSeries ((checkerboardLattice 4).realModel (isPosDef_checkerboardLattice 4)) τ =
      1 + 24 * ∑' m : ℕ, (∑ d ∈ (m + 1).divisors with Odd d, (d : ℂ)) *
        Function.Periodic.qParam 1 τ ^ (m + 1) := by
  have hL : ZLattice.IsEven
      ((checkerboardLattice 4).realModel (isPosDef_checkerboardLattice 4)) :=
    (isEven_realModel_iff _ _).mpr (isEven_checkerboardLattice 4)
  have hs := hL.hasSum_thetaSeries_qParam τ
  have ht := hs.summable.sum_add_tsum_nat_add 1
  rw [hs.tsum_eq] at ht
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, ZLattice.representationNumber_zero,
    Nat.cast_one, pow_zero, smul_eq_mul, mul_one] at ht
  have hterm (m : ℕ) :
      (ZLattice.representationNumber
          ((checkerboardLattice 4).realModel (isPosDef_checkerboardLattice 4))
          (2 * (m + 1 : ℕ)) : ℂ) * Function.Periodic.qParam 1 τ ^ (m + 1) =
        24 * ((∑ d ∈ (m + 1).divisors with Odd d, (d : ℂ)) *
          Function.Periodic.qParam 1 τ ^ (m + 1)) := by
    have hrep := (checkerboardLattice 4).representationNumber_realModel
      (isPosDef_checkerboardLattice 4) (2 * ((m + 1 : ℕ) : ℚ))
    rw [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] at hrep
    rw [hrep, representationNumber_checkerboardLattice_four_two_mul (Nat.succ_ne_zero m)]
    push_cast
    ring
  simp_rw [hterm, tsum_mul_left] at ht
  exact ht.symm

end TauCeti.IntegralLattice
