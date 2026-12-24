/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import scripts.DocRoles

set_option doc.verso true

/-!
# Phase lifts of real-linear maps of the plane

Write the ray of $`\mathbb{C}` through $`\exp(i\pi\varphi)` as the _phase_ $`\varphi`, so that
phases are read modulo $`2` and $`\varphi + 1` is the opposite ray. A _phase lift_ of a real-linear
map $`L : \mathbb{C} \to \mathbb{C}` is a lift $`f` of degree one of a circle map (Mathlib's
{name}`CircleDeg1Lift`: monotone, with $`f (\varphi + 1) = f \varphi + 1`) which is strictly
increasing and sends the phase of each ray to a phase of its image under $`L`:
$`L(\exp(i\pi\varphi))` is a positive real multiple of $`\exp(i\pi f(\varphi))`. Bridgeland's model
of the universal cover of $`\operatorname{GL}^+(2, \mathbb{R})` consists of the pairs of a matrix
and a phase lift of the map it defines.

A map with a phase lift is injective, since it does not vanish on the unit circle, and a phase lift
is onto, hence continuous and invertible. Phase lifts compose, the inverse of a phase lift is a
phase lift of the inverse map, and the phase lifts of the identity are the translations by even
integers. Multiplication by $`\exp(-i\pi\lambda)` has the phase lift
$`\varphi \mapsto \varphi - \operatorname{Re} \lambda`.

## Main definitions

* {forward_lean}`TauCeti.IsPhaseLift L f`: $`f` is a phase lift of $`L`.
* {forward_lean}`TauCeti.beltramiLift μ`: the phase lift of
  $`z \mapsto z + \mu \operatorname{conj}(z)` ($`\operatorname{wirtingerPartsCLM}(1, \mu)`), for
  $`\|\mu\| < 1`.

## Main statements

* {forward}`TauCeti.IsPhaseLift.mul`, {forward}`TauCeti.isPhaseLift_one`: phase lifts compose, and
  the identity lifts the identity.
* {forward}`TauCeti.isPhaseLift_iff`: the ray condition alone makes a {name}`CircleDeg1Lift` a phase
  lift; it is then strictly increasing.
* {forward}`TauCeti.IsPhaseLift.injective`, {forward}`TauCeti.injective_of_exists_pos_mul_exp`: a
  map with a phase lift is injective.
* {forward}`TauCeti.IsPhaseLift.surjective`, {forward}`TauCeti.IsPhaseLift.continuous`: a phase lift
  is onto and continuous.
* {forward}`TauCeti.IsPhaseLift.inv`: the inverse of a phase lift lifts a left inverse of the map.
* {forward}`TauCeti.isPhaseLift_one_iff`: the phase lifts of the identity are the translations by
  even integers.
* {forward}`TauCeti.isPhaseLift_mul_exp`: multiplication by $`\exp(-i\pi\lambda)` has the phase lift
  $`\varphi \mapsto \varphi - \operatorname{Re} \lambda`.
* {forward}`TauCeti.isPhaseLift_beltramiLift`: for $`\|\mu\| < 1`, the map
  $`z \mapsto z + \mu \operatorname{conj}(z)` has the phase lift
  $`\varphi \mapsto \varphi + \arg(1 + \mu \exp(-2\pi i\varphi)) / \pi`.
* {forward}`TauCeti.exists_isPhaseLift`: every real-linear map of positive determinant has a phase
  lift.

## References

* T. Bridgeland, _Stability conditions on triangulated categories_, Ann. of Math. 166 (2007),
  proof of Lemma 8.2.
-/

public section

noncomputable section

open Complex ComplexConjugate Real

namespace TauCeti

/-- {lean}`f` is a _phase lift_ of the real-linear map $`L : \mathbb{C} \to \mathbb{C}`: it is
strictly increasing, and for every phase $`\varphi`, $`L(\exp(i\pi\varphi))` is a positive real
multiple of $`\exp(i\pi f(\varphi))`. -/
structure IsPhaseLift (L : ℂ →ₗ[ℝ] ℂ) (f : CircleDeg1Lift) : Prop where
  /-- A phase lift is strictly increasing. -/
  strictMono : StrictMono f
  /-- {lean}`L` maps the ray of phase {lean}`φ` into the ray of phase {lean}`f φ`. -/
  exists_pos_mul_exp (φ : ℝ) :
    ∃ m : ℝ, 0 < m ∧ L (exp (↑(π * φ) * I)) = m * exp (↑(π * f φ) * I)

/-- A real-linear map of $`\mathbb{C}` that sends the ray of each phase $`\varphi` into the ray of a
phase $`f \varphi` is injective: it vanishes at no point of the unit circle. -/
theorem injective_of_exists_pos_mul_exp {L : ℂ →ₗ[ℝ] ℂ} {f : ℝ → ℝ}
    (h : ∀ φ : ℝ, ∃ m : ℝ, 0 < m ∧ L (exp (↑(π * φ) * I)) = m * exp (↑(π * f φ) * I)) :
    Function.Injective L := by
  refine (injective_iff_map_eq_zero L).2 fun z hz ↦ by_contra fun hz0 ↦ ?_
  obtain ⟨r, hr, φ, rfl⟩ := exists_pos_mul_exp_eq hz0
  obtain ⟨m, hm, hLφ⟩ := h φ
  rw [← real_smul, map_smul, hLφ, real_smul] at hz
  simp [hr.ne', hm.ne', Complex.exp_ne_zero] at hz

/-- The ray condition alone makes {lean}`f` a phase lift of {lean}`L`: a {name}`CircleDeg1Lift` that
sends the phase of each ray to a phase of its image under {lean}`L` is strictly increasing. -/
theorem isPhaseLift_iff {L : ℂ →ₗ[ℝ] ℂ} {f : CircleDeg1Lift} :
    IsPhaseLift L f ↔
      ∀ φ : ℝ, ∃ m : ℝ, 0 < m ∧ L (exp (↑(π * φ) * I)) = m * exp (↑(π * f φ) * I) := by
  refine ⟨fun h ↦ h.exists_pos_mul_exp, fun h ↦ ⟨f.monotone.strictMono_of_injective ?_, h⟩⟩
  intro a b hab
  obtain ⟨m, hm, ha⟩ := h a
  obtain ⟨m', hm', hb⟩ := h b
  -- `L` sends `m' exp (iπa)` and `m exp (iπb)` to the same point, so they are equal.
  have hL : L ((m' : ℝ) • exp (↑(π * a) * I)) = L ((m : ℝ) • exp (↑(π * b) * I)) := by
    rw [map_smul, map_smul, ha, hb, hab]
    simp only [real_smul]
    ring
  obtain ⟨n, hn⟩ := exists_int_eq_add_of_ofReal_mul_exp_eq hm' hm
    (by simpa only [real_smul] using injective_of_exists_pos_mul_exp h hL)
  -- Then `f a = f b + 2n`, so `f a = f b` forces `n = 0`.
  have h2n := f.map_add_int b (2 * n)
  push_cast at h2n
  rw [← hn, hab] at h2n
  linarith

namespace IsPhaseLift

variable {L M : ℂ →ₗ[ℝ] ℂ} {f g : CircleDeg1Lift}

/-- A map with a phase lift is injective: it vanishes at no point of the unit circle. -/
theorem injective (h : IsPhaseLift L f) : Function.Injective L :=
  injective_of_exists_pos_mul_exp h.exists_pos_mul_exp

/-- A phase lift is onto. -/
theorem surjective (h : IsPhaseLift L f) : Function.Surjective f := by
  intro ψ
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 h.injective (exp (↑(π * ψ) * I))
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact Complex.exp_ne_zero (↑(π * ψ) * I) (by simpa using hz.symm)
  obtain ⟨r, hr, φ, rfl⟩ := exists_pos_mul_exp_eq hz0
  obtain ⟨m, hm, hLφ⟩ := h.exists_pos_mul_exp φ
  have hrL : L (↑r * exp (↑(π * φ) * I)) = ↑r * L (exp (↑(π * φ) * I)) := by
    simpa using L.map_smul r (exp (↑(π * φ) * I))
  obtain ⟨n, hn⟩ := exists_int_eq_add_of_ofReal_mul_exp_eq (a := f φ) (b := ψ)
    (mul_pos hr hm) one_pos
    (by rw [ofReal_mul, ofReal_one]; linear_combination hz - hrL - (r : ℂ) * hLφ)
  refine ⟨φ - ((2 * n : ℤ) : ℝ), ?_⟩
  rw [f.map_sub_int, hn]
  push_cast
  ring

/-- A phase lift is continuous. -/
@[continuity, fun_prop]
theorem continuous (h : IsPhaseLift L f) : Continuous f :=
  (f.continuous_iff_surjective).2 h.surjective

/-- A phase lift is invertible. -/
theorem isUnit (h : IsPhaseLift L f) : IsUnit f :=
  CircleDeg1Lift.isUnit_iff_bijective.2 ⟨h.strictMono.injective, h.surjective⟩

/-- Phase lifts compose: if {lean}`f` lifts {lean}`L` and {lean}`g` lifts {lean}`M`, then
$`f \circ g` lifts $`L \circ M`. -/
theorem mul (hL : IsPhaseLift L f) (hM : IsPhaseLift M g) : IsPhaseLift (L * M) (f * g) where
  strictMono := hL.strictMono.comp hM.strictMono
  exists_pos_mul_exp φ := by
    obtain ⟨m, hm, hMφ⟩ := hM.exists_pos_mul_exp φ
    obtain ⟨m', hm', hLφ⟩ := hL.exists_pos_mul_exp (g φ)
    refine ⟨m * m', mul_pos hm hm', ?_⟩
    calc (L * M) (exp (↑(π * φ) * I)) = L (m • exp (↑(π * g φ) * I)) := by
          rw [mul_apply_eq_comp, hMφ, real_smul]
      _ = ↑(m * m') * exp (↑(π * (f * g) φ) * I) := by
          rw [map_smul, hLφ, real_smul, CircleDeg1Lift.mul_apply]
          push_cast
          ring

/-- The inverse of a phase lift of {lean}`L` is a phase lift of every left inverse {lean}`M` of
{lean}`L`. -/
theorem inv {u : CircleDeg1Liftˣ} (h : IsPhaseLift L u) (hML : M * L = 1) :
    IsPhaseLift M ↑u⁻¹ where
  strictMono := (CircleDeg1Lift.toOrderIso u⁻¹).strictMono
  exists_pos_mul_exp ψ := by
    obtain ⟨m, hm, hLφ⟩ := h.exists_pos_mul_exp ((u⁻¹ : CircleDeg1Liftˣ) ψ)
    rw [CircleDeg1Lift.units_apply_inv_apply] at hLφ
    refine ⟨m⁻¹, inv_pos.2 hm, ?_⟩
    have hM : M (L (exp (↑(π * (u⁻¹ : CircleDeg1Liftˣ) ψ) * I))) =
        M ((m : ℝ) • exp (↑(π * ψ) * I)) := by
      rw [hLφ, real_smul]
    rw [← mul_apply_eq_comp, hML, one_apply_eq_self, map_smul, real_smul] at hM
    rw [hM, ofReal_inv, inv_mul_cancel_left₀ (ofReal_ne_zero.2 hm.ne')]

end IsPhaseLift

/-- The identity lift is a phase lift of the identity. -/
theorem isPhaseLift_one : IsPhaseLift 1 1 where
  strictMono := strictMono_id
  exists_pos_mul_exp φ := ⟨1, one_pos, by simp⟩

/-- The phase lifts of the identity are the translations by even integers. -/
theorem isPhaseLift_one_iff {f : CircleDeg1Lift} :
    IsPhaseLift 1 f ↔
      ∃ n : ℤ, f = CircleDeg1Lift.translate (Multiplicative.ofAdd (2 * n : ℝ)) := by
  constructor
  · intro h
    -- At each phase, `f φ - φ` is an even integer.
    have hint (φ : ℝ) : (f φ - φ) / 2 ∈ Set.range ((↑) : ℤ → ℝ) := by
      obtain ⟨m, hm, hφ⟩ := h.exists_pos_mul_exp φ
      obtain ⟨n, hn⟩ := exists_int_eq_add_of_ofReal_mul_exp_eq one_pos hm (by simpa using hφ)
      exact Set.mem_range.2 ⟨-n, by push_cast; linarith⟩
    -- A continuous function with values in the discrete set `ℤ` is constant.
    have hconst (φ : ℝ) : (f φ - φ) / 2 = (f 0 - 0) / 2 :=
      isPreconnected_univ.constant_of_mapsTo
        Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
        ((h.continuous.sub continuous_id).div_const 2).continuousOn (fun φ _ ↦ hint φ)
        (Set.mem_univ φ) (Set.mem_univ 0)
    obtain ⟨n, hn⟩ := Set.mem_range.1 (hint 0)
    refine ⟨n, CircleDeg1Lift.ext fun φ ↦ ?_⟩
    have := hconst φ
    rw [← hn] at this
    simp only [CircleDeg1Lift.translate_apply]
    linarith
  · rintro ⟨n, rfl⟩
    refine isPhaseLift_iff.2 fun φ ↦ ⟨1, one_pos, ?_⟩
    rw [CircleDeg1Lift.translate_apply, one_apply_eq_self, ofReal_one, one_mul,
      exp_eq_exp_iff_exists_int]
    exact ⟨-n, by push_cast; ring⟩

/-- Multiplication by $`\exp(-i\pi\lambda)` has the phase lift
$`\varphi \mapsto \varphi - \operatorname{Re} \lambda`. -/
theorem isPhaseLift_mul_exp (l : ℂ) :
    IsPhaseLift (LinearMap.mul ℝ ℂ (exp (-(π : ℂ) * l * I)))
      (CircleDeg1Lift.translate (Multiplicative.ofAdd (-l.re))) := by
  refine isPhaseLift_iff.2 fun φ ↦ ⟨Real.exp (π * l.im), Real.exp_pos _, ?_⟩
  rw [LinearMap.mul_apply', ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
    CircleDeg1Lift.translate_apply]
  congr 1
  push_cast
  linear_combination ((π : ℂ) * I) * re_add_im l - ((π : ℂ) * l.im) * I_sq

/-! ### Existence of phase lifts -/

/-- The phase lift $`\varphi \mapsto \varphi + \arg(1 + \mu \exp(-2\pi i\varphi)) / \pi` of
$`z \mapsto z + \mu \operatorname{conj}(z)`, for $`\|\mu\| < 1`.
-/
def beltramiLift (μ : Metric.ball (0 : ℂ) 1) : CircleDeg1Lift where
  toFun φ := φ + arg (1 + μ * exp (↑(-(2 * π * φ)) * I)) / π
  monotone' := (strictMono_add_arg_div_pi (mem_ball_zero_iff.1 μ.property)).monotone
  map_add_one' φ := by
    have h : exp (↑(-(2 * π * (φ + 1))) * I) = exp (↑(-(2 * π * φ)) * I) :=
      exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩
    simp only [h]
    ring

theorem beltramiLift_def (μ : Metric.ball (0 : ℂ) 1) (φ : ℝ) :
    beltramiLift μ φ = φ + arg (1 + μ * exp (↑(-(2 * π * φ)) * I)) / π :=
  (rfl)

/-- {forward_lean}`beltramiLift μ φ` depends continuously on $`\mu` and $`\varphi` together. -/
@[continuity, fun_prop]
theorem continuous_beltramiLift_apply :
    Continuous fun q : Metric.ball (0 : ℂ) 1 × ℝ ↦ beltramiLift q.1 q.2 := by
  simp_rw [beltramiLift_def]
  exact continuous_snd.add (Continuous.div_const (continuousOn_arg.comp_continuous (by fun_prop)
    fun q ↦ one_add_mul_exp_ofReal_mul_I_mem_slitPlane (mem_ball_zero_iff.1 q.1.property) _) _)

/-- {lean}`beltramiLift μ` is a phase lift of $`z \mapsto z + \mu \operatorname{conj}(z)`. -/
theorem isPhaseLift_beltramiLift (μ : Metric.ball (0 : ℂ) 1) :
    IsPhaseLift (wirtingerPartsCLM 1 (μ : ℂ)) (beltramiLift μ) where
  strictMono := strictMono_add_arg_div_pi (mem_ball_zero_iff.1 μ.property)
  exists_pos_mul_exp φ := by
    set w := 1 + (μ : ℂ) * exp (↑(-(2 * π * φ)) * I) with hw
    have hw0 : w ≠ 0 := slitPlane_ne_zero
      (one_add_mul_exp_ofReal_mul_I_mem_slitPlane (mem_ball_zero_iff.1 μ.property) _)
    refine ⟨‖w‖, norm_pos_iff.2 hw0, ?_⟩
    -- The map sends `exp (iπφ)` to `w exp (iπφ)`, and `w` is `‖w‖ exp (i arg w)`.
    have hconj : conj (exp (↑(π * φ) * I)) =
        exp (↑(π * φ) * I) * exp (↑(-(2 * π * φ)) * I) := by
      rw [← exp_conj, ← Complex.exp_add, map_mul, conj_ofReal, conj_I]
      congr 1
      push_cast
      ring
    have hphase : (↑(π * beltramiLift μ φ) : ℂ) * I = ↑(π * φ) * I + arg w * I := by
      rw [beltramiLift_def, ← hw]
      push_cast
      field_simp
    rw [ContinuousLinearMap.coe_coe, wirtingerPartsCLM_apply, hphase, Complex.exp_add, hconj]
    simp only [smul_eq_mul]
    linear_combination -exp (↑(π * φ) * I) * (hw + norm_mul_exp_arg_mul_I w)

/-- *Phase lifts exist.* Every real-linear map of $`\mathbb{C}` of positive determinant has a phase
lift. -/
theorem exists_isPhaseLift {L : ℂ →ₗ[ℝ] ℂ} (hL : 0 < L.det) :
    ∃ f : CircleDeg1Lift, IsPhaseLift L f := by
  obtain ⟨l, hl⟩ := exists_exp_neg_pi_mul_mul_I_eq (L.complexCoeff_ne_zero hL)
  have h := (isPhaseLift_mul_exp l).mul (isPhaseLift_beltramiLift (L.beltramiCoeff hL))
  rw [hl, L.mul_complexCoeff_mul_wirtingerPartsCLM_beltramiCoeff hL] at h
  exact ⟨_, h⟩

end TauCeti
