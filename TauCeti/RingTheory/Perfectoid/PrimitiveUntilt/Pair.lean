/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Subring
public import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Map
public import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Perfectoid
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Basic
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Theta

import TauCeti.RingTheory.Huber.OpenIdeal
import TauCeti.RingTheory.Huber.Pair.Complete
import TauCeti.RingTheory.Huber.Reduction
import TauCeti.RingTheory.Perfectoid.Pair
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Teichmuller.Coeff
import scripts.DocRoles

set_option doc.verso true

/-!
# The Huber pair structure and Fontaine kernel of primitive untilts

Let $`(R, R^+)` be a perfect complete Hausdorff Tate Huber pair of characteristic $`p`, and let
$`\xi \in \mathbb{W} R^+` be a primitive element. Building on
{module}`TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Perfectoid` (which proves that the untilt
$`A = \operatorname{untilt}(p, P, (\xi))` is a perfectoid Tate ring with tilt
$`A^\flat \simeq_{+*} R` via
{name (full := TauCeti.Perfectoid.untilt.tiltEquiv)}`untilt.tiltEquiv`), this file establishes the
Huber-pair and Fontaine-$`\theta` properties of $`(A, A^+)`:

* Using Fontaine's surjection $`\theta : \mathbb{W}((A^\flat)^\circ) \to A^\circ`, we prove that
  $`A^+ = \operatorname{untiltPlus}(p, P, (\xi))` is integrally closed in $`A`
  ({forward (full := TauCeti.Perfectoid.untilt.isIntegrallyClosedIn_untiltPlus)}`untilt.isIntegrallyClosedIn_untiltPlus`),
  hence a ring of integral elements
  ({forward (full := TauCeti.Perfectoid.untilt.isRingOfIntegralElements_untiltPlus)}`untilt.isRingOfIntegralElements_untiltPlus`),
  yielding the Huber pair {forward (full := TauCeti.Perfectoid.untilt.pair)}`untilt.pair`.
* Under {name (full := TauCeti.Perfectoid.untilt.tiltEquiv)}`untilt.tiltEquiv`, the tilted plus ring
  $`A^{\flat +}` identifies with $`R^+`
  ({forward (full := TauCeti.Perfectoid.untilt.mem_tilt_plus_iff)}`untilt.mem_tilt_plus_iff`,
  {forward (full := TauCeti.Perfectoid.untilt.tiltPlusEquiv)}`untilt.tiltPlusEquiv`), and when $`p`
  is not a unit in $`A^+`, Mathlib's {name}`PreTilt` of $`A^+` at $`p` identifies with $`R^+`
  ({forward (full := TauCeti.Perfectoid.untilt.preTiltEquiv)}`untilt.preTiltEquiv`).
* When $`A` is nontrivial, {name (full := TauCeti.Perfectoid.uniformTilt.theta)}`uniformTilt.theta`
  identifies with the quotient map $`\mathbb{W} R^+ \to A^+`
  ({forward (full := TauCeti.Perfectoid.untilt.theta_comp_map_tiltPlusEquiv_symm)}`untilt.theta_comp_map_tiltPlusEquiv_symm`)
  so $`\ker \theta` maps to $`(\xi)`
  ({forward (full := TauCeti.Perfectoid.untilt.map_ker_theta_eq_span)}`untilt.map_ker_theta_eq_span`);
  when $`p` is not a unit in $`A^+`, Mathlib's {name}`WittVector.fontaineTheta` likewise identifies
  with $`\mathbb{W} R^+ \to A^+`
  ({forward (full := TauCeti.Perfectoid.untilt.fontaineTheta_comp_map_preTiltEquiv_symm)}`untilt.fontaineTheta_comp_map_preTiltEquiv_symm`)
  and its kernel maps to $`(\xi)`
  ({forward (full := TauCeti.Perfectoid.untilt.map_ker_fontaineTheta_eq_span)}`untilt.map_ker_fontaineTheta_eq_span`).
* {name (full := TauCeti.Perfectoid.untilt.tiltEquiv)}`untilt.tiltEquiv` is natural with respect to
  {name (full := TauCeti.Perfectoid.untilt.map)}`untilt.map`
  ({forward (full := TauCeti.Perfectoid.untilt.tiltEquiv_uniformTilt_map)}`untilt.tiltEquiv_uniformTilt_map`).

## Main definitions

* {forward}`TauCeti.Perfectoid.untilt.pair`: the untilt as a
  {name (full := TauCeti.Huber.Pair)}`Huber.Pair` on $`A` with plus ring $`A^+`.
* {forward}`TauCeti.Perfectoid.untilt.tiltPlusEquiv`: the ring isomorphism
  $`A^{\flat +} \simeq_{+*} R^+`.
* {forward}`TauCeti.Perfectoid.untilt.tiltPairHom`,
  {forward}`TauCeti.Perfectoid.untilt.tiltPairHomSymm`:
  {name (full := TauCeti.Perfectoid.untilt.tiltEquiv)}`untilt.tiltEquiv` and its inverse as mutually
  inverse morphisms of Huber pairs $`(A^\flat, A^{\flat +}) \rightleftarrows (R, R^+)`.
* {forward}`TauCeti.Perfectoid.untilt.preTiltEquiv`: the ring isomorphism
  $`\operatorname{PreTilt}(A^+, p) \simeq_{+*} R^+` (when $`p` is not a unit in $`A^+`).

## Main results

* {forward}`TauCeti.Perfectoid.untilt.isIntegrallyClosedIn_untiltPlus`,
  {forward}`TauCeti.Perfectoid.untilt.isRingOfIntegralElements_untiltPlus`: $`A^+` is a ring of
  integral elements of $`A`.
* {forward}`TauCeti.Perfectoid.untilt.mem_tilt_plus_iff`:
  $`y \in A^{\flat +} \iff \operatorname{tiltEquiv}(y) \in R^+`.
* {forward}`TauCeti.Perfectoid.untilt.map_ker_theta_eq_span`,
  {forward}`TauCeti.Perfectoid.untilt.map_ker_fontaineTheta_eq_span`: under
  $`A^{\flat +} \simeq_{+*} R^+` when $`A` is nontrivial (resp.
  $`\operatorname{PreTilt}(A^+, p) \simeq_{+*} R^+` when $`p` is not a unit in $`A^+`),
  $`\ker \theta` maps to $`(\xi)`.
* {forward}`TauCeti.Perfectoid.untilt.tiltEquiv_uniformTilt_map`: naturality of
  {name (full := TauCeti.Perfectoid.untilt.tiltEquiv)}`tiltEquiv`.

## References

* P. Scholze, _Étale cohomology of diamonds_, Theorem 3.17.
* P. Scholze and J. Weinstein, _Berkeley lectures on $`p`-adic geometry_, Theorem 6.2.11.
* K. S. Kedlaya, _Nonarchimedean geometry of Witt vectors and the tilting equivalence_,
  Arizona Winter School 2017, Lemmas 2.6.14 and 2.7.9.
* K. S. Kedlaya, _Sheaves, stacks, and shtukas_, Theorem 2.3.9.
* B. Bhatt, M. Morrow, P. Scholze, _Integral $`p`-adic Hodge theory_, Lemma 3.21.
-/

public section

open Filter Ideal Topology TauCeti.Huber WittVector
open scoped nonZeroDivisors Pointwise

namespace TauCeti.Perfectoid.untilt

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
  [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
  [CompleteSpace R] [T2Space R] [CharP R p] [PerfectRing R p]
  {P : Pair R} {ξ : WittVector p P.plus}

/-! ### Integral closedness of $`A^+` and the untilt Huber pair -/

private theorem tiltEquiv_mem_powerBoundedSubring [Fact ξ.IsPrimitive]
    (b : uniformTilt.plusSubring p
      (isRingOfIntegralElements_powerBoundedSubring (untilt p P (Ideal.span {ξ})))) :
    tiltEquiv (p := p) (P := P) (ξ := ξ) b ∈ powerBoundedSubring R :=
  mem_powerBoundedSubring.mpr <|
    (mem_powerBoundedSubring.mp (uniformTilt.plusSubring_le_powerBoundedSubring _
      b.property)).map_of_isTateRing
        (f := (tiltEquiv (p := p) (P := P) (ξ := ξ)).toRingHom)
        (isHomeomorph_tiltEquiv (p := p) (P := P) (ξ := ξ)).continuous.continuousAt

private noncomputable def liftToTiltPowerBounded [hξ : Fact ξ.IsPrimitive] :
    P.plus →+* uniformTilt.plusSubring p
      (isRingOfIntegralElements_powerBoundedSubring (untilt p P (Ideal.span {ξ}))) :=
  ((tiltEquiv (p := p) (P := P) (ξ := ξ)).symm.toRingHom.comp P.plus.subtype).codRestrict _
    fun a ↦ uniformTilt.mem_plusSubring_iff_coeff_zero.mpr <|
      untiltPlus_le_powerBoundedSubring <| by
        rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          Subring.coe_subtype, coeff_tiltEquiv_symm, iterateFrobeniusEquiv_symm_zero_apply]
        exact sharp_mem_untiltPlus a

private theorem tiltEquiv_liftToTiltPowerBounded [Fact ξ.IsPrimitive] (a : P.plus) :
    tiltEquiv (p := p) (P := P) (ξ := ξ)
      ((liftToTiltPowerBounded (p := p) (P := P) (ξ := ξ) a : _)) = (a : R) := by
  dsimp only [liftToTiltPowerBounded, RingHom.codRestrict_apply, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Subring.coe_subtype]
  exact (tiltEquiv (p := p) (P := P) (ξ := ξ)).apply_symm_apply _

private theorem theta_map_liftToTiltPowerBounded [hξ : Fact ξ.IsPrimitive]
    [Nontrivial (untilt p P (Ideal.span {ξ}))] (w : WittVector p P.plus) :
    (uniformTilt.theta p (isRingOfIntegralElements_powerBoundedSubring
          (untilt p P (Ideal.span {ξ})))
        (WittVector.map (liftToTiltPowerBounded (p := p) (P := P) (ξ := ξ)) w) :
          untilt p P (Ideal.span {ξ})) =
      algebraMap (WittVector p P.plus ⧸ Ideal.span {ξ}) (untilt p P (Ideal.span {ξ}))
        (Ideal.Quotient.mk (Ideal.span {ξ}) w) := by
  let J := Ideal.span {ξ}
  let A := untilt p P J
  let hPB := isRingOfIntegralElements_powerBoundedSubring A
  have := hPB.isAdicComplete_span_natCast p (isTopologicallyNilpotent_natCast hξ.out)
  let Φ : WittVector p P.plus →+* powerBoundedSubring A :=
    ((algebraMap (WittVector p P.plus ⧸ J) A).comp (Ideal.Quotient.mk J)).codRestrict
      (powerBoundedSubring A) fun _ ↦
        untiltPlus_le_powerBoundedSubring (mem_untiltPlus.mpr ⟨_, rfl⟩)
  have heq : (uniformTilt.theta p hPB).comp
      (WittVector.map (liftToTiltPowerBounded (p := p) (P := P) (ξ := ξ))) = Φ :=
    WittVector.ringHom_ext_teichmuller fun a ↦ Subtype.ext <| by
      rw [RingHom.comp_apply, WittVector.map_teichmuller, uniformTilt.theta_teichmuller,
        uniformTilt.coe_plusSharp, ← sharp_tiltEquiv, tiltEquiv_liftToTiltPowerBounded,
        sharp_apply]
      rfl
  exact congrArg Subtype.val (RingHom.congr_fun heq w)

private theorem theta_natCast_mul_mem_untiltPlus [hξ : Fact ξ.IsPrimitive]
    [Nontrivial (untilt p P (Ideal.span {ξ}))]
    (w₁ : WittVector p (uniformTilt.plusSubring p
      (isRingOfIntegralElements_powerBoundedSubring (untilt p P (Ideal.span {ξ}))))) :
    (uniformTilt.theta p (isRingOfIntegralElements_powerBoundedSubring
          (untilt p P (Ideal.span {ξ})))
        ((p : WittVector p _) * w₁) : untilt p P (Ideal.span {ξ})) ∈
      untiltPlus p P (Ideal.span {ξ}) := by
  let J := Ideal.span {ξ}
  let A := untilt p P J
  let hPB := isRingOfIntegralElements_powerBoundedSubring A
  let B₀ := uniformTilt.plusSubring p hPB
  let Θ : WittVector p B₀ →+* powerBoundedSubring A := uniformTilt.theta p hPB
  let ι := liftToTiltPowerBounded (p := p) (P := P) (ξ := ξ)
  let e := tiltEquiv (p := p) (P := P) (ξ := ξ)
  -- Express `Θ p` in terms of `Θ [ι ξ₀]` using `ξ = [ξ₀] + p * u`.
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ.out.isDistinguished
  let u' : (WittVector p B₀)ˣ := Units.map (WittVector.map ι).toMonoidHom u
  have hξ'_zero : Θ (WittVector.map ι ξ) = 0 := Subtype.ext <| by
    rw [theta_map_liftToTiltPowerBounded, Ideal.Quotient.mk_singleton_self, map_zero,
      ZeroMemClass.coe_zero]
  have hp_eq : Θ (p : WittVector p B₀) =
      -Θ (teichmuller p (ι (ξ.coeff 0)) * (↑u'⁻¹ : WittVector p B₀)) := by
    have h1 : Θ (teichmuller p (ι (ξ.coeff 0))) + Θ (p : WittVector p B₀) * Θ ↑u' = 0 := by
      have hu'val : (u' : WittVector p B₀) = WittVector.map ι ↑u := rfl
      rw [hu'val, ← map_mul, ← map_add, ← WittVector.map_teichmuller,
        ← map_natCast (WittVector.map ι), ← map_mul, ← map_add, ← hu, hξ'_zero]
    have hu' : Θ ↑u' * Θ ↑u'⁻¹ = 1 := by rw [← map_mul, u'.mul_inv, map_one]
    rw [map_mul]
    linear_combination Θ ↑u'⁻¹ * h1 - Θ (p : WittVector p B₀) * hu'
  -- Pull `z := [ι ξ₀] * (u'⁻¹ * w₁)` back to `𝕎 R⁺` via `e`; its coordinates lie in `R⁺` since
  -- `ξ₀` is topologically nilpotent and `e b ∈ R°`.
  set z : WittVector p B₀ := teichmuller p (ι (ξ.coeff 0)) * ((↑u'⁻¹ : WittVector p B₀) * w₁)
  have hcoeff_mem (i : ℕ) : e (z.coeff i : uniformTilt p A) ∈ P.plus := by
    have htc : z.coeff i =
        (ι (ξ.coeff 0)) ^ p ^ i * (((↑u'⁻¹ : WittVector p B₀) * w₁).coeff i) := by
      rw [← teichmullerCoeff_pow, teichmullerCoeff_teichmuller_mul, mul_pow, teichmullerCoeff_pow]
    rw [htc, Subring.coe_mul, Subring.coe_pow, map_mul, map_pow, tiltEquiv_liftToTiltPowerBounded]
    have hnil : IsTopologicallyNilpotent ((ξ.coeff 0 : R) ^ p ^ i) :=
      (hξ.out.isTopologicallyNilpotent_coeff_zero.map (φ := P.plus.subtype)
        continuous_subtypeVal).pow (pow_ne_zero i hp.out.ne_zero)
    rw [mul_comm]
    exact P.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
      ((mem_powerBoundedSubring.mp
        (tiltEquiv_mem_powerBoundedSubring _)).isTopologicallyNilpotent_mul hnil)
  let z₀ : WittVector p P.plus :=
    WittVector.mk p fun i ↦ ⟨e (z.coeff i : uniformTilt p A), hcoeff_mem i⟩
  have hz_eq : WittVector.map ι z₀ = z :=
    WittVector.ext fun i ↦ Subtype.ext <| e.injective <| by
      rw [WittVector.map_coeff, tiltEquiv_liftToTiltPowerBounded]
  have hval : Θ ((p : WittVector p B₀) * w₁) = -Θ z := by
    rw [map_mul, hp_eq, neg_mul, ← map_mul, mul_assoc]
  rw [hval, Subring.coe_neg, ← hz_eq, theta_map_liftToTiltPowerBounded]
  exact neg_mem (mem_untiltPlus.mpr ⟨_, rfl⟩)

/-- For Fontaine's map $`\Theta : \mathbb{W}((A^\flat)^\circ) \to A^\circ`, we have
$`\Theta(w) \in A^+ \iff \operatorname{tiltEquiv}(w_0) \in R^+`. -/
private theorem theta_mem_untiltPlus_iff [hξ : Fact ξ.IsPrimitive]
    [Nontrivial (untilt p P (Ideal.span {ξ}))]
    (w : WittVector p (uniformTilt.plusSubring p
      (isRingOfIntegralElements_powerBoundedSubring (untilt p P (Ideal.span {ξ}))))) :
    (uniformTilt.theta p
      (isRingOfIntegralElements_powerBoundedSubring (untilt p P (Ideal.span {ξ}))) w :
        untilt p P (Ideal.span {ξ})) ∈ untiltPlus p P (Ideal.span {ξ}) ↔
      tiltEquiv (p := p) (P := P) (ξ := ξ)
        (w.coeff 0 : uniformTilt p (untilt p P (Ideal.span {ξ}))) ∈ P.plus := by
  -- Decompose `w = [w₀] + p * w₁`: the remainder `Θ (p * w₁)` lies in `A⁺`, leaving
  -- `Θ [w₀] = ♯(e w₀) ∈ A⁺ ↔ e w₀ ∈ R⁺`.
  obtain ⟨w₁, hw₁⟩ := exists_eq_sum_teichmullerCoeff_add_pow_mul w 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
    teichmullerCoeff_zero] at hw₁
  conv_lhs =>
    rw [hw₁, map_add, Subring.coe_add, uniformTilt.theta_teichmuller, uniformTilt.coe_plusSharp,
      ← sharp_tiltEquiv]
  rw [add_mem_cancel_right (theta_natCast_mul_mem_untiltPlus w₁), sharp_mem_untiltPlus_iff hξ.out]

private noncomputable def thetaReductionPre [Fact ξ.IsPrimitive] :
    WittVector p (uniformTilt.plusSubring p
        (isRingOfIntegralElements_powerBoundedSubring (untilt p P (Ideal.span {ξ})))) →+*
      CanonicalReduction R :=
  let B₀ := uniformTilt.plusSubring p
    (isRingOfIntegralElements_powerBoundedSubring (untilt p P (Ideal.span {ξ})))
  let ePB : B₀ →+* powerBoundedSubring R :=
    ((tiltEquiv (p := p) (P := P) (ξ := ξ)).toRingHom.comp B₀.subtype).codRestrict
      (powerBoundedSubring R) tiltEquiv_mem_powerBoundedSubring
  (Ideal.Quotient.mk (topologicallyNilpotentIdeal R)).comp (ePB.comp constantCoeff)

private theorem ker_theta_le_ker_thetaReductionPre [hξ : Fact ξ.IsPrimitive]
    [Nontrivial (untilt p P (Ideal.span {ξ}))] :
    RingHom.ker (uniformTilt.theta p
        (isRingOfIntegralElements_powerBoundedSubring (untilt p P (Ideal.span {ξ})))) ≤
      RingHom.ker (thetaReductionPre (p := p) (P := P) (ξ := ξ)) := by
  let A := untilt p P (Ideal.span {ξ})
  let Θ := uniformTilt.theta p (isRingOfIntegralElements_powerBoundedSubring A)
  intro w hw
  rw [RingHom.mem_ker] at hw ⊢
  obtain ⟨w₁, hw₁⟩ := exists_eq_sum_teichmullerCoeff_add_pow_mul w 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
    teichmullerCoeff_zero] at hw₁
  have hcoeff0 : uniformTilt.coeff p A 0 (w.coeff 0 : uniformTilt p A) =
      -((p : A) * (Θ w₁ : A)) := by
    have h0 : (Θ w : A) = 0 := congrArg Subtype.val hw
    rw [hw₁, map_add, map_mul, map_natCast, Subring.coe_add, Subring.coe_mul,
      Subring.coe_natCast, uniformTilt.theta_teichmuller, uniformTilt.coe_plusSharp] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hnilA :
      IsTopologicallyNilpotent (uniformTilt.coeff p A 0 (w.coeff 0 : uniformTilt p A)) := by
    rw [hcoeff0, mul_comm (p : A), ← neg_mul, ← Subring.coe_neg]
    exact (mem_powerBoundedSubring.mp (-(Θ w₁)).property).isTopologicallyNilpotent_mul
      (isTopologicallyNilpotent_natCast hξ.out)
  have hnilTilt : IsTopologicallyNilpotent (w.coeff 0 : uniformTilt p A) :=
    uniformTilt.isTopologicallyNilpotent_iff_coeff_zero.mpr hnilA
  have hnilR : IsTopologicallyNilpotent
      (tiltEquiv (p := p) (P := P) (ξ := ξ) (w.coeff 0 : uniformTilt p A)) :=
    hnilTilt.map (isHomeomorph_tiltEquiv (p := p) (P := P) (ξ := ξ)).continuous
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_topologicallyNilpotentIdeal.mpr hnilR)

private theorem surjective_theta [hξ : Fact ξ.IsPrimitive]
    [Nontrivial (untilt p P (Ideal.span {ξ}))] :
    Function.Surjective (uniformTilt.theta p
      (isRingOfIntegralElements_powerBoundedSubring (untilt p P (Ideal.span {ξ})))) :=
  have := isPerfectoidTateRing (p := p) (P := P) (ξ := ξ) hξ.out
  uniformTilt.surjective_theta
    (isRingOfIntegralElements_powerBoundedSubring (untilt p P (Ideal.span {ξ})))
    (IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) (R := untilt p P (Ideal.span {ξ})))

private noncomputable def thetaReduction [Fact ξ.IsPrimitive]
    [Nontrivial (untilt p P (Ideal.span {ξ}))] :
    powerBoundedSubring (untilt p P (Ideal.span {ξ})) →+* CanonicalReduction R :=
  (uniformTilt.theta p
      (isRingOfIntegralElements_powerBoundedSubring (untilt p P (Ideal.span {ξ})))).liftOfSurjective
    surjective_theta ⟨thetaReductionPre, ker_theta_le_ker_thetaReductionPre⟩

private theorem thetaReduction_mem_map_iff [hξ : Fact ξ.IsPrimitive]
    [Nontrivial (untilt p P (Ideal.span {ξ}))]
    (b : powerBoundedSubring (untilt p P (Ideal.span {ξ}))) :
    thetaReduction (p := p) (P := P) (ξ := ξ) b ∈
        (P.plus.comap (powerBoundedSubring R).subtype).map
          (Ideal.Quotient.mk (topologicallyNilpotentIdeal R)) ↔
      (b : untilt p P (Ideal.span {ξ})) ∈ untiltPlus p P (Ideal.span {ξ}) := by
  let qR := Ideal.Quotient.mk (topologicallyNilpotentIdeal R)
  let DR := P.plus.comap (powerBoundedSubring R).subtype
  have hkerR : (RingHom.ker qR : Set (powerBoundedSubring R)) ⊆ DR := fun c hc ↦
    P.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
      (mem_topologicallyNilpotentIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc))
  obtain ⟨w, rfl⟩ := surjective_theta (p := p) (P := P) (ξ := ξ) b
  have hcomp : thetaReduction (p := p) (P := P) (ξ := ξ) (uniformTilt.theta p _ w) =
      thetaReductionPre (p := p) (P := P) (ξ := ξ) w :=
    RingHom.liftOfSurjective_comp_apply _ surjective_theta _ w
  rw [hcomp, theta_mem_untiltPlus_iff]
  dsimp only [thetaReductionPre, RingHom.comp_apply, constantCoeff_apply]
  rw [← Subring.mem_comap, Subring.comap_map_eq_self hkerR]
  rfl

/-- *$`A^+` is integrally closed in the untilt $`A`* for a primitive element {lean}`ξ`. -/
theorem isIntegrallyClosedIn_untiltPlus (hξ : ξ.IsPrimitive) :
    IsIntegrallyClosedIn (untiltPlus p P (Ideal.span {ξ})) (untilt p P (Ideal.span {ξ})) := by
  set J := Ideal.span {ξ}
  set A := untilt p P J
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subring.isIntegrallyClosedIn_iff.mpr fun x _ ↦
      Subsingleton.elim x 0 ▸ zero_mem _
  have : Fact ξ.IsPrimitive := ⟨hξ⟩
  let hPB := isRingOfIntegralElements_powerBoundedSubring A
  let qR := Ideal.Quotient.mk (topologicallyNilpotentIdeal R)
  let DR := P.plus.comap (powerBoundedSubring R).subtype
  have hkerR : (RingHom.ker qR : Set (powerBoundedSubring R)) ⊆ DR := fun c hc ↦
    P.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
      (mem_topologicallyNilpotentIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc))
  have := P.isRingOfIntegralElements.isIntegrallyClosedIn
  have hDR : IsIntegrallyClosedIn (DR.map qR) (CanonicalReduction R) :=
    DR.isIntegrallyClosedIn_map_of_ker_le qR Ideal.Quotient.mk_surjective hkerR
  let ψ := thetaReduction (p := p) (P := P) (ξ := ξ)
  let gA : untiltPlus p P J →+* DR.map qR :=
    (ψ.comp ((untiltPlus p P J).inclusion untiltPlus_le_powerBoundedSubring)).codRestrict
      (DR.map qR) fun a ↦ (thetaReduction_mem_map_iff _).mpr a.property
  refine Subring.isIntegrallyClosedIn_iff.mpr fun x hx ↦ ?_
  have hxpb : IsIntegral (powerBoundedSubring A) x :=
    RingHom.IsIntegralElem.of_comp
      (f := (untiltPlus p P J).inclusion untiltPlus_le_powerBoundedSubring) hx
  have hx0 : x ∈ powerBoundedSubring A :=
    Subring.isIntegrallyClosedIn_iff.mp hPB.isIntegrallyClosedIn hxpb
  let y : powerBoundedSubring A := ⟨x, hx0⟩
  have hy : ((untiltPlus p P J).inclusion
      untiltPlus_le_powerBoundedSubring).IsIntegralElem y :=
    RingHom.IsIntegralElem.of_map (powerBoundedSubring A).subtype_injective hx
  have hψy : IsIntegral (DR.map qR) (ψ y) :=
    RingHom.IsIntegralElem.of_comp (f := gA) (hy.map ψ)
  exact (thetaReduction_mem_map_iff y).mp (Subring.isIntegrallyClosedIn_iff.mp hDR hψy)

/-- *$`A^+` is a ring of integral elements of the untilt $`A`* for a primitive element {lean}`ξ`. -/
theorem isRingOfIntegralElements_untiltPlus (hξ : ξ.IsPrimitive) :
    IsRingOfIntegralElements (untiltPlus p P (Ideal.span {ξ})) where
  isOpen := isOpen_untiltPlus
  isIntegrallyClosedIn := isIntegrallyClosedIn_untiltPlus hξ
  le_powerBoundedSubring := untiltPlus_le_powerBoundedSubring

/-- *The untilt Huber pair $`(A, A^+)`* along a primitive element {lean}`ξ`. -/
noncomputable def pair (hξ : ξ.IsPrimitive) : Pair (untilt p P (Ideal.span {ξ})) where
  plus := untiltPlus p P (Ideal.span {ξ})
  isRingOfIntegralElements := isRingOfIntegralElements_untiltPlus hξ

/-- The plus ring of {name}`untilt.pair` is {name}`untiltPlus`. -/
@[simp]
theorem pair_plus (hξ : ξ.IsPrimitive) :
    (pair hξ).plus = untiltPlus p P (Ideal.span {ξ}) := by
  rfl

-- Not `@[simp]`: `TauCeti.Huber.Pair.tilt_plus` and
-- `TauCeti.Perfectoid.uniformTilt.mem_plusSubring_iff_coeff_zero` already simplify the LHS.
/-- An element of $`A^\flat` lies in {lean}`((untilt.pair hξ.out).tilt (p := p)).plus` iff its image
under {name}`tiltEquiv` lies in {lean}`P.plus`. -/
theorem mem_tilt_plus_iff [hξ : Fact ξ.IsPrimitive]
    (y : uniformTilt p (untilt p P (Ideal.span {ξ}))) :
    y ∈ ((pair hξ.out).tilt (p := p)).plus ↔
      tiltEquiv (p := p) (P := P) (ξ := ξ) y ∈ P.plus := by
  rw [Pair.tilt_plus, uniformTilt.mem_plusSubring_iff_coeff_zero, ← sharp_tiltEquiv y,
    pair_plus, sharp_mem_untiltPlus_iff hξ.out]

/-- *Identification of the tilted plus ring $`A^{\flat +}` with $`R^+`*. -/
noncomputable def tiltPlusEquiv [hξ : Fact ξ.IsPrimitive] :
    uniformTilt.plusSubring p (isRingOfIntegralElements_untiltPlus hξ.out) ≃+* P.plus :=
  (tiltEquiv (p := p) (P := P) (ξ := ξ)).restrict
    (uniformTilt.plusSubring p (isRingOfIntegralElements_untiltPlus hξ.out))
    P.plus fun y ↦ by
      rw [uniformTilt.mem_plusSubring_iff_coeff_zero, ← sharp_tiltEquiv y,
        sharp_mem_untiltPlus_iff hξ.out]

/-- {name}`tiltPlusEquiv` is the restriction of {name}`tiltEquiv`. -/
@[simp]
theorem coe_tiltPlusEquiv [hξ : Fact ξ.IsPrimitive]
    (y : uniformTilt.plusSubring p (isRingOfIntegralElements_untiltPlus hξ.out)) :
    (tiltPlusEquiv (p := p) (P := P) (ξ := ξ) y : R) =
      tiltEquiv (p := p) (P := P) (ξ := ξ) y := by
  rfl

/-- {lean}`(tiltPlusEquiv (p := p) (P := P) (ξ := ξ)).symm` is the restriction of
{lean}`(tiltEquiv (p := p) (P := P) (ξ := ξ)).symm`. -/
@[simp]
theorem coe_tiltPlusEquiv_symm [hξ : Fact ξ.IsPrimitive] (a : P.plus) :
    ((tiltPlusEquiv (p := p) (P := P) (ξ := ξ)).symm a :
        uniformTilt p (untilt p P (Ideal.span {ξ}))) =
      (tiltEquiv (p := p) (P := P) (ξ := ξ)).symm a := by
  apply (tiltEquiv (p := p) (P := P) (ξ := ξ)).injective
  rw [(tiltEquiv (p := p) (P := P) (ξ := ξ)).apply_symm_apply, ← coe_tiltPlusEquiv,
    (tiltPlusEquiv (p := p) (P := P) (ξ := ξ)).apply_symm_apply]

/-- The identification {name}`tiltEquiv` $`: A^\flat \simeq_{+*} R` as a morphism of Huber pairs
$`(A^\flat, A^{\flat +}) \to (R, R^+)`. -/
noncomputable def tiltPairHom [hξ : Fact ξ.IsPrimitive] :
    Pair.Hom ((pair hξ.out).tilt (p := p)) P where
  toRingHom := (tiltEquiv (p := p) (P := P) (ξ := ξ)).toRingHom
  continuous_toRingHom := isHomeomorph_tiltEquiv.continuous
  map_mem_plus y hy := (mem_tilt_plus_iff y).mp hy

/-- The inverse of {name}`tiltEquiv` as a morphism of Huber pairs
$`(R, R^+) \to (A^\flat, A^{\flat +})`. -/
noncomputable def tiltPairHomSymm [hξ : Fact ξ.IsPrimitive] :
    Pair.Hom P ((pair hξ.out).tilt (p := p)) where
  toRingHom := (tiltEquiv (p := p) (P := P) (ξ := ξ)).symm.toRingHom
  continuous_toRingHom :=
    ((Equiv.isHomeomorph_iff _).mp (isHomeomorph_tiltEquiv (p := p) (P := P) (ξ := ξ))).2
  map_mem_plus x hx := (mem_tilt_plus_iff _).mpr <| by
    simpa using hx

/-- The underlying ring homomorphism of {name}`tiltPairHom` is {name}`tiltEquiv`. -/
@[simp]
theorem toRingHom_tiltPairHom [Fact ξ.IsPrimitive] :
    (tiltPairHom (p := p) (P := P) (ξ := ξ)).toRingHom =
      (tiltEquiv (p := p) (P := P) (ξ := ξ)).toRingHom :=
  (rfl)

/-- The underlying ring homomorphism of {name}`tiltPairHomSymm` is the inverse of {name}`tiltEquiv`.
-/
@[simp]
theorem toRingHom_tiltPairHomSymm [Fact ξ.IsPrimitive] :
    (tiltPairHomSymm (p := p) (P := P) (ξ := ξ)).toRingHom =
      (tiltEquiv (p := p) (P := P) (ξ := ξ)).symm.toRingHom :=
  (rfl)

/-- Composing {name}`tiltPairHom` with {name}`tiltPairHomSymm` gives the identity morphism of
$`(R, R^+)`. -/
@[simp]
theorem tiltPairHom_comp_tiltPairHomSymm [Fact ξ.IsPrimitive] :
    (tiltPairHom (p := p) (P := P) (ξ := ξ)).comp tiltPairHomSymm = Pair.Hom.id P := by
  ext x
  simp

/-- Composing {name}`tiltPairHomSymm` with {name}`tiltPairHom` gives the identity morphism of
$`(A^\flat, A^{\flat +})`. -/
@[simp]
theorem tiltPairHomSymm_comp_tiltPairHom [hξ : Fact ξ.IsPrimitive] :
    (tiltPairHomSymm (p := p) (P := P) (ξ := ξ)).comp tiltPairHom =
      Pair.Hom.id ((pair hξ.out).tilt (p := p)) := by
  ext y
  simp

/-- *Identification of $`\operatorname{PreTilt}(A^+, p)` with $`R^+`*, assuming {lean}`p` is not a
unit in $`A^+`. -/
noncomputable def preTiltEquiv [hξ : Fact ξ.IsPrimitive]
    [Fact ¬IsUnit (p : untiltPlus p P (Ideal.span {ξ}))] :
    PreTilt (untiltPlus p P (Ideal.span {ξ})) p ≃+* P.plus :=
  (uniformTilt.plusEquivPreTilt p (isRingOfIntegralElements_untiltPlus hξ.out)).symm.trans
    (tiltPlusEquiv (p := p) (P := P) (ξ := ξ))

/-- {name}`preTiltEquiv` sends {lean}`x` to
{lean}`tiltPlusEquiv (p := p) (P := P) (ξ := ξ) ((uniformTilt.plusEquivPreTilt p (isRingOfIntegralElements_untiltPlus hξ.out)).symm x)`.
-/
@[simp]
theorem preTiltEquiv_apply [hξ : Fact ξ.IsPrimitive]
    [Fact ¬IsUnit (p : untiltPlus p P (Ideal.span {ξ}))]
    (x : PreTilt (untiltPlus p P (Ideal.span {ξ})) p) :
    preTiltEquiv (p := p) (P := P) (ξ := ξ) x =
      tiltPlusEquiv
        ((uniformTilt.plusEquivPreTilt p (isRingOfIntegralElements_untiltPlus hξ.out)).symm x) := by
  rfl

/-- {lean}`(preTiltEquiv (p := p) (P := P) (ξ := ξ)).symm` sends {lean}`a` to
{lean}`uniformTilt.plusEquivPreTilt p (isRingOfIntegralElements_untiltPlus hξ.out) ((tiltPlusEquiv (p := p) (P := P) (ξ := ξ)).symm a)`.
-/
@[simp]
theorem preTiltEquiv_symm_apply [hξ : Fact ξ.IsPrimitive]
    [Fact ¬IsUnit (p : untiltPlus p P (Ideal.span {ξ}))] (a : P.plus) :
    (preTiltEquiv (p := p) (P := P) (ξ := ξ)).symm a =
      uniformTilt.plusEquivPreTilt p (isRingOfIntegralElements_untiltPlus hξ.out)
        ((tiltPlusEquiv (p := p) (P := P) (ξ := ξ)).symm a) := by
  rfl

-- Not `@[simp]`: `simp` already evaluates the LHS via `preTiltEquiv_symm_apply`,
-- `uniformTilt.coeff_plusEquivPreTilt`, `coe_tiltPlusEquiv_symm`, and `coeff_tiltEquiv_symm`.
/-- The {lean}`n`-th coordinate of {lean}`(preTiltEquiv (p := p) (P := P) (ξ := ξ)).symm a` is the
class modulo {lean}`p` of
{lean}`sharp p P (Ideal.span {ξ}) ((iterateFrobeniusEquiv P.plus p n).symm a)`. -/
theorem coeff_preTiltEquiv_symm [hξ : Fact ξ.IsPrimitive]
    [Fact ¬IsUnit (p : untiltPlus p P (Ideal.span {ξ}))] (a : P.plus) (n : ℕ) :
    PreTilt.coeff n ((preTiltEquiv (p := p) (P := P) (ξ := ξ)).symm a) =
      Ideal.Quotient.mk (Ideal.span {(p : untiltPlus p P (Ideal.span {ξ}))})
        ⟨sharp p P (Ideal.span {ξ}) ((iterateFrobeniusEquiv P.plus p n).symm a),
          sharp_mem_untiltPlus _⟩ := by
  rw [preTiltEquiv_symm_apply, uniformTilt.coeff_plusEquivPreTilt]
  congr 1
  refine Subtype.ext ?_
  dsimp only
  rw [coe_tiltPlusEquiv_symm, coeff_tiltEquiv_symm, ← Subring.coe_iterateFrobeniusEquiv_symm]

/-! ### Fontaine's $`\theta` and $`\ker \theta = (\xi)` -/

section Theta

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] in
private theorem map_ker_eq_span_of_comp_map_symm {S : Type*} [CommRing S]
    (hξ : ξ.IsPrimitive) (e : S ≃+* P.plus)
    (f : WittVector p S →+* untiltPlus p P (Ideal.span {ξ}))
    (hf : f.comp (WittVector.map e.symm.toRingHom) =
      (quotientEquivUntiltPlus hξ).toRingHom.comp (Ideal.Quotient.mk (Ideal.span {ξ}))) :
    (RingHom.ker f).map (WittVector.map e.toRingHom) = Ideal.span {ξ} := by
  let eW := WittVector.mapEquiv (p := p) e
  have hmap : WittVector.map (p := p) e.toRingHom =
      (eW : WittVector p S →+* WittVector p P.plus) :=
    RingHom.ext fun w ↦ (WittVector.mapEquiv_apply e w).symm
  have hsymm : (eW.symm : WittVector p P.plus →+* WittVector p S) =
      WittVector.map e.symm.toRingHom :=
    RingHom.ext fun w ↦ by simp [eW]
  rw [hmap, Ideal.map_comap_of_equiv eW, RingHom.comap_ker, hsymm, hf,
    RingHom.ker_comp_of_injective _ (quotientEquivUntiltPlus hξ).injective, Ideal.mk_ker]

/-- *Fontaine's $`\theta_A` coincides with the quotient map $`\mathbb{W} R^+ \to A^+`* under
$`A^{\flat +} \simeq_{+*} R^+`, when $`A` is nontrivial. -/
theorem theta_comp_map_tiltPlusEquiv_symm [hξ : Fact ξ.IsPrimitive]
    [Nontrivial (untilt p P (Ideal.span {ξ}))] :
    (uniformTilt.theta p (isRingOfIntegralElements_untiltPlus hξ.out)).comp
        (WittVector.map (tiltPlusEquiv (p := p) (P := P) (ξ := ξ)).symm.toRingHom) =
      (quotientEquivUntiltPlus hξ.out).toRingHom.comp (Ideal.Quotient.mk (Ideal.span {ξ})) := by
  have := (isRingOfIntegralElements_untiltPlus hξ.out).isAdicComplete_span_natCast p
    (isTopologicallyNilpotent_natCast hξ.out)
  refine WittVector.ringHom_ext_teichmuller fun a ↦ Subtype.ext ?_
  rw [RingHom.comp_apply, WittVector.map_teichmuller, uniformTilt.theta_teichmuller,
    uniformTilt.coe_plusSharp, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    coe_tiltPlusEquiv_symm, coeff_tiltEquiv_symm, iterateFrobeniusEquiv_symm_zero_apply,
    RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    quotientEquivUntiltPlus_mk_teichmuller]

/-- The kernel of $`\theta_A \circ \mathbb{W}(\operatorname{tiltPlusEquiv}^{-1})` is $`(\xi)`, when
$`A` is nontrivial. -/
theorem ker_theta_comp_map_tiltPlusEquiv_symm [hξ : Fact ξ.IsPrimitive]
    [Nontrivial (untilt p P (Ideal.span {ξ}))] :
    RingHom.ker ((uniformTilt.theta p (isRingOfIntegralElements_untiltPlus hξ.out)).comp
        (WittVector.map (tiltPlusEquiv (p := p) (P := P) (ξ := ξ)).symm.toRingHom)) =
      Ideal.span {ξ} := by
  rw [theta_comp_map_tiltPlusEquiv_symm,
    RingHom.ker_comp_of_injective _ (quotientEquivUntiltPlus hξ.out).injective, Ideal.mk_ker]

/-- *The kernel of $`\theta_A` maps to $`(\xi)`* under {name}`WittVector.map` of
{name}`tiltPlusEquiv`, when $`A` is nontrivial. -/
theorem map_ker_theta_eq_span [hξ : Fact ξ.IsPrimitive]
    [Nontrivial (untilt p P (Ideal.span {ξ}))] :
    (RingHom.ker (uniformTilt.theta p (isRingOfIntegralElements_untiltPlus hξ.out))).map
        (WittVector.map (tiltPlusEquiv (p := p) (P := P) (ξ := ξ)).toRingHom) =
      Ideal.span {ξ} :=
  map_ker_eq_span_of_comp_map_symm hξ.out (tiltPlusEquiv (p := p) (P := P) (ξ := ξ)) _
    (theta_comp_map_tiltPlusEquiv_symm (p := p) (P := P) (ξ := ξ))

/-- Mathlib's {name}`WittVector.fontaineTheta` on $`A^+` coincides with the quotient map
$`\mathbb{W} R^+ \to A^+` under {name}`preTiltEquiv`
$`: \operatorname{PreTilt}(A^+, p) \simeq_{+*} R^+`, assuming {lean}`p` is not a unit in $`A^+`
($`A^+` is {lean}`p`-adically complete automatically from primitivity). -/
theorem fontaineTheta_comp_map_preTiltEquiv_symm [hξ : Fact ξ.IsPrimitive]
    [Fact ¬IsUnit (p : untiltPlus p P (Ideal.span {ξ}))] :
    (WittVector.fontaineTheta (untiltPlus p P (Ideal.span {ξ})) p).comp
        (WittVector.map (preTiltEquiv (p := p) (P := P) (ξ := ξ)).symm.toRingHom) =
      (quotientEquivUntiltPlus hξ.out).toRingHom.comp (Ideal.Quotient.mk (Ideal.span {ξ})) := by
  have : Nontrivial (untilt p P (Ideal.span {ξ})) := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact (Fact.out : ¬IsUnit (p : untiltPlus p P (Ideal.span {ξ}))) (isUnit_of_subsingleton _)
  have hcomp :
      WittVector.map (p := p) (preTiltEquiv (p := p) (P := P) (ξ := ξ)).symm.toRingHom =
        (WittVector.map (p := p) (uniformTilt.plusEquivPreTilt p
            (isRingOfIntegralElements_untiltPlus hξ.out)).toRingHom).comp
          (WittVector.map (p := p)
            (tiltPlusEquiv (p := p) (P := P) (ξ := ξ)).symm.toRingHom) :=
    RingHom.ext fun w ↦ WittVector.ext fun n ↦ by simp
  rw [hcomp, ← RingHom.comp_assoc, ← uniformTilt.theta_eq_fontaineTheta,
    theta_comp_map_tiltPlusEquiv_symm]

/-- *The kernel of {name}`WittVector.fontaineTheta` for $`A^+` and $`p` maps to $`(\xi)`* under
{name}`WittVector.map` of {name}`preTiltEquiv`, assuming {lean}`p` is not a unit in $`A^+` ($`A^+`
is {lean}`p`-adically complete automatically from primitivity). -/
theorem map_ker_fontaineTheta_eq_span [hξ : Fact ξ.IsPrimitive]
    [Fact ¬IsUnit (p : untiltPlus p P (Ideal.span {ξ}))] :
    (RingHom.ker (WittVector.fontaineTheta (untiltPlus p P (Ideal.span {ξ})) p)).map
        (WittVector.map (preTiltEquiv (p := p) (P := P) (ξ := ξ)).toRingHom) =
      Ideal.span {ξ} :=
  map_ker_eq_span_of_comp_map_symm hξ.out (preTiltEquiv (p := p) (P := P) (ξ := ξ)) _
    (fontaineTheta_comp_map_preTiltEquiv_symm (p := p) (P := P) (ξ := ξ))

end Theta

/-! ### Naturality of {name}`tiltEquiv` -/

section Naturality

/-- *{name}`tiltEquiv` is natural with respect to {name}`untilt.map`*: for a continuous
plus-preserving ring homomorphism {lean}`f : R →+* S` carrying $`(\xi)` into $`(\xi')`,
{name}`tiltEquiv` intertwines {name}`uniformTilt.map` applied to {name}`untilt.map` of {lean}`f`
with {lean}`f`. -/
@[simp]
theorem tiltEquiv_uniformTilt_map
    {S : Type*} [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    [IsTateRing S] [CompleteSpace S] [T2Space S] [CharP S p] [PerfectRing S p]
    {Q : Pair S} {ξ' : WittVector p Q.plus} [Fact ξ.IsPrimitive] [Fact ξ'.IsPrimitive]
    (f : R →+* S) (hf : Continuous f) (hfplus : ∀ x ∈ P.plus, f x ∈ Q.plus)
    (hJ : Ideal.span {ξ} ≤ (Ideal.span {ξ'}).comap
      (WittVector.map (f.restrict P.plus Q.plus hfplus)))
    (y : uniformTilt p (untilt p P (Ideal.span {ξ}))) :
    tiltEquiv (p := p) (P := Q) (ξ := ξ')
        (uniformTilt.map (untilt.map f hfplus hJ) (continuous_map f hf hfplus hJ) y) =
      f (tiltEquiv (p := p) (P := P) (ξ := ξ) y) := by
  obtain ⟨x, rfl⟩ := (tiltEquiv (p := p) (P := P) (ξ := ξ)).symm.surjective y
  rw [(tiltEquiv (p := p) (P := P) (ξ := ξ)).apply_symm_apply]
  apply (tiltEquiv (p := p) (P := Q) (ξ := ξ')).symm.injective
  rw [(tiltEquiv (p := p) (P := Q) (ξ := ξ')).symm_apply_apply]
  refine uniformTilt.ext fun n ↦ ?_
  rw [uniformTilt.coeff_map, coeff_tiltEquiv_symm, coeff_tiltEquiv_symm, map_sharp,
    RingHom.map_iterateFrobeniusEquiv_symm]

end Naturality

end TauCeti.Perfectoid.untilt
