/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.OrientedLine.Basic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Deriv.LevelCrossing
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Dynamics.Billiard.GeneratingFunction
import TauCeti.Dynamics.Billiard.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# The billiard ball map of a convex table in the coordinates $`(s, \delta)`

Let $`\gamma` be a convex table with unit tangent $`\tau` and perimeter $`\mathcal{l}`. A state
$`(s, \delta)` with $`\delta \in (0, \pi)` is the unit vector $`e = \exp(i\delta) \tau(s)` based at
$`\gamma(s)`. The ball leaves $`\gamma(s)` along $`e`, hits the curve again at $`\gamma(s_1)`, and
is reflected there; the next state is $`(s_1, \delta_1)`, where $`\delta_1` is the angle from
$`\tau(s_1)` to the reflected direction.

This file defines

* {forward}`TauCeti.ConvexTable.billiardLift`, a self-map of $`\mathbb{R} \times \mathbb{R}`: $`s_1`
  is the infimum of the parameters $`t \in (s, s + \mathcal{l})` whose point $`\gamma(t)` lies on or
  to the left of the oriented line through $`\gamma(s)` in the direction $`e`, and
  $`\delta_1 = \arccos \langle e, \tau(s_1) \rangle`;
* {forward}`TauCeti.ConvexTable.billiardMap`, the induced self-map of
  $`\operatorname{AddCircle}(\mathcal{l}) \times \mathbb{R}`, computed through the representative of
  $`s` in $`[0, \mathcal{l})`;
* {forward}`TauCeti.ConvexTable.billiardHomeomorph`, the billiard ball map $`T` as a homeomorphism
  of the phase cylinder $`A = \operatorname{AddCircle}(\mathcal{l}) \times (0, \pi)`, and
  {forward}`TauCeti.phaseReversal`, the time reversal $`I(s, \delta) = (s, \pi - \delta)`.

Off the strip $`0 < \delta < \pi` the values of the lift and of the map carry no meaning, but they
are explicit: the lift is the identity on the line $`\delta = 0`
({forward}`TauCeti.ConvexTable.billiardLift_zero`), depends on $`\delta` only through
$`\exp(i\delta)` ({forward}`TauCeti.ConvexTable.billiardLift_add_int_mul_two_pi`), and its exit
parameter is $`s` when $`\sin \delta < 0`
({forward}`TauCeti.ConvexTable.billiardLift_fst_of_sin_neg`) and the junk value $`0` when
$`\cos \delta = -1` ({forward}`TauCeti.ConvexTable.billiardLift_fst_of_cos_eq_neg_one`);
{forward}`TauCeti.ConvexTable.billiardLift_fst_eq_ite` gathers the cases. On the strip:

* {forward}`TauCeti.ConvexTable.billiardLift_fst`: $`s_1` is the exit parameter
  {name}`TauCeti.ConvexTable.exitParam` of the chord, so $`s < s_1 < s + \mathcal{l}`; the
  parameters of the defining set are exactly $`[s_1, s + \mathcal{l})`
  ({forward}`TauCeti.ConvexTable.setOf_im_conj_mul_sub_nonneg_eq`);
* {forward}`TauCeti.ConvexTable.billiardLift_snd_mem_Ioo`: $`\delta_1 \in (0, \pi)`, and
  {forward}`TauCeti.ConvexTable.cos_billiardLift_snd`: $`\cos \delta_1` is the next tangential
  component of the billiard table
  {name (scope := "TauCeti.Dynamics.Billiard.ConvexTable")}`TauCeti.ConvexTable.toStrictConvexBilliardTable`
  of $`T`, so the lift is the next-collision map of that table read through
  $`(s, \delta) \mapsto (s, \cos \delta)`;
* the reflection law $`\tau(s_1) = \exp(i\delta_1) e`
  ({forward}`TauCeti.ConvexTable.deriv_billiardLift_fst`): the outgoing direction
  $`\exp(i\delta_1) \tau(s_1)` is the mirror image $`\tau(s_1)^2 \operatorname{conj}(e)` of $`e` in
  the tangent line at $`\gamma(s_1)`
  ({forward}`TauCeti.ConvexTable.exp_mul_I_mul_deriv_billiardLift_fst`);
* $`\partial s_1/\partial\delta = L / \sin \delta_1 > 0` with $`L = |\gamma(s_1) - \gamma(s)|`
  ({forward}`TauCeti.ConvexTable.hasDerivAt_exitParam`,
  {forward}`TauCeti.ConvexTable.deriv_exitParam_pos`);
* equivariance under the deck translations ({forward}`TauCeti.ConvexTable.billiardLift_add_zsmul`),
  so the billiard map is the quotient of the lift ({forward}`TauCeti.ConvexTable.billiardMap_mk`);
* naturality under {name}`TauCeti.ConvexTable.shift`: translating the base coordinate conjugates the
  shifted lift to the original lift ({forward}`TauCeti.ConvexTable.eqOn_billiardLift_shift_comp`),
  with coordinate formula {forward}`TauCeti.ConvexTable.billiardLift_shift`;
* time reversal: $`I \circ T` reverses the oriented line of a state,
  $`\Lambda(I(T(s, \delta))) = -\Lambda(s, \delta)`
  ({forward}`TauCeti.ConvexTable.orientedLine_billiardLift_fst_pi_sub`), and on the strip
  $`F(I(F(s, \delta))) = (s + \mathcal{l}, \pi - \delta)`
  ({forward}`TauCeti.ConvexTable.billiardLift_billiardLift_fst_pi_sub`), so the lift is invertible
  on the strip with inverse $`(s, \delta) \mapsto (s_1 - \mathcal{l}, \pi - \delta_1)`,
  $`(s_1, \delta_1) = F(s, \pi - \delta)` ({forward}`TauCeti.ConvexTable.billiardLiftInv`).

Since the oriented line $`\Lambda` of a state is a homeomorphism from $`A` onto the oriented lines
meeting the interior of the table ({name}`TauCeti.ConvexTable.orientedLineHomeomorph`), and
reversing the orientation preserves those lines, $`T = I \circ \Lambda^{-1} \circ R \circ \Lambda`
is a homeomorphism of $`A` for every table of class $`C^1`, with inverse $`I \circ T \circ I`
({forward}`TauCeti.ConvexTable.billiardHomeomorph_symm`); no derivative of the map enters.

On the circle of radius $`R`, $`F(s, \delta) = (s + 2R\delta, \delta)`
({forward}`TauCeti.ConvexTable.billiardLift_circle`), so $`T(s, \delta) = (s + 2R\delta, \delta)`
({forward}`TauCeti.ConvexTable.billiardHomeomorph_circle_mk`).

## References

* Serge Tabachnikov, _Geometry and Billiards_, Student Mathematical Library 30, American
  Mathematical Society, 2005, Chapter 3.
* A. Katok and B. Hasselblatt, _Introduction to the Modern Theory of Dynamical Systems_, Cambridge
  University Press, 1995, Section 9.2.
* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Function Set Filter Topology Complex
open scoped ComplexConjugate

namespace TauCeti

/-! ### Time reversal of the phase cylinder -/

/-- The *time reversal* $`I(s, \delta) = (s, \pi - \delta)` of the phase cylinder
$`\operatorname{AddCircle}(\mathcal{l}) \times (0, \pi)`. -/
def phaseReversal (ℓ : ℝ) : AddCircle ℓ × Ioo 0 Real.pi ≃ₜ AddCircle ℓ × Ioo 0 Real.pi :=
  (Homeomorph.refl _).prodCongr <| (Homeomorph.subLeft Real.pi).subtype fun _ =>
    sub_mem_Ioo_zero_iff_right.symm

@[simp]
theorem phaseReversal_apply_fst (ℓ : ℝ) (x : AddCircle ℓ × Ioo 0 Real.pi) :
    (phaseReversal ℓ x).1 = x.1 :=
  (rfl)

@[simp]
theorem coe_phaseReversal_apply_snd (ℓ : ℝ) (x : AddCircle ℓ × Ioo 0 Real.pi) :
    ((phaseReversal ℓ x).2 : ℝ) = Real.pi - x.2 :=
  (rfl)

@[simp]
theorem phaseReversal_phaseReversal (ℓ : ℝ) (x : AddCircle ℓ × Ioo 0 Real.pi) :
    phaseReversal ℓ (phaseReversal ℓ x) = x :=
  Prod.ext rfl (Subtype.ext (by simp))

@[simp]
theorem phaseReversal_symm (ℓ : ℝ) : (phaseReversal ℓ).symm = phaseReversal ℓ :=
  Homeomorph.ext fun x => (phaseReversal ℓ).symm_apply_eq.2 (phaseReversal_phaseReversal ℓ x).symm

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-! ### The lift and the map -/

/-- The *billiard lift* of a convex table, a self-map of $`\mathbb{R} \times \mathbb{R}` in the
coordinates $`(s, \delta)`. For the unit vector $`e = \exp(i\delta) \tau(s)` at $`\gamma(s)`, the
parameter $`s_1` is the infimum of the $`t \in (s, s + \mathcal{l})` such that $`\gamma(t)` lies on
or to the left of the oriented line through $`\gamma(s)` in the direction $`e`, that is
$`e \times (\gamma(t) - \gamma(s)) \ge 0`, and the angle is
$`\delta_1 = \arccos \langle e, \tau(s_1) \rangle`. On the strip $`0 < \delta < \pi` this is the
billiard map $`(s, \delta) \mapsto (s_1, \delta_1)` normalised by $`s < s_1 < s + \mathcal{l}`
({forward}`TauCeti.ConvexTable.billiardLift_fst`); off the strip its values carry no meaning. -/
def billiardLift (p : ℝ × ℝ) : ℝ × ℝ :=
  let e : ℂ := exp (p.2 * I) * deriv T p.1
  let s₁ : ℝ := sInf {t | t ∈ Ioo p.1 (p.1 + ℓ) ∧ 0 ≤ (conj e * (T t - T p.1)).im}
  (s₁, Real.arccos (conj e * deriv T s₁).re)

/-- The *billiard map* of a convex table, the self-map of {lean}`AddCircle ℓ × ℝ` induced by
{name}`TauCeti.ConvexTable.billiardLift` through the representative of the first coordinate in
$`[0, \mathcal{l})`. Its restriction to the phase cylinder
$`\operatorname{AddCircle}(\mathcal{l}) \times (0, \pi)` is the billiard ball map
({forward}`TauCeti.ConvexTable.billiardMap_mk`,
{forward}`TauCeti.ConvexTable.coe_billiardHomeomorph_apply`); its values off the phase cylinder
carry no meaning. -/
def billiardMap (x : AddCircle ℓ × ℝ) : AddCircle ℓ × ℝ :=
  let q := T.billiardLift ((AddCircle.equivIco ℓ 0 x.1 : ℝ), x.2)
  ((q.1 : AddCircle ℓ), q.2)

theorem billiardLift_def (p : ℝ × ℝ) :
    T.billiardLift p =
      (sInf {t | t ∈ Ioo p.1 (p.1 + ℓ) ∧
          0 ≤ (conj (exp (p.2 * I) * deriv T p.1) * (T t - T p.1)).im},
        Real.arccos (conj (exp (p.2 * I) * deriv T p.1) * deriv T (sInf {t | t ∈ Ioo p.1 (p.1 + ℓ) ∧
          0 ≤ (conj (exp (p.2 * I) * deriv T p.1) * (T t - T p.1)).im})).re) :=
  (rfl)

theorem billiardMap_def (x : AddCircle ℓ × ℝ) :
    T.billiardMap x =
      (((T.billiardLift ((AddCircle.equivIco ℓ 0 x.1 : ℝ), x.2)).1 : AddCircle ℓ),
        (T.billiardLift ((AddCircle.equivIco ℓ 0 x.1 : ℝ), x.2)).2) :=
  (rfl)

/-- The first coordinate of the billiard lift is the infimum of the $`t \in (s, s + \mathcal{l})`
with $`\gamma(t)` on or to the left of the oriented line through $`\gamma(s)` in the direction
$`e = \exp(i\delta) \tau(s)`. -/
theorem billiardLift_fst_eq_sInf (s δ : ℝ) :
    (T.billiardLift (s, δ)).1 =
      sInf {t | t ∈ Ioo s (s + ℓ) ∧ 0 ≤ (conj (exp (δ * I) * deriv T s) * (T t - T s)).im} :=
  (rfl)

/-- The second coordinate of the billiard lift is $`\arccos \langle e, \tau(s_1) \rangle`, with
$`e = \exp(i\delta) \tau(s)` and $`s_1` the first coordinate. -/
theorem billiardLift_snd_eq_arccos (s δ : ℝ) :
    (T.billiardLift (s, δ)).2 =
      Real.arccos (conj (exp (δ * I) * deriv T s) * deriv T (T.billiardLift (s, δ)).1).re :=
  (rfl)

/-- *The billiard lift on the line $`\delta = 0`* is the identity: every point of the curve lies to
the left of the tangent line, so $`s_1 = s`, and $`\delta_1 = \operatorname{arccos}(1) = 0`. -/
@[simp]
theorem billiardLift_zero (s : ℝ) : T.billiardLift (s, 0) = (s, 0) := by
  have h₁ : (T.billiardLift (s, 0)).1 = s := by
    rw [billiardLift_fst_eq_sInf]
    refine (congrArg sInf (Set.ext fun t => and_iff_left_of_imp fun ht => ?_)).trans
      (csInf_Ioo (lt_add_of_pos_right s (Fact.out : 0 < ℓ)))
    simpa using (T.im_conj_deriv_mul_sub_pos_of_mem_Ioo ht).le
  refine Prod.ext h₁ ?_
  rw [billiardLift_snd_eq_arccos, h₁]
  simp [← normSq_eq_conj_mul_self, normSq_eq_norm_sq]

/-! ### The exit parameter as an infimum -/

/-- The unit vector $`e = \exp(i\delta) \tau(s)` satisfies {forward_lean}`conj e * e = 1`. -/
theorem conj_exp_mul_deriv_mul_self (s δ : ℝ) :
    conj (exp (δ * I) * deriv T s) * (exp (δ * I) * deriv T s) = 1 := by
  rw [← coe_orientedLine_fst, Circle.conj_coe_mul_self]

/-- The exit point $`\gamma(s_1)` lies on the line through $`\gamma(s)` in the direction
$`e = \exp(i\delta) \tau(s)`: on the strip, $`e \times (\gamma(s_1) - \gamma(s)) = 0`. -/
theorem im_conj_exp_mul_deriv_mul_apply_exitParam_sub {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (conj (exp (δ * I) * deriv T s) * (T (T.exitParam s δ) - T s)).im = 0 := by
  rw [T.apply_exitParam_sub_eq_norm_smul hδ, real_smul, mul_left_comm, im_ofReal_mul,
    T.conj_exp_mul_deriv_mul_self, one_im, mul_zero]

/-- The signed height $`e \times (\gamma(t) - \gamma(s))` of $`\gamma(t)` over the line through
$`\gamma(s)` in the direction {lean}`e` has derivative $`e \times \tau(t)` in {lean}`t`. -/
private theorem hasDerivAt_im_conj_mul_sub (e : ℂ) (s t : ℝ) :
    HasDerivAt (fun t => (conj e * (T t - T s)).im) (conj e * deriv T t).im t := by
  simpa only [comp_def, imCLM_apply] using imCLM.hasFDerivAt.comp_hasDerivAt t
    (((T.hasDerivAt t).sub_const (T s)).const_mul (conj e))

/-- The chord leaves the table transversally: at the exit point $`\gamma(s_1)` of the state
$`(s, \delta)`, $`e \times \tau(s_1) > 0`. -/
private theorem im_conj_mul_deriv_exitParam_pos {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    0 < (conj (exp (δ * I) * deriv T s) * deriv T (T.exitParam s δ)).im := by
  have h := T.toStrictConvexBilliardTable.areaForm_deriv_nextParam_outgoingDir_neg
    (s := s) (Real.mapsTo_cos_Ioo hδ)
  rw [Complex.areaForm, T.toStrictConvexBilliardTable_outgoingDir_cos (Ioo_subset_Icc_self hδ),
    ← exitParam_eq_nextParam T hδ, coe_toStrictConvexBilliardTable] at h
  have h' : conj (exp (δ * I) * deriv T s) * deriv T (T.exitParam s δ) =
      conj (conj (deriv T (T.exitParam s δ)) * (exp (δ * I) * deriv T s)) := by
    simp only [map_mul, conj_conj]
    ring
  rw [h', conj_im]
  linarith

/-- For a state $`(s, \delta)` of the strip, a parameter $`t \in (s, s + \mathcal{l})` has
$`\gamma(t)` on or to the left of the oriented line through $`\gamma(s)` in the direction
$`e = \exp(i\delta) \tau(s)` exactly when it is at least the exit parameter $`s_1`. -/
theorem im_conj_mul_sub_nonneg_iff {s δ t : ℝ} (hδ : δ ∈ Ioo 0 Real.pi)
    (ht : t ∈ Ioo s (s + ℓ)) :
    0 ≤ (conj (exp (δ * I) * deriv T s) * (T t - T s)).im ↔ T.exitParam s δ ≤ t := by
  set e := exp (δ * I) * deriv T s
  set s₁ := T.exitParam s δ
  set f : ℝ → ℝ := fun t => (conj e * (T t - T s)).im
  have hs₁ : s₁ ∈ Ioo s (s + ℓ) := T.exitParam_mem_Ioo hδ
  have hf : Continuous f := continuous_iff_continuousAt.2 fun t =>
    (T.hasDerivAt_im_conj_mul_sub e s t).continuousAt
  -- In `(s, s + ℓ)` the height vanishes only at `s₁`, where it crosses zero upwards.
  have hf₁ : f s₁ = 0 := T.im_conj_exp_mul_deriv_mul_apply_exitParam_sub hδ
  have hzero : ∀ u ∈ Ioo s (s + ℓ), f u = 0 → u = s₁ := fun u hu hfu => by
    have hmem : T u ∈ orientedLineSet (T.orientedLine s δ) := by
      rw [mem_orientedLineSet, ← mem_orientedLineSet.1 (T.apply_mem_orientedLineSet s δ),
        coe_orientedLine_fst, ← sub_eq_zero, ← sub_im, ← mul_sub]
      exact hfu
    rw [orientedLineSet_eq_range (T.apply_mem_orientedLineSet s δ)] at hmem
    obtain ⟨r, hr⟩ := hmem
    exact T.eq_exitParam hδ hu (r := r) (by rw [← hr, coe_orientedLine_fst])
  have hcross : ∀ {a b : ℝ}, Icc a b ⊆ Ioo s (s + ℓ) → ∀ u ∈ Icc a b, f u = 0 →
      HasDerivAt f (conj e * deriv T u).im u ∧ 0 < (conj e * deriv T u).im := fun hab u hu hfu => by
    obtain rfl := hzero u (hab hu) hfu
    exact ⟨T.hasDerivAt_im_conj_mul_sub e s _, T.im_conj_mul_deriv_exitParam_pos hδ⟩
  refine ⟨fun h => not_lt.1 fun hlt => ?_, fun h => ?_⟩
  · have hsub : Icc t s₁ ⊆ Ioo s (s + ℓ) := Icc_subset_Ioo ht.1 hs₁.2
    exact h.not_gt (image_lt_of_deriv_pos_boundary hf.continuousOn (hcross hsub) hf₁.le
      ⟨le_rfl, hlt⟩)
  · rcases h.eq_or_lt with rfl | hlt
    · exact hf₁.ge
    have hsub : Icc s₁ t ⊆ Ioo s (s + ℓ) := Icc_subset_Ioo hs₁.1 ht.2
    exact (lt_image_of_deriv_pos_boundary hf.continuousOn (hcross hsub) hf₁.ge
      ⟨hlt, le_rfl⟩).le

/-- For a state $`(s, \delta)` of the strip, the parameters $`t \in (s, s + \mathcal{l})` with
$`\gamma(t)` on or to the left of the oriented line through $`\gamma(s)` in the direction
$`\exp(i\delta) \tau(s)` form the interval $`[s_1, s + \mathcal{l})`, where $`s_1` is the exit
parameter. -/
theorem setOf_im_conj_mul_sub_nonneg_eq {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    {t | t ∈ Ioo s (s + ℓ) ∧ 0 ≤ (conj (exp (δ * I) * deriv T s) * (T t - T s)).im} =
      Ico (T.exitParam s δ) (s + ℓ) := by
  ext t
  refine ⟨fun ⟨ht, h⟩ => ⟨(T.im_conj_mul_sub_nonneg_iff hδ ht).1 h, ht.2⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  have ht : t ∈ Ioo s (s + ℓ) := ⟨(T.exitParam_mem_Ioo hδ).1.trans_le h₁, h₂⟩
  exact ⟨ht, (T.im_conj_mul_sub_nonneg_iff hδ ht).2 h₁⟩

/-! ### The lift on the strip -/

/-- On the strip, the billiard lift sends $`(s, \delta)` to the exit parameter $`s_1` and the angle
$`\arccos \langle e, \tau(s_1) \rangle`, with $`e = \exp(i\delta) \tau(s)`. -/
theorem billiardLift_of_mem_Ioo {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    T.billiardLift (s, δ) = (T.exitParam s δ,
      Real.arccos (conj (exp (δ * I) * deriv T s) * deriv T (T.exitParam s δ)).re) := by
  have h : sInf {t | t ∈ Ioo s (s + ℓ) ∧ 0 ≤ (conj (exp (δ * I) * deriv T s) * (T t - T s)).im} =
      T.exitParam s δ := by
    rw [T.setOf_im_conj_mul_sub_nonneg_eq hδ, csInf_Ico (T.exitParam_mem_Ioo hδ).2]
  rw [billiardLift_def, h]

/-- On the strip, the first coordinate of the billiard lift is the exit parameter. -/
theorem billiardLift_fst {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (T.billiardLift (s, δ)).1 = T.exitParam s δ := by
  rw [T.billiardLift_of_mem_Ioo hδ]

/-- On the strip, $`s < s_1 < s + \mathcal{l}`. -/
theorem billiardLift_fst_mem_Ioo {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (T.billiardLift (s, δ)).1 ∈ Ioo s (s + ℓ) := by
  rw [T.billiardLift_fst hδ]
  exact T.exitParam_mem_Ioo hδ

/-- The inner product $`\langle e, \tau(s_1)\rangle` is the next tangential component of the state
{lean}`(s, cos δ)` of the billiard table underlying {lean}`T`. -/
private theorem re_conj_mul_deriv_exitParam {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (conj (exp (δ * I) * deriv T s) * deriv T (T.exitParam s δ)).re =
      T.toStrictConvexBilliardTable.nextTangential s (Real.cos δ) := by
  rw [StrictConvexBilliardTable.nextTangential_def, Complex.inner,
    T.toStrictConvexBilliardTable_outgoingDir_cos (Ioo_subset_Icc_self hδ),
    ← exitParam_eq_nextParam T hδ, coe_toStrictConvexBilliardTable, mul_comm]

/-- On the strip, $`\cos \delta_1` is the next tangential component of the state {lean}`(s, cos δ)`
of the billiard table {lean}`T.toStrictConvexBilliardTable`: the billiard lift is the next-collision
map of that table read through $`(s, \delta) \mapsto (s, \cos \delta)`. -/
theorem cos_billiardLift_snd {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    Real.cos (T.billiardLift (s, δ)).2 =
      T.toStrictConvexBilliardTable.nextTangential s (Real.cos δ) := by
  have h := T.toStrictConvexBilliardTable.nextTangential_mem_Ioo (s := s) (Real.mapsTo_cos_Ioo hδ)
  rw [T.billiardLift_of_mem_Ioo hδ, T.re_conj_mul_deriv_exitParam hδ,
    Real.cos_arccos h.1.le h.2.le]

/-- On the strip, the outgoing angle $`\delta_1` lies in $`(0, \pi)`: the billiard lift maps the
strip $`\mathbb{R} \times (0, \pi)` to itself. -/
theorem billiardLift_snd_mem_Ioo {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (T.billiardLift (s, δ)).2 ∈ Ioo 0 Real.pi := by
  have h := T.toStrictConvexBilliardTable.nextTangential_mem_Ioo (s := s) (Real.mapsTo_cos_Ioo hδ)
  rw [T.billiardLift_of_mem_Ioo hδ, T.re_conj_mul_deriv_exitParam hδ]
  exact ⟨Real.arccos_pos.2 h.2, Real.arccos_lt_pi.2 h.1⟩

/-- The lift maps the open strip $`\mathbb{R} \times (0, \pi)` to itself. -/
theorem mapsTo_billiardLift :
    MapsTo T.billiardLift (univ ×ˢ Ioo 0 Real.pi) (univ ×ˢ Ioo 0 Real.pi) :=
  fun _ hx => ⟨mem_univ _, T.billiardLift_snd_mem_Ioo hx.2⟩

/-- On the strip, the reversed outgoing angle $`\pi - \delta_1` lies in $`(0, \pi)`. -/
theorem pi_sub_billiardLift_snd_mem_Ioo {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    Real.pi - (T.billiardLift (s, δ)).2 ∈ Ioo 0 Real.pi :=
  sub_mem_Ioo_zero_iff_right.2 (T.billiardLift_snd_mem_Ioo hδ)

/-- *The reflection law.* On the strip, the unit tangent at the exit point is
$`\tau(s_1) = \exp(i\delta_1) e` with $`e = \exp(i\delta) \tau(s)`: the angle from the incoming
direction $`e` to $`\tau(s_1)` is $`\delta_1`. -/
theorem deriv_billiardLift_fst {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    deriv T (T.billiardLift (s, δ)).1 =
      exp ((T.billiardLift (s, δ)).2 * I) * (exp (δ * I) * deriv T s) := by
  set δ₁ := (T.billiardLift (s, δ)).2
  have hfst := T.billiardLift_fst (s := s) hδ
  set w := conj (exp (δ * I) * deriv T s) * deriv T (T.billiardLift (s, δ)).1
  have hre : w.re = Real.cos δ₁ := by
    rw [T.cos_billiardLift_snd hδ, ← T.re_conj_mul_deriv_exitParam hδ, ← hfst]
  have him : 0 < w.im := by
    simpa only [w, hfst] using T.im_conj_mul_deriv_exitParam_pos hδ
  have hnorm : ‖w‖ = 1 := by
    rw [norm_mul, norm_conj, norm_mul, norm_exp_ofReal_mul_I, norm_deriv, norm_deriv, one_mul,
      one_mul]
  -- `w = conj e * τ(s₁)` is the unit complex number with real part `cos δ₁` and positive
  -- imaginary part, so its argument is `δ₁` and it is `exp(iδ₁)`.
  have hw : w = exp (δ₁ * I) := by
    have h₁ := T.billiardLift_snd_mem_Ioo (s := s) hδ
    have harg : arg w = δ₁ := by
      rw [arg_of_im_pos him, hnorm, div_one, hre, Real.arccos_cos h₁.1.le h₁.2.le]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I w, hnorm, harg, ofReal_one, one_mul]
  rw [← hw]
  simp only [w]
  linear_combination (-deriv T (T.billiardLift (s, δ)).1) * T.conj_exp_mul_deriv_mul_self s δ

/-- *The outgoing direction is the reflected incoming direction.* On the strip, the outgoing
direction $`\exp(i\delta_1) \tau(s_1)` of the next state is the mirror image
$`\tau(s_1)^2 \operatorname{conj}(e)` of the incoming direction $`e = \exp(i\delta) \tau(s)` in the
tangent line at $`\gamma(s_1)`. -/
theorem exp_mul_I_mul_deriv_billiardLift_fst {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    exp ((T.billiardLift (s, δ)).2 * I) * deriv T (T.billiardLift (s, δ)).1 =
      deriv T (T.billiardLift (s, δ)).1 ^ 2 * conj (exp (δ * I) * deriv T s) := by
  rw [T.deriv_billiardLift_fst hδ]
  linear_combination (-(exp ((T.billiardLift (s, δ)).2 * I) ^ 2 * (exp (δ * I) * deriv T s))) *
    T.conj_exp_mul_deriv_mul_self s δ

/-- *The derivative of the exit parameter in the angle.* On the strip,
$`\partial s_1/\partial\delta = L / \sin \delta_1`, where $`L = |\gamma(s_1) - \gamma(s)|` is the
length of the chord and $`(s_1, \delta_1)` the billiard lift of $`(s, \delta)`: the exit parameter
is the next collision parameter $`t(s, \cos \delta)`, whose derivative in $`v = \cos \delta` is
$`-L / (\sin \delta \sin \delta_1)`. -/
theorem hasDerivAt_exitParam {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (T.exitParam s)
      (‖T (T.billiardLift (s, δ)).1 - T s‖ / Real.sin (T.billiardLift (s, δ)).2) δ := by
  have hv := Real.mapsTo_cos_Ioo hδ
  have hδ₁ := T.billiardLift_snd_mem_Ioo (s := s) hδ
  have h := (T.toStrictConvexBilliardTable.hasDerivAt_nextParam (s := s) hv).comp δ
    (Real.hasDerivAt_cos δ)
  have he : T.exitParam s =ᶠ[𝓝 δ] T.toStrictConvexBilliardTable.nextParam s ∘ Real.cos := by
    filter_upwards [isOpen_Ioo.mem_nhds hδ] with δ' hδ'
    exact T.exitParam_eq_nextParam hδ'
  refine (h.congr_of_eventuallyEq he).congr_deriv ?_
  rw [← Real.sin_eq_sqrt_one_sub_cos_sq hδ.1.le hδ.2.le, ← T.cos_billiardLift_snd hδ,
    ← Real.sin_eq_sqrt_one_sub_cos_sq hδ₁.1.le hδ₁.2.le, coe_toStrictConvexBilliardTable,
    ← T.exitParam_eq_nextParam hδ, ← T.billiardLift_fst hδ]
  have := (Real.sin_pos_of_pos_of_lt_pi hδ.1 hδ.2).ne'
  field_simp

/-- On the strip the exit parameter has positive derivative in the angle:
$`\partial s_1/\partial\delta > 0`. -/
theorem deriv_exitParam_pos {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) : 0 < deriv (T.exitParam s) δ := by
  have hδ₁ := T.billiardLift_snd_mem_Ioo (s := s) hδ
  rw [(T.hasDerivAt_exitParam hδ).deriv]
  refine div_pos (norm_pos_iff.2 (sub_ne_zero.2 ?_)) (Real.sin_pos_of_pos_of_lt_pi hδ₁.1 hδ₁.2)
  rw [T.billiardLift_fst hδ]
  exact T.apply_exitParam_ne hδ

/-- On the strip, the billiard lift commutes with the deck translations
$`(s, \delta) \mapsto (s + m\mathcal{l}, \delta)`, $`m \in \mathbb{Z}`. -/
theorem billiardLift_add_zsmul {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) (m : ℤ) :
    T.billiardLift (s + m • ℓ, δ) =
      ((T.billiardLift (s, δ)).1 + m • ℓ, (T.billiardLift (s, δ)).2) := by
  rw [T.billiardLift_of_mem_Ioo hδ, T.billiardLift_of_mem_Ioo hδ, T.exitParam_add_zsmul,
    (T.periodic_deriv.zsmul m) s, (T.periodic_deriv.zsmul m) (T.exitParam s δ)]

/-- On the strip, the billiard lift commutes with the deck translation
$`(s, \delta) \mapsto (s + \mathcal{l}, \delta)`. -/
theorem billiardLift_add_period {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    T.billiardLift (s + ℓ, δ) = ((T.billiardLift (s, δ)).1 + ℓ, (T.billiardLift (s, δ)).2) := by
  simpa using T.billiardLift_add_zsmul hδ 1

/-! ### Parameter shifts -/

/-- For $`\delta \in (0, \pi)`, the lift of the shifted table {lean}`T.shift c` at $`(s, \delta)` is
the lift of {lean}`T` at $`(s + c, \delta)` with {lean}`c` subtracted from the resulting base
coordinate. -/
theorem billiardLift_shift (c : ℝ) {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (T.shift c).billiardLift (s, δ) =
      ((T.billiardLift (s + c, δ)).1 - c, (T.billiardLift (s + c, δ)).2) := by
  simp only [billiardLift_of_mem_Ioo _ hδ, exitParam_shift, deriv_shift, sub_add_cancel]

/-- On the open strip, translation by {lean}`c` in the base coordinate conjugates the billiard lift
of {lean}`T.shift c` to that of {lean}`T`. -/
theorem eqOn_billiardLift_shift_comp (c : ℝ) :
    EqOn ((Equiv.prodCongr (Equiv.addRight c) (Equiv.refl ℝ)) ∘ (T.shift c).billiardLift)
      (T.billiardLift ∘ (Equiv.prodCongr (Equiv.addRight c) (Equiv.refl ℝ)))
      (univ ×ˢ Ioo 0 Real.pi) := by
  rintro ⟨s, δ⟩ h
  have hδ : δ ∈ Ioo 0 Real.pi := h.2
  simp [T.billiardLift_shift c hδ]

/-! ### The billiard lift off the strip -/

/-- The billiard lift depends on the angle {lean}`δ` only through $`\exp(i\delta)`. -/
theorem billiardLift_add_int_mul_two_pi (s δ : ℝ) (m : ℤ) :
    T.billiardLift (s, δ + m * (2 * Real.pi)) = T.billiardLift (s, δ) := by
  have h : exp (((δ + m * (2 * Real.pi) : ℝ) : ℂ) * I) = exp (δ * I) := by
    rw [show (((δ + m * (2 * Real.pi) : ℝ) : ℂ) * I) = δ * I + m * (2 * Real.pi * I) by
      push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  simp only [billiardLift_def, h]

/-- For $`\sin \delta < 0` the direction $`\exp(i\delta) \tau(s)` points out of the table, every
point $`\gamma(t)` with $`t` slightly larger than {lean}`s` lies to the left of the line, and the
exit parameter is {lean}`s`. -/
theorem billiardLift_fst_of_sin_neg {s δ : ℝ} (hδ : Real.sin δ < 0) :
    (T.billiardLift (s, δ)).1 = s := by
  set e : ℂ := exp (δ * I) * deriv T s
  set f : ℝ → ℝ := fun t => (conj e * (T t - T s)).im
  have hd : HasDerivAt f (conj e * deriv T s).im s := T.hasDerivAt_im_conj_mul_sub e s s
  have hf' : (conj e * deriv T s).im = -Real.sin δ := by
    simp [e, mul_assoc, T.conj_deriv_mul_deriv, ← exp_conj, exp_im]
  have hpos : 0 < deriv f s := by
    rw [hd.deriv, hf']
    linarith
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos hpos (by simp [f])
  -- Points `γ(t)` with `t` slightly larger than `s` lie to the left of the line.
  have key : ∀ c, s < c → ∃ t, (t ∈ Ioo s (s + ℓ) ∧ 0 ≤ f t) ∧ t < c := by
    intro c hc
    obtain ⟨t, ht, hst, htc⟩ := (hsign.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (lt_min hc (lt_add_of_pos_right s (Fact.out : 0 < ℓ)))) |>.exists
    rw [sign_pos (sub_pos.2 hst)] at ht
    exact ⟨t, ⟨⟨hst, htc.trans_le (min_le_right _ _)⟩, (sign_eq_one_iff.1 ht).le⟩,
      htc.trans_le (min_le_left _ _)⟩
  rw [billiardLift_fst_eq_sInf]
  obtain ⟨t, ht, -⟩ := key (s + 1) (by linarith)
  exact csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨t, ht⟩ (fun t ht => ht.1.1.le) key

/-- For {lean}`cos δ = -1` the direction $`\exp(i\delta) \tau(s) = -\tau(s)` leaves every point
$`\gamma(t)`, $`t \ne s` modulo {lean}`ℓ`, strictly on its right; the defining set is empty and the
exit parameter is the junk value {lean}`sInf ∅ = 0`. -/
theorem billiardLift_fst_of_cos_eq_neg_one {s δ : ℝ} (hδ : Real.cos δ = -1) :
    (T.billiardLift (s, δ)).1 = 0 := by
  have hsin : Real.sin δ = 0 := Real.sin_eq_zero_iff_cos_eq.2 (Or.inr hδ)
  have he : exp (δ * I) = -1 := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, hδ, hsin]
    simp
  rw [billiardLift_fst_eq_sInf, he]
  convert Real.sInf_empty using 2
  refine eq_empty_iff_forall_notMem.2 fun t ht => ?_
  have h := T.im_conj_deriv_mul_sub_pos_of_mem_Ioo ht.1
  have h' := ht.2
  simp only [neg_mul, one_mul, map_neg, neg_im] at h'
  linarith

/-- The exit parameter of the billiard lift on all of $`\mathbb{R} \times \mathbb{R}`: the
continuous exit parameter {name}`TauCeti.ConvexTable.exitParam` when $`\sin \delta > 0` or
{lean}`cos δ = 1`, the junk value $`0` when {lean}`cos δ = -1` and {lean}`s` when
$`\sin \delta < 0`. -/
theorem billiardLift_fst_eq_ite (s δ : ℝ) :
    (T.billiardLift (s, δ)).1 =
      if 0 < Real.sin δ ∨ Real.cos δ = 1 then T.exitParam s δ
      else if Real.cos δ = -1 then 0 else s := by
  -- Reduce `δ` to its representative `δ'` in `[0, 2π)`.
  set δ' := toIcoMod Real.two_pi_pos 0 δ
  have hδ' : δ' ∈ Ico 0 (2 * Real.pi) := by
    simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 δ
  have hδ : δ = δ' + (toIcoDiv Real.two_pi_pos 0 δ : ℝ) * (2 * Real.pi) := by
    rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  have hsin : Real.sin δ = Real.sin δ' := by
    rw [hδ, Real.sin_add_int_mul_two_pi]
  have hcos : Real.cos δ = Real.cos δ' := by
    rw [hδ, Real.cos_add_int_mul_two_pi]
  have hexit : T.exitParam s δ = T.exitParam s δ' := by
    rw [exitParam_def, exitParam_def, hcos]
  rw [hδ, billiardLift_add_int_mul_two_pi, ← hδ, hsin, hcos, hexit]
  rcases eq_or_lt_of_le hδ'.1 with h0 | h0
  · rw [← h0]
    simp [exitParam_def]
  rcases lt_trichotomy δ' Real.pi with hπ | hπ | hπ
  · simp only [Real.sin_pos_of_pos_of_lt_pi h0 hπ, true_or, ↓reduceIte,
      T.billiardLift_fst ⟨h0, hπ⟩]
  · have h1 : (-1 : ℝ) ≠ 1 := by norm_num
    simp [hπ, T.billiardLift_fst_of_cos_eq_neg_one Real.cos_pi, h1]
  · have hneg : Real.sin δ' < 0 := by
      have h := Real.sin_pos_of_pos_of_lt_pi (x := δ' - Real.pi) (by linarith)
        (by linarith [hδ'.2])
      rw [Real.sin_sub_pi] at h
      linarith
    have hc : Real.cos δ' ≠ 1 := fun h => hneg.ne (Real.sin_eq_zero_iff_cos_eq.2 (Or.inl h))
    have hc' : Real.cos δ' ≠ -1 := fun h => hneg.ne (Real.sin_eq_zero_iff_cos_eq.2 (Or.inr h))
    simp only [hneg.not_gt, hc, hc', or_self, ↓reduceIte, T.billiardLift_fst_of_sin_neg hneg]

/-! ### The map on the phase cylinder -/

/-- *The billiard map is the quotient of the lift.* On the phase cylinder, the billiard map sends
the state $`(s \bmod \mathcal{l}, \delta)` to $`(s_1 \bmod \mathcal{l}, \delta_1)` for every
representative {lean}`s`. -/
theorem billiardMap_mk (s : ℝ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    T.billiardMap ((s : AddCircle ℓ), δ) =
      (((T.billiardLift (s, δ)).1 : AddCircle ℓ), (T.billiardLift (s, δ)).2) := by
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff ℓ).1
    (by rw [AddCircle.coe_sub, AddCircle.coe_equivIco, sub_self] :
      (((AddCircle.equivIco ℓ 0 (s : AddCircle ℓ) : ℝ) - s : ℝ) : AddCircle ℓ) = 0)
  have hr : (AddCircle.equivIco ℓ 0 (s : AddCircle ℓ) : ℝ) = s + m • ℓ := by
    rw [hm]
    ring
  simp only [billiardMap_def, hr, T.billiardLift_add_zsmul hδ m, AddCircle.coe_add,
    (AddCircle.coe_eq_zero_iff ℓ).2 ⟨m, rfl⟩, add_zero]

/-- The billiard map maps the phase cylinder
$`\operatorname{AddCircle}(\mathcal{l}) \times (0, \pi)` to itself. -/
theorem mapsTo_billiardMap :
    MapsTo T.billiardMap (univ ×ˢ Ioo 0 Real.pi) (univ ×ˢ Ioo 0 Real.pi) := by
  rintro ⟨x, δ⟩ ⟨-, hδ⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [T.billiardMap_mk s hδ]
  exact ⟨mem_univ _, T.billiardLift_snd_mem_Ioo hδ⟩

/-! ### Time reversal -/

/-- *$`I \circ T` reverses the oriented line of a state.* On the strip, the state
$`(s_1, \pi - \delta_1)` has the oriented line $`\Lambda(s, \delta)` with the reverse orientation:
$`\Lambda(I(T(s, \delta))) = -\Lambda(s, \delta)`. -/
theorem orientedLine_billiardLift_fst_pi_sub {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    T.orientedLine (T.billiardLift (s, δ)).1 (Real.pi - (T.billiardLift (s, δ)).2) =
      -T.orientedLine s δ := by
  have h := T.toStrictConvexBilliardTable.orientedLine_nextParam_neg_nextTangential
    (s := s) (Real.mapsTo_cos_Ioo hδ)
  rw [← T.exitParam_eq_nextParam hδ, ← T.billiardLift_fst hδ, ← T.cos_billiardLift_snd hδ,
    ← Real.cos_pi_sub,
    T.toStrictConvexBilliardTable_orientedLine_cos
      (Ioo_subset_Icc_self (T.pi_sub_billiardLift_snd_mem_Ioo hδ)),
    T.toStrictConvexBilliardTable_orientedLine_cos (Ioo_subset_Icc_self hδ)] at h
  exact Prod.ext (Circle.ext (by simpa using congrArg Prod.fst h))
    (by simpa using congrArg Prod.snd h)

/-- *Time reversal on the strip.* Reversing the next state $`(s_1, \delta_1)` to
$`(s_1, \pi - \delta_1)` and applying the billiard lift returns the ball to
$`\gamma(s + \mathcal{l}) = \gamma(s)` with the reversed angle:
$`F(I(F(s, \delta))) = (s + \mathcal{l}, \pi - \delta)`. -/
theorem billiardLift_billiardLift_fst_pi_sub {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    T.billiardLift ((T.billiardLift (s, δ)).1, Real.pi - (T.billiardLift (s, δ)).2) =
      (s + ℓ, Real.pi - δ) := by
  have hδ' := T.pi_sub_billiardLift_snd_mem_Ioo (s := s) hδ
  have hv := Real.mapsTo_cos_Ioo hδ
  have hcos : Real.cos (Real.pi - (T.billiardLift (s, δ)).2) =
      -T.toStrictConvexBilliardTable.nextTangential s (Real.cos δ) := by
    rw [Real.cos_pi_sub, T.cos_billiardLift_snd hδ]
  have hs : (T.billiardLift (s, δ)).1 = T.toStrictConvexBilliardTable.nextParam s (Real.cos δ) := by
    rw [T.billiardLift_fst hδ, T.exitParam_eq_nextParam hδ]
  refine Prod.ext ?_ ?_
  · rw [T.billiardLift_fst hδ', T.exitParam_eq_nextParam hδ', hcos, hs,
      StrictConvexBilliardTable.nextParam_nextParam_neg_nextTangential _ hv,
      toStrictConvexBilliardTable_period]
  · have h₂ := T.billiardLift_snd_mem_Ioo (s := (T.billiardLift (s, δ)).1) hδ'
    refine Real.injOn_cos ⟨h₂.1.le, h₂.2.le⟩
      (Ioo_subset_Icc_self (sub_mem_Ioo_zero_iff_right.2 hδ)) ?_
    rw [T.cos_billiardLift_snd hδ', hcos, hs,
      StrictConvexBilliardTable.nextTangential_nextParam_neg_nextTangential _ hv, Real.cos_pi_sub]

/-- The inverse of the billiard lift on the open strip,
$`(s, \delta) \mapsto (s_1 - \mathcal{l}, \pi - \delta_1)` with
$`(s_1, \delta_1) = F(s, \pi - \delta)`: by time reversal
({name}`TauCeti.ConvexTable.billiardLift_billiardLift_fst_pi_sub`) it undoes the lift
({forward}`TauCeti.ConvexTable.billiardLiftInv_billiardLift`,
{forward}`TauCeti.ConvexTable.billiardLift_billiardLiftInv`). Off the strip its values carry no
meaning. -/
def billiardLiftInv (p : ℝ × ℝ) : ℝ × ℝ :=
  ((T.billiardLift (p.1, Real.pi - p.2)).1 - ℓ, Real.pi - (T.billiardLift (p.1, Real.pi - p.2)).2)

theorem billiardLiftInv_def (p : ℝ × ℝ) :
    T.billiardLiftInv p = ((T.billiardLift (p.1, Real.pi - p.2)).1 - ℓ,
      Real.pi - (T.billiardLift (p.1, Real.pi - p.2)).2) :=
  (rfl)

/-- The inverse lift maps the open strip to itself. -/
theorem mapsTo_billiardLiftInv :
    MapsTo T.billiardLiftInv (univ ×ˢ Ioo 0 Real.pi) (univ ×ˢ Ioo 0 Real.pi) :=
  fun _ hx =>
    ⟨mem_univ _, T.pi_sub_billiardLift_snd_mem_Ioo (sub_mem_Ioo_zero_iff_right.2 hx.2)⟩

/-- The inverse lift undoes the billiard lift on the open strip. -/
theorem billiardLiftInv_billiardLift {p : ℝ × ℝ} (hp : p.2 ∈ Ioo 0 Real.pi) :
    T.billiardLiftInv (T.billiardLift p) = p := by
  obtain ⟨s, δ⟩ := p
  rw [billiardLiftInv_def, T.billiardLift_billiardLift_fst_pi_sub hp]
  exact Prod.ext (add_sub_cancel_right s ℓ) (sub_sub_cancel _ _)

/-- The billiard lift undoes the inverse lift on the open strip. -/
theorem billiardLift_billiardLiftInv {p : ℝ × ℝ} (hp : p.2 ∈ Ioo 0 Real.pi) :
    T.billiardLift (T.billiardLiftInv p) = p := by
  obtain ⟨s, δ⟩ := p
  have hδ := sub_mem_Ioo_zero_iff_right.2 hp
  have hshift := T.billiardLift_add_zsmul (s := (T.billiardLift (s, Real.pi - δ)).1)
    (T.pi_sub_billiardLift_snd_mem_Ioo (s := s) hδ) (-1)
  rw [neg_one_zsmul, ← sub_eq_add_neg] at hshift
  rw [billiardLiftInv_def, hshift, T.billiardLift_billiardLift_fst_pi_sub hδ]
  exact Prod.ext (add_sub_cancel_right s ℓ) (sub_sub_cancel _ _)

/-! ### The billiard ball map as a homeomorphism of the phase cylinder -/

/-- The *billiard ball map* of a convex table as a homeomorphism of the phase cylinder
$`A = \operatorname{AddCircle}(\mathcal{l}) \times (0, \pi)`:
$`T = I \circ \Lambda^{-1} \circ R \circ \Lambda`, where $`\Lambda` is the oriented line of a state
({name}`TauCeti.ConvexTable.orientedLineHomeomorph`), $`R(e, c) = (-e, -c)` reverses the orientation
of a line ({name}`TauCeti.orientedLineReversal`), and $`I(s, \delta) = (s, \pi - \delta)`
({name}`TauCeti.phaseReversal`). It is the restriction of {name}`TauCeti.ConvexTable.billiardMap` to
$`A` ({forward}`TauCeti.ConvexTable.coe_billiardHomeomorph_apply`). -/
def billiardHomeomorph : AddCircle ℓ × Ioo 0 Real.pi ≃ₜ AddCircle ℓ × Ioo 0 Real.pi :=
  T.orientedLineHomeomorph.trans <|
    (orientedLineReversal (interior T.region)).trans <|
      T.orientedLineHomeomorph.symm.trans (phaseReversal ℓ)

/-- The billiard ball map sends the state $`(s \bmod \mathcal{l}, \delta)` to
$`(s_1 \bmod \mathcal{l}, \delta_1)`, where $`(s_1, \delta_1)` is the billiard lift of
$`(s, \delta)`. -/
@[simp]
theorem billiardHomeomorph_apply_mk (s : ℝ) (δ : Ioo 0 Real.pi) :
    T.billiardHomeomorph ((s : AddCircle ℓ), δ) =
      (((T.billiardLift (s, δ)).1 : AddCircle ℓ),
        ⟨(T.billiardLift (s, δ)).2, T.billiardLift_snd_mem_Ioo δ.property⟩) := by
  have hδ' := T.pi_sub_billiardLift_snd_mem_Ioo (s := s) δ.property
  have hΛ : T.orientedLineHomeomorph ((s : AddCircle ℓ), δ) =
      ⟨T.orientedLine s δ, T.orientedLineSet_orientedLine_inter_interior_nonempty δ.property⟩ :=
    Subtype.ext (T.coe_orientedLineHomeomorph_apply_mk s δ)
  have hR : orientedLineReversal (interior T.region) ⟨T.orientedLine s δ,
      T.orientedLineSet_orientedLine_inter_interior_nonempty δ.property⟩ =
      ⟨T.orientedLine (T.billiardLift (s, δ)).1 (⟨_, hδ'⟩ : Ioo 0 Real.pi),
        T.orientedLineSet_orientedLine_inter_interior_nonempty hδ'⟩ :=
    Subtype.ext (by
      rw [coe_orientedLineReversal_apply]
      exact (T.orientedLine_billiardLift_fst_pi_sub δ.property).symm)
  rw [billiardHomeomorph, Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.trans_apply,
    hΛ, hR, orientedLineHomeomorph_symm_apply_mk]
  exact Prod.ext (phaseReversal_apply_fst _ _)
    (Subtype.ext (by rw [coe_phaseReversal_apply_snd]; exact sub_sub_cancel _ _))

/-- *The billiard ball map is the restriction of the billiard map* to the phase cylinder. -/
theorem coe_billiardHomeomorph_apply (x : AddCircle ℓ × Ioo 0 Real.pi) :
    ((T.billiardHomeomorph x).1, ((T.billiardHomeomorph x).2 : ℝ)) =
      T.billiardMap (x.1, x.2) := by
  obtain ⟨a, δ⟩ := x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [T.billiardHomeomorph_apply_mk, T.billiardMap_mk s δ.property]

/-- *$`I \circ T` reverses oriented lines*: $`\Lambda(I(T(x))) = -\Lambda(x)` on the phase cylinder.
-/
theorem coe_orientedLineHomeomorph_phaseReversal_billiardHomeomorph
    (x : AddCircle ℓ × Ioo 0 Real.pi) :
    (T.orientedLineHomeomorph (phaseReversal ℓ (T.billiardHomeomorph x)) : Circle × ℝ) =
      -(T.orientedLineHomeomorph x : Circle × ℝ) := by
  simp only [billiardHomeomorph, Homeomorph.trans_apply, phaseReversal_phaseReversal,
    Homeomorph.apply_symm_apply, coe_orientedLineReversal_apply]

/-- *Time reversal*: the inverse of the billiard ball map is $`T^{-1} = I \circ T \circ I`. -/
theorem billiardHomeomorph_symm :
    T.billiardHomeomorph.symm = (phaseReversal ℓ).trans (T.billiardHomeomorph.trans
      (phaseReversal ℓ)) :=
  Homeomorph.ext fun x => T.billiardHomeomorph.symm_apply_eq.2 <| by
    simp only [billiardHomeomorph, Homeomorph.trans_apply, phaseReversal_phaseReversal,
      Homeomorph.apply_symm_apply, orientedLineReversal_orientedLineReversal,
      Homeomorph.symm_apply_apply]

/-- The billiard map is continuous on the phase cylinder
$`\operatorname{AddCircle}(\mathcal{l}) \times (0, \pi)`. -/
theorem continuousOn_billiardMap : ContinuousOn T.billiardMap (univ ×ˢ Ioo 0 Real.pi) := by
  rw [continuousOn_iff_continuous_domRestrict]
  -- On the phase cylinder the billiard map is the homeomorphism read in the ambient coordinates.
  have h : (univ ×ˢ Ioo 0 Real.pi).domRestrict T.billiardMap = fun y =>
      ((T.billiardHomeomorph (y.val.1, ⟨y.val.2, y.property.2⟩)).1,
        ((T.billiardHomeomorph (y.val.1, ⟨y.val.2, y.property.2⟩)).2 : ℝ)) :=
    domRestrict_eq_iff.2 fun x hx => (T.coe_billiardHomeomorph_apply (x.1, ⟨x.2, hx.2⟩)).symm
  rw [h]
  fun_prop

/-! ### The circle -/

/-- On the circle of radius {lean}`R`, the billiard lift is
$`(s, \delta) \mapsto (s + 2R\delta, \delta)` on the strip. -/
theorem billiardLift_circle (R : ℝ) [Fact (0 < 2 * Real.pi * R)] (s : ℝ) {δ : ℝ}
    (hδ : δ ∈ Ioo 0 Real.pi) : (circle R).billiardLift (s, δ) = (s + 2 * R * δ, δ) := by
  have h₁ := (circle R).billiardLift_snd_mem_Ioo (s := s) hδ
  refine Prod.ext ?_ (Real.injOn_cos ⟨h₁.1.le, h₁.2.le⟩ ⟨hδ.1.le, hδ.2.le⟩ ?_)
  · rw [(circle R).billiardLift_fst hδ, exitParam_circle R s (Ioo_subset_Icc_self hδ)]
  · rw [(circle R).cos_billiardLift_snd hδ, toStrictConvexBilliardTable_circle,
      StrictConvexBilliardTable.nextTangential_circle (Real.mapsTo_cos_Ioo hδ)]

/-- *The billiard ball map of the circle* of radius {lean}`R` is
$`T(s, \delta) = (s + 2R\delta, \delta)`. -/
theorem billiardHomeomorph_circle_mk (R : ℝ) [Fact (0 < 2 * Real.pi * R)] (s : ℝ)
    (δ : Ioo 0 Real.pi) :
    (circle R).billiardHomeomorph ((s : AddCircle (2 * Real.pi * R)), δ) =
      (((s + 2 * R * δ : ℝ) : AddCircle (2 * Real.pi * R)), δ) := by
  have h := billiardLift_circle R s δ.property
  rw [billiardHomeomorph_apply_mk]
  ext <;> simp [h]

end ConvexTable

end TauCeti
