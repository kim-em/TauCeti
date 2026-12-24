/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weierstrass $`\zeta` function

For a pair of periods $`L` with lattice $`\Lambda`, the Weierstrass $`\zeta` function is
$`\zeta(z) = 1 / z + \sum_{l \in \Lambda, l \ne 0} (1 / (z - l) + 1 / l + z / l^2)`
({forward}`PeriodPair.weierstrassZeta`), the series converging absolutely and locally uniformly in
$`z`, since its terms are $`z^2 / (l^2 (z - l)) = O(|l|^{-3})`. It is holomorphic away from
$`\Lambda` with $`\zeta' = -\mathcal{P}`, and it is odd.

Unlike {forward_lean}`℘`, the function $`\zeta` is not $`\Lambda`-periodic (not doubly periodic): it
is _quasi-periodic_. Since $`\zeta(z + l) - \zeta(z)` has derivative
$`\mathcal{P}(z) - \mathcal{P}(z + l) = 0` on the connected open set
$`\mathbb{C} \setminus \Lambda`, it is a constant $`\eta(l)`, the quasi-period of $`l`
({forward}`PeriodPair.quasiPeriod`), and $`\eta : \Lambda \to \mathbb{C}` is additive. At a lattice
point $`l`, a pole of $`\zeta`, the defining series takes the value $`\eta(l)`, so the
quasi-periodicity holds at every $`z`, and, as $`\zeta` is odd, $`\eta(l) = 2 \zeta(l / 2)` for
every $`l \in \Lambda`.

The values of $`\zeta` at the $`N`-division points of $`\mathbb{Z} z + \mathbb{Z}`, corrected by the
quasi-periods so as to depend only on the division point modulo the lattice, are the building blocks
of the weight-one Eisenstein series of level $`\Gamma(N)`, as the values of {forward_lean}`℘` are in
weight two.

## Main definitions

* {forward}`PeriodPair.weierstrassZeta`: the Weierstrass $`\zeta` function of $`L`.
* {forward}`PeriodPair.quasiPeriod`: the quasi-periods $`\eta`, an additive group homomorphism from
  $`\Lambda` to $`\mathbb{C}`, of $`\zeta`.

## Main results

* {forward}`PeriodPair.weierstrassZeta_bound`: the terms of the series are $`O(|l|^{-3})` on balls.
* {forward}`PeriodPair.hasSumLocallyUniformly_weierstrassZeta`,
  {forward}`PeriodPair.hasSum_weierstrassZeta`: the series converges locally uniformly to $`\zeta`.
* {forward}`PeriodPair.hasDerivAt_weierstrassZeta`: $`\zeta' = -\mathcal{P}` away from $`\Lambda`.
* {forward}`PeriodPair.differentiableOn_weierstrassZeta`: $`\zeta` is holomorphic away from
  $`\Lambda`.
* {forward}`PeriodPair.differentiableOn_weierstrassZeta_sub_inv`: $`\zeta(z) - 1 / z` is holomorphic
  away from the nonzero lattice points.
* {forward}`PeriodPair.meromorphic_weierstrassZeta`: $`\zeta` is meromorphic on $`\mathbb{C}`.
* {forward}`PeriodPair.meromorphic_iteratedDeriv_weierstrassZeta`: the iterated derivatives of
  $`\zeta` are meromorphic.
* {forward}`PeriodPair.analyticAt_iteratedDeriv_weierstrassZeta`: the iterated derivatives of
  $`\zeta` are holomorphic off the lattice.
* {forward}`PeriodPair.meromorphicOrderAt_weierstrassZeta_zero`,
  {forward}`PeriodPair.meromorphicOrderAt_deriv_weierstrassZeta_zero`,
  {forward}`PeriodPair.meromorphicOrderAt_iteratedDeriv_weierstrassZeta_zero`: the $`j`-th
  derivative of $`\zeta` has a pole of order exactly $`j + 1` at $`0`.
* {forward}`PeriodPair.periodic_iteratedDeriv_weierstrassZeta`: for $`j \ge 1`, the $`j`-th
  derivative of $`\zeta` is $`\Lambda`-periodic.
* {forward}`PeriodPair.weierstrassZeta_neg`: $`\zeta` is odd.
* {forward}`PeriodPair.weierstrassZeta_coe`: the junk value $`\zeta(l) = \eta(l)` at a lattice
  point.
* {forward}`PeriodPair.weierstrassZeta_add_coe`: the quasi-periodicity
  $`\zeta(z + l) = \zeta(z) + \eta(l)`.
* {forward}`PeriodPair.quasiPeriod_eq_intCast_mul_add`:
  $`\eta(m \omega_1 + n \omega_2) = m \eta(\omega_1) + n \eta(\omega_2)`.
* {forward}`PeriodPair.quasiPeriod_eq_two_mul_weierstrassZeta`: $`\eta(l) = 2 \zeta(l / 2)`.
* {forward}`PeriodPair.weierstrassZeta_eq_of_lattice_eq`,
  {forward}`PeriodPair.quasiPeriod_eq_of_lattice_eq`: $`\zeta` and $`\eta` depend only on the
  lattice.

## References

* M. Abramowitz and I. A. Stegun, _Handbook of mathematical functions_, Chapter 18.
* _NIST Digital Library of Mathematical Functions_, §23.2.
* The convergence and differentiability arguments follow those for Mathlib's
  {name}`PeriodPair.weierstrassP` (Andrew Yang).
-/

public section

noncomputable section

open Filter
open scoped Topology PeriodPair

namespace PeriodPair

variable (L : PeriodPair)

/-- The *Weierstrass $`\zeta` function* of the lattice $`\Lambda` of {lean}`L`,
$`\zeta(z) = 1 / z + \sum_{l \in \Lambda, l \ne 0} (1 / (z - l) + 1 / l + z / l^2)`. With the
convention $`1 / 0 = 0`, the term $`l = 0` of the series below is $`1 / z`. At the points of
$`\Lambda` the value is junk. -/
def weierstrassZeta (z : ℂ) : ℂ := ∑' l : L.lattice, (1 / (z - l) + 1 / l + z / l ^ 2)

/-- The terms $`1 / (s - l) + 1 / l + s / l^2 = s^2 / (l^2 (s - l))` of the series of $`\zeta` are
$`O(|l|^{-3})`, uniformly for {lean}`s` in a ball. -/
lemma weierstrassZeta_bound {r : ℝ} {s : ℂ} (hs : ‖s‖ < r) {l : ℂ} (h : 2 * r ≤ ‖l‖) :
    ‖1 / (s - l) + 1 / l + s / l ^ 2‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl : 0 < ‖l‖ := by linarith [norm_nonneg s]
  have hl0 : l ≠ 0 := norm_pos_iff.mp hl
  have hsl : ‖l‖ / 2 ≤ ‖s - l‖ := by
    rw [norm_sub_rev]
    linarith [norm_sub_norm_le l s]
  have hsl0 : s - l ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hsl
    linarith
  have key : 1 / (s - l) + 1 / l + s / l ^ 2 = s ^ 2 / (l ^ 2 * (s - l)) := by
    field_simp
    ring
  rw [key, norm_div, norm_mul, norm_pow, norm_pow, Real.rpow_neg hl.le]
  calc ‖s‖ ^ 2 / (‖l‖ ^ 2 * ‖s - l‖) ≤ r ^ 2 / (‖l‖ ^ 2 * (‖l‖ / 2)) := by gcongr
    _ = 2 * r ^ 2 * (‖l‖ ^ (3 : ℝ))⁻¹ := by
      norm_cast
      field_simp

/-- The series of $`\zeta` converges locally uniformly on $`\mathbb{C}`. -/
theorem hasSumLocallyUniformly_weierstrassZeta :
    HasSumLocallyUniformly (fun (l : L.lattice) (z : ℂ) ↦ 1 / (z - l) + 1 / l + z / l ^ 2)
      L.weierstrassZeta := by
  refine L.hasSumLocallyUniformly_aux (u := (2 * · ^ 2 * ‖·‖ ^ (-3 : ℝ))) _
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r _ ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  exact weierstrassZeta_bound hs h

/-- The series of $`\zeta` converges to $`\zeta`. -/
theorem hasSum_weierstrassZeta (z : ℂ) :
    HasSum (fun l : L.lattice ↦ 1 / (z - l) + 1 / l + z / l ^ 2) (L.weierstrassZeta z) :=
  L.hasSumLocallyUniformly_weierstrassZeta.hasSum

/-- The derivative of a term of the series of $`\zeta`, away from its pole. -/
private lemma hasDerivAt_weierstrassZeta_term {l z : ℂ} (hz : z ≠ l) :
    HasDerivAt (fun w ↦ 1 / (w - l) + 1 / l + w / l ^ 2) (-(1 / (z - l) ^ 2 - 1 / l ^ 2)) z := by
  have h := ((((hasDerivAt_id z).sub_const l).inv (sub_ne_zero.mpr hz)).add_const
    (1 / l)).add ((hasDerivAt_id z).div_const (l ^ 2))
  convert h using 1
  · ext w
    simp
  · simp only [id_eq, one_div]
    ring

/-- *$`\zeta' = -\mathcal{P}`* away from the lattice. -/
theorem hasDerivAt_weierstrassZeta {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassZeta (-℘[L] z) z := by
  refine hasDerivAt_of_tendstoLocallyUniformlyOn
    L.isClosed_lattice.isOpen_compl
    (L.hasSumLocallyUniformly_weierstrassP.tendstoLocallyUniformlyOn.neg)
    (.of_forall fun s w hw ↦ ?_)
    (fun w _ ↦ L.hasSum_weierstrassZeta w) hz
  simpa only [Pi.neg_apply, Finset.sum_neg_distrib] using
    (HasDerivAt.fun_sum fun (l : L.lattice) (_ : l ∈ s) ↦
      hasDerivAt_weierstrassZeta_term
        (l := (l : ℂ)) (z := w) (fun h ↦ hw (h ▸ l.property)))

/-- $`\zeta` is holomorphic away from the lattice. -/
theorem differentiableOn_weierstrassZeta :
    DifferentiableOn ℂ L.weierstrassZeta (L.lattice : Set ℂ)ᶜ :=
  fun _ hz ↦ (L.hasDerivAt_weierstrassZeta hz).differentiableAt.differentiableWithinAt

/-- *$`\zeta` is odd.* -/
@[simp]
theorem weierstrassZeta_neg (z : ℂ) : L.weierstrassZeta (-z) = -L.weierstrassZeta z := by
  rw [weierstrassZeta, weierstrassZeta, ← (Equiv.neg L.lattice).tsum_eq, ← tsum_neg]
  congr with l
  simp only [Equiv.neg_apply, NegMemClass.coe_neg, neg_sq, one_div, div_neg, neg_div]
  rw [neg_sub_neg, ← neg_sub, inv_neg]
  ring

/-- $`\zeta(0) = 0`, as $`\zeta` is odd. The point $`0` is a pole of $`\zeta`, so this is a junk
value: the term of the defining series at $`l = 0` is $`1 / 0 + 1 / 0 + 0 / 0^2 = 0`. It is also the
constant term of the Laurent expansion of $`\zeta` at $`0`, as $`\zeta(z) - 1 / z` is odd. -/
@[simp]
theorem weierstrassZeta_zero : L.weierstrassZeta 0 = 0 :=
  CharZero.eq_neg_self_iff.mp (by simpa using L.weierstrassZeta_neg 0)

-- The proof is GPT-6 Astra's (`gpt-6-astra`) direct proof of this identity, supplied during the
-- red-team review and lightly reformatted.
/-- $`\zeta(z + l) = \zeta(z) + \zeta(l)` for every {lean}`z` and $`l \in \Lambda`: reindexing the
series of $`\zeta(z + l)` by $`w \mapsto w + l` gives
$`\zeta(z + l) = \zeta(z) + \zeta(l) + (z + l) \mathcal{P}(l)`, and $`\mathcal{P}(l) = 0`. -/
private theorem weierstrassZeta_add_coe_eq_add (z : ℂ) (l : L.lattice) :
    L.weierstrassZeta (z + l) = L.weierstrassZeta z + L.weierstrassZeta l := by
  have hζ := (Equiv.neg L.lattice).hasSum_iff.mpr (L.hasSum_weierstrassZeta l)
  have h℘ := ((Equiv.neg L.lattice).hasSum_iff.mpr (L.hasSum_weierstrassP l)).mul_left (z + l)
  have h := ((L.hasSum_weierstrassZeta z).add hζ).add h℘
  have hshift := (Equiv.addRight l).hasSum_iff.mpr (L.hasSum_weierstrassZeta (z + l))
  suffices H : L.weierstrassZeta (z + l) =
      L.weierstrassZeta z + L.weierstrassZeta l + (z + l) * ℘[L] l by simpa using H
  refine hshift.unique (h.congr_fun fun w ↦ ?_)
  simp only [Function.comp_apply, Equiv.coe_addRight, Equiv.neg_apply, Submodule.coe_neg,
    Submodule.coe_add, add_sub_add_right_eq_sub, sub_neg_eq_add, inv_neg, neg_sq, div_eq_mul_inv]
  ring

/-- The *quasi-periods* of the Weierstrass $`\zeta` function: $`\eta(l)` is the constant value of
$`\zeta(z + l) - \zeta(z)` ({forward}`PeriodPair.weierstrassZeta_add_coe`). It is additive in $`l`.
-/
def quasiPeriod : L.lattice →+ ℂ where
  toFun l := L.weierstrassZeta (L.ω₁ / 2 + l) - L.weierstrassZeta (L.ω₁ / 2)
  map_zero' := by simp
  map_add' l l' := by
    simp only [Submodule.coe_add, ← add_assoc, L.weierstrassZeta_add_coe_eq_add]
    ring

/-- *The value of $`\zeta` at a lattice point is the quasi-period*: $`\zeta(l) = \eta(l)`. The
lattice points are the poles of $`\zeta`, so this is a junk value (compare
{name}`PeriodPair.weierstrassP_coe`); it is the constant term of the Laurent expansion of $`\zeta`
at {lean}`l`. -/
@[simp]
theorem weierstrassZeta_coe (l : L.lattice) : L.weierstrassZeta l = L.quasiPeriod l := by
  simp [quasiPeriod, L.weierstrassZeta_add_coe_eq_add]

/-- *The quasi-periodicity of $`\zeta`*: $`\zeta(z + l) = \zeta(z) + \eta(l)` for every {lean}`z`
and $`l \in \Lambda`. -/
@[simp]
theorem weierstrassZeta_add_coe (z : ℂ) (l : L.lattice) :
    L.weierstrassZeta (z + l) = L.weierstrassZeta z + L.quasiPeriod l := by
  rw [L.weierstrassZeta_add_coe_eq_add, weierstrassZeta_coe]

/-- $`\zeta(z - l) = \zeta(z) - \eta(l)` for every {lean}`z` and $`l \in \Lambda`. -/
@[simp]
theorem weierstrassZeta_sub_coe (z : ℂ) (l : L.lattice) :
    L.weierstrassZeta (z - l) = L.weierstrassZeta z - L.quasiPeriod l := by
  rw [eq_sub_iff_add_eq, ← weierstrassZeta_add_coe, sub_add_cancel]

/-- The quasi-periods are determined by those of the two periods: if $`l = m \omega_1 + n \omega_2`,
then $`\eta(l) = m \eta(\omega_1) + n \eta(\omega_2)`. -/
theorem quasiPeriod_eq_intCast_mul_add (l : L.lattice) {m n : ℤ}
    (h : m * L.ω₁ + n * L.ω₂ = l) :
    L.quasiPeriod l = m * L.quasiPeriod ⟨L.ω₁, L.ω₁_mem_lattice⟩ +
      n * L.quasiPeriod ⟨L.ω₂, L.ω₂_mem_lattice⟩ := by
  have hl : l = m • (⟨L.ω₁, L.ω₁_mem_lattice⟩ : L.lattice) + n • ⟨L.ω₂, L.ω₂_mem_lattice⟩ :=
    Subtype.ext (by simp [← h, zsmul_eq_mul])
  rw [hl, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]

/-- Since $`\zeta` is odd, $`\eta(l) = 2 \zeta(l / 2)` for every $`l \in \Lambda`. -/
theorem quasiPeriod_eq_two_mul_weierstrassZeta (l : L.lattice) :
    L.quasiPeriod l = 2 * L.weierstrassZeta (l / 2) := by
  have h := L.weierstrassZeta_add_coe (-((l : ℂ) / 2)) l
  rw [neg_add_eq_sub, sub_half, weierstrassZeta_neg] at h
  linear_combination -h

/-- $`\zeta` depends only on the lattice, not on the chosen basis. -/
theorem weierstrassZeta_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    L.weierstrassZeta = L'.weierstrassZeta := by
  ext z
  rw [weierstrassZeta, weierstrassZeta, h]

/-- The quasi-periods depend only on the lattice, not on the chosen basis. -/
theorem quasiPeriod_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice)
    (l : L.lattice) : L.quasiPeriod l = L'.quasiPeriod ⟨l, h ▸ l.property⟩ := by
  rw [← weierstrassZeta_coe, ← weierstrassZeta_coe, weierstrassZeta_eq_of_lattice_eq h]

/-- $`\zeta(z) - 1 / z` is holomorphic off the nonzero lattice points: it is the locally uniform sum
of the terms of the series of $`\zeta` with $`l \ne 0`. (At $`z = 0` its value is the junk value
$`\zeta(0) - 0^{-1} = 0`, which is also the value of the holomorphic extension.) -/
theorem differentiableOn_weierstrassZeta_sub_inv :
    DifferentiableOn ℂ (fun z ↦ L.weierstrassZeta z - z⁻¹) (L.lattice \ {0} : Set ℂ)ᶜ := by
  set f : L.lattice → ℂ → ℂ := fun l z ↦
    if (l : ℂ) = 0 then 0 else 1 / (z - l) + 1 / l + z / l ^ 2 with hf_def
  have hf : HasSumLocallyUniformly f (∑' l, f l ·) := by
    refine L.hasSumLocallyUniformly_aux f (u := (2 * · ^ 2 * ‖·‖ ^ (-3 : ℝ)))
      (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r _ ↦
      Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
    rintro _ h s hs l rfl
    simp only [hf_def]
    split_ifs
    · rw [norm_zero]
      positivity
    · exact weierstrassZeta_bound hs h
  -- The sum of the terms with `l ≠ 0` is `ζ(z) - 1 / z`.
  have heq : (fun z ↦ L.weierstrassZeta z - z⁻¹) = (∑' l, f l ·) := by
    ext z
    have h := (L.hasSum_weierstrassZeta z).update 0 0
    simp only [ZeroMemClass.coe_zero, sub_zero, div_zero, add_zero, zero_pow two_ne_zero,
      one_div, zero_sub] at h
    have h2 : HasSum (fun l ↦ f l z) (-z⁻¹ + L.weierstrassZeta z) := h.congr_fun fun l ↦ by
      by_cases hl : l = 0 <;> simp [hf_def, hl]
    rw [h2.tsum_eq]
    ring
  rw [heq]
  refine hf.hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun l _ ↦ ?_) L.isOpen_compl_lattice_sdiff
  simp only [hf_def]
  split_ifs with hl
  · exact differentiableOn_const 0
  · refine .add (.add (.div (by fun_prop) (by fun_prop) fun z hz h0 ↦ hz ⟨?_, ?_⟩) (by fun_prop))
      (by fun_prop)
    · rw [sub_eq_zero.1 h0]
      exact l.property
    · rwa [sub_eq_zero.1 h0]

/-- $`\zeta(z) - 1 / z` is holomorphic at $`0`. -/
theorem analyticAt_weierstrassZeta_sub_inv_zero :
    AnalyticAt ℂ (fun z ↦ L.weierstrassZeta z - z⁻¹) 0 :=
  L.differentiableOn_weierstrassZeta_sub_inv.analyticAt
    (L.compl_lattice_sdiff_singleton_mem_nhds 0)

/-- *$`\zeta` is meromorphic* on $`\mathbb{C}`: it is holomorphic off the lattice,
$`\zeta(z) - 1 / z` is holomorphic at $`0`, and the quasi-periodicity
$`\zeta(z) = \zeta(z - l) + \eta(l)` carries this to every lattice point $`l`. -/
theorem meromorphic_weierstrassZeta : Meromorphic L.weierstrassZeta := by
  have h0 : MeromorphicAt L.weierstrassZeta 0 := by
    have ha := L.analyticAt_weierstrassZeta_sub_inv_zero.meromorphicAt
    have hinv : MeromorphicAt (fun z : ℂ ↦ z⁻¹) 0 := by fun_prop
    convert ha.add hinv using 1
    ext z
    simp
  intro x
  by_cases hx : x ∈ L.lattice
  · have h : L.weierstrassZeta = fun z ↦ L.weierstrassZeta (z - x) + L.quasiPeriod ⟨x, hx⟩ := by
      ext z
      rw [L.weierstrassZeta_sub_coe z ⟨x, hx⟩, sub_add_cancel]
    rw [h]
    exact (meromorphicAt_fun_comp_sub_const_iff_meromorphicAt.2 (by rwa [sub_self])).add
      (MeromorphicAt.const _ x)
  · exact (L.differentiableOn_weierstrassZeta.analyticAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hx)).meromorphicAt

/-- The iterated derivatives of the Weierstrass $`\zeta` function are meromorphic on $`\mathbb{C}`.
-/
theorem meromorphic_iteratedDeriv_weierstrassZeta (j : ℕ) :
    Meromorphic (iteratedDeriv j L.weierstrassZeta) := by
  rw [iteratedDeriv_eq_iterate]
  exact fun x ↦ (L.meromorphic_weierstrassZeta x).iterated_deriv

/-- The {lean}`j`-th derivative of $`\zeta` is holomorphic off the lattice. -/
theorem analyticAt_iteratedDeriv_weierstrassZeta (j : ℕ) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ (iteratedDeriv j L.weierstrassZeta) z := by
  rw [iteratedDeriv_eq_iterate]
  exact (L.differentiableOn_weierstrassZeta.analyticAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).iterated_deriv j

/-- $`\zeta` has a simple pole at $`0`. -/
@[simp]
theorem meromorphicOrderAt_weierstrassZeta_zero :
    meromorphicOrderAt L.weierstrassZeta 0 = ((-1 : ℤ) : WithTop ℤ) := by
  have ha := L.analyticAt_weierstrassZeta_sub_inv_zero
  have hinv : meromorphicOrderAt (fun z : ℂ ↦ z⁻¹) 0 = ((-1 : ℤ) : WithTop ℤ) := by
    simpa using fun_meromorphicOrderAt_zpow_id_sub_const (𝕜 := ℂ) (x := 0) (n := -1)
  have h : L.weierstrassZeta = (fun z : ℂ ↦ z⁻¹) + fun z ↦ L.weierstrassZeta z - z⁻¹ := by
    ext z
    simp
  rw [h, meromorphicOrderAt_add_eq_left_of_lt ha.meromorphicAt, hinv]
  rw [hinv]
  exact lt_of_lt_of_le (by decide) ha.meromorphicOrderAt_nonneg

/-- The {lean}`j`-th derivative of $`\zeta` has a pole of order exactly $`j + 1` at $`0`. -/
@[simp]
theorem meromorphicOrderAt_iteratedDeriv_weierstrassZeta_zero (j : ℕ) :
    meromorphicOrderAt (iteratedDeriv j L.weierstrassZeta) 0 =
      ((-(j + 1) : ℤ) : WithTop ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, meromorphicOrderAt_deriv_eq_sub_one (by norm_cast) ih, WithTop.coe_inj]
    omega

/-- The derivative of $`\zeta` has a pole of order exactly $`2` at $`0`. -/
@[simp]
theorem meromorphicOrderAt_deriv_weierstrassZeta_zero :
    meromorphicOrderAt (deriv L.weierstrassZeta) 0 = ((-2 : ℤ) : WithTop ℤ) := by
  simpa using L.meromorphicOrderAt_iteratedDeriv_weierstrassZeta_zero 1

/-- For $`j \ge 1`, the {lean}`j`-th derivative of $`\zeta` is periodic under every lattice vector
{lean}`l`: the functions $`\zeta(\cdot + l)` and $`\zeta + \eta(l)` agree, and the constant
$`\eta(l)` has vanishing derivatives. -/
theorem periodic_iteratedDeriv_weierstrassZeta {j : ℕ} (hj : 0 < j) (l : L.lattice) :
    (iteratedDeriv j L.weierstrassZeta).Periodic l := by
  intro z
  have h : (fun w ↦ L.weierstrassZeta (w + l)) = fun w ↦ L.quasiPeriod l + L.weierstrassZeta w := by
    ext w
    rw [weierstrassZeta_add_coe, add_comm]
  rw [← congrFun (iteratedDeriv_comp_add_const j L.weierstrassZeta (l : ℂ)) z, h,
    iteratedDeriv_const_add hj]

end PeriodPair
