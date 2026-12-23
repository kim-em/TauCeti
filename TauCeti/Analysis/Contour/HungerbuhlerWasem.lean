/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.On
public import TauCeti.Analysis.Contour.PolarPart.Decomposition
public import TauCeti.Analysis.Contour.PwC1ImmersionOn.Arclength
public import TauCeti.Analysis.Contour.RegularityConditions
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Cauchy.PrincipalValue.Reparam
import TauCeti.Analysis.Contour.ConditionDischarge
import TauCeti.Analysis.Contour.InvSubCPVExistence
import TauCeti.Analysis.Contour.Residue.Assembly
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Reparam
import TauCeti.Analysis.Contour.Winding.Number.Reverse
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.Data.Finset.Basic
import TauCeti.Analysis.Contour.Crossing.Finiteness
import TauCeti.Analysis.Contour.FlatnessOne
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SingularPart
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.Topology.Order.IntermediateValue
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hungerbühler–Wasem generalized residue theorem

HW Thm 3.3: for $`f` holomorphic on $`U \setminus S`, for a finite $`S`, and a *null-homologous,
closed* piecewise-$`C^1` *immersion* $`\gamma` in $`U` rooted off $`S`, along which $`f` is
meromorphic at the points of $`S` it meets, under the regularity conditions (A′) and (B), the
set-level Cauchy principal value of $`f` along $`\gamma` exists and equals
$`2\pi i \cdot \sum_{s \in S} n_s(\gamma) \cdot \operatorname{Res}_s f` — with the generalized
(non-integer) winding numbers as weights, valid when singularities lie *on* the curve. The points of
$`S` in $`U` off the curve may be isolated singularities of any kind, and a point of $`S` outside
$`U` has winding number $`0` and contributes nothing. A singularity $`s` on $`\gamma` with
$`n_s(\gamma) = \tfrac{1}{2}` contributes the summand $`\pi i \cdot \operatorname{Res}_s f` to that
sum. In the valence formula $`f` is the logarithmic derivative of a modular form, with simple poles
at the zeros of the form, and a zero at the smooth boundary point $`i` of the modular fundamental
domain contributes such a summand. The single-singularity case $`S = \{s\}` with
$`n_s(\gamma) = \tfrac{1}{2}` is
{forward (full := TauCeti.Contour.hasCauchyPV_half_residue)}`hasCauchyPV_half_residue`: there $`s`
is the only singularity of $`f` in $`U`, and the principal value is
$`\pi i \cdot \operatorname{Res}_s f`.

The proof first splits off the singular parts of $`f` at the points of $`S` in $`U` off the curve
({name}`DifferentiableOn.exists_sum_singularParts_off`): holomorphic on the curve, they integrate to
their winding-weighted residues by the classical residue theorem, and what remains is meromorphic at
every point of $`S` in $`U`. For that remainder the proof instantiates the canonical polar
decomposition, discharges the conditions into the per-pole hypotheses, and assembles the residue
sum; a reversed parametrization ($`b \le a`) reduces to the oriented case through the orientation
lemmas, every ingredient being endpoint-swap invariant. That assembly is kept separate from the
null-homology hypothesis, which enters only at the last step to kill the analytic remainder — so the
splitting it factors through is available to callers that must add several curves up before any of
them bounds.

## Main results

* {forward (full := TauCeti.Contour.PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_conditions)}`Contour.PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_conditions`
  — the null-homology-free splitting of the principal value into the analytic remainder's contour
  integral and the winding-weighted residue sum, in either parametrization orientation.
* {forward (full := TauCeti.Contour.PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_eqOn_comp)}`Contour.PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_eqOn_comp`
  — the same splitting along a curve that agrees with a monotone or antitone absolutely continuous
  reparametrization of such an immersion, whose speed may vanish; the per-curve step of the cycle
  theorem for such curves.
* {forward (full := TauCeti.Contour.hungerbuhlerWasem_residueTheorem)}`Contour.hungerbuhlerWasem_residueTheorem`
  — HW Thm 3.3.
* {forward (full := TauCeti.Contour.hungerbuhlerWasem_residueTheorem_comp)}`Contour.hungerbuhlerWasem_residueTheorem_comp`
  — HW Thm 3.3 along a monotone or antitone absolutely continuous reparametrization of such an
  immersion, whose speed may vanish.
* {forward (full := TauCeti.Contour.hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On)}`Contour.hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On`
  — HW Thm 3.3 for a piecewise $`C^1` curve $`\gamma` on $`[a, b]` with
  $`\operatorname{deriv}(\gamma, t) = 0` for only finitely many $`t \in [a, b]`, among them every
  point where $`\gamma` is not differentiable, at each of which the unit tangent
  $`\|\gamma'\|^{-1} \cdot \gamma'` has one-sided limits on the sides inside $`[a, b]`, with
  conditions (A′) and (B) asked of its arclength parametrization.
* {forward (full := TauCeti.Contour.hasCauchyPV_half_residue)}`Contour.hasCauchyPV_half_residue` —
  the single-singularity ($`S = \{s\}`), winding-$`\tfrac{1}{2}` on-cycle case.
* {forward (full := TauCeti.Contour.hungerbuhlerWasem_residueTheorem_of_simple_poles)}`Contour.hungerbuhlerWasem_residueTheorem_of_simple_poles`
  — the simple-pole form, with conditions (A′) and (B) discharged automatically; the form the
  argument principle and the valence formula need, since a logarithmic derivative has only simple
  poles.
* {forward (full := TauCeti.Contour.hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On_of_simple_poles)}`Contour.hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On_of_simple_poles`
  — the simple-pole form for a curve that stops, the conditions holding automatically along its
  arclength parametrization
  ({forward (full := TauCeti.IsPiecewiseC1On.conditionAprime_naturalParameterization_of_simple_poles)}`IsPiecewiseC1On.conditionAprime_naturalParameterization_of_simple_poles`,
  {forward}`BoundedVariationOn.conditionB_naturalParameterization_of_simple_poles`).
* {forward (full := TauCeti.Contour.hasCauchyPV_half_residue_of_simple_pole)}`Contour.hasCauchyPV_half_residue_of_simple_pole`
  — its $`S = \{s\}`, winding-$`\tfrac{1}{2}` specialization, the simple-pole form of
  {forward (full := TauCeti.Contour.hasCauchyPV_half_residue)}`Contour.hasCauchyPV_half_residue`.

## Provenance

Migrated from the source's paper-faithful crossing residue theorem of the file MultiCrossingCPV.lean
(re-exported as the source's clean meromorphic HW 3.3 statement in the file HW33Clean.lean) in the
AINTLIB LeanModularForms development, restated for a raw curve over $`[a, b]`; the basepoint
hypothesis that the basepoint lies off $`S` is that statement's hypothesis that the basepoint lies
off $`S`. See N. Hungerbühler, M. Wasem, _Non-integer valued winding numbers and a generalized
Residue Theorem_, arXiv:1808.00997, Thm 3.3.
-/

public section

noncomputable section

namespace TauCeti.Contour

open Filter Set Topology

/-- *The winding-weighted residue sum splits off the generalized principal value.* For {lean}`f`
holomorphic on $`U \setminus S` and meromorphic at each point of the finite $`S \subseteq U`, and a
*closed* piecewise-$`C^1` immersion {lean}`γ` in {lean}`U` rooted off the poles, under conditions
(A′) and (B) the set-level Cauchy principal value of {lean}`f` along {lean}`γ` is the ordinary
contour integral of the analytic remainder of a polar decomposition plus
$`2\pi i \cdot \sum_{s \in S} n_s(\gamma) \cdot \operatorname{Res}_s f`.

No null-homology is asked of {lean}`γ`, so this is the form that survives being summed over the
generators of a formal cycle, none of which need bound on its own
({name (scope := "TauCeti.Analysis.Contour.Cycle.HungerbuhlerWasem")}`TauCeti.Contour.Cycle.hungerbuhlerWasem_residueTheorem`).
Discharging the analytic remainder by the homology Cauchy theorem recovers HW Thm 3.3 itself.

Both parametrization orientations are covered: the reversed case reduces to $`a \le b` on $`(b, a)`
through the orientation lemmas, every ingredient being endpoint-swap invariant. -/
theorem PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_conditions
    {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} (decomp : PolarPartDecomposition f S U)
    (hU : IsOpen U) (h_ord : ∀ s : S, decomp.order s = meromorphicPolarOrderAt f ↑s)
    (hSU : (S : Set ℂ) ⊆ U) {γ : ℝ → ℂ} {a b : ℝ} (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ)) (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U)
    (hA : ConditionAprime γ a b f S) (hB : ConditionB γ a b f) :
    HasCauchyPV γ a b f
      ((∫ t in a..b, deriv γ t • decomp.analyticRemainder (γ t))
        + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber γ a b s * residue f s) := by
  classical
  have hmero : ∀ s ∈ S, MeromorphicAt f s := fun s hs ↦ decomp.meromorphicAt hU (hSU hs)
  -- The oriented case: instantiate the null-homology-free splitting of the polar decomposition,
  -- discharging conditions (A′) and (B) into its per-pole hypotheses.
  have core : ∀ c d : ℝ, c ≤ d → IsPwC1ImmersionOn γ c d → γ c = γ d → γ c ∉ (S : Set ℂ) →
      (∀ t ∈ Set.uIcc c d, γ t ∈ U) → ConditionAprime γ c d f S → ConditionB γ c d f →
      HasCauchyPV γ c d f
        ((∫ t in c..d, deriv γ t • decomp.analyticRemainder (γ t))
          + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber γ c d s * residue f s) := by
    intro c d hcd h_imm hcl hc hcU hA' hB'
    have h_interior : ∀ s : S, ∀ t ∈ Icc c d, γ t = (s : ℂ) → t ∈ Ioo c d := fun s =>
      mem_Ioo_of_closed_of_ne hcl fun h => hc (h ▸ Finset.mem_coe.mpr s.property)
    exact decomp.hasCauchyPV_analyticRemainder_add_residue_sum h_imm hcd hcl hcU h_interior
      (fun s k hk1 _ => hA'.flatOfOrder_of_crossing _ s s.property h_imm hcd (h_interior s)
        (h_ord s) k hk1)
      (fun s => hB'.pow_unit_tangent_eq_of_coeff_ne_zero _ hU hSU s (hmero ↑s s.property) h_imm
        (h_interior s) (h_ord s))
  rcases le_total a b with hab | hba
  · exact core a b hab hγ_imm hclosed hγa hγU hA hB
  · -- reduce the reversed parametrization to the oriented case on `(b, a)`
    have h_core := core b a hba hγ_imm.symm hclosed.symm (fun h => hγa (by rwa [hclosed]))
      (fun t ht => hγU t (by rwa [Set.uIcc_comm])) (conditionAprime_comm.mp hA)
      (conditionB_comm.mp hB)
    have h_exists : ∀ s ∈ S, CauchyPVExistsAt γ b a (fun w => (w - s)⁻¹) s := fun s hs =>
      hγ_imm.symm.cauchyPVExistsAt_inv_sub_of_closed hclosed.symm
        (fun h => hγa (hclosed ▸ h ▸ Finset.mem_coe.mpr hs))
    have h_val : ((∫ t in b..a, deriv γ t • decomp.analyticRemainder (γ t))
          + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber γ b a s * residue f s)
        = -((∫ t in a..b, deriv γ t • decomp.analyticRemainder (γ t))
          + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber γ a b s * residue f s) := by
      have h_sum : (∑ s ∈ S, windingNumber γ b a s * residue f s)
          = -∑ s ∈ S, windingNumber γ a b s * residue f s := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s hs => by
          rw [windingNumber_symm (h_exists s hs)]; ring
      rw [h_sum, intervalIntegral.integral_symm a b]
      ring
    have h := h_core.symm
    rwa [h_val, neg_neg] at h

/-- *The splitting along a reparametrized immersion.* Let {lean}`γ` agree on $`[[a, b]]` with
$`\Gamma \circ \theta`, for {lean}`θ` absolutely continuous and monotone or antitone on $`[[a, b]]`
and {lean}`Γ` a piecewise-$`C^1` immersion on {lean}`[[θ a, θ b]]` satisfying conditions (A′) and
(B) there. For a closed {lean}`γ` in {lean}`U` rooted off the poles, the set-level Cauchy principal
value of {lean}`f` along {lean}`γ` is the contour integral of the analytic remainder of the polar
decomposition plus $`2\pi i \cdot \sum_{s \in S} n_s(\gamma) \cdot \operatorname{Res}_s f`, in
either orientation of $`[a, b]`. The speed of {lean}`γ` may vanish, also where {lean}`γ` meets
{lean}`S`. For $`\theta = id` this is
{name}`PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_conditions`. -/
theorem PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_eqOn_comp
    {f : ℂ → ℂ} {S : Finset ℂ} {U : Set ℂ} (decomp : PolarPartDecomposition f S U)
    (hU : IsOpen U) (h_ord : ∀ s : S, decomp.order s = meromorphicPolarOrderAt f ↑s)
    (hSU : (S : Set ℂ) ⊆ U) {γ Γ : ℝ → ℂ} {θ : ℝ → ℝ} {a b : ℝ}
    (hΓ_imm : IsPwC1ImmersionOn Γ (θ a) (θ b)) (hθ : AbsolutelyContinuousOnInterval θ a b)
    (horder : MonotoneOn θ (uIcc a b) ∨ AntitoneOn θ (uIcc a b))
    (hγΓ : EqOn γ (Γ ∘ θ) (uIcc a b)) (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ))
    (hγU : ∀ t ∈ uIcc a b, γ t ∈ U) (hA : ConditionAprime Γ (θ a) (θ b) f S)
    (hB : ConditionB Γ (θ a) (θ b) f) :
    HasCauchyPV γ a b f
      ((∫ t in a..b, deriv γ t • decomp.analyticRemainder (γ t))
        + 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S, windingNumber γ a b s * residue f s) := by
  have hΓa : Γ (θ a) = γ a := (hγΓ left_mem_uIcc).symm
  have hΓb : Γ (θ b) = γ b := (hγΓ right_mem_uIcc).symm
  wlog hab : a ≤ b generalizing a b
  · -- Reverse the parametrization: the oriented case on `(b, a)`, negated. The winding numbers
    -- change sign with it, their principal values existing along `Γ`, hence along `γ`.
    have hba := (not_le.1 hab).le
    have horder' : MonotoneOn θ (Icc b a) ∨ AntitoneOn θ (Icc b a) := by rwa [← uIcc_of_ge hba]
    have hwind (s : ℂ) (hs : s ∈ S) : windingNumber γ a b s = -windingNumber γ b a s :=
      windingNumber_symm <|
        ((hΓ_imm.symm.cauchyPVExistsAt_inv_sub_of_closed (by rw [hΓa, hΓb, hclosed])
          (by rw [hΓb, ← hclosed]; exact fun h ↦ hγa (h ▸ Finset.mem_coe.2 hs))).comp
          hΓ_imm.symm.isPiecewiseC1On.absolutelyContinuousOnInterval hθ.symm hba
          horder').congr_curve
          fun t ht ↦ (hγΓ (by rw [uIcc_comm]; exact uIoo_subset_uIcc_self ht)).symm
    have h := (this hΓ_imm.symm hθ.symm (by rwa [uIcc_comm]) (by rwa [uIcc_comm]) hclosed.symm
      (hclosed ▸ hγa) (by rwa [uIcc_comm]) (conditionAprime_comm.1 hA) (conditionB_comm.1 hB)
      hΓb hΓa hba).symm
    convert h using 1
    rw [intervalIntegral.integral_symm a b, Finset.sum_congr rfl fun s hs ↦ by rw [hwind s hs]]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  -- The oriented case: the splitting along `Γ`, carried to `Γ ∘ θ`, then to `γ`.
  have horder' : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b) := by rwa [← uIcc_of_le hab]
  have hΓ := hΓ_imm.isPiecewiseC1On.absolutelyContinuousOnInterval
  have hγΓ' : EqOn (Γ ∘ θ) γ (uIoo a b) := fun t ht ↦ (hγΓ (uIoo_subset_uIcc_self ht)).symm
  -- `θ` maps `[[a, b]]` onto `[[θ a, θ b]]`, so `Γ` runs in `U`.
  have hΓU (u : ℝ) (hu : u ∈ uIcc (θ a) (θ b)) : Γ u ∈ U := by
    obtain ⟨t, ht, htu⟩ := hγΓ.image_uIcc_subset_image hθ.continuousOn (mem_image_of_mem Γ hu)
    exact htu ▸ hγU t ht
  have h := decomp.hasCauchyPV_analyticRemainder_add_residue_sum_of_conditions hU h_ord hSU
    hΓ_imm (by rw [hΓa, hΓb, hclosed]) (by rwa [hΓa]) hΓU hA hB
  -- The remainder is continuous along `Γ`, so its contour integral is invariant under the
  -- change of parameter.
  have hint : (∫ t in a..b, deriv γ t • decomp.analyticRemainder (γ t)) =
      ∫ u in θ a..θ b, deriv Γ u • decomp.analyticRemainder (Γ u) := by
    rw [← hΓ.integral_deriv_smul_comp_reparam hθ hab horder' (by
      simpa only [Function.comp_apply] using
        hΓ.intervalIntegrable_deriv_of_finiteDimensional.smul_continuousOn
          (decomp.analyticRemainder_differentiableOn.continuousOn.comp hΓ.continuousOn hΓU))]
    exact intervalIntegral.integral_congr_uIoo fun t ht ↦ by
      rw [hγΓ'.symm.deriv isOpen_Ioo ht, hγΓ (uIoo_subset_uIcc_self ht)]
  rw [hint, Finset.sum_congr rfl fun s _ ↦ by
    rw [windingNumber_congr_curve hγΓ'.symm, hΓ.windingNumber_comp hθ hab horder']]
  exact (h.comp hΓ hθ hab horder').congr_curve hγΓ'

/-- The Hungerbühler–Wasem theorem for {lean}`f` meromorphic at every point of {lean}`S` in
{lean}`U`. -/
private theorem hungerbuhlerWasem_residueTheorem_of_meromorphicAt {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U)
    (S : Finset ℂ) (γ : ℝ → ℂ) (a b : ℝ) (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ))
    (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U) (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s) (hnull : IsNullHomologous γ a b U)
    (hA : ConditionAprime γ a b f S) (hB : ConditionB γ a b f) :
    HasCauchyPV γ a b f
      (2 * (Real.pi : ℂ) * Complex.I * (∑ s ∈ S, windingNumber γ a b s * residue f s)) := by
  classical
  -- The polar-part decomposition of `f` splits the residue sum off the principal value, and the
  -- analytic remainder integrates to `0` by the homology Cauchy theorem.
  -- Restrict to the singularities inside `U`; the others have winding number `0`.
  have hsub : S.filter (· ∈ U) ⊆ S := Finset.filter_subset _ _
  have hf' : DifferentiableOn ℂ f (U \ ((S.filter (· ∈ U) : Finset ℂ) : Set ℂ)) := by
    rwa [Finset.sdiff_coe_filter_mem_eq]
  have hmero' : ∀ s ∈ S.filter (· ∈ U), MeromorphicAt f s := fun s hs ↦
    hmero s (hsub hs) (Finset.mem_filter.mp hs).2
  have h := PolarPartDecomposition.hasCauchyPV_analyticRemainder_add_residue_sum_of_conditions
    (PolarPartDecomposition.ofMeromorphic hf' hmero') hU
    (fun s => PolarPartDecomposition.ofMeromorphic_order s)
    (fun s hs ↦ (Finset.mem_filter.mp hs).2) hγ_imm hclosed (fun h ↦ hγa (hsub h)) hγU
    (hA.mono hsub) hB
  have hsum : ∑ s ∈ S.filter (· ∈ U), windingNumber γ a b s * residue f s =
      ∑ s ∈ S, windingNumber γ a b s * residue f s :=
    Finset.sum_filter_mem_mul_eq S U fun s hsU ↦ isNullHomologous_iff.mp hnull s hsU
  rwa [PolarPartDecomposition.intervalIntegral_deriv_smul_analyticRemainder_eq_zero
    (PolarPartDecomposition.ofMeromorphic hf' hmero') hU
    hγ_imm.isPiecewiseC1On.absolutelyContinuousOnInterval hγU hclosed hnull, zero_add, hsum] at h

/-- A function holomorphic off a point {lean}`s` that the closed curve avoids, such as the singular
part of a Laurent expansion at {lean}`s`, has principal value
$`2\pi i \cdot n_s(\gamma) \cdot \operatorname{Res}_s q` along the curve. -/
private theorem hasCauchyPV_of_analyticOnNhd_compl_singleton {γ : ℝ → ℂ} {a b : ℝ} {q : ℂ → ℂ}
    {s : ℂ} (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hs : s ∉ γ '' uIcc a b) (hq : AnalyticOnNhd ℂ q {s}ᶜ) :
    HasCauchyPV γ a b q
      (2 * (Real.pi : ℂ) * Complex.I * (windingNumber γ a b s * residue q s)) := by
  -- The principal value is the contour integral, which the residue theorem for `s` evaluates.
  have hne : ∀ t ∈ uIcc a b, γ t ≠ s := fun t ht h ↦ hs ⟨t, ht, h⟩
  have hint : IntervalIntegrable (fun t ↦ q (γ t) * deriv γ t) MeasureTheory.volume a b :=
    hγ.intervalIntegrable_deriv_of_finiteDimensional.continuousOn_mul
      (ContinuousOn.comp (g := q) (fun z hz ↦ (hq z hz).continuousAt.continuousWithinAt)
        hγ.continuousOn fun t ht ↦ hne t ht)
  have hres := classicalResidueTheorem_nullHomologous (S := {s}) (f := q) isOpen_univ
    (fun z hz ↦ (hq z (by simpa using hz.2)).differentiableAt.differentiableWithinAt) hγ
    (fun _ _ ↦ mem_univ _) hclosed (fun t ht h ↦ hne t ht (by simpa using h))
    (isNullHomologous_univ γ a b)
  rw [Finset.sum_singleton, smul_eq_mul, smul_eq_mul] at hres
  convert HasCauchyPV.of_integrable hint using 1
  rw [← hres]
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [smul_eq_mul, mul_comm]

/-- *The Hungerbühler–Wasem generalized residue theorem* (HW Thm 3.3): for {lean}`f` holomorphic on
$`U \setminus S`, and a null-homologous closed piecewise-$`C^1` immersion {lean}`γ` in {lean}`U`
rooted off {lean}`S` along which {lean}`f` is meromorphic at the points of {lean}`S` it meets, under
conditions (A′) and (B) the set-level Cauchy principal value of {lean}`f` along {lean}`γ` is
$`2\pi i \cdot \sum_{s \in S} n_s(\gamma) \cdot \operatorname{Res}_s f`, with the generalized
(non-integer) winding numbers as weights — valid when singularities of {lean}`f` lie *on* the curve.
The points of {lean}`S` in {lean}`U` off the curve may be isolated singularities of any kind, and a
point of {lean}`S` outside {lean}`U` has winding number $`0` by null-homology, so nothing is assumed
of {lean}`f` there. -/
theorem hungerbuhlerWasem_residueTheorem {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (S : Finset ℂ) (γ : ℝ → ℂ) (a b : ℝ) (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ))
    (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U) (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b → MeromorphicAt f s)
    (hnull : IsNullHomologous γ a b U)
    (hA : ConditionAprime γ a b f S) (hB : ConditionB γ a b f) :
    HasCauchyPV γ a b f
      (2 * (Real.pi : ℂ) * Complex.I * (∑ s ∈ S, windingNumber γ a b s * residue f s)) := by
  classical
  have hγ := hγ_imm.isPiecewiseC1On.absolutelyContinuousOnInterval
  -- Split off the singular parts of `f` at the points of `S` in `U` off the curve.
  set T := S.filter fun s ↦ s ∈ U ∧ s ∉ γ '' uIcc a b
  obtain ⟨q, hq, hFd, hFm, hQ, hres⟩ :=
    hf.exists_sum_singularParts_off hU (T := T) (fun s ↦ by simp [T]) fun s hs _ ↦ hmero s hs
  have hQγ (t : ℝ) (ht : t ∈ uIcc a b) : AnalyticAt ℂ (fun z ↦ ∑ s ∈ T, q s z) (γ t) :=
    hQ _ ⟨t, ht, rfl⟩
  -- The theorem for meromorphic integrands applies to `f` minus those singular parts.
  have hF := hungerbuhlerWasem_residueTheorem_of_meromorphicAt hU S γ a b hγ_imm hclosed hγa hγU
    hFd hFm hnull (hA.sub_analyticAt fun t ht _ ↦ hQγ t ht) (hB.sub_analyticAt hQγ)
  -- Each singular part integrates along `γ` to its winding-weighted residue.
  have hsing := HasCauchyPV.sum fun s (hs : s ∈ T) ↦
    hasCauchyPV_of_analyticOnNhd_compl_singleton hγ hclosed (Finset.mem_filter.1 hs).2.2 (hq s hs)
  convert hF.add hsing using 1
  · funext z
    ring
  · simp only [smul_eq_mul] at hres
    rw [hres (windingNumber γ a b) fun s hs ↦ isNullHomologous_iff.mp hnull s hs, mul_add,
      Finset.mul_sum, Finset.mul_sum]

/-- *The Hungerbühler–Wasem theorem along a reparametrized immersion.* Let {lean}`Γ` satisfy the
hypotheses of {name}`hungerbuhlerWasem_residueTheorem` from {lean}`θ a` to {lean}`θ b`, in that
orientation, its interval hypotheses being on {lean}`Set.uIcc (θ a) (θ b)`, and let {lean}`θ` be
absolutely continuous and monotone or antitone on $`[a, b]`, $`a \le b`. Then the set-level Cauchy
principal value of {lean}`f` along $`\Gamma \circ \theta` on $`[a, b]` is
$`2\pi i \cdot \sum_{s \in S} n_s(\Gamma \circ \theta) \cdot \operatorname{Res}_s f`. The speed of
$`\Gamma \circ \theta` may vanish, also where the curve meets {lean}`S`. For $`\theta = id` it is
{name}`hungerbuhlerWasem_residueTheorem` with $`a \le b`. -/
theorem hungerbuhlerWasem_residueTheorem_comp {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (S : Finset ℂ) (Γ : ℝ → ℂ) {θ : ℝ → ℝ} {a b : ℝ}
    (hΓ_imm : IsPwC1ImmersionOn Γ (θ a) (θ b)) (hclosed : Γ (θ a) = Γ (θ b))
    (hΓa : Γ (θ a) ∉ (S : Set ℂ)) (hΓU : ∀ t ∈ Set.uIcc (θ a) (θ b), Γ t ∈ U)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ Γ '' Set.uIcc (θ a) (θ b) → MeromorphicAt f s)
    (hnull : IsNullHomologous Γ (θ a) (θ b) U)
    (hA : ConditionAprime Γ (θ a) (θ b) f S) (hB : ConditionB Γ (θ a) (θ b) f)
    (hθ : AbsolutelyContinuousOnInterval θ a b) (hab : a ≤ b)
    (horder : MonotoneOn θ (Icc a b) ∨ AntitoneOn θ (Icc a b)) :
    HasCauchyPV (Γ ∘ θ) a b f
      (2 * (Real.pi : ℂ) * Complex.I * (∑ s ∈ S, windingNumber (Γ ∘ θ) a b s * residue f s)) := by
  have hΓ := hΓ_imm.isPiecewiseC1On.absolutelyContinuousOnInterval
  simp only [hΓ.windingNumber_comp hθ hab horder]
  exact (hungerbuhlerWasem_residueTheorem hU S Γ _ _ hΓ_imm hclosed hΓa hΓU hf hmero hnull hA
    hB).comp hΓ hθ hab horder

/-- *The Hungerbühler–Wasem theorem for a curve that stops.* Let {lean}`γ` be a closed piecewise
$`C^1` curve on $`[a, b]`, $`a \le b`, with $`\operatorname{deriv}(\gamma, t) = 0` for only finitely
many $`t \in [a, b]`, among them every point where {lean}`γ` is not differentiable. At each such
$`t` let the unit tangent $`\|\gamma'\|^{-1} \cdot \gamma'` have a limit from the right if $`t < b`,
and from the left if $`a < t`, and let its arclength parametrization
{lean}`naturalParameterization γ (Icc a b) a` satisfy conditions (A′) and (B) on the length
interval. Under the other hypotheses of {name}`hungerbuhlerWasem_residueTheorem`, the set-level
Cauchy principal value of {lean}`f` along {lean}`γ` is
$`2\pi i \cdot \sum_{s \in S} n_s(\gamma) \cdot \operatorname{Res}_s f`. -/
theorem hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (S : Finset ℂ) (γ : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b)
    (hγ : IsPiecewiseC1On γ a b) (hZ : {t ∈ Icc a b | deriv γ t = 0}.Finite)
    (hright : ∀ t ∈ Ico a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] t) (𝓝 v))
    (hleft : ∀ t ∈ Ioc a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] t) (𝓝 v))
    (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ)) (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b → MeromorphicAt f s)
    (hnull : IsNullHomologous γ a b U)
    (hA : ConditionAprime (naturalParameterization γ (Icc a b) a) 0
      (eVariationOn γ (Icc a b)).toReal f S)
    (hB : ConditionB (naturalParameterization γ (Icc a b) a) 0
      (eVariationOn γ (Icc a b)).toReal f) :
    HasCauchyPV γ a b f
      (2 * (Real.pi : ℂ) * Complex.I * (∑ s ∈ S, windingNumber γ a b s * residue f s)) := by
  -- The arclength parametrization `Γ` is a piecewise `C¹` immersion
  -- (`IsPiecewiseC1On.isPwC1ImmersionOn_naturalParameterization`), and `γ` is `Γ` composed with
  -- the cumulative variation `θ`, so `hungerbuhlerWasem_residueTheorem_comp` applies.
  have hAC := hγ.absolutelyContinuousOnInterval
  obtain ⟨hθa, hθb, hθ, hθm, hfactor⟩ := hAC.arclength_factorization hab
  set Γ := naturalParameterization γ (Icc a b) a
  set θ := variationOnFromTo γ (Icc a b) a
  have himage : Γ '' uIcc (θ a) (θ b) = γ '' uIcc a b := by
    rw [hθa, hθb]
    exact hγ.boundedVariationOn_Icc.image_naturalParameterization_uIcc hγ.continuousOn_Icc hab
  have h := hungerbuhlerWasem_residueTheorem_comp hU S Γ (θ := θ)
    (by rw [hθa, hθb]; exact hγ.isPwC1ImmersionOn_naturalParameterization hZ hright hleft)
    ((hfactor left_mem_uIcc).symm.trans (hclosed.trans (hfactor right_mem_uIcc)))
    (by simpa only [hfactor left_mem_uIcc, Function.comp_apply] using hγa)
    (fun t ht ↦ by
      obtain ⟨u, hu, hut⟩ := himage ▸ mem_image_of_mem Γ ht
      exact hut ▸ hγU u hu)
    hf (by rw [himage]; exact hmero)
    (isNullHomologous_iff.2 fun z hz ↦ by
      rw [hθa, hθb, hAC.windingNumber_naturalParameterization hab]
      exact isNullHomologous_iff.1 hnull z hz)
    (by rw [hθa, hθb]; exact hA) (by rw [hθa, hθb]; exact hB) hθ hab
    (.inl (uIcc_of_le hab ▸ hθm))
  have hfactor' : EqOn (Γ ∘ θ) γ (uIoo a b) := fun t ht ↦ (hfactor (uIoo_subset_uIcc_self ht)).symm
  simp only [windingNumber_congr_curve hfactor'] at h
  exact h.congr_curve hfactor'

/-- *Half-residue: the winding-$`\tfrac{1}{2}` on-cycle case of HW Thm 3.3* — the $`S = \{s\}`
specialisation: when the generalized winding number of the closed, null-homologous immersion about
the on-cycle singularity {lean}`s` is $`\tfrac{1}{2}`, the principal value is
$`\pi i \cdot \operatorname{Res}_s f`. (Then $`s \in U` automatically, since the winding number
about a point outside {lean}`U` vanishes, so meromorphy is only asked of {lean}`f` at {lean}`s` when
$`s \in U`.) -/
theorem hasCauchyPV_half_residue {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (γ : ℝ → ℂ)
    (a b : ℝ) (s : ℂ) (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hclosed : γ a = γ b) (hγa : γ a ≠ s)
    (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U) (hf : DifferentiableOn ℂ f (U \ {s}))
    (hmero : s ∈ U → MeromorphicAt f s) (hnull : IsNullHomologous γ a b U)
    (hA : ConditionAprime γ a b f {s}) (hB : ConditionB γ a b f)
    (hwind : windingNumber γ a b s = 1 / 2) :
    HasCauchyPV γ a b f ((Real.pi : ℂ) * Complex.I * residue f s) := by
  have hsU : s ∈ U := by
    by_contra h
    rw [isNullHomologous_iff.mp hnull s h] at hwind
    norm_num at hwind
  have h := hungerbuhlerWasem_residueTheorem hU {s} γ a b hγ_imm hclosed
    (by simpa using hγa) hγU (by simpa using hf)
    (fun s' hs' _ => (Finset.mem_singleton.mp hs') ▸ hmero hsU) hnull hA hB
  rw [Finset.sum_singleton, hwind] at h
  rw [show (Real.pi : ℂ) * Complex.I * residue f s
    = 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 * residue f s) by ring]
  exact h

/-! ### The simple-pole form

When every prescribed singularity on the curve is at worst a simple pole, conditions (A′) and (B)
hold automatically — first-order flatness is every immersion's geometry, and the sector condition
only constrains poles of order $`> 1`. This is HW's own base regime (Thm 3.3's unconditional
case, "$`C` only contains singularities of $`f` which are poles of order $`1`"), and the form
the argument principle and the valence formula need: a logarithmic derivative has only
simple poles. -/

/-- *Condition (A′) is automatic at simple poles.* The only pole order the interior clause can
meet is $`1`, discharged by the first-order flatness of the immersion, and the basepoint
{lean}`γ (min a b)` is off the singularities.

The curve need not be closed: {name}`ConditionAprime` constrains the basepoint {lean}`γ (min a b)`,
so {lean}`hymin` is the whole premise the proof consumes. A closed contour supplies it from
{lean}`γ a = γ b` together with {lean}`γ a ∉ S`, which is what
{forward}`hungerbuhlerWasem_residueTheorem_of_simple_poles` does at its call site.

This is an instantiation lemma for {name}`TauCeti.Contour.ConditionAprime`: it exhibits a hypothesis
set a caller can actually supply — a piecewise-$`C^1` immersion whose basepoint lies off {lean}`S`,
with {lean}`f` having at worst simple poles on the curve — under which the condition holds. Where an
interior crossing occurs the flatness clause is met with content rather than by vacuity: the pole
order there is forced to $`1` and {name}`IsPwC1ImmersionOn.flatOfOrder_one` supplies the first-order
flatness. On a curve with no interior crossing the clause holds because there is nothing to
discharge. -/
theorem conditionAprime_of_simple_poles {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    {S : Finset ℂ} (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hymin : γ (min a b) ∉ (S : Set ℂ))
    (h_simple : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b →
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s) :
    ConditionAprime γ a b f S := by
  refine ⟨fun s _ => hγ_imm.finite_crossings, fun t₀ ht₀ hmem n hn h_ord => ?_, fun hmem => ?_⟩
  · have h_le := h_simple _ hmem
      ⟨t₀, by rw [← Set.Icc_min_max]; exact Set.Ioo_subset_Icc_self ht₀, rfl⟩
    rw [h_ord] at h_le
    have h_n : n = 1 := by
      have : (-1 : ℤ) ≤ -(n : ℤ) := by exact_mod_cast h_le
      omega
    subst h_n
    exact hγ_imm.flatOfOrder_one ht₀
  · exact absurd hmem hymin

/-- *Condition (B) is automatic when the only poles on the curve are simple.* Both clauses
require an on-curve pole of order greater than one.

The companion instantiation lemma to {name}`conditionAprime_of_simple_poles`: together the two
discharge both regularity hypotheses of HW Thm 3.3 from the same simple-pole hypothesis, which
is what makes {forward}`hungerbuhlerWasem_residueTheorem_of_simple_poles` unconditional. -/
theorem conditionB_of_simple_poles {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ}
    {U : Set ℂ} {S : Finset ℂ} (hU : IsOpen U) (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (h_simple : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b →
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s) :
    ConditionB γ a b f := by
  have h_ge (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f (γ t) :=
    hf.neg_one_le_meromorphicOrderAt hU S.finite_toSet.isClosed (hγU t ht)
      fun hs ↦ h_simple _ hs ⟨t, ht, rfl⟩
  refine ⟨fun t₀ ht₀ h_lt => absurd h_lt (not_lt.mpr
      (h_ge t₀ (by rw [← Set.Icc_min_max]; exact Set.Ioo_subset_Icc_self ht₀))),
    fun h_lt => absurd h_lt (not_lt.mpr (h_ge (min a b)
      (by rw [← Set.Icc_min_max]; exact Set.left_mem_Icc.mpr min_le_max)))⟩

/-- *The generalized residue theorem for simple poles* — HW Thm 3.3's unconditional regime: when
every prescribed singularity on the curve is at worst a simple pole of {lean}`f`
($`\operatorname{meromorphicOrderAt}(f, s) \ge -1`), conditions (A′) and (B) hold automatically, and
the principal value is the winding-weighted residue sum with no regularity hypotheses beyond the
immersion. The points of {lean}`S` in {lean}`U` off the curve may be isolated singularities of any
kind, and a point of {lean}`S` outside {lean}`U` has winding number $`0` by null-homology and
contributes nothing. The form the argument principle and the valence formula need. -/
theorem hungerbuhlerWasem_residueTheorem_of_simple_poles {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (S : Finset ℂ) (γ : ℝ → ℂ) (a b : ℝ) (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ))
    (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U) (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b → MeromorphicAt f s)
    (hnull : IsNullHomologous γ a b U)
    (h_simple : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b →
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s) :
    HasCauchyPV γ a b f
      (2 * (Real.pi : ℂ) * Complex.I * (∑ s ∈ S, windingNumber γ a b s * residue f s)) :=
  hungerbuhlerWasem_residueTheorem hU S γ a b hγ_imm hclosed hγa hγU hf hmero hnull
    (conditionAprime_of_simple_poles hγ_imm
      (by rcases le_total a b with h | h
          · rwa [min_eq_left h]
          · rwa [min_eq_right h, ← hclosed]) h_simple)
    (conditionB_of_simple_poles hU hγU hf h_simple)

/-- Along the arclength parametrization of a curve that stops, as in
{name}`hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On`, *condition (A′) is automatic* when
every prescribed singularity on the curve is at worst a simple pole of {lean}`f` and the basepoint
is not one of them: the parametrization is an immersion
({name}`IsPiecewiseC1On.isPwC1ImmersionOn_naturalParameterization`), with the trace of {lean}`γ`. -/
theorem _root_.TauCeti.IsPiecewiseC1On.conditionAprime_naturalParameterization_of_simple_poles
    {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {S : Finset ℂ} (hγ : IsPiecewiseC1On γ a b) (hab : a ≤ b)
    (hZ : {t ∈ Icc a b | deriv γ t = 0}.Finite)
    (hright : ∀ t ∈ Ico a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] t) (𝓝 v))
    (hleft : ∀ t ∈ Ioc a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] t) (𝓝 v))
    (hγa : γ a ∉ (S : Set ℂ))
    (h_simple : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b →
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s) :
    ConditionAprime (naturalParameterization γ (Icc a b) a) 0
      (eVariationOn γ (Icc a b)).toReal f S := by
  have hBV := hγ.boundedVariationOn_Icc
  refine conditionAprime_of_simple_poles (hγ.isPwC1ImmersionOn_naturalParameterization hZ hright
    hleft) (by rwa [min_eq_left ENNReal.toReal_nonneg,
      hBV.locallyBoundedVariationOn.naturalParameterization_zero (left_mem_Icc.2 hab)]) ?_
  rwa [hBV.image_naturalParameterization_uIcc hγ.continuousOn_Icc hab]

/-- Along the arclength parametrization of a continuous curve {lean}`γ` in {lean}`U` of bounded
variation on $`[a, b]`, *condition (B) is automatic* for {lean}`f` holomorphic on $`U \setminus S`
when every prescribed singularity on the curve is at worst a simple pole: the parametrization has
the trace of {lean}`γ`. -/
theorem _root_.BoundedVariationOn.conditionB_naturalParameterization_of_simple_poles
    {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {U : Set ℂ} {S : Finset ℂ}
    (hγ : BoundedVariationOn γ (Icc a b)) (hcont : ContinuousOn γ (Icc a b)) (hab : a ≤ b)
    (hU : IsOpen U) (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (h_simple : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b →
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s) :
    ConditionB (naturalParameterization γ (Icc a b) a) 0 (eVariationOn γ (Icc a b)).toReal f := by
  have himage := hγ.image_naturalParameterization_uIcc hcont hab
  refine conditionB_of_simple_poles hU (fun u hu ↦ ?_) hf (himage ▸ h_simple)
  obtain ⟨t, ht, htu⟩ := himage ▸ mem_image_of_mem _ hu
  exact htu ▸ hγU t ht

/-- *The generalized residue theorem for simple poles along a curve that stops*: for {lean}`γ` as in
{name}`hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On`, when every prescribed singularity on
the curve is at worst a simple pole of {lean}`f`, conditions (A′) and (B) hold automatically along
the arclength parametrization, and the principal value is the winding-weighted residue sum with no
regularity hypotheses beyond the one-sided limits of the unit tangent where {lean}`γ` stops. -/
theorem hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On_of_simple_poles {f : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (S : Finset ℂ) (γ : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b)
    (hγ : IsPiecewiseC1On γ a b) (hZ : {t ∈ Icc a b | deriv γ t = 0}.Finite)
    (hright : ∀ t ∈ Ico a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] t) (𝓝 v))
    (hleft : ∀ t ∈ Ioc a b, deriv γ t = 0 →
      ∃ v, Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] t) (𝓝 v))
    (hclosed : γ a = γ b) (hγa : γ a ∉ (S : Set ℂ)) (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hmero : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b → MeromorphicAt f s)
    (hnull : IsNullHomologous γ a b U)
    (h_simple : ∀ s ∈ S, s ∈ γ '' Set.uIcc a b →
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s) :
    HasCauchyPV γ a b f
      (2 * (Real.pi : ℂ) * Complex.I * (∑ s ∈ S, windingNumber γ a b s * residue f s)) :=
  hungerbuhlerWasem_residueTheorem_of_isPiecewiseC1On hU S γ hab hγ hZ hright hleft hclosed hγa
    hγU hf hmero hnull
    (hγ.conditionAprime_naturalParameterization_of_simple_poles hab hZ hright hleft hγa h_simple)
    (hγ.boundedVariationOn_Icc.conditionB_naturalParameterization_of_simple_poles
      hγ.continuousOn_Icc hab hU hγU hf h_simple)

/-- *The half-residue theorem at a simple pole*: the $`S = \{s\}`, winding-$`\tfrac{1}{2}`
specialization of {name}`hungerbuhlerWasem_residueTheorem_of_simple_poles`, with conditions (A′) and
(B) discharged automatically. Since {lean}`f` is differentiable on {lean}`U \ {s}`, the point
{lean}`s`, at worst a simple pole, is the only singularity of {lean}`f` in {lean}`U`, and the
principal value is $`\pi i \cdot \operatorname{Res}_s f`, for example when {lean}`γ` is the boundary
of a half-disc and {lean}`s` an interior point of its diameter. With several singularities, such as
the poles of a logarithmic derivative in the argument principle or the valence formula, use
{name}`hungerbuhlerWasem_residueTheorem_of_simple_poles`, where each pole with winding number
$`\tfrac{1}{2}` contributes the summand $`\pi i \cdot \operatorname{Res}_s f`. -/
theorem hasCauchyPV_half_residue_of_simple_pole {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (γ : ℝ → ℂ) (a b : ℝ) (s : ℂ) (hγ_imm : IsPwC1ImmersionOn γ a b)
    (hclosed : γ a = γ b) (hγa : γ a ≠ s)
    (hγU : ∀ t ∈ Set.uIcc a b, γ t ∈ U) (hf : DifferentiableOn ℂ f (U \ {s}))
    (hmero : s ∈ U → MeromorphicAt f s) (hnull : IsNullHomologous γ a b U)
    (h_simple : s ∈ U → ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s)
    (hwind : windingNumber γ a b s = 1 / 2) :
    HasCauchyPV γ a b f ((Real.pi : ℂ) * Complex.I * residue f s) := by
  have htrace : ∀ z ∈ ({s} : Finset ℂ), z ∈ γ '' Set.uIcc a b →
      ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z := by
    intro z hz hmem
    obtain rfl : z = s := Finset.mem_singleton.mp hz
    obtain ⟨t, ht, hts⟩ := hmem
    exact h_simple (hts ▸ hγU t ht)
  exact hasCauchyPV_half_residue hU γ a b s hγ_imm hclosed hγa hγU hf hmero hnull
    (conditionAprime_of_simple_poles hγ_imm
      (by rcases le_total a b with h | h
          · simpa [min_eq_left h] using hγa
          · simpa [min_eq_right h, ← hclosed] using hγa) htrace)
    (conditionB_of_simple_poles hU hγU (S := {s}) (by simpa using hf) htrace)
    hwind

end TauCeti.Contour

end
