/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import scripts.DocRoles

set_option doc.verso true

/-!
# Entropy-conservative and entropy-stable numerical fluxes

For a system of conservation laws $`\partial_t u + \partial_x f(u) = 0` with states in a real inner
product space $`V`, an entropy $`\eta` with entropy variable $`w = \nabla\eta` and entropy flux
$`q`, the entropy flux potential is $`\psi(u) = \langle w(u), f(u)\rangle - q(u)`. A two-point
numerical flux $`g` is _entropy conservative_ if
$`\langle w(b) - w(a), g(a, b)\rangle = \psi(b) - \psi(a)` for all states and _entropy stable_ if
$`\le` holds. Tadmor's numerical entropy flux is
$`G(a, b) = \tfrac12\langle w(a) + w(b), g(a, b)\rangle - \tfrac12(\psi(a) + \psi(b))`.

## Main definitions

* {forward}`TauCeti.entropyFluxPotential` applied to $`w`, $`f` and $`qf`: the potential
  $`\psi = \langle w, f\rangle - q`.
* {forward}`TauCeti.tadmorEntropyFlux` applied to $`w`, $`f`, $`qf` and $`g`: Tadmor's numerical
  entropy flux.
* {forward}`TauCeti.entropyConservativeFlux` applied to $`w`, $`f` and $`qf`: the scalar flux
  $`(\psi b - \psi a) / (w b - w a)`, and $`f(a)` on the diagonal.

## Main results

* {forward}`TauCeti.tadmorEntropyFlux_sub_sub_inner`: the three-point identity
  $`G(b, c) - G(a, b) - \langle w(b), g(b, c) - g(a, b)\rangle = (D(a, b) + D(b, c)) / 2`, where
  $`D(a, b) = \langle w(b) - w(a), g(a, b)\rangle - (\psi(b) - \psi(a))` is the entropy defect at an
  interface.
* {forward}`TauCeti.inner_sub_sub_entropyFluxPotential_eq_add`: for a consistent flux $`g` and a
  numerical entropy flux $`G` consistent with $`q`, the interface defect $`D(a, b)` is the sum of
  the cell defects of $`G` at $`(a, b, b)` and $`(a, a, b)`.
* {forward}`TauCeti.entropyConservative_iff`, {forward}`TauCeti.entropyStable_iff`: a consistent
  flux is entropy conservative (stable) exactly when some numerical entropy flux consistent with
  $`q` satisfies the cell entropy equality (inequality).
* {forward}`TauCeti.hasDerivAt_entropy_le`: the semi-discrete cell entropy inequality along a
  solution of the conservative semi-discrete scheme with an entropy-stable flux.
* {forward}`TauCeti.hasDerivAt_entropyFluxPotential_real`: for a scalar law with $`q' = w f'`, the
  potential has derivative $`\psi' = f w'`.
* {forward}`TauCeti.sub_mul_entropyConservativeFlux`: the scalar flux $`g^*` is entropy conservative
  where $`w` separates points.
* {forward}`TauCeti.continuousOn_entropyConservativeFlux`,
  {forward}`TauCeti.entropyConservativeFlux_eq_integral`,
  {forward}`TauCeti.eq_entropyConservativeFlux_of_sub_mul_eq`: continuity of $`g^*` on
  {forward_lean}`I ×ˢ I`, the weighted-average formula
  $`g^*(a, b) = \left(\int_a^b f w'\right) / (w(b) - w(a))`, and uniqueness of $`g^*` among
  entropy-conservative values where $`w a \ne w b`.
* {forward}`TauCeti.entropyConservativeFlux_spec`: for a scalar law with entropy $`\eta` such that
  $`\eta'' > 0` on a convex set $`I`, $`f` is differentiable on $`I` and $`q' = \eta' f'` on $`I`,
  the flux $`(\psi b - \psi a) / (w b - w a)` with $`w = \eta'` is continuous on
  {forward_lean}`I ×ˢ I`, equals the $`\eta''`-weighted average of $`f`, and is the only
  entropy-conservative flux on $`I` off the diagonal.

## References

* E. Tadmor, *Entropy stability theory for difference approximations of nonlinear conservation
  laws and related time-dependent problems*, Acta Numerica 12 (2003), 451–512: (3.9)–(3.11) and
  Theorem 3.1 (pp. 463–464), (4.4) (p. 465) and Example 4.2 (p. 466).
* The scalar core of the cell entropy inequality is adapted from B. Braams, lean-NASC
  (https://github.com/bjbraams/lean-NASC), file NASC/ConservationLaws/Basic.lean, from its
  theorem on the Tadmor cell entropy inequality.
-/

public section

open Set
open scoped InnerProductSpace

namespace TauCeti

section Tadmor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The entropy flux potential $`\psi(u) = \langle w(u), f(u)\rangle - q(u)` of an entropy variable
{lean}`w`. -/
def entropyFluxPotential (w f : V → V) (qf : V → ℝ) (u : V) : ℝ := ⟪w u, f u⟫_ℝ - qf u

/-- Unfolds {name}`entropyFluxPotential`. -/
theorem entropyFluxPotential_def (w f : V → V) (qf : V → ℝ) (u : V) :
    entropyFluxPotential w f qf u = ⟪w u, f u⟫_ℝ - qf u := (rfl)

/-- Tadmor's numerical entropy flux
$`\tfrac12\langle w(a) + w(b), g(a, b)\rangle - \tfrac12(\psi(a) + \psi(b))`. -/
noncomputable def tadmorEntropyFlux (w f : V → V) (qf : V → ℝ) (g : V → V → V) (a b : V) : ℝ :=
  ⟪w a + w b, g a b⟫_ℝ / 2 -
    (entropyFluxPotential w f qf a + entropyFluxPotential w f qf b) / 2

/-- Unfolds {name}`tadmorEntropyFlux`. -/
theorem tadmorEntropyFlux_def (w f : V → V) (qf : V → ℝ) (g : V → V → V) (a b : V) :
    tadmorEntropyFlux w f qf g a b = ⟪w a + w b, g a b⟫_ℝ / 2 -
      (entropyFluxPotential w f qf a + entropyFluxPotential w f qf b) / 2 := (rfl)

/-- Tadmor's numerical entropy flux of a consistent flux is consistent with the entropy flux. -/
theorem tadmorEntropyFlux_self (w f : V → V) (qf : V → ℝ) {g : V → V → V}
    (hg : ∀ u, g u u = f u) (u : V) : tadmorEntropyFlux w f qf g u u = qf u := by
  simp only [tadmorEntropyFlux_def, entropyFluxPotential_def, hg, inner_add_left]
  ring

/-- *The three-point identity for Tadmor's flux.* The cell entropy defect
$`G(b, c) - G(a, b) - \langle w(b), g(b, c) - g(a, b)\rangle` is half the sum of the interface
defects $`\langle w(b) - w(a), g(a, b)\rangle - (\psi(b) - \psi(a))` and
$`\langle w(c) - w(b), g(b, c)\rangle - (\psi(c) - \psi(b))`. -/
theorem tadmorEntropyFlux_sub_sub_inner (w f : V → V) (qf : V → ℝ) (g : V → V → V) (a b c : V) :
    tadmorEntropyFlux w f qf g b c - tadmorEntropyFlux w f qf g a b - ⟪w b, g b c - g a b⟫_ℝ =
      ((⟪w b - w a, g a b⟫_ℝ - (entropyFluxPotential w f qf b - entropyFluxPotential w f qf a)) +
        (⟪w c - w b, g b c⟫_ℝ -
          (entropyFluxPotential w f qf c - entropyFluxPotential w f qf b))) / 2 := by
  simp only [tadmorEntropyFlux_def, inner_add_left, inner_sub_left, inner_sub_right]
  ring

/-- *The interface defect as a sum of cell defects.* If {lean}`g` is consistent with {lean}`f` and
{lean}`G` is consistent with $`q`, then the interface defect
$`\langle w(b) - w(a), g(a, b)\rangle - (\psi(b) - \psi(a))` is the sum of the cell defects
$`G(c, d) - G(b, c) - \langle w(c), g(c, d) - g(b, c)\rangle` at $`(a, b, b)` and at $`(a, a, b)`.
-/
theorem inner_sub_sub_entropyFluxPotential_eq_add (w f : V → V) (qf : V → ℝ) {g : V → V → V}
    {G : V → V → ℝ} (hG : ∀ u, G u u = qf u) (hg : ∀ u, g u u = f u) (a b : V) :
    ⟪w b - w a, g a b⟫_ℝ - (entropyFluxPotential w f qf b - entropyFluxPotential w f qf a) =
      (G b b - G a b - ⟪w b, g b b - g a b⟫_ℝ) + (G a b - G a a - ⟪w a, g a b - g a a⟫_ℝ) := by
  simp only [hG, hg, inner_sub_left, inner_sub_right, entropyFluxPotential_def]
  ring

/-- *Entropy-conservative fluxes* (Tadmor, Theorem 3.1). A consistent two-point flux satisfies
$`\langle w(b) - w(a), g(a, b)\rangle = \psi(b) - \psi(a)` for all states exactly when the
semi-discrete scheme has a cell entropy equality with some consistent numerical entropy flux. -/
theorem entropyConservative_iff (w f : V → V) (qf : V → ℝ) (g : V → V → V)
    (hg : ∀ u, g u u = f u) :
    (∀ a b, ⟪w b - w a, g a b⟫_ℝ = entropyFluxPotential w f qf b - entropyFluxPotential w f qf a) ↔
      ∃ G : V → V → ℝ, (∀ u, G u u = qf u) ∧ ∀ a b c, G b c - G a b = ⟪w b, g b c - g a b⟫_ℝ := by
  constructor
  · refine fun h ↦ ⟨tadmorEntropyFlux w f qf g, tadmorEntropyFlux_self w f qf hg, fun a b c ↦ ?_⟩
    linarith [tadmorEntropyFlux_sub_sub_inner w f qf g a b c, h a b, h b c]
  · rintro ⟨G, hG, hcell⟩ a b
    linarith [inner_sub_sub_entropyFluxPotential_eq_add w f qf hG hg a b, hcell a b b,
      hcell a a b]

/-- *Entropy-stable fluxes* (Tadmor, Theorem 3.1, the entropy-stable case). A consistent two-point
flux satisfies $`\langle w(b) - w(a), g(a, b)\rangle \le \psi(b) - \psi(a)` for all states exactly
when the semi-discrete scheme has a cell entropy inequality with some consistent numerical entropy
flux. -/
theorem entropyStable_iff (w f : V → V) (qf : V → ℝ) (g : V → V → V) (hg : ∀ u, g u u = f u) :
    (∀ a b, ⟪w b - w a, g a b⟫_ℝ ≤ entropyFluxPotential w f qf b - entropyFluxPotential w f qf a) ↔
      ∃ G : V → V → ℝ, (∀ u, G u u = qf u) ∧ ∀ a b c, G b c - G a b ≤ ⟪w b, g b c - g a b⟫_ℝ := by
  constructor
  · refine fun h ↦ ⟨tadmorEntropyFlux w f qf g, tadmorEntropyFlux_self w f qf hg, fun a b c ↦ ?_⟩
    linarith [tadmorEntropyFlux_sub_sub_inner w f qf g a b c, h a b, h b c]
  · rintro ⟨G, hG, hcell⟩ a b
    linarith [inner_sub_sub_entropyFluxPotential_eq_add w f qf hG hg a b, hcell a b b,
      hcell a a b]

/-- *The semi-discrete entropy inequality* (Tadmor, (3.9) and Theorem 3.1). Along a solution of
$`u_j' = -(g(u_j, u_{j+1}) - g(u_{j-1}, u_j)) / \Delta x` with an entropy-stable flux, the entropy
{lean}`η` with gradient {lean}`w` satisfies
$`(\eta \circ u_j)' \le -(G_{j+1/2} - G_{j-1/2}) / \Delta x` with Tadmor's flux. Consistency of
{lean}`g` is not needed. -/
theorem hasDerivAt_entropy_le (η : V → ℝ) (w f : V → V) (qf : V → ℝ) (g : V → V → V)
    (hη : ∀ u, HasFDerivAt η (innerSL ℝ (w u)) u)
    (hstab : ∀ a b, ⟪w b - w a, g a b⟫_ℝ ≤
      entropyFluxPotential w f qf b - entropyFluxPotential w f qf a)
    {Δx : ℝ} (hΔx : 0 < Δx) (u : ℝ → ℤ → V)
    (hu : ∀ t j, HasDerivAt (fun s => u s j) (-(1 / Δx) • (g (u t j) (u t (j + 1)) -
      g (u t (j - 1)) (u t j))) t) (t : ℝ) (j : ℤ) :
    ∃ d, HasDerivAt (fun s => η (u s j)) d t ∧
      d ≤ -(tadmorEntropyFlux w f qf g (u t j) (u t (j + 1)) -
        tadmorEntropyFlux w f qf g (u t (j - 1)) (u t j)) / Δx := by
  refine ⟨_, (hη (u t j)).comp_hasDerivAt t (hu t j), ?_⟩
  have hcell := tadmorEntropyFlux_sub_sub_inner w f qf g (u t (j - 1)) (u t j) (u t (j + 1))
  have h1 := hstab (u t (j - 1)) (u t j)
  have h2 := hstab (u t j) (u t (j + 1))
  rw [innerSL_apply_apply, inner_smul_right, le_div_iff₀ hΔx]
  field_simp
  linarith

end Tadmor

/-! ### The scalar entropy-conservative flux -/

/-- The scalar entropy-conservative flux $`g\cdot(a, b) = (\psi(b) - \psi(a)) / (w(b) - w(a))`, and
{lean}`f a` on the diagonal. -/
noncomputable def entropyConservativeFlux (w f qf : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a = b then f a else
    (entropyFluxPotential (V := ℝ) w f qf b - entropyFluxPotential (V := ℝ) w f qf a) / (w b - w a)

/-- On the diagonal the scalar entropy-conservative flux is {lean}`f`. -/
@[simp]
theorem entropyConservativeFlux_self (w f qf : ℝ → ℝ) (a : ℝ) :
    entropyConservativeFlux w f qf a a = f a :=
  by simp [entropyConservativeFlux]

/-- Off the diagonal the scalar entropy-conservative flux is $`(\psi b - \psi a) / (w b - w a)`. -/
theorem entropyConservativeFlux_of_ne (w f qf : ℝ → ℝ) {a b : ℝ} (h : a ≠ b) :
    entropyConservativeFlux w f qf a b =
      (entropyFluxPotential (V := ℝ) w f qf b - entropyFluxPotential (V := ℝ) w f qf a) /
        (w b - w a) :=
  by simp [entropyConservativeFlux, h]

/-- *The scalar flux is entropy conservative.* If {lean}`w a ≠ w b` whenever $`a \ne b`, then
$`(w(b) - w(a))(g)\cdot(a, b) = \psi(b) - \psi(a)`. -/
theorem sub_mul_entropyConservativeFlux (w f qf : ℝ → ℝ) {a b : ℝ} (h : a ≠ b → w a ≠ w b) :
    (w b - w a) * entropyConservativeFlux w f qf a b =
      entropyFluxPotential (V := ℝ) w f qf b - entropyFluxPotential (V := ℝ) w f qf a := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rw [entropyConservativeFlux_of_ne w f qf hab,
      mul_div_cancel₀ _ (sub_ne_zero.mpr (h hab).symm)]

/-- The scalar entropy flux potential is $`w(u) \cdot f(u) - q(u)`. -/
theorem entropyFluxPotential_real (w f qf : ℝ → ℝ) (u : ℝ) :
    entropyFluxPotential (V := ℝ) w f qf u = w u * f u - qf u := by
  simp only [entropyFluxPotential_def, RCLike.inner_apply, conj_trivial, mul_comm]

/-- *The derivative of the scalar entropy flux potential.* If {lean}`w'` is the derivative of
{lean}`w`, {lean}`f` is differentiable and $`q' = w f'` at {lean}`u`, then $`\psi' = f w'` at
{lean}`u`. -/
theorem hasDerivAt_entropyFluxPotential_real {w f qf : ℝ → ℝ} {w' u : ℝ} (hw : HasDerivAt w w' u)
    (hf : DifferentiableAt ℝ f u) (hq : HasDerivAt qf (w u * deriv f u) u) :
    HasDerivAt (entropyFluxPotential (V := ℝ) w f qf) (f u * w') u := by
  rw [show entropyFluxPotential (V := ℝ) w f qf = fun u ↦ w u * f u - qf u from
    funext (entropyFluxPotential_real w f qf)]
  convert (hw.mul hf.hasDerivAt).sub hq using 1
  ring

/-- The scalar entropy-conservative flux is symmetric. -/
theorem entropyConservativeFlux_comm (w f qf : ℝ → ℝ) (a b : ℝ) :
    entropyConservativeFlux w f qf a b = entropyConservativeFlux w f qf b a := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  · rw [entropyConservativeFlux_of_ne w f qf hab, entropyConservativeFlux_of_ne w f qf hab.symm,
      ← neg_sub (w a), ← neg_sub (entropyFluxPotential _ _ _ a), neg_div_neg_eq]

/-- *The flux is a mean value of {lean}`f`.* If {lean}`w` has positive derivative {lean}`w'` on an
order-connected set {lean}`I`, and $`\psi' = f w'` on {lean}`I`, then for $`a, b \in I` the flux
$`g\cdot(a, b) = (\psi(b) - \psi(a)) / (w(b) - w(a))` is $`f \xi` for some $`\xi` between {lean}`a`
and {lean}`b` (Cauchy's mean value theorem). -/
theorem exists_mem_uIcc_entropyConservativeFlux_eq {w w' f qf : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hw : ∀ u ∈ I, HasDerivAt w (w' u) u) (hw' : ∀ u ∈ I, 0 < w' u)
    (hψ : ∀ u ∈ I, HasDerivAt (entropyFluxPotential (V := ℝ) w f qf) (f u * w' u) u)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ∃ ξ ∈ uIcc a b, entropyConservativeFlux w f qf a b = f ξ := by
  wlog hab : a ≤ b generalizing a b
  · obtain ⟨ξ, hξ, h⟩ := this hb ha (le_of_not_ge hab)
    exact ⟨ξ, uIcc_comm a b ▸ hξ, entropyConservativeFlux_comm w f qf a b ▸ h⟩
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨a, left_mem_uIcc, entropyConservativeFlux_self w f qf a⟩
  have hsub : Icc a b ⊆ I := hI.out ha hb
  have hmono : StrictMonoOn w I :=
    strictMonoOn_of_hasDerivAt_pos hI.convex hw fun x hx ↦ hw' x (interior_subset hx)
  obtain ⟨c, hc, hcw⟩ := exists_ratio_hasDerivAt_eq_ratio_slope w w' hab
    (fun x hx ↦ (hw x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hw x (hsub (Ioo_subset_Icc_self hx))) (entropyFluxPotential (V := ℝ) w f qf)
    (fun u ↦ f u * w' u) (fun x hx ↦ (hψ x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hψ x (hsub (Ioo_subset_Icc_self hx)))
  have hne : w b - w a ≠ 0 := (sub_pos.mpr (hmono ha hb hab)).ne'
  have hpos := hw' c (hsub (Ioo_subset_Icc_self hc))
  refine ⟨c, Icc_subset_uIcc (Ioo_subset_Icc_self hc), ?_⟩
  rw [entropyConservativeFlux_of_ne w f qf hab.ne, div_eq_iff hne]
  refine mul_right_cancel₀ hpos.ne' ?_
  linear_combination hcw

/-- *Continuity of the scalar flux.* If {lean}`w` has positive derivative {lean}`w'` on a convex set
{lean}`I`, $`\psi' = f w'` on {lean}`I` and {lean}`f` is continuous on {lean}`I`, then $`g^*` is
continuous on {lean}`I ×ˢ I`. -/
theorem continuousOn_entropyConservativeFlux {w w' f qf : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hw : ∀ u ∈ I, HasDerivAt w (w' u) u) (hw' : ∀ u ∈ I, 0 < w' u)
    (hψ : ∀ u ∈ I, HasDerivAt (entropyFluxPotential (V := ℝ) w f qf) (f u * w' u) u)
    (hf : ContinuousOn f I) :
    ContinuousOn (fun z : ℝ × ℝ => entropyConservativeFlux w f qf z.1 z.2) (I ×ˢ I) := by
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  rcases eq_or_ne a b with rfl | hab
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousWithinAt_iff.mp (hf a ha) ε hε
    refine ⟨δ, hδ, fun z hz hzd ↦ ?_⟩
    obtain ⟨ξ, hξ, heq⟩ :=
      exists_mem_uIcc_entropyConservativeFlux_eq hI.ordConnected hw hw' hψ hz.1 hz.2
    rw [Prod.dist_eq, max_lt_iff] at hzd
    have hball : uIcc z.1 z.2 ⊆ Metric.ball a δ :=
      (convex_ball a δ).ordConnected.uIcc_subset hzd.1 hzd.2
    dsimp only
    rw [heq, entropyConservativeFlux_self]
    exact hfδ (hI.ordConnected.uIcc_subset hz.1 hz.2 hξ) (hball hξ)
  · have hmono : StrictMonoOn w I :=
      strictMonoOn_of_hasDerivAt_pos hI hw fun x hx ↦ hw' x (interior_subset hx)
    have hne : w b - w a ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (hmono.injOn hb ha h).symm
    have hcont : ContinuousAt (fun z : ℝ × ℝ ↦ (entropyFluxPotential (V := ℝ) w f qf z.2 -
        entropyFluxPotential (V := ℝ) w f qf z.1) / (w z.2 - w z.1)) (a, b) :=
      (((hψ b hb).continuousAt.comp' continuous_snd.continuousAt).sub
        ((hψ a ha).continuousAt.comp' continuous_fst.continuousAt)).div
      (((hw b hb).continuousAt.comp' continuous_snd.continuousAt).sub
        ((hw a ha).continuousAt.comp' continuous_fst.continuousAt)) hne
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hab] with z hz
    exact (entropyConservativeFlux_of_ne w f qf hz).symm

/-- *The scalar flux as a weighted average.* If {lean}`w` has nonnegative derivative {lean}`w'` on a
convex set {lean}`I`, $`\psi' = f w'` on {lean}`I` and {lean}`f` is continuous on {lean}`I`, then
for distinct $`a, b \in I` the flux is $`g^*(a, b) = \left(\int_a^b f w'\right) / (w(b) - w(a))`. -/
theorem entropyConservativeFlux_eq_integral {w w' f qf : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hw : ∀ u ∈ I, HasDerivAt w (w' u) u) (hw' : ∀ u ∈ I, 0 ≤ w' u)
    (hψ : ∀ u ∈ I, HasDerivAt (entropyFluxPotential (V := ℝ) w f qf) (f u * w' u) u)
    (hf : ContinuousOn f I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) :
    entropyConservativeFlux w f qf a b = (∫ u in a..b, f u * w' u) / (w b - w a) := by
  have hsub : uIcc a b ⊆ I := hI.ordConnected.uIcc_subset ha hb
  have hsub' : Icc (min a b) (max a b) ⊆ I := by rw [Icc_min_max]; exact hsub
  have hint' : MeasureTheory.IntegrableOn w' (uIcc a b) := by
    rw [← Icc_min_max, integrableOn_Icc_iff_integrableOn_Ioc]
    exact intervalIntegral.integrableOn_deriv_of_nonneg
      (fun x hx ↦ (hw x (hsub' hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hw x (hsub' (Ioo_subset_Icc_self hx)))
      fun x hx ↦ hw' x (hsub' (Ioo_subset_Icc_self hx))
  have hint : IntervalIntegrable (fun u ↦ f u * w' u) MeasureTheory.volume a b :=
    (intervalIntegrable_iff' (μ := MeasureTheory.volume)).mpr
      (hint'.continuousOn_mul (hf.mono hsub) isCompact_uIcc)
  rw [entropyConservativeFlux_of_ne w f qf hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hψ x (hsub hx)) hint]

/-- *Uniqueness of the scalar entropy-conservative flux.* If {lean}`w a ≠ w b` and
$`(w b - w a) c = \psi b - \psi a`, then $`c = g\cdot(a, b)`. -/
theorem eq_entropyConservativeFlux_of_sub_mul_eq (w f qf : ℝ → ℝ) {a b c : ℝ} (hw : w a ≠ w b)
    (h : (w b - w a) * c =
      entropyFluxPotential (V := ℝ) w f qf b - entropyFluxPotential (V := ℝ) w f qf a) :
    c = entropyConservativeFlux w f qf a b := by
  rw [entropyConservativeFlux_of_ne w f qf (ne_of_apply_ne w hw),
    eq_div_iff (sub_ne_zero.mpr hw.symm), mul_comm, h]

/-- *The scalar entropy-conservative flux* (Tadmor, (4.4) and Example 4.2). On an interval {lean}`I`
where $`\eta'` has positive derivative $`\eta''`, {lean}`f` is differentiable and $`q' = \eta' f'`,
the flux $`g^*` (with $`w = \eta'`) is continuous on {lean}`I ×ˢ I`, off the diagonal it is the
$`\eta''`-weighted average $`\left(\int_a^b f \eta''\right) / (w(b) - w(a))`, and any two-point flux
satisfying the entropy-conservation identity $`(w b - w a) g a b = \psi b - \psi a` on {lean}`I`
agrees with $`g^*` off the diagonal. The positivity of $`\eta''` forces $`\eta'` to be
differentiable on {lean}`I`, and it makes $`\eta''` integrable on compact subintervals. -/
theorem entropyConservativeFlux_spec {η f qf : ℝ → ℝ} {I : Set ℝ}
    (hIc : Convex ℝ I) (hη2 : ∀ u ∈ I, 0 < deriv (deriv η) u)
    (hf : ∀ u ∈ I, DifferentiableAt ℝ f u)
    (hq : ∀ u ∈ I, HasDerivAt qf (deriv η u * deriv f u) u) :
    ContinuousOn (fun z : ℝ × ℝ => entropyConservativeFlux (deriv η) f qf z.1 z.2) (I ×ˢ I) ∧
    (∀ a ∈ I, ∀ b ∈ I, a ≠ b → entropyConservativeFlux (deriv η) f qf a b =
      (∫ u in a..b, f u * deriv (deriv η) u) / (deriv η b - deriv η a)) ∧
    ∀ g : ℝ → ℝ → ℝ, (∀ a ∈ I, ∀ b ∈ I, (deriv η b - deriv η a) * g a b =
        entropyFluxPotential (V := ℝ) (deriv η) f qf b -
          entropyFluxPotential (V := ℝ) (deriv η) f qf a) →
      ∀ a ∈ I, ∀ b ∈ I, a ≠ b → g a b = entropyConservativeFlux (deriv η) f qf a b := by
  set w := deriv η
  have hw (u : ℝ) (hu : u ∈ I) : HasDerivAt w (deriv w u) u :=
    (differentiableAt_of_deriv_ne_zero (hη2 u hu).ne').hasDerivAt
  have hψ (u : ℝ) (hu : u ∈ I) :
      HasDerivAt (entropyFluxPotential (V := ℝ) w f qf) (f u * deriv w u) u :=
    hasDerivAt_entropyFluxPotential_real (hw u hu) (hf u hu) (hq u hu)
  have hfc : ContinuousOn f I := fun u hu ↦ (hf u hu).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn w I :=
    strictMonoOn_of_hasDerivAt_pos hIc hw fun x hx ↦ hη2 x (interior_subset hx)
  exact ⟨continuousOn_entropyConservativeFlux hIc hw hη2 hψ hfc,
    fun a ha b hb hab ↦
      entropyConservativeFlux_eq_integral hIc hw (fun u hu ↦ (hη2 u hu).le) hψ hfc ha hb hab,
    fun g hg a ha b hb hab ↦ eq_entropyConservativeFlux_of_sub_mul_eq w f qf
      (fun h ↦ hab (hmono.injOn ha hb h)) (hg a ha b hb)⟩

end TauCeti
