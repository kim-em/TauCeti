/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.SliceMoment
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Topology.Discrete
import scripts.DocRoles

set_option doc.verso true

/-!
# The transverse flux of the cutoff current in a tube

Let $`(a, \alpha)` be an abelian Higgs pair on a product $`E \times \mathbb{C}`, with $`a = i b`,
thought of as a tubular neighbourhood of a pseudoholomorphic curve with base coordinate $`z \in E`
and complex normal coordinate $`w \in \mathbb{C}`, and let
$`\Theta = i F_a + d(\chi(|\alpha|^2) \tau)` be its cutoff current
({name}`TauCeti.SeibergWitten.cutoffCurrent`), for a cutoff $`\chi` vanishing near $`0` and equal to
$`1` on $`(c, \infty)`. In Taubes's passage from Seiberg–Witten solutions to pseudoholomorphic
curves, the zeros of $`\alpha` concentrate along the curve, so outside a tube $`\{\|w\| \le R\}` the
section $`\alpha` lies in the vacuum region $`|\alpha|^2 > c`. This file shows that $`\Theta` then
has *constant integer transverse flux*: it is a two-form supported in the tube whose normal slices
$`\mu_z = \Theta(z, w)(\partial_x, \partial_y) \, dx \, dy` ({name}`TauCeti.sliceMoment`) all have
the same total flux $`\int d\mu_z = 2\pi n`, where $`n \in \mathbb{Z}` is the winding number of
$`\alpha` around any normal circle $`\{z\} \times \{\|w\| = \rho\}` outside the tube.

* Outside the tube the cutoff current vanishes
  ({forward}`TauCeti.SeibergWitten.cutoffCurrent_eq_zero_of_notMem_closedBall`), since there
  $`\chi = 1` near $`|\alpha|^2`.
* Over every base point $`z` the flux $`\int d\mu_z` is the charge of the normal disc
  $`w \mapsto (z, w)` of any radius $`\rho \ge 0` with $`\rho > R`, which is $`2\pi` times the
  winding number of $`w \mapsto \alpha(z, w)` around its boundary circle
  ({forward}`TauCeti.SeibergWitten.exists_int_sliceMoment_cutoffCurrent_eq`, by
  {name}`TauCeti.SeibergWitten.exists_int_integral_cutoffCurrent_comp_closedBall`).
* The flux is continuous in $`z` and takes values in $`2\pi \mathbb{Z}`, so it is the same integer
  over the whole base
  ({forward}`TauCeti.SeibergWitten.exists_int_forall_sliceMoment_cutoffCurrent_eq`). No closedness
  of $`\Theta` is used for this, only the continuity of a $`C^2` section and a $`C^1` connection
  form. So a winding number $`m` around a single normal circle outside the tube fixes the flux
  $`2\pi m` over every base point
  ({forward}`TauCeti.SeibergWitten.sliceMoment_cutoffCurrent_eq_of_windingNumber_eq`).
* With the closedness of $`\Theta`, the pairing of the cutoff current with a form
  $`k \pi^*\beta + d\eta` on a two-dimensional base, for a compactly supported continuous base form
  $`\beta` and a compactly supported $`C^1` one-form $`\eta`, is topological,
  $`\int \Theta \wedge (k \pi^*\beta + d\eta) = 2\pi n k \int \beta`
  ({forward (full := TauCeti.SeibergWitten.exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst_add_extDeriv)}`exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst_add_extDeriv`).
  With $`\eta = 0` and a cutoff $`\varphi(w)` equal to one on the tube in place of $`k`, the pairing
  is $`2\pi n \int \beta`
  ({forward (full := TauCeti.SeibergWitten.exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst)}`exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst`).
  This is a model, on the flat product chart $`E \times \mathbb{C}` and with $`n` the winding number
  above, of the pairing of the cutoff current with a taming form; it does not by itself transport to
  a curved tube or identify $`n` with the degree of the curve.
* The normal dilation $`\Phi_a (z, W) = (z, a W)` carries the cutoff current of $`(b, \alpha)` to
  that of the dilated pair $`(\Phi_a^* b, \alpha \circ \Phi_a)`, whose slice moments are those of
  $`\Theta` with the weight rescaled by $`a^{-1}`
  ({forward}`TauCeti.SeibergWitten.sliceMoment_cutoffCurrent_comp_prodMap_smul`). So the dilated
  current has the same flux, and its moments $`M_k` are $`a^{-k}` times those of $`\Theta`.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Filter Set MeasureTheory
open scoped Topology Real

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {χ : ℝ → ℝ}
  {b : E × ℂ → (E × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} {α : E × ℂ → ℂ} {c R : ℝ}

/-- *The cutoff current vanishes outside the tube.* If $`\chi = 1` on $`(c, \infty)` with
$`c \ge 0`, and $`|\alpha(z, w)|^2 > c` whenever $`\|w\| > R`, then the cutoff current vanishes at
every point $`(z, w)` with {lean}`w` outside the closed disc of radius {lean}`R`. -/
theorem cutoffCurrent_eq_zero_of_notMem_closedBall (hc : 0 ≤ c) (hα : ContDiff ℝ 2 α)
    (hχc : EqOn χ 1 (Ioi c)) (hR : ∀ z w, R < ‖w‖ → c < normSq (α (z, w))) (z : E) {w : ℂ}
    (hw : w ∉ Metric.closedBall 0 R) : cutoffCurrent χ b α (z, w) = 0 := by
  by_contra h
  have hle := tsupport_cutoffCurrent_subset (b := b) hc hα hχc (subset_tsupport _ h)
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
  exact (hR z w hw).not_ge hle

/-- *The flux through a normal fibre is the winding number at its boundary.* Let {lean}`α` be a
$`C^2` section and {lean}`b` a $`C^1` connection form, let the cutoff {lean}`χ` be $`C^1`, vanish
near $`0` and equal $`1` on $`(c, \infty)`, and let $`|\alpha(z, w)|^2 > c` whenever $`\|w\| > R`.
Then for every radius $`\rho \ge 0` with $`\rho > R` the flux $`\int d\mu_z` of the cutoff current
through the normal fibre over {lean}`z` is $`2\pi n`, where the integer $`n` is the winding number
of $`\alpha(z, \cdot)` around the circle of radius {lean}`ρ`. -/
theorem exists_int_sliceMoment_cutoffCurrent_eq (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b)
    (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχc : EqOn χ 1 (Ioi c))
    (hR : ∀ z w, R < ‖w‖ → c < normSq (α (z, w))) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : R < ρ) (z : E) :
    ∃ n : ℤ, Contour.windingNumber (fun θ ↦ α (z, circleMap 0 ρ θ)) (-π) π 0 = n ∧
      sliceMoment (cutoffCurrent χ b α) (fun _ ↦ (1 : ℝ)) z = 2 * π * n := by
  have hc := nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχc
  have hσ : ContDiff ℝ 2 fun w : ℂ ↦ (z, w) := contDiff_prodMk_right z
  have hbd (θ : ℝ) : χ (normSq (α (z, circleMap 0 ρ θ))) = 1 :=
    hχc (hR z _ (by rwa [norm_circleMap_zero, abs_of_nonneg hρ₀]))
  obtain ⟨n, hn, hI⟩ := exists_int_integral_cutoffCurrent_comp_closedBall hρ₀ hα hb hχ hχ₀ hσ hbd
  refine ⟨n, hn, ?_⟩
  -- The pullback by the normal disc `w ↦ (z, w)` evaluates the cutoff current on `(0, 1), (0, i)`.
  have hframe :
      ⇑(ContinuousLinearMap.inr ℝ E ℂ) ∘ ![(1 : ℂ), I] = ![((0 : E), (1 : ℂ)), (0, I)] := by
    ext i : 1
    fin_cases i <;> simp
  simp only [(hasFDerivAt_prodMk_right z _).fderiv, compContinuousLinearMap_apply, hframe] at hI
  rw [sliceMoment_def, ← hI, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Metric.closedBall 0 ρ) fun w hw ↦ ?_]
  · simp
  · rw [cutoffCurrent_eq_zero_of_notMem_closedBall hc hα hχc hR z
      (fun h ↦ hw (Metric.closedBall_subset_closedBall hρ.le h))]
    simp

/-- *Constant integer transverse flux.* Let {lean}`α` be a $`C^2` section and {lean}`b` a $`C^1`
connection form, let the cutoff {lean}`χ` be $`C^1`, vanish near $`0` and equal $`1` on
$`(c, \infty)`, and let $`|\alpha(z, w)|^2 > c` whenever $`\|w\| > R`. Then there is one integer
$`n` such that the flux $`\int d\mu_z` of the cutoff current through the normal fibre over every
base point $`z` is $`2\pi n`, and $`n` is the winding number of $`\alpha(z, \cdot)` around every
circle of radius $`\rho \ge 0` with $`\rho > R`. -/
theorem exists_int_forall_sliceMoment_cutoffCurrent_eq (hα : ContDiff ℝ 2 α)
    (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχc : EqOn χ 1 (Ioi c))
    (hR : ∀ z w, R < ‖w‖ → c < normSq (α (z, w))) :
    ∃ n : ℤ, (∀ z, sliceMoment (cutoffCurrent χ b α) (fun _ ↦ (1 : ℝ)) z = 2 * π * n) ∧
      ∀ z ρ, 0 ≤ ρ → R < ρ →
        Contour.windingNumber (fun θ ↦ α (z, circleMap 0 ρ θ)) (-π) π 0 = n := by
  have hc := nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχc
  set f := sliceMoment (cutoffCurrent χ b α) (fun _ ↦ (1 : ℝ))
  have hR₁ : R < max R 0 + 1 := by linarith [le_max_left R 0]
  have hρ₁ : 0 ≤ max R 0 + 1 := by linarith [le_max_right R 0]
  have hint (z : E) : ∃ n : ℤ, f z = 2 * π * n :=
    (exists_int_sliceMoment_cutoffCurrent_eq hα hb hχ hχ₀ hχc hR hρ₁ hR₁ z).imp
      fun _ h ↦ h.2
  -- The flux is continuous in the base point, since the cutoff current is continuous and vanishes
  -- outside the tube.
  have hf : Continuous f :=
    (contDiff_sliceMoment (n := 0) (isCompact_closedBall 0 R)
      (contDiff_cutoffCurrent (n := 1) hα hb hχ hχ₀ (by norm_num)) contDiff_const
      fun z _ hw ↦ cutoffCurrent_eq_zero_of_notMem_closedBall hc hα hχc hR z hw).continuous
  -- A continuous function with values in `2π ℤ` is locally constant, hence constant.
  have hloc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun z ↦ ?_
    obtain ⟨n₀, hn₀⟩ := (hf.tendsto z).exists_eventually_eq_mul_intCast
      (Eventually.of_forall hint)
    exact hn₀.mono fun y hy ↦ hy.trans (mem_of_mem_nhds hn₀).symm
  obtain ⟨n, hn⟩ := hint 0
  have hconst (z : E) : f z = 2 * π * n := (hloc.apply_eq_of_preconnectedSpace z 0).trans hn
  refine ⟨n, hconst, fun z ρ hρ₀ hρ ↦ ?_⟩
  obtain ⟨m, hm, hfm⟩ := exists_int_sliceMoment_cutoffCurrent_eq hα hb hχ hχ₀ hχc hR hρ₀ hρ z
  rw [hm, Int.cast_inj, ← @Int.cast_inj ℝ]
  have := hfm.symm.trans (hconst z)
  exact mul_left_cancel₀ Real.two_pi_pos.ne' this

/-- *The flux is $`2\pi` times the boundary winding.* Let {lean}`α` be a $`C^2` section and
{lean}`b` a $`C^1` connection form, let the cutoff {lean}`χ` be $`C^1`, vanish near $`0` and equal
$`1` on $`(c, \infty)`, and let $`|\alpha(z, w)|^2 > c` whenever $`\|w\| > R`. If {lean}`α` has
winding number {lean}`m` around one normal circle $`\{z_0\} \times \{\|w\| = \rho\}` with
$`\rho > R`, then the flux of the cutoff current through every normal fibre is $`2\pi m`. -/
theorem sliceMoment_cutoffCurrent_eq_of_windingNumber_eq (hα : ContDiff ℝ 2 α)
    (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχc : EqOn χ 1 (Ioi c))
    (hR : ∀ z w, R < ‖w‖ → c < normSq (α (z, w))) {m : ℤ} {z₀ : E} {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ : R < ρ) (hm : Contour.windingNumber (fun θ ↦ α (z₀, circleMap 0 ρ θ)) (-π) π 0 = m)
    (z : E) : sliceMoment (cutoffCurrent χ b α) (fun _ ↦ (1 : ℝ)) z = 2 * π * m := by
  obtain ⟨n, hflux, hn⟩ := exists_int_forall_sliceMoment_cutoffCurrent_eq hα hb hχ hχ₀ hχc hR
  rw [hflux, Int.cast_inj.1 ((hn z₀ ρ hρ₀ hρ).symm.trans hm)]

open ContinuousLinearMap in
/-- *The pairing of the cutoff current with a taming form is topological.* Let the base {lean}`E` be
two-dimensional with basis {lean}`e`. Let {lean}`α` be a $`C^3` section and {lean}`b` a $`C^2`
connection form, let the cutoff {lean}`χ` be $`C^2`, vanish near $`0` and equal $`1` on
$`(c, \infty)`, and let $`|\alpha(z, w)|^2 > c` whenever $`\|w\| > R`; then the cutoff current is
closed. Let $`n` be the winding number of {lean}`α` around the normal circles outside the tube. For
a compactly supported continuous base two-form {lean}`β` and a compactly supported $`C^1` one-form
{lean}`η` on $`E \times \mathbb{C}`,

$`\int \Theta \wedge (k \pi^*\beta + d\eta) = 2\pi n k \int \beta`.

Top-degree coefficients are taken on the product frame $`(e_0, 0), (e_1, 0), (0, 1), (0, i)` and
integrated against its Haar measure. -/
theorem exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst_add_extDeriv
    [MeasurableSpace E] [BorelSpace E] (e : Module.Basis (Fin 2) ℝ E) (hα : ContDiff ℝ 3 α)
    (hb : ContDiff ℝ 2 b) (hχ : ContDiff ℝ 2 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hχc : EqOn χ 1 (Ioi c)) (hR : ∀ z w, R < ‖w‖ → c < normSq (α (z, w)))
    {β : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hβ : Continuous β) (hβc : HasCompactSupport β)
    {η : E × ℂ → (E × ℂ) [⋀^Fin 1]→L[ℝ] ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (k : ℝ) :
    ∃ n : ℤ, (∀ z ρ, 0 ≤ ρ → R < ρ →
        Contour.windingNumber (fun θ ↦ α (z, circleMap 0 ρ θ)) (-π) π 0 = n) ∧
      ∫ x, (cutoffCurrent χ b α x).wedge (k • (β x.1).compContinuousLinearMap (fst ℝ E ℂ) +
          extDeriv η x) ((e.prod Complex.basisOneI).reindex finSumFinEquiv)
          ∂((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar =
        2 * π * n * k * ∫ z, β z e ∂e.addHaar := by
  have hc := nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχc
  obtain ⟨n, hflux, hwind⟩ := exists_int_forall_sliceMoment_cutoffCurrent_eq
    (hα.of_le (by norm_num)) (hb.of_le (by norm_num)) (hχ.of_le (by norm_num)) hχ₀ hχc hR
  refine ⟨n, hwind, ?_⟩
  have hT : ContDiff ℝ 1 (cutoffCurrent χ b α) :=
    contDiff_cutoffCurrent (n := 2) hα hb hχ hχ₀ (by norm_num)
  rw [integral_wedge_smul_compContinuousLinearMap_fst_add_extDeriv e (isCompact_closedBall 0 R) hT
    (fun z _ hw ↦
      cutoffCurrent_eq_zero_of_notMem_closedBall hc (hα.of_le (by norm_num)) hχc hR z hw)
    (fun x ↦ congr_fun (extDeriv_cutoffCurrent hα hb hχ hχ₀) x) hβ hβc hη hηc k 0, hflux 0]
  ring

open ContinuousLinearMap in
/-- *The pairing with a cutoff of a base form.* Let the base {lean}`E` be two-dimensional with basis
{lean}`e`. Let {lean}`α` be a $`C^3` section and {lean}`b` a $`C^2` connection form, let the cutoff
{lean}`χ` be $`C^2`, vanish near $`0` and equal $`1` on $`(c, \infty)`, and let
$`|\alpha(z, w)|^2 > c` whenever $`\|w\| > R`. Let $`n` be the winding number of {lean}`α` around
the normal circles outside the tube. For a compactly supported continuous base two-form {lean}`β`
and a function {lean}`φ` equal to one on the closed disc of radius {lean}`R`,

$`\int \Theta \wedge \varphi(w) \pi^*\beta = 2\pi n \int \beta`.

Top-degree coefficients are taken on the product frame $`(e_0, 0), (e_1, 0), (0, 1), (0, i)` and
integrated against its Haar measure. -/
theorem exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst
    [MeasurableSpace E] [BorelSpace E] (e : Module.Basis (Fin 2) ℝ E) (hα : ContDiff ℝ 3 α)
    (hb : ContDiff ℝ 2 b) (hχ : ContDiff ℝ 2 χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hχc : EqOn χ 1 (Ioi c)) (hR : ∀ z w, R < ‖w‖ → c < normSq (α (z, w)))
    {β : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hβ : Continuous β) (hβc : HasCompactSupport β) {φ : ℂ → ℝ}
    (hφ : EqOn φ 1 (Metric.closedBall 0 R)) :
    ∃ n : ℤ, (∀ z ρ, 0 ≤ ρ → R < ρ →
        Contour.windingNumber (fun θ ↦ α (z, circleMap 0 ρ θ)) (-π) π 0 = n) ∧
      ∫ x, (cutoffCurrent χ b α x).wedge
          (φ x.2 • (β x.1).compContinuousLinearMap (fst ℝ E ℂ))
          ((e.prod Complex.basisOneI).reindex finSumFinEquiv)
          ∂((e.prod Complex.basisOneI).reindex finSumFinEquiv).addHaar =
        2 * π * n * ∫ z, β z e ∂e.addHaar := by
  have hc := nonneg_of_cutoff_eventuallyEq_zero_of_eqOn_one hχ₀ hχc
  obtain ⟨n, hwind, hint⟩ :=
    exists_int_integral_cutoffCurrent_wedge_smul_compContinuousLinearMap_fst_add_extDeriv e hα hb
      hχ hχ₀ hχc hR hβ hβc (η := fun _ ↦ 0) contDiff_const HasCompactSupport.zero 1
  refine ⟨n, hwind, ?_⟩
  rw [mul_one] at hint
  rw [← hint]
  congr 1 with ⟨z, w⟩
  -- On the tube the cutoff `φ` is one, and off it the cutoff current vanishes.
  by_cases hw : w ∈ Metric.closedBall 0 R
  · simp [hφ hw, extDeriv_const]
  · simp [cutoffCurrent_eq_zero_of_notMem_closedBall hc (hα.of_le (by norm_num)) hχc hR z hw]

/-- *The cutoff current under the normal dilation.* Let $`\Phi_a (z, W) = (z, a W)` be the normal
dilation, $`a \ne 0`. The cutoff current of the dilated pair $`(\Phi_a^* b, \alpha \circ \Phi_a)` is
the pullback $`\Phi_a^* \Theta` of the cutoff current $`\Theta` of $`(b, \alpha)`
({name}`cutoffCurrent_comp`), so its slice moments are those of $`\Theta` with the weight rescaled
by $`a^{-1}`: $`\int g \, d\mu_z(\Phi_a^* \Theta) = \int g(a^{-1} w) \, d\mu_z(\Theta)`. In
particular the dilated current has the same flux as $`\Theta`. -/
theorem sliceMoment_cutoffCurrent_comp_prodMap_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hα : ContDiff ℝ 2 α) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (g : ℂ → F) {a : ℝ} (ha : a ≠ 0) (z : E) :
    sliceMoment (cutoffCurrent χ
        (fun x ↦ (b (x.1, a • x.2)).compContinuousLinearMap
          ((ContinuousLinearMap.id ℝ E).prodMap (a • ContinuousLinearMap.id ℝ ℂ)))
        fun x ↦ α (x.1, a • x.2)) g z =
      sliceMoment (cutoffCurrent χ b α) (fun w ↦ g (a⁻¹ • w)) z := by
  set L := (ContinuousLinearMap.id ℝ E).prodMap (a • ContinuousLinearMap.id ℝ ℂ)
  have hL (x : E × ℂ) : L x = (x.1, a • x.2) := by simp [L, Prod.map]
  have hcomp (x : E × ℂ) : cutoffCurrent χ (fun x ↦ (b (L x)).compContinuousLinearMap L)
      (α ∘ L) x = (cutoffCurrent χ b α (L x)).compContinuousLinearMap L := by
    simpa only [L.fderiv] using cutoffCurrent_comp (f := L) hα.contDiffAt hb.contDiffAt hχ hχ₀
      L.contDiff.contDiffAt
  simp only [Function.comp_def, hL] at hcomp
  rw [← sliceMoment_compContinuousLinearMap_prodMap_smul _ g ha]
  exact congrArg (fun T ↦ sliceMoment T g z) (funext hcomp)

end TauCeti.SeibergWitten
