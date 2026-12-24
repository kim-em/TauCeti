/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Hessian
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Homothety
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Restrictions and $`L^p` bounds for changes of variables in $`W^{k,p}`

This file collects consequences of the change-of-variables theory of
{module}`TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables` used to straighten a curved boundary:
restricting a pair of mutually inverse changes of variables to the two sides of a boundary, $`L^p`
bounds for precomposition with a change of variables, the resulting bounds for the value, weak
gradient and weak Hessian of $`u \circ \Phi`, and the transfer of local $`W^{k,p}` regularity of
$`u \circ \Phi` back to $`u`.

## Main declarations

* {forward}`TauCeti.Wkp.IsChangeOfVariables.smul_add_const`: a homothety is a change of variables.
* {forward}`TauCeti.Wkp.IsChangeOfVariables.mono_const` and
  {forward}`TauCeti.Wkp.IsChangeOfVariables.norm_fderiv_fderiv_le`: weakening the constants of a
  change of variables, and the bound $`L` on its second derivative.
* {forward}`TauCeti.Wkp.IsChangeOfVariables.norm_iteratedFDeriv_comp_le`: the pointwise bound
  $`N! \max(1, L)^N B` on the derivatives of order at most $`N` of a composite $`g \circ \Phi`.
* {forward}`TauCeti.Wkp.IsChangeOfVariables.inf_of_image_eq` and
  {forward}`TauCeti.Wkp.IsChangeOfVariables.exists_inf_of_image_eq`: a pair of mutually inverse
  changes of variables mapping $`H \cap U` onto $`\Omega \cap V` restricts to the two sides, and to
  $`V \cap W` for any open $`W`.
* {forward}`TauCeti.Wkp.IsChangeOfVariables.memLp_comp` and
  {forward}`TauCeti.Wkp.IsChangeOfVariables.lpNorm_comp_le`: precomposition with a change of
  variables is bounded on $`L^p`, between measurable subsets of its domain and of its target, and
  {forward}`TauCeti.Wkp.IsChangeOfVariables.lpNorm_le_of_ae_le_mul_comp` the resulting bound for a
  function dominated pointwise by such a composition.
* {forward}`TauCeti.Wkp.IsChangeOfVariables.memLp_of_ae_eq_adjoint_comp`: a vector field transported
  by the adjoint derivative of a change of variables, the shape of the weak gradient of
  $`u \circ \Phi`, stays in $`L^q`.
* {forward}`TauCeti.Wkp.norm_value_compL_le` and
  {forward}`TauCeti.Wkp.norm_gradient_firstOrder_compL_le`: the $`L^p` bounds for the value and the
  weak gradient of $`u \circ \Phi`, with {forward}`TauCeti.Wkp.norm_value_compOfLipschitzFDerivL_le`
  and {forward}`TauCeti.Wkp.norm_gradient_firstOrder_compOfLipschitzFDerivL_le` their forms along a
  change of variables of class $`C^{1,1}`, and
  {forward}`TauCeti.Wkp.IsChangeOfVariables.memLp_value_compL` and
  {forward}`TauCeti.Wkp.IsChangeOfVariables.memLp_gradient_firstOrder_compL` their $`L^q` membership
  for any exponent $`q`.
* {forward}`TauCeti.Wkp.norm_iteratedGradient_compL_le_ae`: the pointwise bound
  $`\|D^2(u \circ \Phi)\| \le L^2 \|D^2u(\Phi \cdot)\| + L \|\nabla u(\Phi \cdot)\|` for the weak
  Hessian, and {forward}`TauCeti.Wkp.norm_iteratedGradient_compOfLipschitzFDerivL_le_ae` its form
  $`\|D^2(u \circ \Phi)\| \le L^2 \|D^2u(\Phi \cdot)\| + M \|\nabla u(\Phi \cdot)\|` along a change
  of variables whose derivative is $`M`-Lipschitz.
* {forward}`TauCeti.Wkp.iteratedGradient_compL_smul_add_const_ae`: the weak Hessian under a
  homothety $`\Phi y = R y + a` is $`R^2 D^2u \circ \Phi`.
* {forward}`TauCeti.Wkp.value_eq_value_restrictL_of_ae_eq_comp` and
  {forward}`TauCeti.Wkp.value_compL_eq_value_restrictL`: if $`w` has value $`u \circ \Phi` and
  $`\Phi \circ \Psi = id`, then $`w \circ \Psi` has the value of the restriction of $`u`, and
  {forward}`TauCeti.Wkp.value_eq_value_restrictL_of_w1pCompL` the same when $`u \circ \Phi` is the
  first-order change of variables of $`u`.
* {forward}`TauCeti.Wkp.IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_of_ae_eq` and
  {forward}`TauCeti.Wkp.IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_compL`: zero boundary
  values of $`u \in W^{2,p}(\Omega)` on a boundary portion carry over to $`u \circ \Phi`.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal NNReal ContDiff

namespace TauCeti.Wkp

namespace IsChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U V : Opens E} {Φ : E → E} {k : ℕ} {L c : ℝ}

/-- A change of variables with constants {lean}`L` and {lean}`c` is one with any larger derivative
bound $`L' \ge L` and any smaller positive Jacobian bound $`c' \le c`. -/
theorem mono_const {L' c' : ℝ} (h : IsChangeOfVariables k U V Φ L c) (hL : L ≤ L')
    (hc : 0 < c') (hc' : c' ≤ c) : IsChangeOfVariables k U V Φ L' c' where
  contDiffOn := h.contDiffOn
  differentiableOn := h.differentiableOn
  injOn := h.injOn
  mapsTo := h.mapsTo
  norm_iteratedFDeriv_le i hi hik x hx := (h.norm_iteratedFDeriv_le i hi hik x hx).trans hL
  pos := hc
  le_abs_det x hx := hc'.trans (h.le_abs_det x hx)

/-- The second derivative of a change of variables of order at least two is bounded by {lean}`L`. -/
theorem norm_fderiv_fderiv_le (h : IsChangeOfVariables (k + 2) U V Φ L c) :
    ∀ x ∈ (U : Set E), ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ L := fun x hx => by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact h.norm_iteratedFDeriv_le 2 one_le_two (by omega) x hx

/-- The derivatives of order at most {lean}`N` of a composite $`g \circ \Phi` with a change of
variables {lean}`Φ` of order {lean}`N` are bounded by $`N! \max(1, L)^N B` at a point {lean}`x` of
its domain, when those of {lean}`g` of order at most {lean}`N` at {lean}`Φ x` are bounded by
{lean}`B`.
-/
theorem norm_iteratedFDeriv_comp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ}
    (h : IsChangeOfVariables N U V Φ L c) {g : E → F} {x : E} (hx : x ∈ (U : Set E))
    (hg : ContDiffAt ℝ N g (Φ x)) {B : ℝ} (hB : ∀ i ≤ N, ‖iteratedFDeriv ℝ i g (Φ x)‖ ≤ B)
    {j : ℕ} (hj : j ≤ N) :
    ‖iteratedFDeriv ℝ j (fun y => g (Φ y)) x‖ ≤ N.factorial * max 1 L ^ N * B := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le N))
  calc ‖iteratedFDeriv ℝ j (g ∘ Φ) x‖ ≤ j.factorial * B * max 1 L ^ j :=
        TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt (hg.of_le (by exact_mod_cast hj))
          ((h.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by exact_mod_cast hj))
          (fun i hi => hB i (hi.trans hj)) fun i hi₁ hi => (h.norm_iteratedFDeriv_le i hi₁
            (hi.trans hj) x hx).trans ((le_max_right 1 L).trans
              (le_self_pow₀ (le_max_left 1 L) (by omega)))
    _ ≤ N.factorial * max 1 L ^ N * B := by
      rw [mul_right_comm]
      gcongr
      exact le_max_left 1 L

/-- A homothety $`x \mapsto \varepsilon x + a` with $`\varepsilon > 0` mapping {lean}`U` into
{lean}`V` is a change of variables of every order, with constants {lean}`ε` and
{lean}`ε ^ Module.finrank ℝ E`.
-/
theorem smul_add_const {ε : ℝ} (hε : 0 < ε) (a : E) (hA : MapsTo (fun x : E => ε • x + a) U V) :
    IsChangeOfVariables k U V (fun x : E => ε • x + a) ε (ε ^ Module.finrank ℝ E) := by
  have hd := fderiv_smul_add_const ε a
  exact
    { contDiffOn := ((contDiff_id.const_smul ε).add contDiff_const).contDiffOn
      differentiableOn := ((differentiable_id.const_smul ε).add_const a).differentiableOn
      injOn := fun _ _ _ _ h => smul_right_injective E hε.ne' (add_right_cancel h)
      mapsTo := hA
      norm_iteratedFDeriv_le := fun i hi _ x _ => by
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
        rw [← norm_iteratedFDeriv_fderiv]
        rcases n with _ | n
        · simpa [hd, norm_smul, abs_of_pos hε] using
            mul_le_of_le_one_right hε.le ContinuousLinearMap.norm_id_le
        · rw [hd, iteratedFDeriv_const_of_ne n.succ_ne_zero]
          simpa using hε.le
      pos := pow_pos hε _
      le_abs_det := fun x _ => (abs_det_fderiv_smul_add_const hε a x).ge }

/-- *The chart between the two sides.* If mutually inverse changes of variables {lean}`Φ` and
{lean}`Ψ` between {lean}`U` and {lean}`V` satisfy $`\Phi '' (H \cap U) = \Omega \cap V`, then
{lean}`Φ` restricts to a change of variables from $`H \cap U` into $`\Omega \cap V` and {lean}`Ψ` to
one from $`\Omega \cap V` into $`H \cap U`, with the same constants. -/
theorem inf_of_image_eq {Omega H : Opens E} {Ψ : E → E} {L' c' : ℝ}
    (hΦ : IsChangeOfVariables k U V Φ L c) (hΨ : IsChangeOfVariables k V U Ψ L' c')
    (hΨΦ : LeftInvOn Ψ Φ U) (himage : Φ '' ((H : Set E) ∩ U) = (Omega : Set E) ∩ V) :
    IsChangeOfVariables k (H ⊓ U) (Omega ⊓ V) Φ L c ∧
      IsChangeOfVariables k (Omega ⊓ V) (H ⊓ U) Ψ L' c' := by
  refine ⟨hΦ.mono_set inf_le_right fun x hx => ?_, hΨ.mono_set inf_le_right fun y hy => ?_⟩
  · have h : Φ x ∈ Φ '' ((H : Set E) ∩ U) := mem_image_of_mem Φ hx
    rw [himage] at h
    exact h
  · have h : y ∈ (Omega : Set E) ∩ V := hy
    rw [← himage] at h
    obtain ⟨x, hx, rfl⟩ := h
    rw [hΨΦ hx.2]
    exact hx

/-- *Restricting a straightening chart.* If mutually inverse changes of variables {lean}`Φ` and
{lean}`Ψ` between {lean}`U` and {lean}`V` satisfy $`\Phi '' (H \cap U) = \Omega \cap V`, then for
every open {lean}`W` they restrict to mutually inverse changes of variables between
$`U_1 = U \cap \Phi^{-1}(W)` and $`V \cap W`, with the same constants, and
$`\Phi '' (H \cap U_1) = \Omega \cap V \cap W`. -/
theorem exists_inf_of_image_eq {Omega H : Set E} {Ψ : E → E} {L' c' : ℝ}
    (hΦ : IsChangeOfVariables k U V Φ L c) (hΨ : IsChangeOfVariables k V U Ψ L' c')
    (hΨΦ : LeftInvOn Ψ Φ U) (hΦΨ : RightInvOn Ψ Φ V) (himage : Φ '' (H ∩ U) = Omega ∩ V)
    (W : Opens E) :
    ∃ U₁ : Opens E, IsChangeOfVariables k U₁ (V ⊓ W) Φ L c ∧
      IsChangeOfVariables k (V ⊓ W) U₁ Ψ L' c' ∧ LeftInvOn Ψ Φ U₁ ∧
        RightInvOn Ψ Φ (V ⊓ W : Opens E) ∧ Φ '' (H ∩ U₁) = Omega ∩ (V ⊓ W : Opens E) := by
  let U₁ : Opens E := ⟨U ∩ Φ ⁻¹' W,
    hΦ.differentiableOn.continuousOn.isOpen_inter_preimage U.isOpen W.isOpen⟩
  have hU₁ : U₁ ≤ U := fun x hx => hx.1
  refine ⟨U₁, hΦ.mono_set hU₁ fun x hx => ⟨hΦ.mapsTo hx.1, hx.2⟩,
    hΨ.mono_set inf_le_left fun y hy => ⟨hΨ.mapsTo hy.1, ?_⟩, hΨΦ.mono hU₁,
    hΦΨ.mono inf_le_left, ?_⟩
  · rw [mem_preimage, hΦΨ hy.1]
    exact hy.2
  · ext y
    constructor
    · rintro ⟨x, ⟨hxH, hxU, hxW⟩, rfl⟩
      have hx : Φ x ∈ Omega ∩ V := himage ▸ mem_image_of_mem Φ ⟨hxH, hxU⟩
      exact ⟨hx.1, hx.2, hxW⟩
    · rintro ⟨hyΩ, hyV, hyW⟩
      obtain ⟨x, ⟨hxH, hxU⟩, rfl⟩ : y ∈ Φ '' (H ∩ U) := himage ▸ ⟨hyΩ, hyV⟩
      exact ⟨x, ⟨hxH, hxU, hyW⟩, rfl⟩

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {mu : Measure E}

/-- Precomposition with a change of variables preserves $`L^p`: if $`g \in L^p(T)` and {lean}`Φ`
maps a measurable $`S \subseteq U` into {lean}`T`, then $`g \circ \Phi \in L^p(S)`. -/
theorem memLp_comp [mu.IsAddHaarMeasure] {p : ℝ≥0∞} (h : IsChangeOfVariables k U V Φ L c)
    {S T : Set E} (hS : MeasurableSet S) (hSU : S ⊆ U) (hST : MapsTo Φ S T) {G : Type*}
    [NormedAddCommGroup G] {g : E → G} (hg : MemLp g p (mu.restrict T)) :
    MemLp (fun x => g (Φ x)) p (mu.restrict S) :=
  (hg.mono_measure (Measure.restrict_mono hST.image_subset le_rfl)).comp_restrict_of_le_abs_det
    U.isOpen h.differentiableOn (h.injOn.mono hSU) hSU hS h.pos fun x hx => h.le_abs_det x (hSU hx)

/-- Transporting a vector field by the adjoint derivative preserves $`L^q`: if $`f \in L^q(V)` and
{lean}`g` is a.e. strongly measurable with $`g(x) = D\Phi(x)^* (f(\Phi(x)))` for almost every
$`x \in U`, then $`g \in L^q(U)`. This is the shape of the weak gradient of $`u \circ \Phi`. -/
theorem memLp_of_ae_eq_adjoint_comp [mu.IsAddHaarMeasure] {q : ℝ≥0∞}
    (h : IsChangeOfVariables (k + 1) U V Φ L c) {f g : E → E} (hf : MemLp f q (mu.restrict V))
    (hg : AEStronglyMeasurable g (mu.restrict U))
    (hfg : g =ᵐ[mu.restrict U] fun x => (fderiv ℝ Φ x).adjoint (f (Φ x))) :
    MemLp g q (mu.restrict U) := by
  have hU : MeasurableSet (U : Set E) := U.isOpen.measurableSet
  refine (h.memLp_comp hU subset_rfl h.mapsTo hf).of_le_mul (c := L) hg ?_
  filter_upwards [hfg, ae_restrict_mem hU] with x h1 hx
  rw [h1]
  refine ((fderiv ℝ Φ x).adjoint.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (h.norm_fderiv_le x hx) (norm_nonneg _)

/-- Precomposition with a change of variables is bounded on $`L^p`: if {lean}`Φ` maps a measurable
$`S \subseteq U` into {lean}`T`, then $`\|g \circ \Phi\|_{L^p(S)} \le c^{-1/p} \|g\|_{L^p(T)}`. -/
theorem lpNorm_comp_le [mu.IsAddHaarMeasure] {p : ℝ≥0∞} (h : IsChangeOfVariables k U V Φ L c)
    {S T : Set E} (hS : MeasurableSet S) (hSU : S ⊆ U) (hST : MapsTo Φ S T) {G : Type*}
    [NormedAddCommGroup G] {g : E → G} (hg : MemLp g p (mu.restrict T)) :
    lpNorm (fun x => g (Φ x)) p (mu.restrict S) ≤
      c⁻¹ ^ (1 / p).toReal * lpNorm g p (mu.restrict T) := by
  have hle : eLpNorm (fun x => g (Φ x)) p (mu.restrict S) ≤
      (ENNReal.ofReal c)⁻¹ ^ (1 / p).toReal * eLpNorm g p (mu.restrict T) :=
    (eLpNorm_comp_restrict_le U.isOpen h.differentiableOn (h.injOn.mono hSU) hSU hS h.pos
      (fun x hx => h.le_abs_det x (hSU hx)) g).trans (by gcongr; exact hST.image_subset)
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (by simp [h.pos])) hg.eLpNorm_ne_top) hle).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal h.pos.le]

/-- *$`L^p` bound from a pointwise bound by a composition.* If {lean}`Φ` maps a measurable
$`S \subseteq U` into {lean}`T`, $`g \in L^p(T)` and $`\|F x\| \le K \|g (\Phi x)\|` almost
everywhere on {lean}`S` with $`K \ge 0`, then $`\|F\|_{L^p(S)} \le K c^{-1/p} \|g\|_{L^p(T)}`. -/
theorem lpNorm_le_of_ae_le_mul_comp [mu.IsAddHaarMeasure] {p : ℝ≥0∞}
    (h : IsChangeOfVariables k U V Φ L c) {S T : Set E} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hST : MapsTo Φ S T) {G H : Type*} [NormedAddCommGroup G] [NormedAddCommGroup H]
    {F : E → H} {g : E → G} {K : ℝ} (hK : 0 ≤ K) (hF : AEStronglyMeasurable F (mu.restrict S))
    (hg : MemLp g p (mu.restrict T)) (hFg : ∀ᵐ x ∂mu.restrict S, ‖F x‖ ≤ K * ‖g (Φ x)‖) :
    lpNorm F p (mu.restrict S) ≤ K * (c⁻¹ ^ (1 / p).toReal * lpNorm g p (mu.restrict T)) :=
  (lpNorm_le_mul_lpNorm_of_ae_le_mul hF (h.memLp_comp hS hSU hST hg) hFg).trans
    (mul_le_mul_of_nonneg_left (h.lpNorm_comp_le hS hSU hST hg) hK)

end IsChangeOfVariables

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {U V : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : E → E} {k : ℕ} {L c : ℝ}

omit [Fact (1 ≤ p)] in
/-- If $`g \in L^p(U)` is dominated pointwise by $`M \|f \circ \Phi\|` for some $`f \in L^p(V)` and
$`M \ge 0`, then $`\|g\| \le M c^{-1/p} \|f\|`: the norm bounds for $`u \circ \Phi` below. -/
private theorem norm_le_of_ae_le_mul_comp {G : Type*} [NormedAddCommGroup G]
    (h : IsChangeOfVariables k U V Φ L c) {M : ℝ} (hM : 0 ≤ M) {g : Lp G p (mu.restrict U)}
    {f : Lp G p (mu.restrict V)} (hg : ∀ᵐ x ∂mu.restrict U, ‖g x‖ ≤ M * ‖f (Φ x)‖) :
    ‖g‖ ≤ M * (c⁻¹ ^ (1 / p).toReal * ‖f‖) := by
  rw [Lp.norm_def, toReal_eLpNorm, Lp.norm_def, toReal_eLpNorm]
  exact h.lpNorm_le_of_ae_le_mul_comp U.isOpen.measurableSet subset_rfl h.mapsTo hM
    (Lp.aestronglyMeasurable _) (Lp.memLp _) hg

/-- The value of {lean}`compL h u` has $`L^p(U)` norm at most $`c^{-1/p} \|u\|_{L^p(V)}`. -/
theorem norm_value_compL_le (h : IsChangeOfVariables k U V Φ L c) (u : Wkp mu V p k) :
    ‖value k (compL h u)‖ ≤ c⁻¹ ^ (1 / p).toReal * ‖value k u‖ := by
  refine (norm_le_of_ae_le_mul_comp h zero_le_one ?_).trans_eq (one_mul _)
  filter_upwards [value_compL_ae h u] with x hx
  rw [hx, one_mul]

/-- For $`L \ge 0`, the weak gradient of the first-order part of {lean}`compL h u` has $`L^p(U)`
norm at most $`L c^{-1/p} \|\nabla u\|_{L^p(V)}`. -/
theorem norm_gradient_firstOrder_compL_le (h : IsChangeOfVariables (k + 1) U V Φ L c)
    (hL : 0 ≤ L) (u : Wkp mu V p (k + 1)) :
    ‖W1p.gradient (firstOrder k (compL h u))‖ ≤
      L * (c⁻¹ ^ (1 / p).toReal * ‖W1p.gradient (firstOrder k u)‖) := by
  refine norm_le_of_ae_le_mul_comp h hL ?_
  filter_upwards [gradient_firstOrder_compL_ae h u, ae_restrict_mem U.isOpen.measurableSet]
    with x h1 hx
  rw [h1]
  refine ((fderiv ℝ Φ x).adjoint.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  gcongr
  exact h.norm_fderiv_le x hx

/-- The value of {lean}`compOfLipschitzFDerivL h hM hp u` has $`L^p(U)` norm at most
$`c^{-1/p} \|u\|_{L^p(V)}`. -/
theorem norm_value_compOfLipschitzFDerivL_le (h : IsChangeOfVariables 1 U V Φ L c) {M : ℝ≥0}
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (u : Wkp mu V p 2) :
    ‖value 2 (compOfLipschitzFDerivL h hM hp u)‖ ≤ c⁻¹ ^ (1 / p).toReal * ‖value 2 u‖ := by
  refine (norm_le_of_ae_le_mul_comp h zero_le_one ?_).trans_eq (one_mul _)
  filter_upwards [value_compOfLipschitzFDerivL_ae h hM hp u] with x hx
  rw [hx, one_mul]

/-- For $`L \ge 0`, the weak gradient of {lean}`compOfLipschitzFDerivL h hM hp u` has $`L^p(U)` norm
at most $`L c^{-1/p} \|\nabla u\|_{L^p(V)}`. -/
theorem norm_gradient_firstOrder_compOfLipschitzFDerivL_le (h : IsChangeOfVariables 1 U V Φ L c)
    {M : ℝ≥0} (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (hL : 0 ≤ L)
    (u : Wkp mu V p 2) :
    ‖W1p.gradient (firstOrder 1 (compOfLipschitzFDerivL h hM hp u))‖ ≤
      L * (c⁻¹ ^ (1 / p).toReal * ‖W1p.gradient (firstOrder 1 u)‖) := by
  refine norm_le_of_ae_le_mul_comp h hL ?_
  filter_upwards [gradient_firstOrder_compOfLipschitzFDerivL_ae h hM hp u,
    ae_restrict_mem U.isOpen.measurableSet] with x h1 hx
  rw [h1]
  refine ((fderiv ℝ Φ x).adjoint.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  gcongr
  exact h.norm_fderiv_le x hx

/-- If the value of $`u \in W^{k,p}(V)` lies in $`L^q(V)`, so does the value of {lean}`compL h u` in
$`L^q(U)`, for any exponent {lean}`q`. -/
theorem IsChangeOfVariables.memLp_value_compL (h : IsChangeOfVariables k U V Φ L c)
    (u : Wkp mu V p k) {q : ℝ≥0∞} (hu : MemLp (value k u) q (mu.restrict V)) :
    MemLp (value k (compL h u)) q (mu.restrict U) :=
  (h.memLp_comp U.isOpen.measurableSet subset_rfl h.mapsTo hu).ae_eq (value_compL_ae h u).symm

/-- If the weak gradient of the first-order part of $`u \in W^{k+1,p}(V)` lies in $`L^q(V)`, so does
that of {lean}`compL h u` in $`L^q(U)`, for any exponent {lean}`q`. -/
theorem IsChangeOfVariables.memLp_gradient_firstOrder_compL
    (h : IsChangeOfVariables (k + 1) U V Φ L c) (u : Wkp mu V p (k + 1)) {q : ℝ≥0∞}
    (hu : MemLp (W1p.gradient (firstOrder k u)) q (mu.restrict V)) :
    MemLp (W1p.gradient (firstOrder k (compL h u))) q (mu.restrict U) :=
  h.memLp_of_ae_eq_adjoint_comp hu (Lp.aestronglyMeasurable _) (gradient_firstOrder_compL_ae h u)

/-- If the value of $`u \in W^{2,p}(V)` lies in $`L^q(V)`, so does the value of
{lean}`compOfLipschitzFDerivL h hM hp u` in $`L^q(U)`, for any exponent {lean}`q`. -/
theorem IsChangeOfVariables.memLp_value_compOfLipschitzFDerivL
    (h : IsChangeOfVariables 1 U V Φ L c) {M : ℝ≥0} (hM : LipschitzOnWith M (fderiv ℝ Φ) U)
    (hp : p ≠ ⊤) (u : Wkp mu V p 2) {q : ℝ≥0∞} (hu : MemLp (value 2 u) q (mu.restrict V)) :
    MemLp (value 2 (compOfLipschitzFDerivL h hM hp u)) q (mu.restrict U) :=
  (h.memLp_comp U.isOpen.measurableSet subset_rfl h.mapsTo hu).ae_eq
    (value_compOfLipschitzFDerivL_ae h hM hp u).symm

/-- If the weak gradient of the first-order part of $`u \in W^{2,p}(V)` lies in $`L^q(V)`, so does
that of {lean}`compOfLipschitzFDerivL h hM hp u` in $`L^q(U)`, for any exponent {lean}`q`. -/
theorem IsChangeOfVariables.memLp_gradient_firstOrder_compOfLipschitzFDerivL
    (h : IsChangeOfVariables 1 U V Φ L c) {M : ℝ≥0} (hM : LipschitzOnWith M (fderiv ℝ Φ) U)
    (hp : p ≠ ⊤) (u : Wkp mu V p 2) {q : ℝ≥0∞}
    (hu : MemLp (W1p.gradient (firstOrder 1 u)) q (mu.restrict V)) :
    MemLp (W1p.gradient (firstOrder 1 (compOfLipschitzFDerivL h hM hp u))) q (mu.restrict U) :=
  h.memLp_of_ae_eq_adjoint_comp hu (Lp.aestronglyMeasurable _)
    (gradient_firstOrder_compOfLipschitzFDerivL_ae h hM hp u)

/-- *The Hessian under a change of variables.* Let {lean}`Φ` be a change of variables of order two
from {lean}`U` into {lean}`V` with constant {lean}`L`, and $`1 \le p < \infty`. For
$`u \in W^{2,p}(V)`, the weak Hessian of $`u \circ \Phi` satisfies
$`\|D^2(u \circ \Phi)(x)\| \le L^2 \|D^2u(\Phi x)\| + L \|\nabla u(\Phi x)\|` for almost every
$`x \in U`. -/
theorem norm_iteratedGradient_compL_le_ae (h : IsChangeOfVariables 2 U V Φ L c) (hp : p ≠ ⊤)
    (u : Wkp mu V p 2) :
    ∀ᵐ x ∂mu.restrict U, ‖iteratedGradient 1 (compL h u) x‖ ≤
      L ^ 2 * ‖iteratedGradient 1 u (Φ x)‖ + L * ‖iteratedGradient 0 (lowerOrder 1 u) (Φ x)‖ := by
  filter_upwards [inner_iteratedGradient_compL_ae h hp u, ae_restrict_mem U.isOpen.measurableSet]
    with x hx hxU
  exact ContinuousLinearMap.opNorm_le_of_forall_inner_eq hx (h.norm_fderiv_le x hxU)
    (h.norm_fderiv_fderiv_le (k := 0) x hxU)

/-- *The Hessian under a change of variables of class $`C^{1,1}`.* Let {lean}`Φ` be a change of
variables of order one from {lean}`U` into {lean}`V` with constant {lean}`L`, whose derivative is
{lean}`M`-Lipschitz on {lean}`U`, and $`1 \le p < \infty`. For $`u \in W^{2,p}(V)`, the weak Hessian
of $`u \circ \Phi` satisfies
$`\|D^2(u \circ \Phi)(x)\| \le L^2 \|D^2u(\Phi x)\| + M \|\nabla u(\Phi x)\|` for almost every
$`x \in U`. -/
theorem norm_iteratedGradient_compOfLipschitzFDerivL_le_ae (h : IsChangeOfVariables 1 U V Φ L c)
    {M : ℝ≥0} (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (u : Wkp mu V p 2) :
    ∀ᵐ x ∂mu.restrict U, ‖iteratedGradient 1 (compOfLipschitzFDerivL h hM hp u) x‖ ≤
      L ^ 2 * ‖iteratedGradient 1 u (Φ x)‖ + M * ‖iteratedGradient 0 (lowerOrder 1 u) (Φ x)‖ := by
  filter_upwards [inner_iteratedGradient_compOfLipschitzFDerivL_ae h hM hp u,
    ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
  exact ContinuousLinearMap.opNorm_le_of_forall_inner_eq hx (h.norm_fderiv_le x hxU)
    (norm_fderiv_le_of_lipschitzOn ℝ (U.isOpen.mem_nhds hxU) hM)

/-- *The Hessian under a homothety.* For a homothety $`\Phi y = R y + a` and $`1 \le p < \infty`,
the weak Hessian of $`u \circ \Phi` is $`D^2(u \circ \Phi) = R^2 D^2u \circ \Phi` almost everywhere
on {lean}`U`. -/
theorem iteratedGradient_compL_smul_add_const_ae (hp : p ≠ ⊤) {R : ℝ} {a : E}
    (h : IsChangeOfVariables 2 U V (fun y => R • y + a) L c) (u : Wkp mu V p 2) :
    iteratedGradient 1 (compL h u) =ᵐ[mu.restrict U]
      fun y => R ^ 2 • iteratedGradient 1 u (R • y + a) := by
  filter_upwards [inner_iteratedGradient_compL_ae h hp u] with y hy
  refine ContinuousLinearMap.ext fun f => ext_inner_right ℝ fun g => ?_
  rw [hy, fderiv_smul_add_const]
  simp only [fderiv_fun_const, zero_apply, inner_zero_right,
    add_zero, smul_apply, ContinuousLinearMap.id_apply, map_smul,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

/-- *Undoing a change of variables.* Let {lean}`Ψ` be a change of variables of any order from
$`V \subseteq \Omega` into {lean}`U` with $`\Phi \circ \Psi = id` on {lean}`V`. If the value of
$`w \in W^{k,p}(U)` is $`u \circ \Phi` almost everywhere on {lean}`U`, then every
$`w' \in W^{k,p}(V)` whose value is $`w \circ \Psi` almost everywhere on {lean}`V` has the value of
the restriction of {lean}`u` to {lean}`V`. -/
theorem value_eq_value_restrictL_of_ae_eq_comp {Omega : Opens E} {Ψ : E → E} {j : ℕ} {L' c' : ℝ}
    (hV : V ≤ Omega) (hΨ : IsChangeOfVariables j V U Ψ L' c') (hΦΨ : RightInvOn Ψ Φ V)
    {u : W1p mu Omega p} {w : Wkp mu U p k}
    (hw : value k w =ᵐ[mu.restrict U] fun y => W1p.value u (Φ y)) {w' : Wkp mu V p k}
    (hw' : value k w' =ᵐ[mu.restrict V] fun x => value k w (Ψ x)) :
    value k w' = W1p.value (W1p.restrictL hV u) := by
  refine Lp.ext ?_
  filter_upwards [hw', hΨ.ae_comp hw, W1p.value_restrictL_ae hV u,
    ae_restrict_mem V.isOpen.measurableSet] with x h1 h2 h3 hx
  rw [h1, h2, hΦΨ hx, h3]

/-- *Undoing a change of variables by precomposition.* Let {lean}`Ψ` be a change of variables of
order {lean}`k` from $`V \subseteq \Omega` into {lean}`U` with $`\Phi \circ \Psi = id` on {lean}`V`.
If the value of $`w \in W^{k,p}(U)` is $`u \circ \Phi` almost everywhere on {lean}`U`, then the
value of $`w \circ \Psi \in W^{k,p}(V)` is that of the restriction of {lean}`u` to {lean}`V`. -/
theorem value_compL_eq_value_restrictL {Omega : Opens E} {Ψ : E → E} {L' c' : ℝ}
    (hV : V ≤ Omega) (hΨ : IsChangeOfVariables k V U Ψ L' c') (hΦΨ : RightInvOn Ψ Φ V)
    {u : W1p mu Omega p} {w : Wkp mu U p k}
    (hw : value k w =ᵐ[mu.restrict U] fun y => W1p.value u (Φ y)) :
    value k (compL hΨ w) = W1p.value (W1p.restrictL hV u) :=
  value_eq_value_restrictL_of_ae_eq_comp hV hΨ hΦΨ hw (value_compL_ae hΨ w)

/-- *Pulling $`W^{k,p}` back from a straightened side.* Let {lean}`Φ` be a change of variables from
{lean}`Ω'` into $`D \subseteq \Omega`, and {lean}`Ψ` one of any order from $`\Omega \cap V` into
$`\Omega' \cap V''` with $`\Phi \circ \Psi = id` on $`\Omega \cap V`. If $`u \circ \Phi` is the
value of $`w \in W^{k,p}(\Omega' \cap V'')`, then every $`w' \in W^{k,p}(\Omega \cap V)` whose value
is $`w \circ \Psi` almost everywhere has the value of the restriction of {lean}`u` to
$`\Omega \cap V`. -/
theorem value_eq_value_restrictL_of_w1pCompL {Omega D V Ω' V'' : Opens E} {Ψ : E → E} {j : ℕ}
    {L' c' : ℝ} (hp : p ≠ ⊤) (hD : D ≤ Omega)
    (hΦ : IsChangeOfVariables 1 Ω' D Φ L c)
    (hΨ : IsChangeOfVariables j (Omega ⊓ V) (Ω' ⊓ V'') Ψ L' c')
    (hΦΨ : RightInvOn Ψ Φ (Omega ⊓ V : Opens E)) {u : W1p mu Omega p}
    {w : Wkp mu (Ω' ⊓ V'') p k}
    (hw : value k w =
      W1p.value (W1p.restrictL inf_le_left (hΦ.w1pCompL hp (W1p.restrictL hD u))))
    {w' : Wkp mu (Omega ⊓ V) p k}
    (hw' : value k w' =ᵐ[mu.restrict (Omega ⊓ V : Opens E)] fun x => value k w (Ψ x)) :
    value k w' = W1p.value (W1p.restrictL inf_le_left u) := by
  refine value_eq_value_restrictL_of_ae_eq_comp inf_le_left hΨ hΦΨ ?_ hw'
  have hΩ'V : ((Ω' ⊓ V'' : Opens E) : Set E) ⊆ Ω' := fun x hx => hx.1
  rw [hw]
  filter_upwards [W1p.value_restrictL_ae (mu := mu) (p := p) (inf_le_left : Ω' ⊓ V'' ≤ Ω') _,
    ae_restrict_of_ae_restrict_of_subset hΩ'V
      (hΦ.value_w1pCompL_ae hp (W1p.restrictL hD u)),
    ae_restrict_of_ae_restrict_of_subset hΩ'V
      (hΦ.ae_comp (W1p.value_restrictL_ae hD u))] with x h1 h2 h3
  rw [h1, h2, h3]

/-- *Zero boundary values along a straightening chart.* Let {lean}`Φ` be a change of variables of
order one from {lean}`Ω'` into $`\Omega \cap O`, with continuous left inverse {lean}`Ψ` mapping
$`\Omega \cap O` into {lean}`Ω'`, and let {lean}`Φ` be continuous on an open {lean}`U''` that it
maps into {lean}`O`. If $`\chi u \in W_0^{1,p}(\Omega)` for every smooth $`\chi` compactly supported
in {lean}`O`, then $`\psi v \in W_0^{1,p}(\Omega')` for every $`v \in W^{2,p}(\Omega')` with value
$`u \circ \Phi` and every smooth {lean}`ψ` compactly supported in {lean}`U''`. This is
{name}`TauCeti.Wkp.IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_w1pCompL` for the
first-order part of $`u \in W^{2,p}(\Omega)`. -/
theorem IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_of_ae_eq {Omega O Ω' U'' : Opens E}
    {Ψ : E → E} (hΦ : IsChangeOfVariables 1 Ω' (Omega ⊓ O) Φ L c) (hp : p ≠ ⊤)
    (hΦc : ContinuousOn Φ U'') (hΦU'' : MapsTo Φ U'' O) (hΨc : ContinuousOn Ψ (Omega ⊓ O : Opens E))
    (hΨmaps : MapsTo Ψ (Omega ⊓ O : Opens E) Ω') (hΨΦ : LeftInvOn Ψ Φ Ω') {u : Wkp mu Omega p 2}
    (hu0 : ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      ∃ w : W1p0 mu Omega p,
        W1p.value (w : W1p mu Omega p) =ᵐ[mu.restrict Omega] fun x => χ x * value 2 u x)
    {v : Wkp mu Ω' p 2} (hv : value 2 v =ᵐ[mu.restrict Ω'] fun x => value 2 u (Φ x))
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ U'') :
    ∃ w : W1p0 mu Ω' p, W1p.value (w : W1p mu Ω' p) =ᵐ[mu.restrict Ω']
      fun x => ψ x * value 2 v x := by
  obtain ⟨w, hw⟩ := hΦ.exists_w1p0_value_ae_eq_mul_value_w1pCompL hp hΦc hΨc hΨmaps hΨΦ hΦU''
    (u := lowerOrder 1 u) (fun χ hχ hχc hχs => by
      simpa only [value_lowerOrder_one] using hu0 χ hχ hχc hχs) ψ hψ hψc hψs
  refine ⟨w, hw.trans ?_⟩
  filter_upwards [hΦ.value_w1pCompL_ae hp (W1p.restrictL inf_le_left (lowerOrder 1 u)),
    hΦ.ae_comp (W1p.value_restrictL_ae inf_le_left (lowerOrder 1 u)), hv] with x h1 h2 h3
  rw [h1, h2, h3, value_lowerOrder_one]

/-- *Zero boundary values along a straightening chart of order two.* Let {lean}`Φ` be a change of
variables of order two from {lean}`Ω'` into $`\Omega \cap O`, with continuous left inverse {lean}`Ψ`
mapping $`\Omega \cap O` into {lean}`Ω'`, and let {lean}`Φ` be continuous on an open {lean}`U''`
that it maps into {lean}`O`. If $`\chi u \in W_0^{1,p}(\Omega)` for every smooth $`\chi` compactly
supported in {lean}`O`, then $`\psi (u \circ \Phi) \in W_0^{1,p}(\Omega')` for every smooth
{lean}`ψ` compactly supported in {lean}`U''`. This is
{name}`TauCeti.Wkp.IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_of_ae_eq` for
{name}`TauCeti.Wkp.compL`. -/
theorem IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_compL {Omega O Ω' U'' : Opens E}
    {Ψ : E → E} (hΦ : IsChangeOfVariables 2 Ω' (Omega ⊓ O) Φ L c) (hp : p ≠ ⊤)
    (hΦc : ContinuousOn Φ U'') (hΦU'' : MapsTo Φ U'' O) (hΨc : ContinuousOn Ψ (Omega ⊓ O : Opens E))
    (hΨmaps : MapsTo Ψ (Omega ⊓ O : Opens E) Ω') (hΨΦ : LeftInvOn Ψ Φ Ω') {u : Wkp mu Omega p 2}
    (hu0 : ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
      ∃ w : W1p0 mu Omega p,
        W1p.value (w : W1p mu Omega p) =ᵐ[mu.restrict Omega] fun x => χ x * value 2 u x)
    (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ U'') :
    ∃ w : W1p0 mu Ω' p, W1p.value (w : W1p mu Ω' p) =ᵐ[mu.restrict Ω']
      fun x => ψ x * value 2 (compL hΦ (restrictL inf_le_left 2 u)) x := by
  refine (hΦ.mono one_le_two).exists_w1p0_value_ae_eq_mul_value_of_ae_eq hp hΦc hΦU'' hΨc hΨmaps
    hΨΦ hu0 ?_ ψ hψ hψc hψs
  filter_upwards [value_compL_ae hΦ (restrictL inf_le_left 2 u),
    hΦ.ae_comp (value_restrictL_ae inf_le_left 2 u)] with x h1 h2
  rw [h1, h2]

end TauCeti.Wkp
