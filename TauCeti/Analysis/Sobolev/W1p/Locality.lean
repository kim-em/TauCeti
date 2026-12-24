/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Multiplication
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.BumpFunction.AEEq
import scripts.DocRoles

set_option doc.verso true

/-!
# Operators on $`W^{1,p}(\Omega)` commuting with smooth multiplication

Let $`T` be a bounded linear operator from $`W^{1,p}(\Omega)` to $`L^q(\sigma)`, such as a boundary
trace. This file proves two generic facts about such operators, which need nothing about the shape
of $`\Omega`.

* If $`T` sends every function continuous on $`\operatorname{closure}(\Omega)` to itself, and
  restrictions of test functions are dense in $`W^{1,p}(\Omega)`, then $`T(\psi u) = \psi \, T(u)`
  for every smooth $`\psi` bounded together with its gradient on $`\Omega`
  ({forward}`TauCeti.W1p.apply_contDiffSMul_ae_of_denseRange`).
* If $`T(\psi u) = \psi \, T(u)` for all such $`\psi`, then $`T` is *local*, even without linearity:
  $`T(u)` on an open set $`U` depends only on $`u` on $`\Omega \cap U`
  ({forward}`TauCeti.W1p.apply_ae_eq_of_value_ae_eq_inter`), and if $`T` moreover sends functions
  continuous on $`\operatorname{closure}(\Omega)` to themselves, then $`T(u) = f` on $`U` as soon as
  $`u = f` on $`\Omega \cap U` for some $`f` continuous on $`\operatorname{closure}(\Omega) \cap U`
  ({forward}`TauCeti.W1p.apply_ae_eq_of_continuousOn_inter`).

For the locality statements, choose near each point of $`U` a smooth cutoff $`\psi` with compact
support in $`U` that equals $`1` near the point. Then $`\psi u` depends only on $`u` on
$`\Omega \cap U` ({forward}`TauCeti.W1p.value_contDiffSMul_ae_of_value_ae_eq_inter`), and so does
$`\psi \, T(u) = T(\psi u)`. Countably many such neighbourhoods cover $`U`
({name}`IsOpen.ae_eq_restrict_of_forall_contDiff_smul_ae_eq`).

## Main declarations

* {forward}`TauCeti.W1p.apply_contDiffSMul_ae_of_denseRange`: a bounded operator with the classical
  values on functions continuous up to the boundary commutes with smooth bounded multiplication.
* {forward}`TauCeti.W1p.value_contDiffSMul_ae_of_value_ae_eq_inter`: the product with a cutoff
  supported in $`U` depends only on the function on $`\Omega \cap U`.
* {forward}`TauCeti.W1p.apply_ae_eq_of_value_ae_eq_inter`,
  {forward}`TauCeti.W1p.apply_ae_eq_of_continuousOn_inter`: locality of an operator commuting with
  smooth bounded multiplication.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.5, Theorem 1.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Gradient Distributions

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] {σ : Measure F} {ψ : F → ℝ} {M : ℝ} {U : Set F}

/-- *A boundary-value operator commutes with smooth bounded multiplication.* Let {lean}`T` be a
bounded linear operator from $`W^{1,p}(\Omega)` to $`L^q(\sigma)`, for a measure {lean}`σ` carried
by $`\operatorname{closure}(\Omega)`, that sends every {lean}`u` represented by a function $`f`
continuous on $`\operatorname{closure}(\Omega)` to $`f`. If the restrictions to {lean}`Ω` of test
functions on the whole space are dense in $`W^{1,p}(\Omega)`, then $`T(\psi u) = \psi \, T(u)`
almost everywhere for {lean}`σ`, for every smooth {lean}`ψ` bounded together with its gradient on
{lean}`Ω`. The trace operators of bounded Lipschitz domains are such operators. The density argument
is adapted from the flat version
{name (scope := "TauCeti.Analysis.Sobolev.Trace.Multiplication")}`TauCeti.W1p.hyperplaneTrace_contDiffSMul_ae`
in {module -checked}`TauCeti.Analysis.Sobolev.Trace.Multiplication`. -/
theorem W1p.apply_contDiffSMul_ae_of_denseRange [Fact (1 ≤ q)] {T : W1p mu Ω p →L[ℝ] Lp ℝ q σ}
    (hd : DenseRange fun φ : 𝓓((⊤ : Opens F), ℝ) =>
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p φ))
    (hT : ∀ (u : W1p mu Ω p) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T u =ᵐ[σ] f)
    (hσ : ∀ᵐ x ∂σ, x ∈ closure (Ω : Set F)) (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : W1p mu Ω p) :
    T (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[σ] fun x => ψ x * T u x := by
  -- `σ` lives on `closure Ω`, where `ψ` is still bounded by `M`.
  have hB : MemLp ψ ∞ σ := memLp_top_of_bound hψ.continuous.aestronglyMeasurable M <|
    hσ.mono fun x hx => closure_minimal (fun y hy => (Real.norm_eq_abs _).trans_le (hψM y hy))
      (isClosed_le hψ.continuous.norm continuous_const) hx
  let S : Lp ℝ q σ →L[ℝ] Lp ℝ q σ :=
    (ContinuousLinearMap.lsmul ℝ ℝ).holderL σ ∞ q q (hB.toLp ψ)
  have hS (f : Lp ℝ q σ) : S f =ᵐ[σ] fun x => ψ x * f x := by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := q) (hB.toLp ψ) f,
      hB.coeFn_toLp] with x hx hψx
    simpa only [S, ContinuousLinearMap.holderL_apply_apply, hψx,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hx
  -- Both sides are continuous in `u`, so it suffices to check restrictions of test functions.
  have heq : T (W1p.contDiffSMul ψ hψ hM hψM hgM u) = S (T u) := by
    refine hd.induction_on u (isClosed_eq ?_ ?_) fun φ => ?_
    · exact (T.continuous.comp (W1p.contDiffSMulL ψ hψ hM hψM hgM).continuous).congr fun v =>
        congrArg _ (W1p.contDiffSMulL_apply hψ hM hψM hgM v)
    · exact S.continuous.comp T.continuous
    have hφ := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : Ω ≤ ⊤) φ
    refine Lp.ext <| (hT _ _ (hψ.continuous.mul φ.continuous).continuousOn
      (Filter.EventuallyEq.trans (W1p.value_contDiffSMul_ae hψ hM hψM hgM _)
        (Filter.EventuallyEq.rfl.smul hφ))).trans ?_
    exact ((hS _).trans (Filter.EventuallyEq.rfl.mul (hT _ _ φ.continuous.continuousOn hφ))).symm
  exact (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ q σ => (f : F → ℝ)) heq)).trans
    (hS _)

/-- *Multiplication by a cutoff only sees the function on its support.* If {lean}`ψ` is supported in
{lean}`U` and $`u = g` almost everywhere on $`\Omega \cap U`, then $`\psi u = \psi g` almost
everywhere on {lean}`Ω`. -/
theorem W1p.value_contDiffSMul_ae_of_value_ae_eq_inter (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (hts : tsupport ψ ⊆ U)
    {u : W1p mu Ω p} {g : F → ℝ} (hu : W1p.value u =ᵐ[mu.restrict ((Ω : Set F) ∩ U)] g) :
    W1p.value (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[mu.restrict (Ω : Set F)]
      fun x => ψ x * g x := by
  -- Only the measurable piece `Ω ∩ tsupport ψ` of `Ω ∩ U` matters.
  have hu' := (ae_restrict_iff' (Ω.isOpen.measurableSet.inter
    (isClosed_tsupport ψ).measurableSet)).1
    (ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_right _ hts) hu)
  filter_upwards [W1p.value_contDiffSMul_ae hψ hM hψM hgM u, ae_restrict_of_ae hu',
    ae_restrict_mem Ω.isOpen.measurableSet] with x hxu hx hxΩ
  rw [hxu, smul_eq_mul]
  by_cases hxs : x ∈ tsupport ψ
  · rw [hx ⟨hxΩ, hxs⟩]
  · rw [image_eq_zero_of_notMem_tsupport hxs, zero_mul, zero_mul]

/-- *Operators commuting with smooth multiplication are local.* Let {lean}`T` be a map, not
necessarily linear, from $`W^{1,p}(\Omega)` to $`L^q(\sigma)` with $`T(\psi u) = \psi \, T(u)` for
every smooth $`\psi` bounded together with its gradient on {lean}`Ω`. If $`u = v` almost everywhere
on $`\Omega \cap U`, for an open set {lean}`U`, then {lean}`T u = T v` almost everywhere on
{lean}`U` for {lean}`σ`. -/
theorem W1p.apply_ae_eq_of_value_ae_eq_inter {T : W1p mu Ω p → Lp ℝ q σ}
    (hmul : ∀ (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ) (M : ℝ) (hM : 0 ≤ M)
      (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : W1p mu Ω p),
      T (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[σ] fun x => ψ x * T u x)
    (hU : IsOpen U) {u v : W1p mu Ω p}
    (huv : W1p.value u =ᵐ[mu.restrict ((Ω : Set F) ∩ U)] W1p.value v) :
    T u =ᵐ[σ.restrict U] T v := by
  refine hU.ae_eq_restrict_of_forall_contDiff_smul_ae_eq fun ψ hψ hcpt hts => ?_
  simp only [smul_eq_mul]
  obtain ⟨M, hM, hψM, hgM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  -- The cutoff vanishes off `U`, so `ψ u = ψ v`.
  have heq : W1p.contDiffSMul ψ hψ hM (fun x _ => hψM x) (fun x _ => hgM x) u =
      W1p.contDiffSMul ψ hψ hM (fun x _ => hψM x) (fun x _ => hgM x) v :=
    W1p.ext_value (Lp.ext
      ((W1p.value_contDiffSMul_ae_of_value_ae_eq_inter hψ hM _ _ hts huv).trans
        (W1p.value_contDiffSMul_ae_of_value_ae_eq_inter hψ hM _ _ hts
          Filter.EventuallyEq.rfl).symm))
  exact (hmul ψ hψ M hM _ _ u).symm.trans
    ((EventuallyEq.of_eq (congrArg (fun w => (T w : F → ℝ)) heq)).trans (hmul ψ hψ M hM _ _ v))

/-- *Local boundary values of continuous functions.* Let {lean}`T` be a map, not necessarily linear,
from $`W^{1,p}(\Omega)` to $`L^q(\sigma)` with $`T(\psi u) = \psi \, T(u)` for every smooth $`\psi`
bounded together with its gradient on {lean}`Ω`, and sending every {lean}`u` represented by a
function continuous on $`\operatorname{closure}(\Omega)` to that function. If {lean}`u` agrees
almost everywhere on $`\Omega \cap U`, for an open set {lean}`U`, with a function {lean}`f`
continuous on {lean}`closure Ω ∩ U`, then {lean}`T u = f` almost everywhere on {lean}`U` for
{lean}`σ`. -/
theorem W1p.apply_ae_eq_of_continuousOn_inter {T : W1p mu Ω p → Lp ℝ q σ}
    (hmul : ∀ (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ) (M : ℝ) (hM : 0 ≤ M)
      (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) (u : W1p mu Ω p),
      T (W1p.contDiffSMul ψ hψ hM hψM hgM u) =ᵐ[σ] fun x => ψ x * T u x)
    (hT : ∀ (u : W1p mu Ω p) (f : F → ℝ), ContinuousOn f (closure (Ω : Set F)) →
      W1p.value u =ᵐ[mu.restrict (Ω : Set F)] f → T u =ᵐ[σ] f)
    (hU : IsOpen U) {u : W1p mu Ω p} {f : F → ℝ} (hf : ContinuousOn f (closure (Ω : Set F) ∩ U))
    (hu : W1p.value u =ᵐ[mu.restrict ((Ω : Set F) ∩ U)] f) :
    T u =ᵐ[σ.restrict U] f := by
  refine hU.ae_eq_restrict_of_forall_contDiff_smul_ae_eq fun ψ hψ hcpt hts => ?_
  simp only [smul_eq_mul]
  obtain ⟨M, hM, hψM, hgM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hcpt
  -- `ψ f` is continuous on `closure Ω`: near points off `U` it vanishes identically.
  have hcont : ContinuousOn (fun x => ψ x * f x) (closure (Ω : Set F)) := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact hψ.continuous.continuousWithinAt.mul ((hf x ⟨hx, hxU⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin _ (hU.mem_nhds hxU)))
    refine ((continuousAt_const : ContinuousAt (fun _ : F => (0 : ℝ)) x).congr
      ?_).continuousWithinAt
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds fun h => hxU (hts h)] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  exact (hmul ψ hψ M hM _ _ u).symm.trans (hT _ _ hcont
    (W1p.value_contDiffSMul_ae_of_value_ae_eq_inter hψ hM (fun x _ => hψM x) (fun x _ => hgM x)
      hts hu))

end TauCeti
