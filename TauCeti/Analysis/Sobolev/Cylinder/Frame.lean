/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.Strip.Frame
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import TauCeti.Analysis.ODE.FrameTrivialization
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.Constructions.SumProd
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp
import TauCeti.Analysis.Normed.Operator.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Changes of frame on the Sobolev space of the cylinder

Let $`\Phi : \mathbb{R} \times \mathbb{R} \to L(V, W)` be a frame on the cylinder
$`\mathbb{R} \times S^1`: a $`C^2` family of linear maps of period one in $`t`, bounded together
with its derivative. Reading sections of the trivial bundle with fibre $`V` in the frame,
$`\xi \mapsto (w \mapsto \Phi(w)(\xi(w)))`, acts on jets through the coefficient field
{name}`TauCeti.StripSobolev.frameJetCoeff` of Φ, and this file shows that it acts on the Sobolev
spaces of the cylinder:

* it maps test sections to test sections ({forward}`TauCeti.CylinderSobolev.frame_mem_testSection`),
  so it maps $`W^{1,p}(\mathbb{R} \times S^1, V)` into $`W^{1,p}(\mathbb{R} \times S^1, W)` for
  every exponent $`p \ge 1`, through the bounded operator {name}`TauCeti.StripSobolev.frameL` of
  changes of frame on spaces of jets;
* if $`\Psi z` is a two-sided inverse of $`\Phi z` and $`\Psi` is $`C^2` and bounded, then $`\Psi`
  is a frame as well, and reading in a frame is an isomorphism of Sobolev spaces
  $`W^{1,p}(\mathbb{R} \times S^1, V) \simeq W^{1,p}(\mathbb{R} \times S^1, W)`
  ({name}`TauCeti.StripSobolev.frameEquiv`). The inverse frame $`\Psi` has period one in $`t`
  ({forward}`TauCeti.CylinderSobolev.periodic_of_comp_eq_id`) and a bounded derivative
  automatically, so only $`\Phi` needs these hypotheses
  ({forward}`TauCeti.CylinderSobolev.exists_frameEquiv_of_comp_eq_id`).

Consequently Fredholmness and the index of first-order operators on the cylinder do not depend on
the frame in which they are written, for any exponent $`p \ge 1`. If
$`D : W^{1,p}(\mathbb{R} \times S^1, W) \to L^p(\mathbb{R} \times S^1, U)` has coefficient field
$`M`, then $`D` composed with the change of frame is the operator of the coefficient field
$`M \circ \operatorname{frameJetCoeff}(\Phi)`, which is Fredholm exactly when $`D` is, with the same
index ({forward}`TauCeti.CylinderSobolev.isFredholm_jetOperator_comp_frameJetCoeff_iff`,
{forward}`TauCeti.CylinderSobolev.index_jetOperator_comp_frameJetCoeff`). For operators
$`\partial s + A \partial t + C` ({name}`TauCeti.firstOrderJetCoeff`), reading in the frame $`\Phi`
and applying $`\Psi = \Phi^{-1}` gives the operator
$`\partial s + (\Psi A \Phi) \partial t + \Psi (C \Phi + \partial s \Phi + A \partial t \Phi)` of
the same form ({name}`TauCeti.StripSobolev.comp_firstOrderJetCoeff_comp_frameJetCoeff`), and the two
are Fredholm together, with equal indices
({forward}`TauCeti.CylinderSobolev.isFredholm_jetOperator_firstOrderJetCoeff_frame_iff`,
{forward}`TauCeti.CylinderSobolev.index_jetOperator_firstOrderJetCoeff_frame`). The multiplication
by $`\Psi` on $`L^p` used for the target is invertible by
{name}`MeasureTheory.Lp.isInvertible_operatorMultiplication_of_comp_eq_id`. A $`C^1` frame of
invertible maps that, far out on each end, does not depend on $`s` is bounded together with its
derivative and its inverses
({forward}`TauCeti.CylinderSobolev.exists_forall_norm_le_of_eq_comp_snd`), as these bounds require,
and so is one whose values, inverses and derivatives converge uniformly at both ends
({forward}`TauCeti.CylinderSobolev.exists_forall_norm_le_of_tendstoUniformlyOn_frame`), or one equal
near each end to $`G\pm(t, u)` along a map $`u` whose loops and derivative converge uniformly to
those of stationary cylinders
({forward}`TauCeti.CylinderSobolev.exists_forall_norm_le_of_tendstoUniformlyOn_fderiv`).

For a linearized Floer operator $`\partial s + J \partial t + C` written in a trivialization along a
cylinder, this says that its Fredholm property and index do not depend on the trivialization. For a
loop of frames $`\Phi_t` that does not depend on $`s` and intertwines $`{J_0}_t` with $`J_t`, the
operator $`\partial s + J_t (\partial t - S(s, t))` becomes
$`\partial s + {J_0}_t (\partial t - S_{\Phi}(s, t))` with
$`S_{\Phi}(s, \cdot) = \Phi^{-1} (S(s, \cdot) \Phi - \Phi')` the trivialized coefficient
({name}`TauCeti.trivializedCoeff`), and the two operators are Fredholm together, with equal indices
({forward}`TauCeti.CylinderSobolev.isFredholm_jetOperator_firstOrderJetCoeff_trivializedCoeff_iff`,
{forward}`TauCeti.CylinderSobolev.index_jetOperator_firstOrderJetCoeff_trivializedCoeff`), and one
is an isomorphism exactly when the other is
({forward}`TauCeti.CylinderSobolev.isInvertible_jetOperator_firstOrderJetCoeff_trivializedCoeff_iff`).
The ends $`\partial s + J (\partial t - S_{\pm})` are trivialized along the same loop, so when two
trivializations differ by a loop $`g` of symplectic maps the Conley–Zehnder indices of both ends
shift by the same amount $`2 \mu(g)`
({name (scope := "TauCeti.Geometry.Symplectic.ConleyZehnder.FrameChange")}`TauCeti.SymplecticForm.conleyZehnderIndex_frameChange`),
while the index of the cylinder operator does not change.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Appendix C, on real Cauchy–Riemann operators in trivializations and their Fredholm theory.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2.
-/

public section

noncomputable section

open MeasureTheory Filter Function Topology
open scoped ENNReal

namespace TauCeti.CylinderSobolev

open StripSobolev

variable {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Reading sections in a frame -/

section Frame

variable {Φ : ℝ × ℝ → V →L[ℝ] W}

/-- Reading a test section in a $`C^2` frame of period one in $`t` gives a test section. -/
theorem frame_mem_testSection (hΦ : ContDiff ℝ 2 Φ) (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t))
    {ξ : ℝ × ℝ → V} (hξ : ξ ∈ testSection V) : (fun w ↦ Φ w (ξ w)) ∈ testSection W := by
  obtain ⟨hξ2, hξp, R, hR⟩ := mem_testSection_iff.1 hξ
  exact mem_testSection_iff.2 ⟨hΦ.clm_apply hξ2, fun s t ↦ by simp only [hΦp, hξp],
    R, fun s t hs ↦ by simp only [hR s t hs, map_zero]⟩

end Frame

/-! ### Inverse frames -/

section Inverse

variable {Φ : ℝ × ℝ → V →L[ℝ] W} {Ψ : ℝ × ℝ → W →L[ℝ] V} {B B' D : ℝ}

/-- A pointwise two-sided inverse of a frame of period one in {lean}`t` has period one in {lean}`t`.
-/
theorem periodic_of_comp_eq_id (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t))
    (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
    (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W) (s t : ℝ) :
    Ψ (s, t + 1) = Ψ (s, t) := by
  rw [← ContinuousLinearMap.inverse_eq (hΦΨ (s, t + 1)) (hΨΦ (s, t + 1)),
    ← ContinuousLinearMap.inverse_eq (hΦΨ (s, t)) (hΨΦ (s, t)), hΦp]

/-- *Reading in a frame is an isomorphism of Sobolev spaces.* For a $`C^2` frame {lean}`Φ` of period
one in $`t`, bounded together with its derivative, whose pointwise inverse {lean}`Ψ` is $`C^2` and
bounded, reading sections in the frame {lean}`Φ` ({name}`TauCeti.StripSobolev.frameL`) is an
isomorphism $`W^{1,p}(\mathbb{R} \times S^1, V) \simeq W^{1,p}(\mathbb{R} \times S^1, W)`
({name}`TauCeti.StripSobolev.frameEquiv`). The inverse frame {lean}`Ψ` has period one in $`t` and a
bounded derivative $`d\Psi = -\Psi \, d\Phi \, \Psi` automatically. -/
theorem exists_frameEquiv_of_comp_eq_id (hΦ : ContDiff ℝ 2 Φ) (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t))
    (hΦB : ∀ z, ‖Φ z‖ ≤ B) (hΦ'B : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B') (hΨ : ContDiff ℝ 2 Ψ)
    (hΨB : ∀ z, ‖Ψ z‖ ≤ D) (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
    (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W) :
    ∃ e : W1p V p ≃L[ℝ] W1p W p,
      (e : W1p V p →L[ℝ] W1p W p) =
        frameL hΦ (fun _ ↦ frame_mem_testSection hΦ hΦp) hΦB hΦ'B := by
  have hΨp := periodic_of_comp_eq_id hΦp hΨΦ hΦΨ
  have hΨ'B z := norm_fderiv_le_of_comp_eq_id (hΦ.differentiable (by norm_num) z)
    (hΨ.differentiable (by norm_num) z) (hΨB z) (hΦ'B z) hΨΦ hΦΨ
  exact ⟨frameEquiv hΦ (fun _ ↦ frame_mem_testSection hΦ hΦp) hΦB hΦ'B hΨ
    (fun _ ↦ frame_mem_testSection hΨ hΨp) hΨB hΨ'B hΨΦ hΦΨ, coe_frameEquiv ..⟩

end Inverse

/-- A $`C^1` family {lean}`Φ` of invertible maps on the cylinder, of period one in $`t`, whose
values, inverses and derivatives in $`s` and $`t` converge uniformly on $`[0, 1]` at both ends, is
bounded together with its derivative and its inverses. Frames that do not depend on $`s` far out are
{forward}`TauCeti.CylinderSobolev.exists_forall_norm_le_of_eq_comp_snd`. -/
theorem exists_forall_norm_le_of_tendstoUniformlyOn_frame [CompleteSpace V]
    {Φ : ℝ × ℝ → V →L[ℝ] W} (hΦ : ContDiff ℝ 1 Φ) (hΦi : ∀ z, (Φ z).IsInvertible)
    (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t))
    {fm fp : ℝ → (V →L[ℝ] W) × (W →L[ℝ] V) × (V →L[ℝ] W) × (V →L[ℝ] W)}
    (hfm : TendstoUniformlyOn (fun s t ↦ (Φ (s, t), (Φ (s, t)).inverse,
      fderiv ℝ Φ (s, t) (1, 0), fderiv ℝ Φ (s, t) (0, 1))) fm atBot (Set.Icc 0 1))
    (hfp : TendstoUniformlyOn (fun s t ↦ (Φ (s, t), (Φ (s, t)).inverse,
      fderiv ℝ Φ (s, t) (1, 0), fderiv ℝ Φ (s, t) (0, 1))) fp atTop (Set.Icc 0 1)) :
    ∃ B B' D : ℝ, (∀ z, ‖Φ z‖ ≤ B) ∧ (∀ z, ‖fderiv ℝ Φ z‖ ≤ B') ∧
      ∀ z, ‖(Φ z).inverse‖ ≤ D := by
  have hdΦ := hΦ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn
    (f := fun z ↦ (Φ z, (Φ z).inverse, fderiv ℝ Φ z (1, 0), fderiv ℝ Φ z (0, 1)))
    (hΦ.continuous.prodMk ((hΦ.clm_inverse hΦi).continuous.prodMk
      ((hdΦ.clm_apply continuous_const).prodMk (hdΦ.clm_apply continuous_const))))
    (fun s t ↦ by simp only [hΦp, fderiv_add_snd_of_periodic_snd (𝕜 := ℝ) hΦp]) hfm hfp
  refine ⟨C, C + C, C, fun z ↦ (_root_.norm_fst_le _).trans (hC z), fun z ↦ ?_,
    fun z ↦ ((_root_.norm_fst_le _).trans (_root_.norm_snd_le _)).trans (hC z)⟩
  exact (fderiv ℝ Φ z).opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one.trans (add_le_add
    ((((_root_.norm_fst_le _).trans (_root_.norm_snd_le _)).trans
      (_root_.norm_snd_le _)).trans (hC z))
    ((((_root_.norm_snd_le _).trans (_root_.norm_snd_le _)).trans
      (_root_.norm_snd_le _)).trans (hC z)))

/-- A $`C^1` family {lean}`Φ` of invertible maps on the cylinder, of period one in $`t`, which for
$`s \le -R` and for $`s \ge R` does not depend on $`s`, is bounded together with its derivative and
its inverses. -/
theorem exists_forall_norm_le_of_eq_comp_snd [CompleteSpace V] {Φ : ℝ × ℝ → V →L[ℝ] W}
    (hΦ : ContDiff ℝ 1 Φ) (hΦi : ∀ z, (Φ z).IsInvertible)
    (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t)) {R : ℝ} (hm : ∀ s ≤ -R, ∀ t, Φ (s, t) = Φ (-R, t))
    (hp : ∀ s, R ≤ s → ∀ t, Φ (s, t) = Φ (R, t)) :
    ∃ B B' D : ℝ, (∀ z, ‖Φ z‖ ≤ B) ∧ (∀ z, ‖fderiv ℝ Φ z‖ ≤ B') ∧
      ∀ z, ‖(Φ z).inverse‖ ≤ D := by
  -- Far out, `dΦ` is the derivative of a function of `t` alone.
  have hd (b : ℝ) (z : ℝ × ℝ) (hz : Φ =ᶠ[𝓝 z] fun w ↦ Φ (b, w.2)) :
      fderiv ℝ Φ z = fderiv ℝ (fun w : ℝ × ℝ ↦ Φ (b, w.2)) (0, z.2) := by
    rw [hz.fderiv_eq, ← Function.comp_def (fun t ↦ Φ (b, t)) Prod.snd, fderiv_comp_snd,
      fderiv_comp_snd]
  -- So far out the values, inverses and derivatives are a constant loop in `s`.
  have hlim (b : ℝ) {l : Filter ℝ} (h : ∀ᶠ s in l, ∀ t, Φ =ᶠ[𝓝 (s, t)] fun w ↦ Φ (b, w.2)) :
      TendstoUniformlyOn (fun s t ↦ (Φ (s, t), (Φ (s, t)).inverse,
        fderiv ℝ Φ (s, t) (1, 0), fderiv ℝ Φ (s, t) (0, 1)))
        (fun t ↦ (Φ (b, t), (Φ (b, t)).inverse,
          fderiv ℝ (fun w : ℝ × ℝ ↦ Φ (b, w.2)) (0, t) (1, 0),
          fderiv ℝ (fun w : ℝ × ℝ ↦ Φ (b, w.2)) (0, t) (0, 1))) l (Set.Icc 0 1) :=
    (tendstoUniformlyOn_const _ l _).congr (h.mono fun s hs t _ ↦ by
      simp only [hd b (s, t) (hs t), (hs t).eq_of_nhds])
  exact exists_forall_norm_le_of_tendstoUniformlyOn_frame hΦ hΦi hΦp
    (hlim (-R) (eventually_atBot.2 ⟨-R - 1, fun s hs t ↦
      eventuallyEq_comp_snd_of_lt hm (by simp only; linarith)⟩))
    (hlim R (eventually_atTop.2 ⟨R + 1, fun s hs t ↦
      eventuallyEq_comp_snd_of_gt hp (by simp only; linarith)⟩))

/-- *Bounds on frames along a map whose derivative converges.* Let {lean}`Φ` be a $`C^1` family of
invertible maps on the cylinder, of period one in $`t`, equal near the points of each end to
$`G\pm(t, u)` for $`C^1` families $`G\pm` of invertible maps. If the loops of {lean}`u` and its
derivative converge uniformly on $`[0, 1]` at the ends to $`C^1` loops $`x\pm` and to the
derivatives $`(a, b) \mapsto b x\pm'(t)` of the stationary cylinders over them, then {lean}`Φ` is
bounded together with its derivative and its inverses. -/
theorem exists_forall_norm_le_of_tendstoUniformlyOn_fderiv [CompleteSpace V] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Φ : ℝ × ℝ → V →L[ℝ] W} (hΦ : ContDiff ℝ 1 Φ)
    (hΦi : ∀ z, (Φ z).IsInvertible) (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t)) {u : ℝ × ℝ → X}
    (hu : ContDiff ℝ 1 u) {Gm Gp : ℝ × X → V →L[ℝ] W} (hGm : ContDiff ℝ 1 Gm)
    (hGmi : ∀ q, (Gm q).IsInvertible) (hGp : ContDiff ℝ 1 Gp) (hGpi : ∀ q, (Gp q).IsInvertible)
    (hm : ∀ᶠ s in atBot, ∀ t, ∀ᶠ w in 𝓝 (s, t), Φ w = Gm (w.2, u w))
    (hp : ∀ᶠ s in atTop, ∀ t, ∀ᶠ w in 𝓝 (s, t), Φ w = Gp (w.2, u w)) {xm xp : ℝ → X}
    (hxm : ContDiff ℝ 1 xm)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Set.Icc 0 1))
    (hduxm : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (fderiv ℝ xm t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) atBot (Set.Icc 0 1))
    (hxp : ContDiff ℝ 1 xp)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Set.Icc 0 1))
    (hduxp : TendstoUniformlyOn (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (fderiv ℝ xp t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) atTop (Set.Icc 0 1)) :
    ∃ B B' D : ℝ, (∀ z, ‖Φ z‖ ≤ B) ∧ (∀ z, ‖fderiv ℝ Φ z‖ ≤ B') ∧
      ∀ z, ‖(Φ z).inverse‖ ≤ D := by
  -- Far out, `Φ`, its inverses and its derivative are continuous functions of `(t, u, du)`, and
  -- the loops of `(u, du)` converge to those of the stationary cylinders.
  have hjet {x : ℝ → X} (hx : ContDiff ℝ 1 x) : ContinuousOn
      (fun t ↦ (x t, (fderiv ℝ x t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) (Set.Icc 0 1) :=
    (hx.continuous.prodMk
      ((hx.continuous_fderiv one_ne_zero).clm_comp continuous_const)).continuousOn
  have hpr : Continuous fun q : ℝ × X × (ℝ × ℝ →L[ℝ] X) ↦ (q.1, q.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  have hdc {G : ℝ × X → V →L[ℝ] W} (hG : ContDiff ℝ 1 G) :
      Continuous fun q : ℝ × X × (ℝ × ℝ →L[ℝ] X) ↦
        (fderiv ℝ G (q.1, q.2.1)).comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod q.2.2) :=
    ((hG.continuous_fderiv one_ne_zero).comp hpr).clm_comp
      ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_const.prodMk continuous_snd.snd))
  have hvm := huxm.prodMk_same hduxm
  have hvp := huxp.prodMk_same hduxp
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_periodic_of_eventually_eq_comp hΦ.continuous hΦp
    (v := fun z ↦ (u z, fderiv ℝ u z)) (hjet hxm) hvm (hjet hxp) hvp (hGm.continuous.comp hpr)
    (hGp.continuous.comp hpr) (hm.mono fun s hs t ↦ (hs t).self_of_nhds)
    (hp.mono fun s hs t ↦ (hs t).self_of_nhds)
  obtain ⟨D, hD⟩ := exists_forall_norm_le_of_periodic_of_eventually_eq_comp
    (hΦ.clm_inverse hΦi).continuous (fun s t ↦ by simp only [hΦp])
    (v := fun z ↦ (u z, fderiv ℝ u z)) (hjet hxm) hvm (hjet hxp) hvp
    ((hGm.clm_inverse hGmi).continuous.comp hpr) ((hGp.clm_inverse hGpi).continuous.comp hpr)
    (hm.mono fun s hs t ↦ by simp only [(hs t).self_of_nhds, Function.comp_apply])
    (hp.mono fun s hs t ↦ by simp only [(hs t).self_of_nhds, Function.comp_apply])
  obtain ⟨B', hB'⟩ := exists_forall_norm_le_of_periodic_of_eventually_eq_comp
    (hΦ.continuous_fderiv one_ne_zero) (fun s t ↦ fderiv_add_snd_of_periodic_snd hΦp s t)
    (v := fun z ↦ (u z, fderiv ℝ u z)) (hjet hxm) hvm (hjet hxp) hvp (hdc hGm) (hdc hGp)
    (hm.mono fun s hs t ↦ (EventuallyEq.fderiv_eq (hs t)).trans (fderiv_comp_snd_prodMk
      (hGm.differentiable one_ne_zero _) (hu.differentiable one_ne_zero _)))
    (hp.mono fun s hs t ↦ (EventuallyEq.fderiv_eq (hs t)).trans (fderiv_comp_snd_prodMk
      (hGp.differentiable one_ne_zero _) (hu.differentiable one_ne_zero _)))
  exact ⟨B, B', D, hB, hB', hD⟩

/-! ### Fredholm operators in a frame -/

section Fredholm

variable {Φ : ℝ × ℝ → V →L[ℝ] W} {Ψ : ℝ × ℝ → W →L[ℝ] V} {B B' D : ℝ}
  (hΦ : ContDiff ℝ 2 Φ) (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t))
  (hΦB : ∀ z, ‖Φ z‖ ≤ B) (hΦ'B : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B')
  (hΨ : ContDiff ℝ 2 Ψ) (hΨB : ∀ z, ‖Ψ z‖ ≤ D)
  (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
  (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W)
  {M : ℝ × ℝ → W × W × W →L[ℝ] U} (hM : MemLp M ∞ stripMeasure)

include hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ hM in
/-- *Fredholmness does not depend on the frame.* A first-order operator with coefficient field
{lean}`M` on $`W^{1,p}(\mathbb{R} \times S^1, W)` is Fredholm exactly when the operator with
coefficient field $`M \circ \operatorname{frameJetCoeff}(\Phi)` on
$`W^{1,p}(\mathbb{R} \times S^1, V)`, its reading in the frame {lean}`Φ`, is Fredholm. -/
theorem isFredholm_jetOperator_comp_frameJetCoeff_iff :
    ((jetOperator p stripMeasure fun z ↦ (M z).comp (frameJetCoeff Φ z)).comp
        (W1p V p).subtypeL).IsFredholm ↔
      ((jetOperator p stripMeasure M).comp (W1p W p).subtypeL).IsFredholm := by
  obtain ⟨e, he⟩ := exists_frameEquiv_of_comp_eq_id (p := p) hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ
  rw [← jetOperator_comp_subtypeL_comp_frameL hΦ (fun _ ↦ frame_mem_testSection hΦ hΦp) hΦB hΦ'B
    hM, ← he, ContinuousLinearMap.isFredholm_comp_equiv]

include hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ hM in
/-- *The index does not depend on the frame.* A first-order operator with coefficient field
{lean}`M` on $`W^{1,p}(\mathbb{R} \times S^1, W)` and its reading in the frame {lean}`Φ`, the
operator with coefficient field $`M \circ \operatorname{frameJetCoeff}(\Phi)` on
$`W^{1,p}(\mathbb{R} \times S^1, V)`, have the same index. -/
theorem index_jetOperator_comp_frameJetCoeff :
    ((jetOperator p stripMeasure fun z ↦ (M z).comp (frameJetCoeff Φ z)).comp
        (W1p V p).subtypeL).index =
      ((jetOperator p stripMeasure M).comp (W1p W p).subtypeL).index := by
  obtain ⟨e, he⟩ := exists_frameEquiv_of_comp_eq_id (p := p) hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ
  rw [← jetOperator_comp_subtypeL_comp_frameL hΦ (fun _ ↦ frame_mem_testSection hΦ hΦp) hΦB hΦ'B
    hM, ← he, ContinuousLinearMap.index_comp_equiv]

end Fredholm

/-! ### Operators $`\partial s + A \partial t + C` in a frame -/

section FirstOrder

variable {Φ : ℝ × ℝ → V →L[ℝ] W} {Ψ : ℝ × ℝ → W →L[ℝ] V} {B B' D : ℝ}
  (hΦ : ContDiff ℝ 2 Φ) (hΦp : ∀ s t, Φ (s, t + 1) = Φ (s, t))
  (hΦB : ∀ z, ‖Φ z‖ ≤ B) (hΦ'B : ∀ z, ‖fderiv ℝ Φ z‖ ≤ B')
  (hΨ : ContDiff ℝ 2 Ψ) (hΨB : ∀ z, ‖Ψ z‖ ≤ D)
  (hΨΦ : ∀ z, (Ψ z).comp (Φ z) = ContinuousLinearMap.id ℝ V)
  (hΦΨ : ∀ z, (Φ z).comp (Ψ z) = ContinuousLinearMap.id ℝ W)
  {A C : ℝ × ℝ → W →L[ℝ] W}
  (hAC : MemLp (fun z ↦ firstOrderJetCoeff (A z) (C z)) ∞ stripMeasure)

include hΨΦ hAC in
/-- The operator $`\partial s + A \partial t + C` read in the frame {lean}`Φ`, with {lean}`Ψ`
applied to its values, factors as multiplication by {lean}`Ψ` after $`\partial s + A \partial t + C`
after the change of frame. -/
private theorem jetOperator_firstOrderJetCoeff_frame_eq (hΨL : MemLp Ψ ∞ stripMeasure) :
    (jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff ((Ψ z).comp ((A z).comp (Φ z)))
        ((Ψ z).comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
          (A z).comp (fderiv ℝ Φ z (0, 1))))).comp (W1p V p).subtypeL =
      (Lp.operatorMultiplication p (hΨL.toLp Ψ)).comp
        (((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (A z) (C z)).comp
          (W1p W p).subtypeL).comp
            (frameL hΦ (fun _ ↦ frame_mem_testSection hΦ hΦp) hΦB hΦ'B)) := by
  rw [jetOperator_comp_subtypeL_comp_frameL hΦ (fun _ ↦ frame_mem_testSection hΦ hΦp) hΦB hΦ'B hAC,
    ← ContinuousLinearMap.comp_assoc,
    ← jetOperator_comp_eq_operatorMultiplication_comp hΨL
      (hAC.clm_comp ∞ (memLp_frameJetCoeff (hΦ.of_le one_le_two) hΦB hΦ'B))]
  congr 2
  funext z
  rw [← comp_firstOrderJetCoeff_comp_frameJetCoeff (hΨΦ z)]
  exact ContinuousLinearMap.comp_assoc _ _ _

include hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ hAC in
/-- The operator $`\partial s + A \partial t + C` read in the frame {lean}`Φ` is
$`\partial s + A \partial t + C` composed with isomorphisms on both sides. -/
private theorem exists_jetOperator_firstOrderJetCoeff_frame_eq_comp :
    ∃ (e : Lp W p stripMeasure ≃L[ℝ] Lp V p stripMeasure) (e' : W1p V p ≃L[ℝ] W1p W p),
      (jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff ((Ψ z).comp ((A z).comp (Φ z)))
          ((Ψ z).comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
            (A z).comp (fderiv ℝ Φ z (0, 1))))).comp (W1p V p).subtypeL =
        (e : Lp W p stripMeasure →L[ℝ] Lp V p stripMeasure).comp
          (((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (A z) (C z)).comp
            (W1p W p).subtypeL).comp (e' : W1p V p →L[ℝ] W1p W p)) := by
  have hΦL : MemLp Φ ∞ stripMeasure :=
    memLp_top_of_bound hΦ.continuous.aestronglyMeasurable B (ae_of_all _ hΦB)
  have hΨL : MemLp Ψ ∞ stripMeasure :=
    memLp_top_of_bound hΨ.continuous.aestronglyMeasurable D (ae_of_all _ hΨB)
  obtain ⟨e, he⟩ := Lp.isInvertible_operatorMultiplication_of_comp_eq_id (p := p) hΨL hΦL
    (ae_of_all _ hΦΨ) (ae_of_all _ hΨΦ)
  obtain ⟨e', he'⟩ := exists_frameEquiv_of_comp_eq_id (p := p) hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ
  refine ⟨e, e', ?_⟩
  rw [jetOperator_firstOrderJetCoeff_frame_eq hΦ hΦp hΦB hΦ'B hΨΦ hAC hΨL, he, he']

include hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ hAC in
/-- *Fredholmness of $`\partial s + A \partial t + C` does not depend on the frame.* For a frame
{lean}`Φ` with inverse frame {lean}`Ψ`, the operator $`\partial s + A \partial t + C` on
$`W^{1,p}(\mathbb{R} \times S^1, W)` is Fredholm exactly when its reading in the frame,
$`\partial s + (\Psi A \Phi) \partial t + \Psi (C \Phi + \partial s \Phi + A \partial t \Phi)` on
$`W^{1,p}(\mathbb{R} \times S^1, V)`, is. -/
theorem isFredholm_jetOperator_firstOrderJetCoeff_frame_iff :
    ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff ((Ψ z).comp ((A z).comp (Φ z)))
        ((Ψ z).comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
          (A z).comp (fderiv ℝ Φ z (0, 1))))).comp (W1p V p).subtypeL).IsFredholm ↔
      ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (A z) (C z)).comp
        (W1p W p).subtypeL).IsFredholm := by
  obtain ⟨e, e', h⟩ := exists_jetOperator_firstOrderJetCoeff_frame_eq_comp (p := p) hΦ hΦp hΦB hΦ'B
    hΨ hΨB hΨΦ hΦΨ hAC
  rw [h, ContinuousLinearMap.isFredholm_equiv_comp, ContinuousLinearMap.isFredholm_comp_equiv]

include hΦ hΦp hΦB hΦ'B hΨ hΨB hΨΦ hΦΨ hAC in
/-- *The index of $`\partial s + A \partial t + C` does not depend on the frame.* For a frame
{lean}`Φ` with inverse frame {lean}`Ψ`, the operator $`\partial s + A \partial t + C` on
$`W^{1,p}(\mathbb{R} \times S^1, W)` and its reading in the frame,
$`\partial s + (\Psi A \Phi) \partial t + \Psi (C \Phi + \partial s \Phi + A \partial t \Phi)` on
$`W^{1,p}(\mathbb{R} \times S^1, V)`, have the same index. -/
theorem index_jetOperator_firstOrderJetCoeff_frame :
    ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff ((Ψ z).comp ((A z).comp (Φ z)))
        ((Ψ z).comp ((C z).comp (Φ z) + fderiv ℝ Φ z (1, 0) +
          (A z).comp (fderiv ℝ Φ z (0, 1))))).comp (W1p V p).subtypeL).index =
      ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (A z) (C z)).comp
        (W1p W p).subtypeL).index := by
  obtain ⟨e, e', h⟩ := exists_jetOperator_firstOrderJetCoeff_frame_eq_comp (p := p) hΦ hΦp hΦB hΦ'B
    hΨ hΨB hΨΦ hΦΨ hAC
  rw [h, ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]

end FirstOrder

/-! ### Loops of frames -/

section Loop

variable [CompleteSpace V] {Φ : ℝ → V →L[ℝ] W} (hΦ : ContDiff ℝ 2 Φ) (hΦp : Periodic Φ 1)
  (hΦi : ∀ t, (Φ t).IsInvertible) {J : ℝ → W →L[ℝ] W} {J₀ : ℝ → V →L[ℝ] V}
  (hJ : ∀ t, (J t).comp (Φ t) = (Φ t).comp (J₀ t)) {S : ℝ × ℝ → W →L[ℝ] W}

omit [CompleteSpace V] in
include hΦi hJ in
/-- *Cylinder operators in a loop of frames.* Reading $`\partial s + J_t (\partial t - S)` in a loop
of frames $`\Phi_t` intertwining $`{J_0}_t` with $`J_t` gives
$`\partial s + {J_0}_t (\partial t - S_{\Phi})`, with $`S_{\Phi} = \Phi^{-1} (S \Phi - \Phi')` the
trivialized coefficient: the coefficient field of
{name}`TauCeti.StripSobolev.comp_firstOrderJetCoeff_comp_frameJetCoeff` for the frame
$`(s, t) \mapsto \Phi_t`. -/
theorem firstOrderJetCoeff_frame_loop_eq (z : ℝ × ℝ) :
    firstOrderJetCoeff ((Φ z.2).inverse.comp ((J z.2).comp (Φ z.2)))
        ((Φ z.2).inverse.comp ((-(J z.2).comp (S z)).comp (Φ z.2) +
          fderiv ℝ (fun w : ℝ × ℝ ↦ Φ w.2) z (1, 0) +
          (J z.2).comp (fderiv ℝ (fun w : ℝ × ℝ ↦ Φ w.2) z (0, 1)))) =
      firstOrderJetCoeff (J₀ z.2)
        (-(J₀ z.2).comp (trivializedCoeff Φ (fun t ↦ S (z.1, t)) z.2)) := by
  have hinv (v : V) : (Φ z.2).inverse (Φ z.2 v) = v := (hΦi z.2).inverse_apply_self v
  -- `Φ⁻¹ J = J₀ Φ⁻¹`, from `J Φ = Φ J₀`.
  have hJ' (w : W) : (Φ z.2).inverse (J z.2 w) = J₀ z.2 ((Φ z.2).inverse w) := by
    conv_lhs => rw [← (hΦi z.2).self_apply_inverse w]
    rw [← ContinuousLinearMap.comp_apply (J z.2), hJ, ContinuousLinearMap.comp_apply, hinv]
  rw [← Function.comp_def Φ Prod.snd, fderiv_comp_snd]
  congr 1 <;> refine ContinuousLinearMap.ext fun v ↦ ?_
  · simp [hJ', hinv]
  · simp only [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', fderiv_eq_smul_deriv, zero_smul, add_zero, one_smul,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_neg, add_apply, neg_apply, hJ',
      trivializedCoeff_apply, Prod.mk.eta, map_sub, neg_sub]
    abel

include hΦ hΦp hΦi hJ in
/-- In a loop of frames, $`\partial s + {J_0}_t (\partial t - S_{\Phi})` is
$`\partial s + J_t (\partial t - S)` composed with isomorphisms on both sides. -/
private theorem exists_jetOperator_firstOrderJetCoeff_trivializedCoeff_eq_comp
    (hM : MemLp (fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))) ∞ stripMeasure) :
    ∃ (e : Lp W p stripMeasure ≃L[ℝ] Lp V p stripMeasure) (e' : W1p V p ≃L[ℝ] W1p W p),
      (jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J₀ z.2)
          (-(J₀ z.2).comp (trivializedCoeff Φ (fun t ↦ S (z.1, t)) z.2))).comp (W1p V p).subtypeL =
        (e : Lp W p stripMeasure →L[ℝ] Lp V p stripMeasure).comp
          (((jetOperator p stripMeasure fun z ↦
              firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))).comp
            (W1p W p).subtypeL).comp (e' : W1p V p →L[ℝ] W1p W p)) := by
  have hΨ : ContDiff ℝ 2 fun t ↦ (Φ t).inverse := hΦ.clm_inverse hΦi
  have hΨp : Periodic (fun t ↦ (Φ t).inverse) 1 := fun t ↦ by simp only [hΦp t]
  obtain ⟨B₁, hB₁⟩ :=
    hΦp.exists_forall_norm_le_comp_snd (E := ℝ) one_ne_zero (hΦ.of_le one_le_two)
  obtain ⟨B₂, hB₂⟩ := (hΨp.isBounded_of_continuous one_ne_zero hΨ.continuous).exists_norm_le
  rw [← funext (firstOrderJetCoeff_frame_loop_eq hΦi hJ (S := S))]
  exact exists_jetOperator_firstOrderJetCoeff_frame_eq_comp (hΦ.comp contDiff_snd)
    (fun _ t ↦ hΦp t) (fun z ↦ (hB₁ z).1) (fun z ↦ (hB₁ z).2) (hΨ.comp contDiff_snd)
    (fun z ↦ hB₂ _ (Set.mem_range_self z.2)) (fun z ↦ (hΦi z.2).inverse_comp_self)
    (fun z ↦ (hΦi z.2).self_comp_inverse) hM

include hΦ hΦp hΦi hJ in
/-- *Fredholmness of cylinder operators in a loop of frames.* Let $`\Phi_t` be a $`C^2` loop of
invertible maps $`V \to W` of period one, intertwining loops of operators $`{J_0}_t` on {lean}`V`
and $`J_t` on {lean}`W`. The operator $`\partial s + J_t (\partial t - S(s, t))` on
$`W^{1,p}(\mathbb{R} \times S^1, W)` is Fredholm exactly when the operator
$`\partial s + {J_0}_t (\partial t - S_{\Phi}(s, t))` on $`W^{1,p}(\mathbb{R} \times S^1, V)` is,
where $`S_{\Phi}(s, \cdot) = \Phi^{-1} (S(s, \cdot) \Phi - \Phi')` is the trivialization of
$`S(s, \cdot)` along {lean}`Φ` ({name}`TauCeti.trivializedCoeff`). -/
theorem isFredholm_jetOperator_firstOrderJetCoeff_trivializedCoeff_iff
    (hM : MemLp (fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))) ∞ stripMeasure) :
    ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J₀ z.2)
        (-(J₀ z.2).comp (trivializedCoeff Φ (fun t ↦ S (z.1, t)) z.2))).comp
          (W1p V p).subtypeL).IsFredholm ↔
      ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))).comp
        (W1p W p).subtypeL).IsFredholm := by
  obtain ⟨e, e', h⟩ :=
    exists_jetOperator_firstOrderJetCoeff_trivializedCoeff_eq_comp (p := p) hΦ hΦp hΦi hJ hM
  rw [h, ContinuousLinearMap.isFredholm_equiv_comp, ContinuousLinearMap.isFredholm_comp_equiv]

include hΦ hΦp hΦi hJ in
/-- *The index of cylinder operators in a loop of frames.* Let $`\Phi_t` be a $`C^2` loop of
invertible maps $`V \to W` of period one, intertwining loops of operators $`{J_0}_t` on {lean}`V`
and $`J_t` on {lean}`W`. The operator $`\partial s + J_t (\partial t - S(s, t))` on
$`W^{1,p}(\mathbb{R} \times S^1, W)` and the operator
$`\partial s + {J_0}_t (\partial t - S_{\Phi}(s, t))` on $`W^{1,p}(\mathbb{R} \times S^1, V)`, where
$`S_{\Phi}(s, \cdot) = \Phi^{-1} (S(s, \cdot) \Phi - \Phi')` is the trivialization of $`S(s, \cdot)`
along {lean}`Φ` ({name}`TauCeti.trivializedCoeff`), have the same index. -/
theorem index_jetOperator_firstOrderJetCoeff_trivializedCoeff
    (hM : MemLp (fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))) ∞ stripMeasure) :
    ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J₀ z.2)
        (-(J₀ z.2).comp (trivializedCoeff Φ (fun t ↦ S (z.1, t)) z.2))).comp
          (W1p V p).subtypeL).index =
      ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))).comp
        (W1p W p).subtypeL).index := by
  obtain ⟨e, e', h⟩ :=
    exists_jetOperator_firstOrderJetCoeff_trivializedCoeff_eq_comp (p := p) hΦ hΦp hΦi hJ hM
  rw [h, ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]

include hΦ hΦp hΦi hJ in
/-- *Invertibility of cylinder operators in a loop of frames.* Let $`\Phi_t` be a $`C^2` loop of
invertible maps $`V \to W` of period one, intertwining loops of operators $`{J_0}_t` on {lean}`V`
and $`J_t` on {lean}`W`. The operator $`\partial s + J_t (\partial t - S(s, t))` from
$`W^{1,p}(\mathbb{R} \times S^1, W)` to $`L^p(\mathbb{R} \times S^1, W)` is an isomorphism exactly
when the operator $`\partial s + {J_0}_t (\partial t - S_{\Phi}(s, t))` from
$`W^{1,p}(\mathbb{R} \times S^1, V)` to $`L^p(\mathbb{R} \times S^1, V)` is, where
$`S_{\Phi}(s, \cdot) = \Phi^{-1} (S(s, \cdot) \Phi - \Phi')` is the trivialization of $`S(s, \cdot)`
along {lean}`Φ` ({name}`TauCeti.trivializedCoeff`). -/
theorem isInvertible_jetOperator_firstOrderJetCoeff_trivializedCoeff_iff
    (hM : MemLp (fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))) ∞ stripMeasure) :
    ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J₀ z.2)
        (-(J₀ z.2).comp (trivializedCoeff Φ (fun t ↦ S (z.1, t)) z.2))).comp
          (W1p V p).subtypeL).IsInvertible ↔
      ((jetOperator p stripMeasure fun z ↦ firstOrderJetCoeff (J z.2) (-(J z.2).comp (S z))).comp
        (W1p W p).subtypeL).IsInvertible := by
  obtain ⟨e, e', h⟩ :=
    exists_jetOperator_firstOrderJetCoeff_trivializedCoeff_eq_comp (p := p) hΦ hΦp hΦi hJ hM
  rw [h, ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]

end Loop

end TauCeti.CylinderSobolev
