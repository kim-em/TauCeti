/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation
public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Weak
public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
import TauCeti.Analysis.Complex.Wirtinger.Leibniz
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.Local.ChainRule
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.RankOne
import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import scripts.DocRoles

set_option doc.verso true

/-!
# The similarity principle for linear Cauchy–Riemann equations

Let $`V` be a finite-dimensional complex normed space, $`\Omega \subseteq \mathbb{C}` open, and
$`\xi : \mathbb{C} \to V` a continuous map on $`\Omega` solving the linear Cauchy–Riemann equation

$`\partial_s \xi + i \partial_t \xi + C \xi = 0`

on $`\Omega` distributionally, in the coordinate $`z = s + i t`, for a field $`C` of _real_-linear
endomorphisms of $`V` which is locally $`L^p` for some $`p > 2`. With
$`\bar\partial = (\partial_s + i \partial_t)/2` the equation reads
$`\bar\partial \xi = \tfrac{1}{2} (-C \xi)`, in the sense of
{name}`TauCeti.HasWeakConjWirtingerDerivOn`; for a weak solution of
{name (scope := "TauCeti.Analysis.Complex.CauchyRiemann.Weak")}`TauCeti.IsWeakLinearCauchyRiemannOn`
with the constant structure $`i` this is
{name (scope := "TauCeti.Analysis.Complex.CauchyRiemann.Weak.Comparison")}`TauCeti.IsWeakCauchyRiemannOn.hasWeakConjWirtingerDerivOn`.
The *similarity principle* says that near every point $`z_0 \in \Omega` the solution factors as
$`\xi = \Phi \sigma` with $`\Phi` a continuous family of invertible complex-linear maps and
$`\sigma` holomorphic ({forward}`TauCeti.exists_similarity_of_hasWeakConjWirtingerDerivOn`). In
particular $`\xi` has a similarity factorization in the sense of
{name}`TauCeti.HasSimilarityFactorizationAt` at every point of $`\Omega`
({forward}`TauCeti.hasSimilarityFactorizationAt_of_hasWeakConjWirtingerDerivOn`), so it inherits the
zero structure of a holomorphic map: unique continuation from a zero of infinite order
({forward}`TauCeti.eqOn_zero_of_hasWeakConjWirtingerDerivOn_of_forall_isBigO`) and isolated zeros
({forward}`TauCeti.setOf_ne_zero_mem_codiscreteWithin_of_hasWeakConjWirtingerDerivOn`). Some
integrability of $`C` is needed:
{module -checked}`TauCeti.Analysis.Complex.Wirtinger.Similarity.Examples` has a smooth solution
vanishing to infinite order, and nowhere else, whose coefficient is locally $`L^p` for no
$`p \ge 1`.

Classical solutions, of class $`C^1` with a measurable, locally bounded coefficient, are the special
case $`p = \infty` ({forward}`TauCeti.exists_similarity_of_contDiffOn` and its consequences). A
$`C^1` map satisfying only the differential inequality
$`\|\partial_s \eta + i \partial_t \eta\| \le M \|\eta\|`, with $`M` locally bounded above, is such
a solution for a rank-one coefficient, and so factors too
({forward}`TauCeti.hasSimilarityFactorizationAt_of_norm_le`).

A scalar function need not be given with its equation: a $`C^1` function
$`f : \mathbb{C} \to \mathbb{C}` with $`\|\bar\partial f\| \le K \|f\|` for a locally bounded $`K`
solves $`\bar\partial f = a f` for the bounded coefficient $`a = \bar\partial f / f`, extended by
$`0` at the zeros of $`f`, so its zeros are isolated as well unless it vanishes identically
({forward}`TauCeti.setOf_ne_zero_mem_codiscreteWithin_of_norm_conjWirtingerDeriv_le`).

The coefficient $`C` need not commute with $`i`, and a solution is in general not holomorphic. The
proof follows Carleman's argument as presented by McDuff and Salamon, after transporting the
equation along a complex-linear equivalence of $`V` with a Euclidean space, whose inner product is
used only in the next step. First the real-linear term $`C \xi` is absorbed into a complex-linear
coefficient depending on $`\xi`: the rank-one map $`D w = \|\xi\|^{-2} \langle \xi, w \rangle C \xi`
({name}`TauCeti.rankOneDivNormSq`) is complex-linear, satisfies $`D \xi = C \xi` and
$`\|D\| \le \|C\|`, and is merely measurable, since it jumps at the zeros of $`\xi`. Then the Cauchy
integral equation $`\Psi = 1 + T(\tfrac{1}{2} \Psi D)`, for the Cauchy transform $`T` inverting
$`\bar\partial`, is solved on a small closed disc by the contraction mapping theorem in the
continuous maps on the disc. For $`p > 2` the Cauchy transform maps $`L^p` data on a disc to
continuous maps, with a sup bound by the $`L^p` norm ({name}`TauCeti.norm_cauchyTransform_le`,
{name}`TauCeti.continuous_cauchyTransform_of_memLp`), and the $`L^p` norm of $`C` on a disc tends to
$`0` with its radius, which makes the map a contraction. Its solution $`\Psi` is continuous, close
to $`1` and hence invertible, and has weak derivative $`\bar\partial \Psi = \tfrac{1}{2} \Psi D`.
The Leibniz rule for $`\bar\partial` ({name}`TauCeti.HasWeakConjWirtingerDerivOn.clm_apply`) then
gives
$`\bar\partial (\Psi \xi) = \Psi (\bar\partial \xi + \tfrac{1}{2} D \xi) = \Psi (\bar\partial \xi + \tfrac{1}{2} C \xi) = 0`
weakly, so $`\sigma = \Psi \xi` is holomorphic by Weyl's lemma, and $`\xi = \Psi^{-1} \sigma`. For
finite $`p` the Calderón–Zygmund inequality
({name}`TauCeti.memWkpLoc_one_cauchyTransform_of_memLp_of_finiteDimensional`) puts $`\Psi`, and with
it $`\Psi^{-1}` ({name}`TauCeti.MemWkpLoc.ring_inverse`), in $`W^{1,p}_{\mathrm{loc}}`.

## Main results

* {forward}`TauCeti.exists_eq_two_inv_smul_one_add_cauchyTransform_comp_of_memLp`: the Cauchy
  integral equation $`g = \tfrac{1}{2} (1 + T g) D` on a closed disc, for a coefficient $`D` that is
  $`L^p` on the disc with small norm.
* {forward}`TauCeti.exists_similarity_of_hasWeakConjWirtingerDerivOn`: the local factorization
  $`\xi = \Phi \sigma` on a disc, for continuous weak solutions with locally $`L^p` coefficient,
  $`p > 2`.
* {forward}`TauCeti.exists_similarity_of_hasWeakConjWirtingerDerivOn_of_ne_top`: for finite $`p`,
  the factor $`\Phi` is moreover of class $`W^{1,p}_{\mathrm{loc}}`.
* {forward}`TauCeti.hasSimilarityFactorizationAt_of_hasWeakConjWirtingerDerivOn`: the factorization
  in the form consumed by {module}`TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation`.
* {forward}`TauCeti.eqOn_zero_of_hasWeakConjWirtingerDerivOn_of_forall_isBigO`: unique continuation
  from a zero of infinite order.
* {forward}`TauCeti.setOf_ne_zero_mem_codiscreteWithin_of_hasWeakConjWirtingerDerivOn`: a solution
  that is not identically zero on a connected open set has isolated zeros.
* {forward}`TauCeti.exists_analyticOrderAt_eq_of_hasWeakConjWirtingerDerivOn`: each zero of such a
  solution has a finite positive order $`m`, with $`\|\xi(z)\| \asymp \|z - z_0\|^m` near it.
* {forward}`TauCeti.exists_similarity_of_contDiffOn`,
  {forward}`TauCeti.hasSimilarityFactorizationAt_of_contDiffOn`,
  {forward}`TauCeti.eqOn_zero_of_contDiffOn_of_forall_isBigO` and
  {forward}`TauCeti.setOf_ne_zero_mem_codiscreteWithin_of_contDiffOn`: the same for classical
  solutions.
* {forward}`TauCeti.hasSimilarityFactorizationAt_of_norm_le`: the factorization for a classical
  solution of the differential inequality $`\|\partial_s \eta + i \partial_t \eta\| \le M \|\eta\|`
  with $`M` locally bounded above.
* {forward}`TauCeti.setOf_ne_zero_mem_codiscreteWithin_of_norm_conjWirtingerDeriv_le`: isolated
  zeros of a scalar $`C^1` function satisfying $`\|\bar\partial f\| \le K \|f\|` that is not
  identically zero on a connected open set.
* {forward}`TauCeti.exists_similarity_of_norm_le`: the disc form of the factorization under the
  differential inequality, with $`\Phi` complex-linear.
* {forward}`TauCeti.exists_eventually_eq_mul_of_norm_le`,
  {forward}`TauCeti.exists_eventually_eq_mul_of_norm_conjWirtingerDeriv_le`: a scalar $`C^1`
  function satisfying $`\|\partial_s f + i \partial_t f\| \le M \|f\|`, or
  $`\|\bar\partial f\| \le K \|f\|`, is, near each point, a holomorphic function times a continuous
  nonvanishing complex factor, through
  {forward}`TauCeti.exists_eventually_eq_mul_of_eventually_eq_clm_apply`, which reads a scalar
  factorization near a point as such a product.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Theorem 2.3.5 (the Carleman similarity principle) and its proof.
* T. Carleman, *Sur les systèmes linéaires aux dérivées partielles du premier ordre à deux
  variables*, C. R. Acad. Sci. Paris *197* (1933), 471–474.
-/

public noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti

/-! ### The Cauchy integral equation -/

section CauchyEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The source term $`\tfrac{1}{2} \Psi D` of the Cauchy integral equation, for {lean}`Ψ` given on
the closed disc and extended by $`0`. -/
private def cauchySource {c : ℂ} {r : ℝ} (D : ℂ → E →L[ℂ] E)
    (Ψ : C(closedBall c r, E →L[ℂ] E)) (z : ℂ) : E →L[ℂ] E :=
  (2 : ℂ)⁻¹ • (extend Subtype.val Ψ 0 z).comp (D z)

private theorem cauchySource_of_mem {c : ℂ} {r : ℝ} (D : ℂ → E →L[ℂ] E)
    (Ψ : C(closedBall c r, E →L[ℂ] E)) {z : ℂ} (hz : z ∈ closedBall c r) :
    cauchySource D Ψ z = (2 : ℂ)⁻¹ • (Ψ ⟨z, hz⟩).comp (D z) := by
  rw [cauchySource, Subtype.val_injective.extend_apply Ψ 0 ⟨z, hz⟩]

private theorem cauchySource_of_notMem {c : ℂ} {r : ℝ} (D : ℂ → E →L[ℂ] E)
    (Ψ : C(closedBall c r, E →L[ℂ] E)) {z : ℂ} (hz : z ∉ closedBall c r) :
    cauchySource D Ψ z = 0 := by
  rw [cauchySource, extend_apply' _ _ _ fun ⟨w, hw⟩ ↦ hz (hw ▸ w.property)]
  simp

private theorem support_cauchySource_subset {c : ℂ} {r : ℝ} (D : ℂ → E →L[ℂ] E)
    (Ψ : C(closedBall c r, E →L[ℂ] E)) : support (cauchySource D Ψ) ⊆ closedBall c r :=
  fun _ hz ↦ by_contra fun h ↦ hz (cauchySource_of_notMem D Ψ h)

private theorem cauchySource_sub {c : ℂ} {r : ℝ} (D : ℂ → E →L[ℂ] E)
    (Ψ Ψ' : C(closedBall c r, E →L[ℂ] E)) :
    cauchySource D (Ψ - Ψ') = cauchySource D Ψ - cauchySource D Ψ' := by
  ext1 z
  by_cases hz : z ∈ closedBall c r
  · simp only [Pi.sub_apply, cauchySource_of_mem D _ hz, sub_apply,
      ContinuousLinearMap.sub_comp, smul_sub]
  · simp [cauchySource_of_notMem D _ hz]

private theorem norm_cauchySource_le {c : ℂ} {r : ℝ} (D : ℂ → E →L[ℂ] E)
    (Ψ : C(closedBall c r, E →L[ℂ] E)) (z : ℂ) :
    ‖cauchySource D Ψ z‖ ≤ 2⁻¹ * ‖Ψ‖ * ‖D z‖ := by
  by_cases hz : z ∈ closedBall c r
  · rw [cauchySource_of_mem D Ψ hz, norm_smul, norm_inv, Complex.norm_ofNat, mul_assoc]
    gcongr
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (Ψ.norm_coe_le_norm _) (norm_nonneg _))
  · rw [cauchySource_of_notMem D Ψ hz, norm_zero]
    positivity

private theorem aestronglyMeasurable_cauchySource {c : ℂ} {r : ℝ} {D : ℂ → E →L[ℂ] E}
    (hD : AEStronglyMeasurable D (volume.restrict (closedBall c r)))
    (Ψ : C(closedBall c r, E →L[ℂ] E)) : AEStronglyMeasurable (cauchySource D Ψ) volume := by
  have he : ContinuousOn (extend Subtype.val Ψ 0) (closedBall c r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert Ψ.continuous using 1
    ext1 z
    exact Subtype.val_injective.extend_apply Ψ 0 z
  have heq : cauchySource D Ψ = (closedBall c r).indicator (cauchySource D Ψ) :=
    (indicator_eq_self.2 (support_cauchySource_subset D Ψ)).symm
  rw [heq, aestronglyMeasurable_indicator_iff measurableSet_closedBall]
  exact ((ContinuousLinearMap.compL ℂ E E E).aestronglyMeasurable_comp₂
    (he.aestronglyMeasurable measurableSet_closedBall) hD).const_smul (2 : ℂ)⁻¹

/-- The source is $`L^p` with $`\|\tfrac{1}{2} \Psi D\|_p \le \tfrac{1}{2} \|\Psi\| \|D\|_p`, the
$`L^p` norm of {lean}`D` taken on the disc. -/
private theorem memLp_cauchySource {c : ℂ} {r : ℝ} {p : ℝ≥0∞} {D : ℂ → E →L[ℂ] E}
    (hD : MemLp D p (volume.restrict (closedBall c r))) (Ψ : C(closedBall c r, E →L[ℂ] E)) :
    MemLp (cauchySource D Ψ) p volume ∧ (eLpNorm (cauchySource D Ψ) p volume).toReal ≤
      2⁻¹ * ‖Ψ‖ * (eLpNorm D p (volume.restrict (closedBall c r))).toReal := by
  have hm := aestronglyMeasurable_cauchySource hD.aestronglyMeasurable Ψ
  have hrestr := eLpNorm_restrict_eq_of_support_subset (p := p) hm
    (support_cauchySource_subset D Ψ)
  have hle : eLpNorm (cauchySource D Ψ) p volume ≤
      ENNReal.ofReal (2⁻¹ * ‖Ψ‖) * eLpNorm D p (volume.restrict (closedBall c r)) := by
    rw [← hrestr]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm.restrict
      (ae_of_all _ (norm_cauchySource_le D Ψ)) p
  have hfin : ENNReal.ofReal (2⁻¹ * ‖Ψ‖) * eLpNorm D p (volume.restrict (closedBall c r)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD.eLpNorm_ne_top
  have hmem : MemLp (cauchySource D Ψ) p volume := by
    rcases eq_or_ne p 0 with rfl | hp0
    · exact (memLp_exponent_zero hm).2 ((measure_mono (support_cauchySource_subset D Ψ)).trans_lt
        measure_closedBall_lt_top)
    · exact (memLp_iff_eLpNorm_of_ne_zero hp0).2 (hle.trans_lt hfin.lt_top)
  refine ⟨hmem, ?_⟩
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2⁻¹ * ‖Ψ‖)] using
    ENNReal.toReal_mono hfin hle

/-- On the disc, the Cauchy transform of the source $`\tfrac{1}{2} \Psi D` is at most
$`\|\Psi\| / 4`, when {lean}`K` bounds the Cauchy transform there by {lean}`K` times the $`L^p` norm
and $`K \|D\|_p \le 1/2`. -/
private theorem norm_cauchyTransform_cauchySource_le {D : ℂ → E →L[ℂ] E} {c : ℂ} {r K : ℝ}
    {p : ℝ≥0∞} (hK : 0 ≤ K)
    (hT : ∀ f : ℂ → E →L[ℂ] E, MemLp f p volume → support f ⊆ closedBall c r →
      ∀ w ∈ closedBall c r, ‖cauchyTransform f w‖ ≤ K * (eLpNorm f p volume).toReal)
    (hD : MemLp D p (volume.restrict (closedBall c r)))
    (hKD : K * (eLpNorm D p (volume.restrict (closedBall c r))).toReal ≤ 2⁻¹)
    (Ψ : C(closedBall c r, E →L[ℂ] E)) {w : ℂ} (hw : w ∈ closedBall c r) :
    ‖cauchyTransform (cauchySource D Ψ) w‖ ≤ 4⁻¹ * ‖Ψ‖ :=
  calc ‖cauchyTransform (cauchySource D Ψ) w‖
      ≤ K * (eLpNorm (cauchySource D Ψ) p volume).toReal :=
        hT _ (memLp_cauchySource hD Ψ).1 (support_cauchySource_subset D Ψ) w hw
    _ ≤ K * (2⁻¹ * ‖Ψ‖ * (eLpNorm D p (volume.restrict (closedBall c r))).toReal) := by
        gcongr
        exact (memLp_cauchySource hD Ψ).2
    _ = 2⁻¹ * ‖Ψ‖ * (K * (eLpNorm D p (volume.restrict (closedBall c r))).toReal) := by ring
    _ ≤ 2⁻¹ * ‖Ψ‖ * 2⁻¹ := by gcongr
    _ = 4⁻¹ * ‖Ψ‖ := by ring

/-- The Cauchy transform of the source $`\tfrac{1}{2} \Psi D` is linear in {lean}`Ψ`. -/
private theorem cauchyTransform_cauchySource_sub {D : ℂ → E →L[ℂ] E} {c : ℂ} {r : ℝ}
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hq : q < 2)
    (hD : MemLp D p (volume.restrict (closedBall c r))) (Ψ Ψ' : C(closedBall c r, E →L[ℂ] E)) :
    cauchyTransform (cauchySource D Ψ) - cauchyTransform (cauchySource D Ψ') =
      cauchyTransform (cauchySource D (Ψ - Ψ')) := by
  rw [cauchySource_sub, cauchyTransform_sub_of_memLp hq (memLp_cauchySource hD Ψ).1
    (support_cauchySource_subset D Ψ) (memLp_cauchySource hD Ψ').1
    (support_cauchySource_subset D Ψ')]

/-- *The Cauchy integral equation of the similarity principle.* Let {lean}`p` be conjugate to some
$`q < 2`, so $`p > 2`, and let {lean}`K` bound the Cauchy transform on the closed disc of radius
{lean}`r` about {lean}`c` of data supported in it, by {lean}`K` times their $`L^p` norm. If a
measurable field {lean}`D` of complex-linear maps has $`K \|D\|_p \le 1/2` on the disc, there is
$`g \in L^p`, vanishing off the disc, whose Cauchy transform is continuous and satisfies
$`g = \tfrac{1}{2} (1 + T g) D` on the disc, with $`\|T g\| < 1` there. So $`\Psi = 1 + T g` is a
continuous family of invertible maps on the disc solving $`\bar\partial \Psi = \tfrac{1}{2} \Psi D`.
It is the fixed point of the contraction $`\Psi \mapsto 1 + T(\tfrac{1}{2} \Psi D)` of the
continuous maps on the disc. -/
theorem exists_eq_two_inv_smul_one_add_cauchyTransform_comp_of_memLp [CompleteSpace E]
    {D : ℂ → E →L[ℂ] E} {c : ℂ} {r K : ℝ} {p q : ℝ≥0∞} [p.HolderConjugate q] (hq : q < 2)
    (hK : 0 ≤ K)
    (hT : ∀ f : ℂ → E →L[ℂ] E, MemLp f p volume → support f ⊆ closedBall c r →
      ∀ w ∈ closedBall c r, ‖cauchyTransform f w‖ ≤ K * (eLpNorm f p volume).toReal)
    (hD : MemLp D p (volume.restrict (closedBall c r)))
    (hKD : K * (eLpNorm D p (volume.restrict (closedBall c r))).toReal ≤ 2⁻¹) :
    ∃ g : ℂ → E →L[ℂ] E, MemLp g p volume ∧ support g ⊆ closedBall c r ∧
      Continuous (cauchyTransform g) ∧
      (∀ z ∈ closedBall c r, g z = (2 : ℂ)⁻¹ • (1 + cauchyTransform g z).comp (D z)) ∧
      ∀ z ∈ closedBall c r, ‖cauchyTransform g z‖ < 1 := by
  have hTΨ := norm_cauchyTransform_cauchySource_le hK hT hD hKD
  have hcont (Ψ : C(closedBall c r, E →L[ℂ] E)) :
      Continuous (cauchyTransform (cauchySource D Ψ)) :=
    continuous_cauchyTransform_of_memLp hq (memLp_cauchySource hD Ψ).1
      (support_cauchySource_subset D Ψ)
  let op (Ψ : C(closedBall c r, E →L[ℂ] E)) : C(closedBall c r, E →L[ℂ] E) :=
    ⟨fun w ↦ 1 + cauchyTransform (cauchySource D Ψ) w,
      (continuous_const.add (hcont Ψ)).comp continuous_subtypeVal⟩
  have hop : ContractingWith (4⁻¹ : ℝ).toNNReal op := by
    refine ⟨by rw [Real.toNNReal_lt_one]; norm_num, LipschitzWith.of_dist_le_mul fun Ψ Ψ' ↦ ?_⟩
    rw [Real.coe_toNNReal _ (by norm_num)]
    refine (ContinuousMap.dist_le (by positivity)).2 fun w ↦ ?_
    simp only [op, ContinuousMap.coe_mk, dist_eq_norm, add_sub_add_left_eq_sub, ← Pi.sub_apply,
      cauchyTransform_cauchySource_sub hq hD]
    rw [dist_eq_norm Ψ Ψ']
    exact hTΨ (Ψ - Ψ') w.property
  set Ψ₀ := ContractingWith.fixedPoint op hop
  set g := cauchySource D Ψ₀ with hg
  have hfix : op Ψ₀ = Ψ₀ := ContractingWith.fixedPoint_isFixedPt hop
  have hΨ₀ (z : ℂ) (hz : z ∈ closedBall c r) : Ψ₀ ⟨z, hz⟩ = 1 + cauchyTransform g z := by
    rw [← hfix]
    simp only [op, ContinuousMap.coe_mk, hg]
  have hnorm : ‖Ψ₀‖ ≤ 4 / 3 := by
    have h1 : ‖Ψ₀‖ ≤ 1 + 4⁻¹ * ‖Ψ₀‖ := by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun w ↦ ?_
      rw [hΨ₀ w w.property]
      exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (hTΨ Ψ₀ w.property))
    linarith
  refine ⟨g, (memLp_cauchySource hD Ψ₀).1, support_cauchySource_subset D Ψ₀, hcont Ψ₀,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hg, cauchySource_of_mem D Ψ₀ hz, hΨ₀ z hz]
  · calc ‖cauchyTransform g z‖ ≤ 4⁻¹ * ‖Ψ₀‖ := hTΨ Ψ₀ hz
      _ ≤ 4⁻¹ * (4 / 3) := by gcongr
      _ < 1 := by norm_num

/-- A locally $`L^p` complex-linear coefficient has an invertible integrating factor
$`1 + T g` near every point, where $`T` is the Cauchy transform. This local version of the
Cauchy integral equation shrinks the disc until the coefficient has small enough norm. -/
theorem exists_closedBall_cauchyTransform_eq_of_memLpLoc [CompleteSpace E] {Ω : Opens ℂ}
    {D : ℂ → E →L[ℂ] E} {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤)
    (hD : MemLpLoc p Ω D) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ r, 0 < r ∧ closedBall z₀ r ⊆ Ω ∧ ∃ g : ℂ → E →L[ℂ] E, MemLp g p volume ∧
      support g ⊆ closedBall z₀ r ∧ Continuous (cauchyTransform g) ∧
      (∀ z ∈ closedBall z₀ r, g z = (2 : ℂ)⁻¹ • (1 + cauchyTransform g z).comp (D z)) ∧
      ∀ z ∈ closedBall z₀ r, ‖cauchyTransform g z‖ < 1 := by
  have hp1 : 1 < p := (by norm_num : (1 : ℝ≥0∞) < 2).trans hp
  have : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hq : p.conjExponent < 2 := ENNReal.HolderConjugate.lt_two hp
  obtain ⟨R, hR, hRΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hz₀)
  set K := Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (R + R)) p.conjExponent volume).toReal
  have hK : 0 ≤ K := by positivity
  have hDR : MemLp ((closedBall z₀ R).indicator D) p volume :=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2
      (memLpLoc_iff.1 hD _ hRΩ (isCompact_closedBall _ _))
  obtain ⟨r, hDr, hr, hrR⟩ := ((((tendsto_eLpNorm_restrict_closedBall hp_top hDR
    z₀).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (show 0 < 2⁻¹ / (K + 1) by
      positivity)))).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hR)).exists
  have hsub : closedBall z₀ r ⊆ closedBall z₀ R := closedBall_subset_closedBall hrR.le
  have hsubΩ : closedBall z₀ r ⊆ Ω := hsub.trans hRΩ
  rw [eLpNorm_congr_ae ((ae_restrict_iff' measurableSet_closedBall).2
    (ae_of_all _ fun z hz ↦ indicator_of_mem (hsub hz) D))] at hDr
  have hKD : K * (eLpNorm D p (volume.restrict (closedBall z₀ r))).toReal ≤ 2⁻¹ := by
    have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hDr.le
    calc _ ≤ K * (2⁻¹ / (K + 1)) := by gcongr
      _ ≤ 2⁻¹ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have hT (f : ℂ → E →L[ℂ] E) (hf : MemLp f p volume) (hfs : support f ⊆ closedBall z₀ r)
      (w : ℂ) (hw : w ∈ closedBall z₀ r) :
      ‖cauchyTransform f w‖ ≤ K * (eLpNorm f p volume).toReal :=
    norm_cauchyTransform_le hq hf (hfs.trans hsub) (hsub hw)
  exact ⟨r, hr, hsubΩ, exists_eq_two_inv_smul_one_add_cauchyTransform_comp_of_memLp hq hK hT
    (memLpLoc_iff.1 hD _ hsubΩ (isCompact_closedBall _ _)) hKD⟩

end CauchyEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### The similarity principle -/

/-- *The Cauchy integral equation near a point.* For a finite exponent $`p > 2`, a locally $`L^p`
coefficient {lean}`C` and a continuous {lean}`ξ` on {lean}`Ω`, every point $`z_0 \in \Omega` is the
centre of a closed disc in {lean}`Ω` carrying a solution $`g \in L^p`, vanishing off the disc, of
$`g = \tfrac{1}{2} (1 + T g) D` with $`T g` continuous and of norm less than $`1` on the disc, where
$`D = \|\xi\|^{-2} \langle \xi, \cdot \rangle C \xi` agrees with {lean}`C` along {lean}`ξ`. -/
private theorem exists_closedBall_cauchyTransform_eq [FiniteDimensional ℂ E] {Ω : Opens ℂ}
    {ξ : ℂ → E} {C : ℂ → E →L[ℝ] E} {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤)
    (hC : MemLpLoc p Ω C) (hξ : ContinuousOn ξ Ω) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ r, 0 < r ∧ closedBall z₀ r ⊆ Ω ∧ ∃ g : ℂ → E →L[ℂ] E, MemLp g p volume ∧
      support g ⊆ closedBall z₀ r ∧ Continuous (cauchyTransform g) ∧
      (∀ z ∈ closedBall z₀ r, g z =
        (2 : ℂ)⁻¹ • (1 + cauchyTransform g z).comp (rankOneDivNormSq ℂ (C z (ξ z)) (ξ z))) ∧
      ∀ z ∈ closedBall z₀ r, ‖cauchyTransform g z‖ < 1 := by
  have := FiniteDimensional.completeSpace ℂ E
  have hD : MemLpLoc p Ω (fun z ↦ rankOneDivNormSq ℂ (C z (ξ z)) (ξ z)) := by
    rw [memLpLoc_iff] at hC ⊢
    intro K hKΩ hK
    exact (hC K hKΩ hK).rankOneDivNormSq_apply (𝕜 := ℂ)
      ((hξ.mono hKΩ).aestronglyMeasurable hK.isClosed.measurableSet)
  exact exists_closedBall_cauchyTransform_eq_of_memLpLoc hp hp_top hD hz₀

/-- The value of $`\bar\partial (\Psi \xi)` vanishes where
$`\bar\partial \xi = \tfrac{1}{2} (-C \xi)` and $`\bar\partial \Psi = \tfrac{1}{2} \Psi D`, for
$`\Psi = 1 + T` and $`D \xi = C \xi`. -/
private theorem add_add_eq_zero {C : E →L[ℝ] E} {T G D : E →L[ℂ] E} {x : E}
    (hG : G = (2 : ℂ)⁻¹ • (1 + T).comp D) (hD : D x = C x) :
    (2 : ℂ)⁻¹ • -C x + (G x + T ((2 : ℂ)⁻¹ • -C x)) = 0 := by
  rw [hG]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, hD, add_apply, one_apply_eq_self,
    map_smul, map_neg]
  module

/-- *The integrating factor.* Let {lean}`ξ` be continuous on {lean}`Ω` with
$`\bar\partial \xi = \tfrac{1}{2} (-C \xi)`, for {lean}`C` locally $`L^p`, $`p > 2`, and let
$`g \in L^p`, vanishing off a closed disc in {lean}`Ω`, solve $`g = \tfrac{1}{2} (1 + T g) D` on the
disc, with $`T g` continuous and $`D \xi = C \xi`. Then $`(1 + T g) \xi` is holomorphic on the open
disc: by the Leibniz rule its $`\bar\partial` is
$`(1 + T g)(\bar\partial \xi) + g \xi = (1 + T g)(\tfrac{1}{2} (-C \xi) + \tfrac{1}{2} D \xi) = 0`.
-/
private theorem differentiableOn_one_add_cauchyTransform_apply [FiniteDimensional ℂ E]
    {Ω : Opens ℂ} {ξ : ℂ → E} {C : ℂ → E →L[ℝ] E} {p : ℝ≥0∞} (hp : 2 < p)
    (hC : MemLpLoc p Ω C) (hξ : ContinuousOn ξ Ω)
    (heq : HasWeakConjWirtingerDerivOn volume Ω ξ (fun z ↦ (2 : ℂ)⁻¹ • -C z (ξ z))) {z₀ : ℂ}
    {r : ℝ} (hsubΩ : closedBall z₀ r ⊆ Ω) {g : ℂ → E →L[ℂ] E} (hg : MemLp g p volume)
    (hgs : support g ⊆ closedBall z₀ r) (hTg : Continuous (cauchyTransform g))
    (hgeq : ∀ z ∈ closedBall z₀ r, g z =
      (2 : ℂ)⁻¹ • (1 + cauchyTransform g z).comp (rankOneDivNormSq ℂ (C z (ξ z)) (ξ z))) :
    DifferentiableOn ℂ (fun z ↦ (1 + cauchyTransform g z) (ξ z)) (ball z₀ r) := by
  have := FiniteDimensional.completeSpace ℂ E
  have hp1 : 1 < p := (by norm_num : (1 : ℝ≥0∞) < 2).trans hp
  let B : Opens ℂ := ⟨ball z₀ r, isOpen_ball⟩
  have hBΩ : (B : Set ℂ) ⊆ Ω := ball_subset_closedBall.trans hsubΩ
  have hgi : Integrable g := by
    have : IsFiniteMeasure (volume.restrict (closedBall z₀ r)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    have hgo : IntegrableOn g (closedBall z₀ r) volume :=
      (hg.restrict (closedBall z₀ r)).integrable hp1.le
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (f := g) hgo fun z hz ↦ ?_
    by_contra h
    exact hz (hgs h)
  have hh : MemLpLoc p B (fun z ↦ (2 : ℂ)⁻¹ • -C z (ξ z)) := by
    simpa using ((hC.mono_set hBΩ).clm_apply_continuousOn (hξ.mono hBΩ)).clm_comp
      ((-(2 : ℂ)⁻¹ • ContinuousLinearMap.id ℂ E : E →L[ℂ] E).restrictScalars ℝ)
  -- `bar∂ (ξ + T g ξ) = ½ (-C ξ) + g ξ + T g (½ (-C ξ))`, which vanishes on the disc
  have hw := (heq.mono hBΩ).add ((hasWeakConjWirtingerDerivOn_cauchyTransform hgi B).clm_apply
    hp1 (heq.mono hBΩ) hTg.continuousOn (hξ.mono hBΩ) (hg.restrict _).memLpLoc hh)
  have hw0 := hw.congr_ae_deriv (k := 0) ((ae_restrict_iff' B.isOpen.measurableSet).2
    (ae_of_all _ fun z hz ↦ add_add_eq_zero (hgeq z (ball_subset_closedBall hz))
      ((C z).rankOneDivNormSq_apply_map (ξ z))))
  have hσ : (ξ + fun z ↦ cauchyTransform g z (ξ z)) = fun z ↦ (1 + cauchyTransform g z) (ξ z) := by
    ext1 z
    simp
  rw [hσ] at hw0
  exact hw0.differentiableOn ((continuous_const.add hTg).continuousOn.clm_apply (hξ.mono hBΩ))

/-- *The similarity principle* on a complex inner product space, for a continuous weak solution with
locally $`L^p` coefficient, $`2 < p < \infty`: the factorization on a disc, with $`\Phi` of class
$`W^{1,p}_{\mathrm{loc}}`. -/
private theorem exists_similarity_of_innerProductSpace [FiniteDimensional ℂ E] {Ω : Opens ℂ}
    {ξ : ℂ → E} {C : ℂ → E →L[ℝ] E} {p : ℝ≥0∞} (hp : 2 < p) (hp_top : p ≠ ⊤)
    (hC : MemLpLoc p Ω C) (hξ : ContinuousOn ξ Ω)
    (heq : HasWeakConjWirtingerDerivOn volume Ω ξ (fun z ↦ (2 : ℂ)⁻¹ • -C z (ξ z))) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) :
    ∃ r, 0 < r ∧ ball z₀ r ⊆ Ω ∧ ∃ (Φ : ℂ → E →L[ℂ] E) (σ : ℂ → E),
      ContinuousOn Φ (ball z₀ r) ∧ MemWkpLoc p (ball z₀ r) 1 Φ ∧
      (∀ z ∈ ball z₀ r, IsUnit (Φ z)) ∧
      DifferentiableOn ℂ σ (ball z₀ r) ∧ EqOn ξ (fun z ↦ Φ z (σ z)) (ball z₀ r) := by
  have := FiniteDimensional.completeSpace ℂ E
  obtain ⟨r, hr, hsubΩ, g, hg, hgs, hTg, hgeq, hTg1⟩ :=
    exists_closedBall_cauchyTransform_eq hp hp_top hC hξ hz₀
  -- `Ψ = 1 + T g` is invertible on the disc, and `ξ = Ψ⁻¹ (Ψ ξ)`
  set Ψ : ℂ → E →L[ℂ] E := fun z ↦ 1 + cauchyTransform g z with hΨ
  have hunit (z : ℂ) (hz : z ∈ ball z₀ r) : IsUnit (Ψ z) := by
    by_contra h
    refine nonunits.subset_compl_ball h ?_
    rw [mem_ball_iff_norm, hΨ, add_sub_cancel_left]
    exact hTg1 z (ball_subset_closedBall hz)
  -- `T g` is `W^{1,p}_loc` by the Calderón–Zygmund inequality, hence so is `Ψ⁻¹`
  have hΨw : MemWkpLoc p (ball z₀ r) 1 Ψ := (memWkpLoc_const 1).add
    (memWkpLoc_one_cauchyTransform_of_memLp_of_finiteDimensional
      ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp) hp_top hg hgs _)
  refine ⟨r, hr, ball_subset_closedBall.trans hsubΩ, fun z ↦ Ring.inverse (Ψ z),
    fun z ↦ Ψ z (ξ z), fun z hz ↦ ?_,
    hΨw.ring_inverse (continuous_const.add hTg).continuousOn hunit, fun z hz ↦ ?_,
    differentiableOn_one_add_cauchyTransform_apply hp hC hξ heq hsubΩ hg hgs hTg hgeq,
    fun z hz ↦ ?_⟩
  · have hc := NormedRing.inverse_continuousAt (hunit z hz).unit
    rw [IsUnit.unit_spec] at hc
    exact (hc.comp (continuous_const.add hTg).continuousAt).continuousWithinAt
  · beta_reduce
    rw [← (hunit z hz).unit_spec, Ring.inverse_unit]
    exact Units.isUnit _
  · beta_reduce
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      Ring.inverse_mul_cancel _ (hunit z hz), one_apply_eq_self]

/-! ### Weak solutions with $`L^p` coefficients -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {Ω : Opens ℂ} {ξ : ℂ → V} {C : ℂ → V →L[ℝ] V} {p : ℝ≥0∞}

/-- The disc form of the similarity principle, with complex-linear $`\Phi`, gives a similarity
factorization at the centre. -/
private theorem hasSimilarityFactorizationAt_of_exists_similarity {s : Set ℂ} {z₀ : ℂ}
    (h : ∃ r, 0 < r ∧ ball z₀ r ⊆ s ∧ ∃ (Φ : ℂ → V →L[ℂ] V) (σ : ℂ → V),
      ContinuousOn Φ (ball z₀ r) ∧ (∀ z ∈ ball z₀ r, IsUnit (Φ z)) ∧
      DifferentiableOn ℂ σ (ball z₀ r) ∧ EqOn ξ (fun z ↦ Φ z (σ z)) (ball z₀ r)) :
    HasSimilarityFactorizationAt ξ z₀ := by
  have := FiniteDimensional.completeSpace ℂ V
  obtain ⟨r, hr, -, Φ, σ, hΦ, hΦu, hσ, hξσ⟩ := h
  exact .of_eqOn_ball hr (Φ := fun z ↦ (Φ z).restrictScalars ℝ)
    ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℂ).continuous.comp_continuousOn hΦ)
    (ContinuousLinearMap.isUnit_restrictScalars (hΦu z₀ (mem_ball_self hr))) hσ hξσ

/-- *The similarity principle* (Carleman) for weak solutions with $`L^p` coefficients, {lean}`p`
finite. Let {lean}`ξ` be continuous on an open set $`\Omega \subseteq \mathbb{C}` and solve
$`\partial_s \xi + i \partial_t \xi + C \xi = 0` distributionally on {lean}`Ω`, that is
$`\bar\partial \xi = \tfrac{1}{2} (-C \xi)`, for a field {lean}`C` of real-linear endomorphisms of a
finite-dimensional complex normed space {lean}`V` which is locally $`L^p` on {lean}`Ω` for some
$`2 < p < \infty`. Then every point $`z_0 \in \Omega` is the centre of a disc in {lean}`Ω` on which
$`\xi = \Phi \sigma`, with $`\Phi` a continuous $`W^{1,p}_{\mathrm{loc}}` family of invertible
complex-linear maps and $`\sigma` holomorphic. -/
theorem exists_similarity_of_hasWeakConjWirtingerDerivOn_of_ne_top (hp : 2 < p) (hp_top : p ≠ ⊤)
    (hC : MemLpLoc p Ω C) (hξ : ContinuousOn ξ Ω)
    (heq : HasWeakConjWirtingerDerivOn volume Ω ξ (fun z ↦ (2 : ℂ)⁻¹ • -C z (ξ z))) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) :
    ∃ r, 0 < r ∧ ball z₀ r ⊆ Ω ∧ ∃ (Φ : ℂ → V →L[ℂ] V) (σ : ℂ → V),
      ContinuousOn Φ (ball z₀ r) ∧ MemWkpLoc p (ball z₀ r) 1 Φ ∧
      (∀ z ∈ ball z₀ r, IsUnit (Φ z)) ∧
      DifferentiableOn ℂ σ (ball z₀ r) ∧ EqOn ξ (fun z ↦ Φ z (σ z)) (ball z₀ r) := by
  have := FiniteDimensional.completeSpace ℂ V
  -- transport the equation to a Euclidean space, whose inner product absorbs `C`
  let e : V ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let E := EuclideanSpace ℂ (Fin (Module.finrank ℂ V))
  let eR : V →L[ℝ] E := (e : V →L[ℂ] E).restrictScalars ℝ
  let eR' : E →L[ℝ] V := (e.symm : E →L[ℂ] V).restrictScalars ℝ
  -- conjugation `A ↦ e A e⁻¹` of the coefficients
  let L : (V →L[ℝ] V) →L[ℝ] E →L[ℝ] E :=
    (ContinuousLinearMap.compL ℝ E V E eR).comp ((ContinuousLinearMap.compL ℝ E V V).flip eR')
  have hL (z : ℂ) : L (C z) (e (ξ z)) = e (C z (ξ z)) := by
    simp [L, eR, eR']
  have heq' : HasWeakConjWirtingerDerivOn volume Ω (fun z ↦ e (ξ z))
      (fun z ↦ (2 : ℂ)⁻¹ • -L (C z) (e (ξ z))) := by
    simpa only [hL, map_smul, map_neg, ContinuousLinearEquiv.coe_coe] using
      heq.clm_comp e.toContinuousLinearMap
  obtain ⟨r, hr, hrΩ, Φ, σ, hΦ, hΦw, hΦu, hσ, hξσ⟩ := exists_similarity_of_innerProductSpace hp
    hp_top (hC.clm_comp L) (e.continuous.comp_continuousOn hξ) heq' hz₀
  -- and the factor back, by the inverse conjugation
  let M : (E →L[ℂ] E) →L[ℝ] V →L[ℂ] V :=
    (e.symm.conjContinuousAlgEquiv.toContinuousLinearEquiv :
      (E →L[ℂ] E) →L[ℂ] V →L[ℂ] V).restrictScalars ℝ
  refine ⟨r, hr, hrΩ, fun z ↦ M (Φ z), fun z ↦ e.symm (σ z),
    M.continuous.comp_continuousOn hΦ, hΦw.clm_comp M,
    fun z hz ↦ (hΦu z hz).map e.symm.conjContinuousAlgEquiv,
    ((e.symm : _ →L[ℂ] V).differentiable.comp_differentiableOn hσ).congr fun _ _ ↦ rfl,
    fun z hz ↦ ?_⟩
  have h := congrArg e.symm (hξσ hz)
  rw [Function.comp_apply, e.symm_apply_apply] at h
  simp [M, h]

/-- *The similarity principle* (Carleman) for weak solutions with $`L^p` coefficients. Let {lean}`ξ`
be continuous on an open set $`\Omega \subseteq \mathbb{C}` and solve
$`\partial_s \xi + i \partial_t \xi + C \xi = 0` distributionally on {lean}`Ω`, that is
$`\bar\partial \xi = \tfrac{1}{2} (-C \xi)`, for a field {lean}`C` of real-linear endomorphisms of a
finite-dimensional complex normed space {lean}`V` which is locally $`L^p` on {lean}`Ω` for some
$`p > 2`. Then every point $`z_0 \in \Omega` is the centre of a disc in {lean}`Ω` on which
$`\xi = \Phi \sigma`, with $`\Phi` a continuous family of invertible complex-linear maps and
$`\sigma` holomorphic. -/
theorem exists_similarity_of_hasWeakConjWirtingerDerivOn (hp : 2 < p) (hC : MemLpLoc p Ω C)
    (hξ : ContinuousOn ξ Ω)
    (heq : HasWeakConjWirtingerDerivOn volume Ω ξ (fun z ↦ (2 : ℂ)⁻¹ • -C z (ξ z))) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) :
    ∃ r, 0 < r ∧ ball z₀ r ⊆ Ω ∧ ∃ (Φ : ℂ → V →L[ℂ] V) (σ : ℂ → V),
      ContinuousOn Φ (ball z₀ r) ∧ (∀ z ∈ ball z₀ r, IsUnit (Φ z)) ∧
      DifferentiableOn ℂ σ (ball z₀ r) ∧ EqOn ξ (fun z ↦ Φ z (σ z)) (ball z₀ r) := by
  -- the coefficient is also locally `Lᵖ` for the finite exponent `min p 3 ∈ (2, p]`
  obtain ⟨r, hr, hrΩ, Φ, σ, hΦ, -, hΦu, hσ, hξσ⟩ :=
    exists_similarity_of_hasWeakConjWirtingerDerivOn_of_ne_top (lt_min hp (by norm_num))
      ((min_le_right _ _).trans_lt (by norm_num : (3 : ℝ≥0∞) < ⊤)).ne
      (hC.mono_exponent (min_le_left _ _)) hξ heq hz₀
  exact ⟨r, hr, hrΩ, Φ, σ, hΦ, hΦu, hσ, hξσ⟩

/-- A continuous weak solution of $`\partial_s \xi + i \partial_t \xi + C \xi = 0` on an open set
{lean}`Ω`, with locally $`L^p` real-linear coefficient {lean}`C` for some $`p > 2`, has a similarity
factorization at every point of {lean}`Ω`. -/
theorem hasSimilarityFactorizationAt_of_hasWeakConjWirtingerDerivOn (hp : 2 < p)
    (hC : MemLpLoc p Ω C) (hξ : ContinuousOn ξ Ω)
    (heq : HasWeakConjWirtingerDerivOn volume Ω ξ (fun z ↦ (2 : ℂ)⁻¹ • -C z (ξ z))) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) : HasSimilarityFactorizationAt ξ z₀ :=
  hasSimilarityFactorizationAt_of_exists_similarity
    (exists_similarity_of_hasWeakConjWirtingerDerivOn hp hC hξ heq hz₀)

/-- *Unique continuation* for weak solutions with $`L^p` coefficients, $`p > 2`. On a connected open
set {lean}`Ω`, a continuous weak solution of $`\partial_s \xi + i \partial_t \xi + C \xi = 0` that
vanishes on a nonempty open subset of {lean}`Ω` vanishes on {lean}`Ω`. -/
theorem eqOn_zero_of_hasWeakConjWirtingerDerivOn_of_eqOn_zero (hp : 2 < p)
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hC : MemLpLoc p Ω C) (hξ : ContinuousOn ξ Ω)
    (heq : HasWeakConjWirtingerDerivOn volume Ω ξ (fun z ↦ (2 : ℂ)⁻¹ • -C z (ξ z)))
    {U : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω) (h₀ : EqOn ξ 0 U) :
    EqOn ξ 0 Ω := by
  have := FiniteDimensional.completeSpace ℂ V
  exact eqOn_zero_of_hasSimilarityFactorizationAt_of_eqOn_zero Ω.isOpen hΩc hξ
    (fun _ hz _ ↦ hasSimilarityFactorizationAt_of_hasWeakConjWirtingerDerivOn hp hC hξ heq hz)
    hU hUne hUΩ h₀

/-- *Unique continuation from a zero of infinite order* for weak solutions with $`L^p` coefficients,
$`p > 2`. On a connected open set {lean}`Ω`, a continuous weak solution of
$`\partial_s \xi + i \partial_t \xi + C \xi = 0` that vanishes to infinite order at one point of
{lean}`Ω` vanishes on {lean}`Ω`. -/
theorem eqOn_zero_of_hasWeakConjWirtingerDerivOn_of_forall_isBigO (hp : 2 < p)
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hC : MemLpLoc p Ω C) (hξ : ContinuousOn ξ Ω)
    (heq : HasWeakConjWirtingerDerivOn volume Ω ξ (fun z ↦ (2 : ℂ)⁻¹ • -C z (ξ z))) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) (h₀ : ∀ n : ℕ, ξ =O[𝓝 z₀] fun z ↦ (z - z₀) ^ n) : EqOn ξ 0 Ω := by
  have := FiniteDimensional.completeSpace ℂ V
  exact eqOn_zero_of_hasSimilarityFactorizationAt_of_forall_isBigO Ω.isOpen hΩc hξ
    (fun _ hz _ ↦ hasSimilarityFactorizationAt_of_hasWeakConjWirtingerDerivOn hp hC hξ heq hz)
    hz₀ h₀

/-- *Isolated zeros* of weak solutions with $`L^p` coefficients, $`p > 2`. On a connected open set
{lean}`Ω`, the zeros of a continuous weak solution of
$`\partial_s \xi + i \partial_t \xi + C \xi = 0` that is not identically zero on {lean}`Ω` form a
discrete subset of {lean}`Ω`. -/
theorem setOf_ne_zero_mem_codiscreteWithin_of_hasWeakConjWirtingerDerivOn (hp : 2 < p)
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hC : MemLpLoc p Ω C) (hξ : ContinuousOn ξ Ω)
    (heq : HasWeakConjWirtingerDerivOn volume Ω ξ (fun z ↦ (2 : ℂ)⁻¹ • -C z (ξ z)))
    (hne : ∃ z ∈ Ω, ξ z ≠ 0) : {z | ξ z ≠ 0} ∈ codiscreteWithin (Ω : Set ℂ) := by
  have := FiniteDimensional.completeSpace ℂ V
  exact setOf_ne_zero_mem_codiscreteWithin_of_hasSimilarityFactorizationAt Ω.isOpen hΩc hξ
    (fun _ hz _ ↦ hasSimilarityFactorizationAt_of_hasWeakConjWirtingerDerivOn hp hC hξ heq hz) hne

/-- *Positive orders* of the zeros of weak solutions with $`L^p` coefficients, $`p > 2`. On a
connected open set {lean}`Ω`, let {lean}`ξ` be a continuous weak solution of
$`\partial_s \xi + i \partial_t \xi + C \xi = 0` that is not identically zero. At a zero
$`z_0 \in \Omega`, every similarity factorization $`\xi = \Phi \sigma` has $`\sigma` of the same
finite positive analytic order $`m`, and $`\|\xi z\|` is comparable to $`\|z - z_0\|^m` near
{lean}`z₀`. -/
theorem exists_analyticOrderAt_eq_of_hasWeakConjWirtingerDerivOn (hp : 2 < p)
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hC : MemLpLoc p Ω C) (hξ : ContinuousOn ξ Ω)
    (heq : HasWeakConjWirtingerDerivOn volume Ω ξ (fun z ↦ (2 : ℂ)⁻¹ • -C z (ξ z)))
    (hne : ∃ z ∈ Ω, ξ z ≠ 0) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hξ₀ : ξ z₀ = 0) :
    ∃ m : ℕ, 0 < m ∧ (ξ =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ m) ∧
      ∀ (Φ : ℂ → V →L[ℝ] V) (σ : ℂ → V), ContinuousAt Φ z₀ → IsUnit (Φ z₀) →
        AnalyticAt ℂ σ z₀ → (∀ᶠ z in 𝓝 z₀, ξ z = Φ z (σ z)) → analyticOrderAt σ z₀ = m := by
  have := FiniteDimensional.completeSpace ℂ V
  exact exists_analyticOrderAt_eq_of_hasSimilarityFactorizationAt Ω.isOpen hΩc hξ
    (fun _ hz _ ↦ hasSimilarityFactorizationAt_of_hasWeakConjWirtingerDerivOn hp hC hξ heq hz)
    hne hz₀ hξ₀

/-! ### Classical solutions -/

section Classical

variable {Ω : Set ℂ}

/-- *The similarity principle* (Carleman) for classical solutions. Let {lean}`ξ` be of class $`C^1`
on an open set $`\Omega \subseteq \mathbb{C}` and solve
$`\partial_s \xi + i \partial_t \xi + C \xi = 0` on {lean}`Ω`, for a measurable, locally bounded
field {lean}`C` of real-linear endomorphisms of a finite-dimensional complex normed space {lean}`V`
(for instance a continuous one). Then every point $`z_0 \in \Omega` is the centre of a disc in
{lean}`Ω` on which $`\xi = \Phi \sigma`, with $`\Phi` a continuous family of invertible
complex-linear maps and $`\sigma` holomorphic. -/
theorem exists_similarity_of_contDiffOn (hΩ : IsOpen Ω) (hξ : ContDiffOn ℝ 1 ξ Ω)
    (hCm : AEStronglyMeasurable C (volume.restrict Ω))
    (hCb : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, ‖C w‖ ≤ M)
    (heq : ∀ z ∈ Ω, fderiv ℝ ξ z 1 + I • fderiv ℝ ξ z I + C z (ξ z) = 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) :
    ∃ r, 0 < r ∧ ball z₀ r ⊆ Ω ∧ ∃ (Φ : ℂ → V →L[ℂ] V) (σ : ℂ → V),
      ContinuousOn Φ (ball z₀ r) ∧ (∀ z ∈ ball z₀ r, IsUnit (Φ z)) ∧
      DifferentiableOn ℂ σ (ball z₀ r) ∧ EqOn ξ (fun z ↦ Φ z (σ z)) (ball z₀ r) := by
  have := FiniteDimensional.completeSpace ℂ V
  -- the locally bounded coefficient is locally essentially bounded
  let B : Opens ℂ := ⟨Ω, hΩ⟩
  have hC : MemLpLoc ⊤ B C := memLpLoc_of_forall_eventually_norm_le hCm hCb
  -- the classical equation is the weak one
  have heqB : HasWeakConjWirtingerDerivOn volume B ξ (fun z ↦ (2 : ℂ)⁻¹ • -C z (ξ z)) :=
    (hasWeakConjWirtingerDerivOn_of_contDiffOn hξ).congr_ae_deriv
      ((ae_restrict_iff' B.isOpen.measurableSet).2 (ae_of_all _ fun z hz ↦ by
        beta_reduce
        rw [conjWirtingerDeriv_apply, smul_eq_mul, mul_one, ← neg_eq_of_add_eq_zero_left
          (heq z hz)]))
  exact exists_similarity_of_hasWeakConjWirtingerDerivOn (by simp) hC hξ.continuousOn heqB hz₀

/-- A $`C^1` solution of $`\partial_s \xi + i \partial_t \xi + C \xi = 0` on an open set {lean}`Ω`,
with measurable, locally bounded real-linear coefficient {lean}`C`, has a similarity factorization
at every point of {lean}`Ω`. -/
theorem hasSimilarityFactorizationAt_of_contDiffOn (hΩ : IsOpen Ω) (hξ : ContDiffOn ℝ 1 ξ Ω)
    (hCm : AEStronglyMeasurable C (volume.restrict Ω))
    (hCb : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, ‖C w‖ ≤ M)
    (heq : ∀ z ∈ Ω, fderiv ℝ ξ z 1 + I • fderiv ℝ ξ z I + C z (ξ z) = 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) : HasSimilarityFactorizationAt ξ z₀ :=
  hasSimilarityFactorizationAt_of_exists_similarity
    (exists_similarity_of_contDiffOn hΩ hξ hCm hCb heq hz₀)

/-- *Unique continuation* for classical solutions. On a connected open set {lean}`Ω`, a $`C^1`
solution of $`\partial_s \xi + i \partial_t \xi + C \xi = 0`, with measurable, locally bounded
real-linear coefficient {lean}`C`, that vanishes to infinite order at one point of {lean}`Ω`
vanishes on {lean}`Ω`. -/
theorem eqOn_zero_of_contDiffOn_of_forall_isBigO (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hξ : ContDiffOn ℝ 1 ξ Ω) (hCm : AEStronglyMeasurable C (volume.restrict Ω))
    (hCb : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, ‖C w‖ ≤ M)
    (heq : ∀ z ∈ Ω, fderiv ℝ ξ z 1 + I • fderiv ℝ ξ z I + C z (ξ z) = 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) (h₀ : ∀ n : ℕ, ξ =O[𝓝 z₀] fun z ↦ (z - z₀) ^ n) : EqOn ξ 0 Ω := by
  have := FiniteDimensional.completeSpace ℂ V
  exact eqOn_zero_of_hasSimilarityFactorizationAt_of_forall_isBigO hΩ hΩc hξ.continuousOn
    (fun _ hz _ ↦ hasSimilarityFactorizationAt_of_contDiffOn hΩ hξ hCm hCb heq hz) hz₀ h₀

/-- *Isolated zeros* of classical solutions. On a connected open set {lean}`Ω`, the zeros of a
$`C^1` solution of $`\partial_s \xi + i \partial_t \xi + C \xi = 0`, with measurable, locally
bounded real-linear coefficient {lean}`C`, that is not identically zero on {lean}`Ω` form a discrete
subset of {lean}`Ω`. -/
theorem setOf_ne_zero_mem_codiscreteWithin_of_contDiffOn (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hξ : ContDiffOn ℝ 1 ξ Ω)
    (hCm : AEStronglyMeasurable C (volume.restrict Ω))
    (hCb : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, ‖C w‖ ≤ M)
    (heq : ∀ z ∈ Ω, fderiv ℝ ξ z 1 + I • fderiv ℝ ξ z I + C z (ξ z) = 0)
    (hne : ∃ z ∈ Ω, ξ z ≠ 0) : {z | ξ z ≠ 0} ∈ codiscreteWithin Ω := by
  have := FiniteDimensional.completeSpace ℂ V
  exact setOf_ne_zero_mem_codiscreteWithin_of_hasSimilarityFactorizationAt hΩ hΩc hξ.continuousOn
    (fun _ hz _ ↦ hasSimilarityFactorizationAt_of_contDiffOn hΩ hξ hCm hCb heq hz) hne

/-- *The similarity principle for a differential inequality*, on a disc. Let {lean}`η` be of class
$`C^1` on an open set $`\Omega \subseteq \mathbb{C}`, with values in a finite-dimensional complex
inner product space, and satisfy $`\|\partial_s \eta + i \partial_t \eta\| \le M \|\eta\|` on
{lean}`Ω` for a function {lean}`M` bounded above near every point of {lean}`Ω`. Then {lean}`η`
solves $`\partial_s \eta + i \partial_t \eta + C \eta = 0` for the rank-one coefficient
$`C = -(\partial_s \eta + i \partial_t \eta) \eta^* / \|\eta\|^2`
({name}`TauCeti.rankOneDivNormSq`), which is measurable and locally bounded, so near every point of
{lean}`Ω` it factors as $`\eta = \Phi \sigma`, with $`\Phi` a continuous family of invertible
complex-linear maps and $`\sigma` holomorphic. -/
theorem exists_similarity_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {η : ℂ → E} {M : ℂ → ℝ} (hΩ : IsOpen Ω)
    (hη : ContDiffOn ℝ 1 η Ω) (hM : ∀ z ∈ Ω, ∃ K, ∀ᶠ w in 𝓝 z, M w ≤ K)
    (hle : ∀ z ∈ Ω, ‖fderiv ℝ η z 1 + I • fderiv ℝ η z I‖ ≤ M z * ‖η z‖) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) :
    ∃ r, 0 < r ∧ ball z₀ r ⊆ Ω ∧ ∃ (Φ : ℂ → E →L[ℂ] E) (σ : ℂ → E),
      ContinuousOn Φ (ball z₀ r) ∧ (∀ z ∈ ball z₀ r, IsUnit (Φ z)) ∧
      DifferentiableOn ℂ σ (ball z₀ r) ∧ EqOn η (fun z ↦ Φ z (σ z)) (ball z₀ r) := by
  set g : ℂ → E := fun z ↦ -(fderiv ℝ η z 1 + I • fderiv ℝ η z I) with hg
  set R : ℂ → E →L[ℝ] E := fun z ↦ (rankOneDivNormSq ℂ (g z) (η z)).restrictScalars ℝ with hR
  have hDη : ContinuousOn (fderiv ℝ η) Ω := hη.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hgc : ContinuousOn g Ω := ((hDη.clm_apply continuousOn_const).add
    (continuousOn_const.smul (hDη.clm_apply continuousOn_const))).neg
  refine exists_similarity_of_contDiffOn (C := R) hΩ hη ?_ (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) hz₀
  · exact (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℂ).continuous.comp_aestronglyMeasurable
      ((hgc.aestronglyMeasurable hΩ.measurableSet).rankOneDivNormSq
        (hη.continuousOn.aestronglyMeasurable hΩ.measurableSet))
  · -- `‖R w‖ = ‖g w‖ / ‖η w‖ ≤ M w`
    obtain ⟨K, hK⟩ := hM z hz
    refine ⟨max K 0, ?_⟩
    filter_upwards [hΩ.mem_nhds hz, hK] with w hw hKw
    rw [hR, ContinuousLinearMap.norm_restrictScalars, norm_rankOneDivNormSq, hg, norm_neg]
    refine div_le_of_le_mul₀ (norm_nonneg _) (le_max_right _ _) ((hle w hw).trans ?_)
    gcongr
    exact hKw.trans (le_max_left _ _)
  · -- `R η = g`, also at the zeros of `η`, where `g` vanishes
    by_cases h0 : η z = 0
    · have hg0 := hle z hz
      rw [h0, norm_zero, mul_zero, norm_le_zero_iff] at hg0
      rw [h0, map_zero, add_zero, hg0]
    · rw [hR, ContinuousLinearMap.coe_restrictScalars', rankOneDivNormSq_apply_self _ h0, hg,
        add_neg_cancel]

/-- *The similarity principle for a differential inequality.* Let {lean}`η` be of class $`C^1` on an
open set $`\Omega \subseteq \mathbb{C}`, with values in a finite-dimensional complex inner product
space, and satisfy $`\|\partial_s \eta + i \partial_t \eta\| \le M \|\eta\|` on {lean}`Ω` for a
function {lean}`M` bounded above near every point of {lean}`Ω`. Then {lean}`η` has a similarity
factorization at every point of {lean}`Ω` ({name}`TauCeti.exists_similarity_of_norm_le`). -/
theorem hasSimilarityFactorizationAt_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {η : ℂ → E} {M : ℂ → ℝ} (hΩ : IsOpen Ω)
    (hη : ContDiffOn ℝ 1 η Ω) (hM : ∀ z ∈ Ω, ∃ K, ∀ᶠ w in 𝓝 z, M w ≤ K)
    (hle : ∀ z ∈ Ω, ‖fderiv ℝ η z 1 + I • fderiv ℝ η z I‖ ≤ M z * ‖η z‖) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) : HasSimilarityFactorizationAt η z₀ :=
  hasSimilarityFactorizationAt_of_exists_similarity
    (exists_similarity_of_norm_le hΩ hη hM hle hz₀)

/-- The bound $`\|\bar\partial f\| \le K \|f\|`, for a locally bounded {lean}`K`, gives
$`\|\partial_s f + i \partial_t f\| = 2 \|\bar\partial f(1)\| \le 2 K \|f\|`, with $`2 \cdot K`
again locally bounded: the hypotheses of {name}`TauCeti.exists_similarity_of_norm_le`. -/
private theorem norm_fderiv_one_add_I_smul_le_of_norm_conjWirtingerDeriv_le {f : ℂ → ℂ}
    {K : ℂ → ℝ} (hK : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, K w ≤ M)
    (hfK : ∀ z ∈ Ω, ‖conjWirtingerDeriv f z‖ ≤ K z * ‖f z‖) :
    (∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, 2 * K w ≤ M) ∧
      ∀ z ∈ Ω, ‖fderiv ℝ f z 1 + I • fderiv ℝ f z I‖ ≤ 2 * K z * ‖f z‖ := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hK z hz
    exact ⟨2 * M, hM.mono fun w hw ↦ by gcongr⟩
  · rw [fderiv_apply_one_add_I_smul_fderiv_apply_I, norm_smul, Complex.norm_two, mul_assoc]
    gcongr
    exact ((conjWirtingerDeriv f z).le_opNorm 1).trans (by simpa using hfK z hz)

/-- *Isolated zeros under a differential inequality.* On a connected open set
$`\Omega \subseteq \mathbb{C}`, a function $`f : \mathbb{C} \to \mathbb{C}` of class $`C^1` with
$`\|\bar\partial f(z)\| \le K(z) \|f(z)\|` on {lean}`Ω`, for a locally bounded {lean}`K`, that is
not identically zero on {lean}`Ω` has isolated zeros. -/
theorem setOf_ne_zero_mem_codiscreteWithin_of_norm_conjWirtingerDeriv_le (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f Ω) {K : ℂ → ℝ}
    (hK : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, K w ≤ M)
    (hfK : ∀ z ∈ Ω, ‖conjWirtingerDeriv f z‖ ≤ K z * ‖f z‖) (hne : ∃ z ∈ Ω, f z ≠ 0) :
    {z | f z ≠ 0} ∈ codiscreteWithin Ω := by
  -- `‖∂ₛ f + i ∂ₜ f‖ = 2 ‖\bar∂ f(1)‖ ≤ 2 K ‖f‖`, so `f` has similarity factorizations
  obtain ⟨hM, hle⟩ := norm_fderiv_one_add_I_smul_le_of_norm_conjWirtingerDeriv_le hK hfK
  exact setOf_ne_zero_mem_codiscreteWithin_of_hasSimilarityFactorizationAt hΩ hΩc
    hf.continuousOn (fun _ hz _ ↦ hasSimilarityFactorizationAt_of_norm_le (M := fun w ↦ 2 * K w)
      hΩ hf hM hle hz) hne

/-- A scalar similarity factorization $`f = \Phi \sigma` near {lean}`z₀`, with {lean}`Φ` a family of
complex-linear endomorphisms of $`\mathbb{C}` continuous and invertible at {lean}`z₀` and {lean}`σ`
analytic at {lean}`z₀`, is a factorization $`f = v \cdot \sigma` near {lean}`z₀` with $`v`
continuous and nonzero at {lean}`z₀`: a complex-linear endomorphism of $`\mathbb{C}` is
multiplication by its value at $`1`. -/
theorem exists_eventually_eq_mul_of_eventually_eq_clm_apply {f : ℂ → ℂ} {z₀ : ℂ}
    {Φ : ℂ → ℂ →L[ℂ] ℂ} {σ : ℂ → ℂ} (hΦ : ContinuousAt Φ z₀) (hΦu : IsUnit (Φ z₀))
    (hσ : AnalyticAt ℂ σ z₀) (hfσ : ∀ᶠ z in 𝓝 z₀, f z = Φ z (σ z)) :
    ∃ v σ : ℂ → ℂ, ContinuousAt v z₀ ∧ v z₀ ≠ 0 ∧ AnalyticAt ℂ σ z₀ ∧
      ∀ᶠ z in 𝓝 z₀, f z = v z * σ z := by
  refine ⟨fun z ↦ Φ z 1, σ, hΦ.clm_apply continuousAt_const, fun h0 ↦ ?_, hσ,
    hfσ.mono fun z hz ↦ ?_⟩
  · exact hΦu.ne_zero (ContinuousLinearMap.ext_ring (by simpa using h0))
  · calc f z = Φ z (σ z • 1) := by rw [hz, smul_eq_mul, mul_one]
      _ = Φ z 1 * σ z := by rw [map_smul, smul_eq_mul, mul_comm]

/-- *Scalar similarity factorization under a differential inequality.* A function
$`f : \mathbb{C} \to \mathbb{C}` of class $`C^1` on an open set {lean}`Ω`, with
$`\|\partial_s f + i \partial_t f\| \le M \|f\|` on {lean}`Ω` for a function {lean}`M` bounded above
near every point of {lean}`Ω`, is near every point $`z_0 \in \Omega` the product $`v \cdot \sigma`
of a function $`v` continuous and nonzero at {lean}`z₀` and a function $`\sigma` analytic at
{lean}`z₀`. -/
theorem exists_eventually_eq_mul_of_norm_le (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) {M : ℂ → ℝ} (hM : ∀ z ∈ Ω, ∃ K, ∀ᶠ w in 𝓝 z, M w ≤ K)
    (hle : ∀ z ∈ Ω, ‖fderiv ℝ f z 1 + I • fderiv ℝ f z I‖ ≤ M z * ‖f z‖) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) :
    ∃ v σ : ℂ → ℂ, ContinuousAt v z₀ ∧ v z₀ ≠ 0 ∧ AnalyticAt ℂ σ z₀ ∧
      ∀ᶠ z in 𝓝 z₀, f z = v z * σ z := by
  obtain ⟨r, hr, -, Φ, σ, hΦ, hΦu, hσ, hfσ⟩ := exists_similarity_of_norm_le hΩ hf hM hle hz₀
  have hball : ball z₀ r ∈ 𝓝 z₀ := ball_mem_nhds z₀ hr
  exact exists_eventually_eq_mul_of_eventually_eq_clm_apply (hΦ.continuousAt hball)
    (hΦu z₀ (mem_ball_self hr)) (hσ.analyticAt hball) (eventually_of_mem hball hfσ)

/-- *Scalar similarity factorization under a bound on $`\bar\partial`.* A function
$`f : \mathbb{C} \to \mathbb{C}` of class $`C^1` on an open set {lean}`Ω`, with
$`\|\bar\partial f(z)\| \le K(z) \|f(z)\|` on {lean}`Ω` for a locally bounded {lean}`K`, is near
every point $`z_0 \in \Omega` the product $`v \cdot \sigma` of a function $`v` continuous and
nonzero at {lean}`z₀` and a function $`\sigma` analytic at {lean}`z₀`. The factor $`v` is a complex
number, not merely a real-linear map: this is what makes the zeros of {lean}`f` count positively, as
the zeros of $`\sigma` do. -/
theorem exists_eventually_eq_mul_of_norm_conjWirtingerDeriv_le (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 1 f Ω) {K : ℂ → ℝ} (hK : ∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, K w ≤ M)
    (hfK : ∀ z ∈ Ω, ‖conjWirtingerDeriv f z‖ ≤ K z * ‖f z‖) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ v σ : ℂ → ℂ, ContinuousAt v z₀ ∧ v z₀ ≠ 0 ∧ AnalyticAt ℂ σ z₀ ∧
      ∀ᶠ z in 𝓝 z₀, f z = v z * σ z := by
  -- `‖∂ₛ f + i ∂ₜ f‖ = 2 ‖\bar∂ f(1)‖ ≤ 2 K ‖f‖`
  obtain ⟨hM, hle⟩ := norm_fderiv_one_add_I_smul_le_of_norm_conjWirtingerDeriv_le hK hfK
  exact exists_eventually_eq_mul_of_norm_le hΩ hf hM hle hz₀

end Classical

end TauCeti
