/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Sobolev.Local.Norm
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.HigherOrder.Estimate
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Invariance
import TauCeti.Analysis.Calculus.ContDiff.Compactness
import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Sobolev.Local.ChainRule.Bound.Higher
import TauCeti.Analysis.Sobolev.Local.Compactness.ContDiff
import TauCeti.Analysis.Sobolev.Local.Wkp.Norm
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform estimates and compactness for the nonlinear Cauchy–Riemann equation in the plane

Let $`\Omega \subseteq \mathbb{C}` be open, write $`z = s + i t`, and let $`V` be a
finite-dimensional real normed space. This file proves the planar interior case of McDuff–Salamon,
Theorem B.4.2 with Remark B.4.3, for domain-dependent structures and inhomogeneous terms. Let
$`p > 2` and $`\mathcal{l} : \mathbb{N}`, and let $`u n : \mathbb{C} \to V` be weak solutions
{forward_lean}`TauCeti.IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n)` of

$`\partial_s u + J n(z, u)\, \partial_t u = \eta n(z, u)`,

where $`J n` and $`\eta n` are of class $`C^{\mathcal{l}}` jointly in $`(z, x)`, with
$`J n (z, u n z)^2 = -1`. Suppose that the images under the $`u n` of every compact
$`K \subseteq \Omega` lie in one compact set, and that their weak derivatives are bounded in
$`L^p(W)` on every open $`W` with compact closure in $`\Omega`.

* _Uniform estimates._ If $`p < \infty` and the derivatives of orders at most $`\mathcal{l}` of the
  data are bounded on compact sets uniformly in $`n`, then the $`u n` are bounded in
  $`W^{\mathcal{l}+1,p}(U)` for every $`U` with compact closure in $`\Omega`
  ({forward}`TauCeti.exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn`).
* _Compactness._ If $`\mathcal{l} \ge 1` and the data converge in $`C^{\mathcal{l}}` on compact sets
  to $`J` and $`\eta`, a subsequence of the $`u n` converges in $`C^{\mathcal{l}}` on compact
  subsets of $`\Omega` to a solution $`v` of the limiting equation in the sense of
  {name}`TauCeti.IsWeakCauchyRiemannOn` (exponent $`p`, domain $`\Omega`, data $`J` and $`\eta`, map
  $`v`) ({forward}`TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn`). Here
  $`p = \infty` is allowed: the hypotheses for $`p` give those for the finite exponent
  {forward_lean}`min p 3`.
* _Smooth data._ If the data are smooth and converge in $`C^{\infty}` on compact sets, a subsequence
  converges in $`C^{\infty}` on compact subsets of $`\Omega` to a smooth solution of the limiting
  equation
  ({forward}`TauCeti.exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn`). Both
  cases are combined for $`1 \le \mathcal{l} \le \infty`, with orders read in {lean}`ℕ∞`, in
  {forward}`TauCeti.exists_subseq_forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn`.
* _Gradient bounds_ (McDuff–Salamon, Theorem 4.1.1). In the compactness theorem for
  $`\mathcal{l} \ge 1` and data converging in $`C^{\mathcal{l}}`, and in the one for smooth data
  converging in $`C^{\infty}` (in particular fixed smooth data), a bound on $`\|du n\|` on each
  compact subset of $`\Omega`, uniform in $`n`, may replace the $`L^p` bound on the weak derivatives
  ({forward (full := TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le)}`exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le`
  and
  {forward (full := TauCeti.exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le)}`exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le`).

## The argument

The estimate is proved by induction on the order, as in the qualitative bootstrapping
{name}`TauCeti.memWkpLoc_of_isWeakCauchyRiemannOn`. If the $`u n` are bounded in $`W^{m+1,p}` on a
set $`W` with compact closure in $`\Omega`, with $`m + 1 \le \mathcal{l}`, then so are the graphs
$`z \mapsto (z, u n z)`, whose values over $`W` lie in a fixed compact set, on which the derivatives
of the data are bounded uniformly in $`n`. The composition bound
{name}`TauCeti.exists_eLpNormWkp_succ_comp_le_of_norm_le`, whose constant depends on the composed
map only through such a bound, bounds the frozen coefficients $`A(n, z) = J(n, z, u(n, z))` and
$`f(n, z) = \eta(n, z, u(n, z))` in $`W^{m+1,p}` on a smaller set $`W_1`. The interior estimate of
order $`m + 1` for $`\partial_s u + A\, \partial_t u = f`
({forward}`TauCeti.exists_eLpNormWkp_succ_le_of_isWeakCauchyRiemannOn`, which is
{name}`TauCeti.crInteriorEstimate` with $`S = 0` and $`q = p`, read on a Euclidean model of $`V`),
whose constant depends on the coefficient only through a bound for its norm, then bounds the $`u n`
in $`W^{m+2,p}` on every $`U` with compact closure in $`W_1`.

For compactness, $`C^{\mathcal{l}}` convergence of the data bounds their derivatives on compact sets
uniformly in $`n` ({name}`TauCeti.exists_forall_norm_iteratedFDeriv_le_of_tendstoLocallyUniformly`),
so the uniform estimate applies. The bounds in $`W^{\mathcal{l}+1,p}` are bounds in the spaces
{name}`TauCeti.Wkp` ({name}`TauCeti.exists_wkp_norm_le_eLpNormWkp`), and Rellich's theorem with
classical derivatives
({name}`Module.Basis.exists_subseq_memWkpLoc_tendstoLocallyUniformlyOn_iteratedFDeriv`) gives a
subsequence converging in $`C^{\mathcal{l}}` on compact subsets. Each $`u n` is $`C^{\mathcal{l}}`
by {name}`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn` and solves its equation pointwise
({name}`TauCeti.isWeakCauchyRiemannOn_iff_of_contDiffOn`); for $`\mathcal{l} \ge 1` the pointwise
equations pass to the limit.

For smooth data, every subsequence has, for each $`\mathcal{l}`, a further subsequence converging in
$`C^{\mathcal{l}}`, so a diagonal extraction
({name}`IsOpen.exists_strictMono_forall_tendstoLocallyUniformlyOn_iteratedFDeriv`) gives one
subsequence converging in every order to a smooth map. It solves the limiting equation because it
agrees on $`\Omega` with the limit given by the case $`\mathcal{l} = 1` along a further subsequence.

Under gradient bounds each $`u n` is $`C^1` on $`\Omega`, so its classical derivative is a weak
derivative, and a pointwise bound on compact sets bounds it in $`L^p` on sets of finite measure.

## Main results

* {forward}`TauCeti.exists_eLpNormWkp_succ_le_of_isWeakCauchyRiemannOn`: the interior estimates for
  the linear equation $`\partial_s u + A\, \partial_t u = f` on a finite-dimensional normed space,
  uniform in bounded sets of coefficients.
* {forward}`TauCeti.exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn`: uniform $`W^{\mathcal{l}+1,p}`
  estimates for sequences of solutions with $`C^{\mathcal{l}}`-bounded data.
* {forward}`TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn`: a subsequence
  converges in $`C^{\mathcal{l}}` on compact subsets to a solution of the limiting equation.
* {forward (full := TauCeti.forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn)}`forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn`:
  when a locally uniform limit is given, the Sobolev bounds and derivative convergence hold for the
  full sequence, and the limit is a $`C^{\mathcal{l}}` solution of the limiting equation.
* {forward}`TauCeti.forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_contDiffOn`: the
  same conclusions for data that are only $`C^{\mathcal{l}}` on an open product
  {forward_lean}`S ×ˢ T`, read through cutoffs $`c` and $`d` that are the identity on $`\Omega` and
  on a compact set containing the values.
* {forward}`TauCeti.exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn`: for
  smooth data converging in $`C^{\infty}`, a subsequence converges in $`C^{\infty}` on compact
  subsets to a smooth solution of the limiting equation.
* {forward (full := TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le)}`exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le`
  and
  {forward (full := TauCeti.exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le)}`exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le`:
  the same conclusions under pointwise gradient bounds on compact sets.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Theorem 4.1.1 and Appendix B.4 (Theorems B.4.1 and B.4.2 and Remark B.4.3).
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ}

/-! ### The linear equation -/

/-- *Interior estimates for $`\partial_s u + A\, \partial_t u = f`.* Let {lean}`V` be a
finite-dimensional real normed space, $`p > 2` finite and $`k : \mathbb{N}`, and let {lean}`U` have
compact closure contained in {lean}`Ω`. For every {lean}`M` there is a constant $`C` such that every
weak solution $`u` on {lean}`Ω` of $`\partial_s u + A\, \partial_t u = f` with $`A^2 = -1`,
$`\|A\|_{W^{\max(k, 1), p}(\Omega)} \le M` and $`f \in W^{k,p}_{\mathrm{loc}}(\Omega)` satisfies
$`\|u\|_{W^{k+1,p}(U)} \le C (\|f\|_{W^{k,p}(\Omega)} + \|u\|_{L^p(\Omega)})`. This is
{name}`TauCeti.crInteriorEstimate` with $`S = 0` and $`q = p`, applied on a Euclidean model of
{lean}`V`. -/
theorem exists_eLpNormWkp_succ_le_of_isWeakCauchyRiemannOn {p : ℝ≥0} (hp : 2 < p) (k : ℕ)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (A : ℂ → V →L[ℝ] V) (f u : ℂ → V),
      IsWeakCauchyRiemannOn p Ω (fun z _ => A z) (fun z _ => f z) u →
      (∀ᵐ z ∂volume.restrict Ω, A z * A z = -1) → eLpNormWkp p Ω (max k 1) A ≤ M →
      MemWkpLoc p Ω k f →
      eLpNormWkp p U (k + 1) u ≤ C * (eLpNormWkp p Ω k f + eLpNorm u p (volume.restrict Ω)) := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let e : V ≃L[ℝ] E := toEuclidean
  let c : (V →L[ℝ] V) →L[ℝ] (E →L[ℝ] E) :=
    (e.conjContinuousAlgEquiv.toContinuousLinearEquiv :
      (V →L[ℝ] V) ≃L[ℝ] (E →L[ℝ] E)).toContinuousLinearMap
  obtain ⟨C, hC⟩ := crInteriorEstimate_iff.1 (crInteriorEstimate (V := E) hp
    (ENNReal.inv_add_inv_lt_one_of_two_lt (by exact_mod_cast hp)) le_rfl k hUc hUΩ (‖c‖₊ * M))
  refine ⟨‖(e.symm : E →L[ℝ] V)‖₊ * C * ‖(e : V →L[ℝ] E)‖₊, fun A f u h hA2 hA hf => ?_⟩
  -- Transport the equation to `E`, where the linear theory applies.
  have hcA (z : ℂ) : c (A z) = (e : V →L[ℝ] E) ∘L A z ∘L (e.symm : E →L[ℝ] V) := by
    simp [c, ← ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  have hA' : eLpNormWkp p Ω (max k 1) (fun z => c (A z)) ≤ ↑(‖c‖₊ * M) :=
    (eLpNormWkp_clm_comp_le c).trans (by rw [eNorm_eq_nnNorm, ENNReal.coe_mul]; gcongr)
  have hA1 : MemWkpLoc p Ω 1 (fun z => c (A z)) :=
    (memWkpLoc_of_eLpNormWkp_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hA')).of_le
      (le_max_right k 1)
  obtain ⟨DA, hDA, hDAk⟩ := hA1.exists_weakFDeriv_of_isOpen
  have hc : IsSobolevCRCoefficients p Ω (fun z => c (A z)) DA 0 :=
    ⟨hDA, hA1.memLpLoc, hDAk.memLpLoc, memLpLoc_zero⟩
  have h' : IsWeakCauchyRiemannOn p Ω (fun z _ => c (A z)) (fun z _ => e (f z))
      (fun z => e (u z)) := by
    simpa only [hcA, ContinuousLinearEquiv.symm_apply_apply] using h.continuousLinearEquiv_comp e
  have hA2' : ∀ᵐ z ∂volume.restrict Ω, c (A z) * c (A z) = -1 := by
    filter_upwards [hA2] with z hz
    -- `c` is the algebra equivalence `e.conjContinuousAlgEquiv`, read as a linear map.
    have h := congrArg e.conjContinuousAlgEquiv hz
    rwa [map_mul, map_neg, map_one] at h
  have hest := hC _ 0 DA _ _ (h'.isWeakCRSolution hp.le hc (hf.clm_comp (e : V →L[ℝ] E)).memLpLoc)
    hc hA2' hA' (by simp [eLpNormWkp_zero_fun])
    (hf.clm_comp (e : V →L[ℝ] E))
  -- Transport the estimate back to `V`.
  have hf' := eLpNormWkp_clm_comp_le (p := p) (U := Ω) (k := k) (e : V →L[ℝ] E) (f := f)
  have hu' := eLpNormWkp_clm_comp_le (p := p) (U := Ω) (k := 0) (e : V →L[ℝ] E) (f := u)
  rw [eLpNormWkp_zero, eLpNormWkp_zero] at hu'
  calc
    _ = eLpNormWkp p U (k + 1) (fun z => (e.symm : E →L[ℝ] V) (e (u z))) := by simp
    _ ≤ ‖(e.symm : E →L[ℝ] V)‖ₑ * eLpNormWkp p U (k + 1) (fun z => e (u z)) :=
      eLpNormWkp_clm_comp_le _
    _ ≤ ‖(e.symm : E →L[ℝ] V)‖ₑ * (C * (‖(e : V →L[ℝ] E)‖ₑ * eLpNormWkp p Ω k f +
        ‖(e : V →L[ℝ] E)‖ₑ * eLpNorm u p (volume.restrict Ω))) := by
      gcongr
      exact hest.trans (by gcongr <;> assumption)
    _ = _ := by simp only [eNorm_eq_nnNorm, ENNReal.coe_mul]; ring

/-! ### Uniform estimates -/

/-- The step of the uniform estimates: bounds for the $`u n` in $`W^{m+1,p}` on every set with
compact closure in {lean}`Ω` give bounds in $`W^{m+2,p}`, for data of class $`C^{m+1}` whose
derivatives of orders at most $`m + 1` are bounded on compact sets uniformly in $`n`. -/
private theorem exists_eLpNormWkp_add_two_le {p : ℝ≥0} (hp : 2 < p) {m : ℕ}
    {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ (m + 1) (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ (m + 1) (fun x : ℂ × V => η n x.1 x.2))
    (hBJ : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ m + 1, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) x‖ ≤ B)
    (hBη : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ m + 1, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) x‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n))
    (hK : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (ih : ∀ U : Set ℂ, IsCompact (closure U) → closure U ⊆ Ω →
      ∃ R : ℝ≥0, ∀ n, eLpNormWkp p U (m + 1) (u n) ≤ R)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ R : ℝ≥0, ∀ n, eLpNormWkp p U (m + 2) (u n) ≤ R := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨W, hUW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hUc hUΩ
  obtain ⟨W₁, hUW₁, hW₁W, hW₁c⟩ := Opens.exists_between_and_isCompact_closure hUc hUW
  have hW₁le : (W₁ : Set ℂ) ⊆ W := subset_closure.trans hW₁W
  have hWle : (W : Set ℂ) ⊆ Ω := subset_closure.trans hWΩ
  obtain ⟨R, hR⟩ := ih W hWc hWΩ
  obtain ⟨K', hK', hK'u⟩ := hK _ hWΩ hWc
  obtain ⟨BJ, hBJ⟩ := hBJ _ (hWc.prod hK')
  obtain ⟨Bη, hBη⟩ := hBη _ (hWc.prod hK')
  -- The data derivatives are bounded on the compact set containing all the graphs.
  have hgB (n : ℕ) (z : ℂ) (hz : z ∈ W) : (z, u n z) ∈ closure (W : Set ℂ) ×ˢ K' :=
    ⟨subset_closure hz, hK'u n (subset_closure hz)⟩
  obtain ⟨CJ, hCJ⟩ := exists_eLpNormWkp_comp_graph_le (V := V) (G := V →L[ℝ] V)
    hp m hWc hW₁c hW₁W BJ.toNNReal R
  obtain ⟨Cη, hCη⟩ := exists_eLpNormWkp_comp_graph_le (V := V) (G := V)
    hp m hWc hW₁c hW₁W Bη.toNNReal R
  set M : ℝ≥0 := CJ + Cη
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_le_of_isWeakCauchyRiemannOn (V := V) hp (m + 1) hUc
    hUW₁ M
  refine ⟨C * (M + R), fun n => ?_⟩
  -- The frozen coefficients are bounded in `W^{m+1,p}(W₁)` by `M`.
  have huW := (hu n).continuousOn.mono hWle
  have hA : eLpNormWkp p W₁ (m + 1) (fun z => J n z (u n z)) ≤ M :=
    (hCJ _ univ _ isOpen_univ (hJ n).contDiffOn huW (fun _ _ => mem_univ _)
      (fun z hz i hi => (hBJ n i hi _ (hgB n z hz)).trans (Real.le_coe_toNNReal BJ))
      (hR n)).trans (by simp [M])
  have hf : eLpNormWkp p W₁ (m + 1) (fun z => η n z (u n z)) ≤ M :=
    (hCη _ univ _ isOpen_univ (hη n).contDiffOn huW (fun _ _ => mem_univ _)
      (fun z hz i hi => (hBη n i hi _ (hgB n z hz)).trans (Real.le_coe_toNNReal Bη))
      (hR n)).trans (by simp [M])
  have hsol : IsWeakCauchyRiemannOn p W₁ (fun z _ => J n z (u n z)) (fun z _ => η n z (u n z))
      (u n) := (isWeakCauchyRiemannOn_congr_ae (J' := fun z _ => J n z (u n z))
        (η' := fun z _ => η n z (u n z)) (.of_forall fun _ => rfl)
        (.of_forall fun _ => rfl)).1 ((hu n).mono (hW₁le.trans hWle))
  refine (hC _ _ _ hsol (ae_mono (Measure.restrict_mono (hW₁le.trans hWle) le_rfl) (hJ2 n))
    (by rwa [max_eq_left (by omega)])
    (memWkpLoc_of_eLpNormWkp_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hf))).trans ?_
  push_cast
  gcongr
  exact eLpNorm_le_eLpNormWkp.trans ((eLpNormWkp_mono_set hW₁le).trans (hR n))

omit [FiniteDimensional ℝ V] in
/-- The base of the uniform estimates: images of compact sets in one compact set and bounds for the
weak derivatives in $`L^p` give bounds in $`W^{1,p}(U)` for {lean}`U` with compact closure in
{lean}`Ω`. -/
private theorem exists_eLpNormWkp_one_le {p : ℝ≥0∞} {u : ℕ → ℂ → V}
    (hu : ∀ n, ContinuousOn (u n) Ω)
    (hK : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧ eLpNorm D p (volume.restrict W) ≤ c)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ R : ℝ≥0, ∀ n, eLpNormWkp p U 1 (u n) ≤ R := by
  obtain ⟨W, hUW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hUc hUΩ
  obtain ⟨K', hK', hK'u⟩ := hK _ hWΩ hWc
  obtain ⟨r, hr⟩ := hK'.isBounded.exists_norm_le
  obtain ⟨c, hc⟩ := hd W hWc hWΩ
  obtain ⟨c₀, hc₀⟩ := exists_eLpNorm_le_of_ae_norm_le (μ := volume) (F := V) (p := p)
    ((measure_mono subset_closure).trans_lt hWc.measure_lt_top).ne r
  refine ⟨c₀ + c, fun n => ?_⟩
  obtain ⟨D, hD, hDc⟩ := hc n
  refine (eLpNormWkp_mono_set (subset_closure.trans hUW)).trans
    ((eLpNormWkp_succ_le (k := 0) (by rwa [Opens.interior_coe])).trans ?_)
  rw [eLpNormWkp_zero, ENNReal.coe_add]
  exact add_le_add (hc₀ _
    (((hu n).mono (subset_closure.trans hWΩ)).aestronglyMeasurable W.isOpen.measurableSet)
    ((ae_restrict_mem W.isOpen.measurableSet).mono
      fun z hz => hr _ (hK'u n (subset_closure hz)))) hDc

/-- *Uniform estimates for the nonlinear Cauchy–Riemann equation* (McDuff–Salamon, Theorem B.4.2 and
Remark B.4.3, planar interior case). Let $`2 < p < \infty` and $`\mathcal{l} : \mathbb{N}`. Let
$`J n : \mathbb{C} \to V \to \operatorname{End} V` and $`\eta n : \mathbb{C} \to V \to V` be of
class $`C^{\mathcal{l}}` jointly in $`(z, x)`, with derivatives of orders at most {lean}`ℓ` bounded
on each compact set uniformly in $`n`, and let $`u n` be weak solutions of
$`\partial_s u + J n(z, u)\, \partial_t u = \eta n(z, u)` on {lean}`Ω` with $`J n (z, u n z)^2 = -1`
almost everywhere. Suppose that the images under the $`u n` of each compact $`K \subseteq \Omega`
lie in one compact set, and that on each open $`W` with compact closure in {lean}`Ω` the weak
derivatives of the $`u n` are bounded in $`L^p(W)`. Then on every {lean}`U` with compact closure in
{lean}`Ω` the $`u n` are bounded in $`W^{\mathcal{l}+1,p}(U)`. -/
theorem exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤)
    {ℓ : ℕ} {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => η n x.1 x.2))
    (hBJ : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) x‖ ≤ B)
    (hBη : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) x‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n))
    (hK : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧ eLpNorm D p (volume.restrict W) ≤ c)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ R : ℝ≥0, ∀ n, eLpNormWkp p U (ℓ + 1) (u n) ≤ R := by
  lift p to ℝ≥0 using hp'
  have hp2 : 2 < p := by exact_mod_cast hp
  suffices ∀ m ≤ ℓ, ∀ U : Set ℂ, IsCompact (closure U) → closure U ⊆ Ω →
      ∃ R : ℝ≥0, ∀ n, eLpNormWkp p U (m + 1) (u n) ≤ R from this ℓ le_rfl U hUc hUΩ
  intro m hm
  induction m with
  | zero =>
    exact fun U hUc hUΩ => exists_eLpNormWkp_one_le (fun n => (hu n).continuousOn) hK hd hUc hUΩ
  | succ m ih =>
    have hmℓ : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hm
    intro U hUc hUΩ
    exact exists_eLpNormWkp_add_two_le hp2 (fun n => by exact_mod_cast (hJ n).of_le hmℓ)
      (fun n => by exact_mod_cast (hη n).of_le hmℓ)
      (fun L hL => (hBJ L hL).imp fun B hB n i hi => hB n i (by omega))
      (fun L hL => (hBη L hL).imp fun B hB n i hi => hB n i (by omega)) hJ2 hu hK
      (ih (by omega)) hUc hUΩ

/-! ### Compactness -/

omit [FiniteDimensional ℝ V] in
/-- If the derivatives of order $`0` of continuous maps $`g n` converge locally uniformly to those
of {lean}`g₀`, then {lean}`g₀` is continuous and $`g(\varphi(n)) \to g_0` locally uniformly along
every $`\varphi \to \infty`. -/
private theorem continuous_and_tendstoLocallyUniformly_comp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {g : ℕ → ℂ × V → G} {g₀ : ℂ × V → G} (hg : ∀ n, Continuous (g n))
    (h : TendstoLocallyUniformly (fun n => iteratedFDeriv ℝ 0 (g n)) (iteratedFDeriv ℝ 0 g₀)
      atTop) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Continuous g₀ ∧ TendstoLocallyUniformly (fun n => g (φ n)) g₀ atTop := by
  have h0 := tendstoLocallyUniformlyOn_univ.1 (tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.1
    (tendstoLocallyUniformlyOn_univ.2 h))
  exact ⟨h0.continuous (.of_forall hg), h0.comp_tendsto hφ⟩

/-- *Passage to the limit in the equation.* If $`C^1` solutions $`u n` of the equations for
$`(J n, \eta n)` converge pointwise on {lean}`Ω` with their derivatives to a $`C^1` map {lean}`v`,
and the frozen coefficients converge pointwise to those of $`(J, \eta)` along {lean}`v`, then
{lean}`v` solves the equation for $`(J, \eta)`. -/
private theorem isWeakCauchyRiemannOn_of_tendsto {p : ℝ≥0∞} {J : ℕ → ℂ → V → V →L[ℝ] V}
    {η : ℕ → ℂ → V → V} {J₀ : ℂ → V → V →L[ℝ] V} {η₀ : ℂ → V → V} {u : ℕ → ℂ → V}
    {v : ℂ → V} (hu : ∀ n, ContDiffOn ℝ 1 (u n) Ω)
    (hJu : ∀ n, ContinuousOn (fun z => J n z (u n z)) Ω)
    (hηu : ∀ n, ContinuousOn (fun z => η n z (u n z)) Ω)
    (hsol : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n)) (hv : ContDiffOn ℝ 1 v Ω)
    (hJv : ContinuousOn (fun z => J₀ z (v z)) Ω) (hηv : ContinuousOn (fun z => η₀ z (v z)) Ω)
    (hJ : ∀ z ∈ Ω, Tendsto (fun n => J n z (u n z)) atTop (𝓝 (J₀ z (v z))))
    (hη : ∀ z ∈ Ω, Tendsto (fun n => η n z (u n z)) atTop (𝓝 (η₀ z (v z))))
    (hD : ∀ z ∈ Ω, ∀ w, Tendsto (fun n => fderiv ℝ (u n) z w) atTop (𝓝 (fderiv ℝ v z w))) :
    IsWeakCauchyRiemannOn p Ω J₀ η₀ v := by
  refine (isWeakCauchyRiemannOn_iff_of_contDiffOn hv hJv hηv).2 fun z hz => ?_
  have heq (n : ℕ) := (isWeakCauchyRiemannOn_iff_of_contDiffOn (hu n) (hJu n) (hηu n)).1
    (hsol n) z hz
  refine tendsto_nhds_unique (((hD z hz 1).add ((isBoundedBilinearMap_apply.continuous.tendsto
    _).comp ((hJ z hz).prodMk_nhds (hD z hz I)))).congr fun n => ?_) (hη z hz)
  exact heq n

/-- The compactness part for a finite exponent: under the hypotheses of the uniform estimates, with
data bounded in $`C^{\mathcal{l}}` on compact sets, a subsequence of the $`u n` converges in
$`C^{\mathcal{l}}` on compact subsets of {lean}`Ω` to a map of class $`C^{\mathcal{l}}` on
{lean}`Ω`, by Rellich's theorem. -/
private theorem exists_subseq_tendstoLocallyUniformlyOn_iteratedFDeriv {p : ℝ≥0∞} (hp : 2 < p)
    (hp' : p ≠ ⊤) {ℓ : ℕ} {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => η n x.1 x.2))
    (hBJ : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) x‖ ≤ B)
    (hBη : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) x‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n))
    (hK : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧ eLpNorm D p (volume.restrict W) ≤ c) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → V), StrictMono φ ∧ ContDiffOn ℝ ℓ v Ω ∧ ∀ i ≤ ℓ,
      TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ i (u (φ n))) (iteratedFDeriv ℝ i v)
        atTop Ω := by
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp.le⟩
  obtain ⟨φ, hφ, v, -, hv, hconv⟩ :=
    (Module.finBasis ℝ V).exists_subseq_memWkpLoc_tendstoLocallyUniformlyOn_iteratedFDeriv hp
      fun W hWc hWΩ i => (exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn hp hp' hJ hη hBJ hBη hJ2 hu
        hK hd hWc hWΩ).elim fun _ hR => (Module.finBasis ℝ V).exists_forall_wkp_repr_le i hR
  exact ⟨φ, v, hφ, hv, hconv u (fun n => (hu n).continuousOn) fun n => .rfl⟩

/-- *Compactness for the nonlinear Cauchy–Riemann equation* (McDuff–Salamon, Theorem B.4.2 and
Remark B.4.3, planar interior case). Let $`p > 2`, possibly $`p = \infty`, and $`\mathcal{l} \ge 1`.
Let $`J n` and $`\eta n` be of class $`C^{\mathcal{l}}` jointly in $`(z, x)`, converging to
{lean}`J₀` and {lean}`η₀` in $`C^{\mathcal{l}}` on compact subsets of $`\mathbb{C} \times V`: their
derivatives of orders at most {lean}`ℓ` converge locally uniformly. Let $`u n` be weak solutions on
{lean}`Ω` of $`\partial_s u + J n(z, u)\, \partial_t u = \eta n(z, u)` with $`J n (z, u n z)^2 = -1`
almost everywhere, such that the images under the $`u n` of each compact $`K \subseteq \Omega` lie
in one compact set and, on each open $`W` with compact closure in {lean}`Ω`, their weak derivatives
are bounded in $`L^p(W)`. Then a subsequence $`u(\varphi(n))` converges in $`C^{\mathcal{l}}` on
compact subsets of {lean}`Ω` to a map $`v`, of class $`C^{\mathcal{l}}` on {lean}`Ω`, that solves
the limiting equation $`\partial_s v + J_0(z, v)\, \partial_t v = \eta_0(z, v)`.
-/
theorem exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn {p : ℝ≥0∞}
    (hp : 2 < p) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {J : ℕ → ℂ → V → V →L[ℝ] V}
    {η : ℕ → ℂ → V → V} {J₀ : ℂ → V → V →L[ℝ] V} {η₀ : ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => η n x.1 x.2))
    (hJt : ∀ i ≤ ℓ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => J₀ x.1 x.2)) atTop)
    (hηt : ∀ i ≤ ℓ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => η₀ x.1 x.2)) atTop)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n))
    (hK : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧ eLpNorm D p (volume.restrict W) ≤ c) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → V), StrictMono φ ∧ ContDiffOn ℝ ℓ v Ω ∧
      IsWeakCauchyRiemannOn p Ω J₀ η₀ v ∧ ∀ i ≤ ℓ, TendstoLocallyUniformlyOn
        (fun n => iteratedFDeriv ℝ i (u (φ n))) (iteratedFDeriv ℝ i v) atTop Ω := by
  -- Pass to the finite exponent `q = min p 3 > 2` for the estimates.
  have hq : 2 < min p 3 := lt_min hp (by norm_num)
  have hq' : min p 3 ≠ ⊤ := ((min_le_right _ _).trans_lt (by norm_num)).ne
  -- The data are bounded in `C^ℓ` on compact sets, so the uniform estimates apply; read in the
  -- coordinates of a basis, they are bounds in the spaces `Wkp`.
  have hdq (W : Opens ℂ) (hWc : IsCompact (closure (W : Set ℂ)))
      (hWΩ : closure (W : Set ℂ) ⊆ Ω) : ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧
        eLpNorm D (min p 3) (volume.restrict W) ≤ c :=
    (hd W hWc hWΩ).elim fun _ => exists_forall_hasWeakFDerivOn_eLpNorm_le_of_le (min_le_left p 3)
      ((measure_mono subset_closure).trans_lt hWc.measure_lt_top).ne
  obtain ⟨φ, v, hφ, hv, hconv⟩ := exists_subseq_tendstoLocallyUniformlyOn_iteratedFDeriv hq hq'
    hJ hη (fun _ => exists_forall_norm_iteratedFDeriv_le_of_tendstoLocallyUniformly hJ hJt)
    (fun _ => exists_forall_norm_iteratedFDeriv_le_of_tendstoLocallyUniformly hη hηt) hJ2
    (fun n => (hu n).mono_exponent (min_le_left _ _)) hK hdq
  refine ⟨φ, v, hφ, hv, ?_, hconv⟩
  -- Each `u n` is `C^ℓ`, and its pointwise equation passes to the limit.
  have hℓ1 : (1 : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have hun (n : ℕ) : ContDiffOn ℝ 1 (u n) Ω :=
    (contDiffOn_of_isWeakCauchyRiemannOn hp isOpen_univ (hJ n).contDiffOn (hη n).contDiffOn
      (fun _ _ => mem_univ _) (hJ2 n) (hu n)).of_le (by exact_mod_cast hℓ1)
  have hgraph (n : ℕ) : ContinuousOn (fun z => ((z, u n z) : ℂ × V)) Ω :=
    continuousOn_id.prodMk (hu n).continuousOn
  have hval (z : ℂ) (hz : z ∈ Ω) : Tendsto (fun n => u (φ n) z) atTop (𝓝 (v z)) :=
    (tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.1 (hconv 0 (Nat.zero_le ℓ))).tendsto_at hz
  have hvg : ContinuousOn (fun z => ((z, v z) : ℂ × V)) Ω := continuousOn_id.prodMk hv.continuousOn
  -- The data converge locally uniformly along the subsequence, to continuous limits.
  obtain ⟨hJc, hφJ⟩ := continuous_and_tendstoLocallyUniformly_comp (fun n => (hJ n).continuous)
    (hJt 0 (Nat.zero_le ℓ)) hφ.tendsto_atTop
  obtain ⟨hηc, hφη⟩ := continuous_and_tendstoLocallyUniformly_comp (fun n => (hη n).continuous)
    (hηt 0 (Nat.zero_le ℓ)) hφ.tendsto_atTop
  refine isWeakCauchyRiemannOn_of_tendsto (fun n => hun (φ n))
    (fun n => (hJ (φ n)).continuous.comp_continuousOn (hgraph (φ n)))
    (fun n => (hη (φ n)).continuous.comp_continuousOn (hgraph (φ n))) (fun n => hu (φ n))
    (hv.of_le (by exact_mod_cast hℓ1)) (hJc.comp_continuousOn hvg) (hηc.comp_continuousOn hvg)
    (fun z hz => hφJ.tendsto_comp hJc.continuousAt (tendsto_const_nhds.prodMk_nhds (hval z hz)))
    (fun z hz => hφη.tendsto_comp hηc.continuousAt (tendsto_const_nhds.prodMk_nhds (hval z hz)))
    fun z hz w => ?_
  simpa [Function.comp_def, iteratedFDeriv_one_apply] using
    ((continuous_eval_const (fun _ : Fin 1 => w)).tendsto _).comp ((hconv 1 hℓ).tendsto_at hz)

/-- *Smooth compactness for the nonlinear Cauchy–Riemann equation* (McDuff–Salamon, Theorem B.4.2
and Remark B.4.3, planar interior case, for smooth data). Let $`p > 2`, possibly $`p = \infty`. Let
$`J n` and $`\eta n` be smooth jointly in $`(z, x)`, converging to {lean}`J₀` and {lean}`η₀` in
$`C^{\infty}` on compact subsets of $`\mathbb{C} \times V`: their derivatives of every order
converge locally uniformly. Let $`u n` be weak solutions on {lean}`Ω` of
$`\partial_s u + J n(z, u)\, \partial_t u = \eta n(z, u)` with $`J n (z, u n z)^2 = -1` almost
everywhere, such that the images under the $`u n` of each compact $`K \subseteq \Omega` lie in one
compact set and, on each open $`W` with compact closure in {lean}`Ω`, their weak derivatives are
bounded in $`L^p(W)`. Then a subsequence $`u(\varphi(n))` converges in $`C^{\infty}` on compact
subsets of {lean}`Ω` to a map $`v`, smooth on {lean}`Ω`, that solves the limiting equation
$`\partial_s v + J_0(z, v)\, \partial_t v = \eta_0(z, v)`. -/
theorem exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn {p : ℝ≥0∞}
    (hp : 2 < p) {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {J₀ : ℂ → V → V →L[ℝ] V}
    {η₀ : ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ × V => η n x.1 x.2))
    (hJt : ∀ i : ℕ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => J₀ x.1 x.2)) atTop)
    (hηt : ∀ i : ℕ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => η₀ x.1 x.2)) atTop)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n))
    (hK : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧ eLpNorm D p (volume.restrict W) ≤ c) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → V), StrictMono φ ∧ ContDiffOn ℝ (⊤ : ℕ∞) v Ω ∧
      IsWeakCauchyRiemannOn p Ω J₀ η₀ v ∧ ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n => iteratedFDeriv ℝ k (u (φ n))) (iteratedFDeriv ℝ k v) atTop Ω := by
  have hℓ (ℓ : ℕ) : (ℓ : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
  -- Along every subsequence, the compactness theorem of each order `ℓ ≥ 1` applies.
  have hsub (ℓ : ℕ) (h1 : 1 ≤ ℓ) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :=
    exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn hp h1
      (u := fun n => u (ψ n)) (fun n => (hJ (ψ n)).of_le (hℓ ℓ))
      (fun n => (hη (ψ n)).of_le (hℓ ℓ)) (fun i _ => (hJt i).comp_tendsto hψ.tendsto_atTop)
      (fun i _ => (hηt i).comp_tendsto hψ.tendsto_atTop) (fun n => hJ2 (ψ n)) (fun n => hu (ψ n))
      (fun K hKΩ hKc => (hK K hKΩ hKc).imp fun _ h => ⟨h.1, fun n => h.2 (ψ n)⟩)
      fun W hWc hWΩ => (hd W hWc hWΩ).imp fun _ h n => h (ψ n)
  -- A diagonal subsequence converges in every order to a smooth map `v`.
  obtain ⟨σ, hσ, v, hv, hconv⟩ :=
    Ω.isOpen.exists_strictMono_forall_tendstoLocallyUniformlyOn_iteratedFDeriv
      (fun n => contDiffOn_of_isWeakCauchyRiemannOn hp (ℓ := ⊤) isOpen_univ (hJ n).contDiffOn
        (hη n).contDiffOn (fun _ _ => mem_univ _) (hJ2 n) (hu n)) fun k ψ hψ => by
      obtain ⟨ψ', w, hψ', -, -, hw⟩ := hsub (k + 1) (Nat.le_add_left 1 k) ψ hψ
      exact ⟨ψ', hψ', _, hw k (Nat.le_succ k)⟩
  -- The case `ℓ = 1` along a further subsequence gives a solution, which agrees with `v` on `Ω`.
  obtain ⟨ψ', w, hψ', -, hw, hconv'⟩ := hsub 1 le_rfl σ hσ
  have hvw : EqOn w v Ω := fun z hz => tendsto_nhds_unique
    ((tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.1 (hconv' 0 (Nat.zero_le 1))).tendsto_at hz)
    (((tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.1 (hconv 0)).comp_tendsto
      hψ'.tendsto_atTop).tendsto_at hz)
  exact ⟨σ, v, hσ, hv, hw.congr hvw, hconv⟩

/-- *Compactness for the nonlinear Cauchy–Riemann equation, any order* (McDuff–Salamon, Theorem
B.4.2 and Remark B.4.3, planar interior case). For $`1 \le \mathcal{l} \le \infty` and data of class
$`C^{\mathcal{l}}` converging in $`C^{\mathcal{l}}` on compact subsets of $`\mathbb{C} \times V`, a
subsequence of the solutions converges in $`C^{\mathcal{l}}` on compact subsets of {lean}`Ω` to a
solution of the limiting equation of class $`C^{\mathcal{l}}` on {lean}`Ω`. This combines
{name}`TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn` for finite
{lean}`ℓ` and
{name}`TauCeti.exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn` for
$`\mathcal{l} = \infty`, with the orders $`k \le \mathcal{l}` read in {lean}`ℕ∞`. -/
theorem exists_subseq_forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn {p : ℝ≥0∞}
    (hp : 2 < p) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V}
    {J₀ : ℂ → V → V →L[ℝ] V} {η₀ : ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => η n x.1 x.2))
    (hJt : ∀ i : ℕ, (i : ℕ∞) ≤ ℓ → TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => J₀ x.1 x.2)) atTop)
    (hηt : ∀ i : ℕ, (i : ℕ∞) ≤ ℓ → TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => η₀ x.1 x.2)) atTop)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n))
    (hK : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧ eLpNorm D p (volume.restrict W) ≤ c) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → V), StrictMono φ ∧ ContDiffOn ℝ ℓ v Ω ∧
      IsWeakCauchyRiemannOn p Ω J₀ η₀ v ∧ ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
        (fun n => iteratedFDeriv ℝ k (u (φ n))) (iteratedFDeriv ℝ k v) atTop Ω := by
  induction ℓ using ENat.recTopCoe with
  | top =>
    obtain ⟨φ, v, hφ, hv, hw, hconv⟩ :=
      exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn hp hJ hη
        (fun i ↦ hJt i le_top) (fun i ↦ hηt i le_top) hJ2 hu hK hd
    exact ⟨φ, v, hφ, hv, hw, fun k _ ↦ hconv k⟩
  | coe ℓ =>
    obtain ⟨φ, v, hφ, hv, hw, hconv⟩ :=
      exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn hp (by exact_mod_cast hℓ)
        hJ hη (fun i hi ↦ hJt i (by exact_mod_cast hi)) (fun i hi ↦ hηt i (by exact_mod_cast hi))
        hJ2 hu hK hd
    exact ⟨φ, v, hφ, hv, hw, fun k hk ↦ hconv k (by exact_mod_cast hk)⟩

/-! ### Gradient bounds -/

omit [FiniteDimensional ℝ V] in
/-- *Gradient bounds bound the weak derivatives in $`L^p`.* If the maps $`u n` are $`C^1` on
{lean}`Ω` and their classical derivatives are bounded on each compact subset of {lean}`Ω` uniformly
in $`n`, then on each open {lean}`W` with compact closure in {lean}`Ω` the $`u n` have weak
derivatives bounded in $`L^p(W)` uniformly in $`n`, namely their classical derivatives. This is the
derivative hypothesis of the compactness theorems above. -/
theorem exists_forall_hasWeakFDerivOn_eLpNorm_le_of_norm_fderiv_le [CompleteSpace V] {p : ℝ≥0∞}
    {u : ℕ → ℂ → V}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) Ω)
    (hC : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ C : ℝ, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (u n) z‖ ≤ C)
    (W : Opens ℂ) (hWc : IsCompact (closure (W : Set ℂ))) (hWΩ : closure (W : Set ℂ) ⊆ Ω) :
    ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧
      eLpNorm D p (volume.restrict W) ≤ c := by
  obtain ⟨C, hC⟩ := hC _ hWΩ hWc
  obtain ⟨c, hc⟩ := exists_eLpNorm_le_of_ae_norm_le (μ := volume) (F := ℂ →L[ℝ] V) (p := p)
    ((measure_mono subset_closure).trans_lt hWc.measure_lt_top).ne C
  have huW (n : ℕ) : ContDiffOn ℝ 1 (u n) W := (hu n).mono (subset_closure.trans hWΩ)
  exact ⟨c, fun n => ⟨fderiv ℝ (u n), (huW n).hasWeakFDerivOn_fderiv, hc _
    (((huW n).continuousOn_fderiv_of_isOpen W.isOpen le_rfl).aestronglyMeasurable
      W.isOpen.measurableSet)
    ((ae_restrict_mem W.isOpen.measurableSet).mono fun z hz => hC n z (subset_closure hz))⟩⟩

/-- *$`C^{\mathcal{l}}` compactness under gradient bounds.* The compactness theorem
{name}`TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn` for
$`\mathcal{l} \ge 1` and data converging in $`C^{\mathcal{l}}`, with the $`L^p` bound on the weak
derivatives replaced by a bound on $`\|du n\|` on each compact $`K \subseteq \Omega`, uniform in
$`n`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le
    {p : ℝ≥0∞} (hp : 2 < p) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {J : ℕ → ℂ → V → V →L[ℝ] V}
    {η : ℕ → ℂ → V → V} {J₀ : ℂ → V → V →L[ℝ] V} {η₀ : ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => η n x.1 x.2))
    (hJt : ∀ i ≤ ℓ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => J₀ x.1 x.2)) atTop)
    (hηt : ∀ i ≤ ℓ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => η₀ x.1 x.2)) atTop)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n))
    (hK : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hC : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ C : ℝ, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (u n) z‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → V), StrictMono φ ∧ ContDiffOn ℝ ℓ v Ω ∧
      IsWeakCauchyRiemannOn p Ω J₀ η₀ v ∧ ∀ i ≤ ℓ, TendstoLocallyUniformlyOn
        (fun n => iteratedFDeriv ℝ i (u (φ n))) (iteratedFDeriv ℝ i v) atTop Ω := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  exact exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn hp hℓ hJ hη hJt hηt hJ2
    hu hK (exists_forall_hasWeakFDerivOn_eLpNorm_le_of_norm_fderiv_le (fun n =>
      (contDiffOn_of_isWeakCauchyRiemannOn hp (ℓ := ℓ) isOpen_univ (hJ n).contDiffOn
        (hη n).contDiffOn (fun _ _ => mem_univ _) (hJ2 n) (hu n)).of_le
        (by exact_mod_cast hℓ)) hC)

/-- *Full-sequence convergence to a given limit.* Let $`2 < p < \infty` and $`1 \le \mathcal{l}`,
let the data $`J n`, $`\eta n` be $`C^{\mathcal{l}}` and converge in $`C^{\mathcal{l}}` to
{lean}`J₀`, {lean}`η₀`, and let the solutions $`u n` of
$`\partial_s u + J n\, \partial_t u = \eta n` on {lean}`Ω` stay in compact sets over compact subsets
of {lean}`Ω` and have weak derivatives uniformly bounded in $`L^p` on relatively compact open
subsets. If the $`u n` converge locally uniformly on {lean}`Ω` to {lean}`v`, then the whole sequence
is bounded in $`W^{\mathcal{l}+1,p}` on every set with compact closure in {lean}`Ω`, {lean}`v` is
$`C^{\mathcal{l}}` on {lean}`Ω` and solves the limiting equation
$`\partial_s v + J_0\, \partial_t v = \eta_0`, and the derivatives of the $`u n` through order
{lean}`ℓ` converge locally uniformly on {lean}`Ω` to those of {lean}`v`. -/
theorem forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn
    {Ω : Opens ℂ} {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V}
    {J₀ : ℂ → V → V →L[ℝ] V} {η₀ : ℂ → V → V} {u : ℕ → ℂ → V} {v : ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ℓ (fun z : ℂ × V ↦ J n z.1 z.2))
    (hη : ∀ n, ContDiff ℝ ℓ (fun z : ℂ × V ↦ η n z.1 z.2))
    (hJt : ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformly
      (fun n ↦ iteratedFDeriv ℝ k (fun z : ℂ × V ↦ J n z.1 z.2))
      (iteratedFDeriv ℝ k (fun z : ℂ × V ↦ J₀ z.1 z.2)) atTop)
    (hηt : ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformly
      (fun n ↦ iteratedFDeriv ℝ k (fun z : ℂ × V ↦ η n z.1 z.2))
      (iteratedFDeriv ℝ k (fun z : ℂ × V ↦ η₀ z.1 z.2)) atTop)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n))
    (hK : ∀ Q ⊆ (Ω : Set ℂ), IsCompact Q → ∃ K : Set V, IsCompact K ∧ ∀ n, MapsTo (u n) Q K)
    (hD : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ B : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧
        eLpNorm D p (volume.restrict W) ≤ B)
    (hv : TendstoLocallyUniformlyOn u v atTop Ω) :
    (∀ W : Set ℂ, IsCompact (closure W) → closure W ⊆ Ω →
      ∃ B : ℝ≥0, ∀ n, eLpNormWkp p W (ℓ + 1) (u n) ≤ B) ∧
    ContDiffOn ℝ ℓ v Ω ∧ IsWeakCauchyRiemannOn p Ω J₀ η₀ v ∧
      ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (u n)) (iteratedFDeriv ℝ k v) atTop Ω := by
  refine ⟨fun W hWc hWΩ ↦ exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn hp hp' hJ hη
    (fun _ ↦ exists_forall_norm_iteratedFDeriv_le_of_tendstoLocallyUniformly hJ
      fun k hk ↦ hJt k (by exact_mod_cast hk))
    (fun _ ↦ exists_forall_norm_iteratedFDeriv_le_of_tendstoLocallyUniformly hη
      fun k hk ↦ hηt k (by exact_mod_cast hk)) hJ2 hu hK hD hWc hWΩ, ?_⟩
  have hsub (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ContDiffOn ℝ ℓ v Ω ∧
        IsWeakCauchyRiemannOn p Ω J₀ η₀ v ∧
        ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
          (fun n ↦ iteratedFDeriv ℝ k (u (ψ (ψ' n)))) (iteratedFDeriv ℝ k v) atTop Ω := by
    obtain ⟨ψ', w, hψ', hw, hwsol, hwconv⟩ :=
      exists_subseq_forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn
        hp (by exact_mod_cast hℓ) (fun n ↦ hJ (ψ n)) (fun n ↦ hη (ψ n))
        (fun k hk ↦ (hJt k hk).comp_tendsto hψ.tendsto_atTop)
        (fun k hk ↦ (hηt k hk).comp_tendsto hψ.tendsto_atTop)
        (fun n ↦ hJ2 (ψ n)) (fun n ↦ hu (ψ n))
        (fun Q hQ hQc ↦ (hK Q hQ hQc).imp fun _ h ↦ ⟨h.1, fun n ↦ h.2 (ψ n)⟩)
        fun W hWc hWΩ ↦ (hD W hWc hWΩ).imp fun _ h ↦ fun n ↦ h (ψ n)
    have heq : EqOn w v Ω :=
      (tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff.1 (hwconv 0 (by simp))).unique
        (hv.comp_tendsto (hψ.comp hψ').tendsto_atTop)
    refine ⟨ψ', hψ', hw.congr heq.symm, hwsol.congr heq, fun k hk ↦ ?_⟩
    exact (hwconv k hk).congr_right fun z hz ↦
      ((eventuallyEq_of_mem (Ω.isOpen.mem_nhds hz) heq).iteratedFDeriv ℝ k).eq_of_nhds
  obtain ⟨_, -, hv, hvsol, -⟩ := hsub id strictMono_id
  exact ⟨hv, hvsol, fun k hk ↦ tendstoLocallyUniformlyOn_of_forall_exists_subseq
    Ω.isOpen.isLocallyClosed fun ψ hψ ↦ (hsub ψ hψ).imp fun _ h ↦ ⟨h.1, h.2.2.2 k hk⟩⟩

/-- *Full-sequence convergence for data on an open product.* This is
{name}`forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn`
for data $`F n`, $`G n` that are $`C^{\mathcal{l}}` only on an open product {lean}`S ×ˢ T` and
converge in $`C^{\mathcal{l}}` there to {lean}`F₀`, {lean}`G₀`, with $`F(n, z, u(n, z))` almost
everywhere a complex structure on {lean}`Ω`. The solutions $`u n` take values in a compact {lean}`K`
over {lean}`Ω`, and on each open set with compact closure in {lean}`Ω` the weak derivatives of the
$`u n` are bounded in $`L^p` uniformly in $`n`. $`C^{\mathcal{l}}` maps $`c : \mathbb{C} \to S` and
$`d : V \to T` that are the identity on {lean}`Ω` and on {lean}`K` extend the data to all of
$`\mathbb{C} \times V` without changing the equations on {lean}`Ω`. The conclusions are those of the
global-data version: uniform $`W^{\mathcal{l}+1,p}` bounds on sets with compact closure in
{lean}`Ω`, $`C^{\mathcal{l}}` regularity of {lean}`v` and the limiting equation on {lean}`Ω`, and
locally uniform convergence on {lean}`Ω` of the derivatives through order {lean}`ℓ`. -/
theorem forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_contDiffOn
    {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {S : Set ℂ} (hS : IsOpen S) {T : Set V} (hT : IsOpen T)
    {F : ℕ → ℂ → V → V →L[ℝ] V} {G : ℕ → ℂ → V → V}
    {F₀ : ℂ → V → V →L[ℝ] V} {G₀ : ℂ → V → V}
    (hF : ∀ n, ContDiffOn ℝ ℓ (fun z : ℂ × V ↦ F n z.1 z.2) (S ×ˢ T))
    (hG : ∀ n, ContDiffOn ℝ ℓ (fun z : ℂ × V ↦ G n z.1 z.2) (S ×ˢ T))
    (hF₀ : ContDiffOn ℝ ℓ (fun z : ℂ × V ↦ F₀ z.1 z.2) (S ×ˢ T))
    (hG₀ : ContDiffOn ℝ ℓ (fun z : ℂ × V ↦ G₀ z.1 z.2) (S ×ˢ T))
    (hFt : ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k fun z : ℂ × V ↦ F n z.1 z.2)
      (iteratedFDeriv ℝ k fun z : ℂ × V ↦ F₀ z.1 z.2) atTop (S ×ˢ T))
    (hGt : ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k fun z : ℂ × V ↦ G n z.1 z.2)
      (iteratedFDeriv ℝ k fun z : ℂ × V ↦ G₀ z.1 z.2) atTop (S ×ˢ T))
    {Ω : Opens ℂ} {K : Set V} (hK : IsCompact K) {u : ℕ → ℂ → V} {v : ℂ → V}
    (hF2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, F n z (u n z) * F n z (u n z) = -1)
    (hKmaps : ∀ n, MapsTo (u n) Ω K)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (F n) (G n) (u n))
    (hD : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ B : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧
        eLpNorm D p (volume.restrict W) ≤ B)
    (hconv : TendstoLocallyUniformlyOn u v atTop Ω)
    {c : ℂ → ℂ} (hc : ContDiff ℝ ℓ c) (hcS : MapsTo c univ S) (hcId : EqOn c id Ω)
    {d : V → V} (hd : ContDiff ℝ ℓ d) (hdT : MapsTo d univ T) (hdId : EqOn d id K) :
    (∀ W : Set ℂ, IsCompact (closure W) → closure W ⊆ Ω →
      ∃ B : ℝ≥0, ∀ n, eLpNormWkp p W (ℓ + 1) (u n) ≤ B) ∧
    ContDiffOn ℝ ℓ v Ω ∧ IsWeakCauchyRiemannOn p Ω F₀ G₀ v ∧
      ∀ k : ℕ, (k : ℕ∞) ≤ ℓ → TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (u n)) (iteratedFDeriv ℝ k v) atTop Ω := by
  have hcd : ContDiff ℝ ℓ (Prod.map c d) := hc.prodMap hd
  have hcdST : MapsTo (Prod.map c d) univ (S ×ˢ T) :=
    fun z _ ↦ ⟨hcS (mem_univ z.1), hdT (mem_univ z.2)⟩
  have hcdST' (z : ℂ × V) : Prod.map c d z ∈ S ×ˢ T := hcdST (mem_univ z)
  have hFc (n : ℕ) := (hF n).comp_contDiff hcd hcdST'
  have hGc (n : ℕ) := (hG n).comp_contDiff hcd hcdST'
  have hFct := tendstoLocallyUniformly_iteratedFDeriv_comp (hS.prod hT) hF hF₀ hcd hcdST hFt
  have hGct := tendstoLocallyUniformly_iteratedFDeriv_comp (hS.prod hT) hG hG₀ hcd hcdST hGt
  have hu' (n : ℕ) : IsWeakCauchyRiemannOn p Ω (fun z w ↦ F n (c z) (d w))
      (fun z w ↦ G n (c z) (d w)) (u n) :=
    (isWeakCauchyRiemannOn_comp_eqOn_id_iff hcId fun _ hz ↦ hdId (hKmaps n hz)).2 (hu n)
  have hvK : MapsTo v Ω K := fun z hz ↦
    hK.isClosed.mem_of_tendsto (hconv.tendsto_at hz) (Eventually.of_forall fun n ↦ hKmaps n hz)
  obtain ⟨hBd, hv, hvsol, ht⟩ :=
    forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_tendstoLocallyUniformlyOn
    hp hp' hℓ (u := u) (v := v)
    (J := fun n z w ↦ F n (c z) (d w)) (η := fun n z w ↦ G n (c z) (d w))
    (J₀ := fun z w ↦ F₀ (c z) (d w)) (η₀ := fun z w ↦ G₀ (c z) (d w))
    hFc hGc hFct hGct
    (fun n ↦ by
      filter_upwards [hF2 n, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
      simpa only [hcId hzΩ, hdId (hKmaps n hzΩ), id] using hz)
    hu' (fun _ hQ _ ↦ ⟨K, hK, fun n ↦ (hKmaps n).mono_left hQ⟩) hD hconv
  exact ⟨hBd, hv, (isWeakCauchyRiemannOn_comp_eqOn_id_iff hcId
    fun _ hz ↦ hdId (hvK hz)).1 hvsol, ht⟩

/-- *Compactness under gradient bounds* (McDuff–Salamon, Theorem 4.1.1, planar case). Let $`p > 2`,
possibly $`p = \infty`. Let $`J n` and $`\eta n` be smooth jointly in $`(z, x)`, converging to
{lean}`J₀` and {lean}`η₀` in $`C^{\infty}` on compact subsets of $`\mathbb{C} \times V`; fixed data
{lean}`J` and {lean}`η` are the constant sequences, by
{name}`TauCeti.tendstoLocallyUniformly_const`. Let $`u n` be weak solutions on {lean}`Ω` of
$`\partial_s u + J n(z, u)\, \partial_t u = \eta n(z, u)` with $`J n (z, u n z)^2 = -1` almost
everywhere, such that the images under the $`u n` of each compact $`K \subseteq \Omega` lie in one
compact set and $`\|du n\|` is bounded on each compact $`K \subseteq \Omega` uniformly in $`n`. Then
a subsequence $`u(\varphi(n))` converges in $`C^{\infty}` on compact subsets of {lean}`Ω` to a map
$`v`, smooth on {lean}`Ω`, that solves the limiting equation
$`\partial_s v + J_0(z, v)\, \partial_t v = \eta_0(z, v)`.

The image bound is needed: for $`J = i` and $`\eta = 0` on the unit disc, the constant solutions
$`m` satisfy the gradient bound, but their images lie in no fixed compact set
({module -checked}`TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Checks`). The maps
$`z \mapsto z / m` satisfy both bounds and converge with every derivative to the solution $`0`. -/
theorem
    exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le
    {p : ℝ≥0∞} (hp : 2 < p) {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V}
    {J₀ : ℂ → V → V →L[ℝ] V} {η₀ : ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x : ℂ × V => η n x.1 x.2))
    (hJt : ∀ i : ℕ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => J₀ x.1 x.2)) atTop)
    (hηt : ∀ i : ℕ, TendstoLocallyUniformly
      (fun n => iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2))
      (iteratedFDeriv ℝ i (fun x : ℂ × V => η₀ x.1 x.2)) atTop)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n))
    (hK : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hC : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ C : ℝ, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (u n) z‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (v : ℂ → V), StrictMono φ ∧ ContDiffOn ℝ (⊤ : ℕ∞) v Ω ∧
      IsWeakCauchyRiemannOn p Ω J₀ η₀ v ∧ ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n => iteratedFDeriv ℝ k (u (φ n))) (iteratedFDeriv ℝ k v) atTop Ω := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  exact exists_subseq_forall_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn hp hJ hη hJt hηt
    hJ2 hu hK (exists_forall_hasWeakFDerivOn_eLpNorm_le_of_norm_fderiv_le (fun n =>
      (contDiffOn_of_isWeakCauchyRiemannOn hp (ℓ := ⊤) isOpen_univ (hJ n).contDiffOn
        (hη n).contDiffOn (fun _ _ => mem_univ _) (hJ2 n) (hu n)).of_le
        (by exact_mod_cast le_top)) hC)

end TauCeti
