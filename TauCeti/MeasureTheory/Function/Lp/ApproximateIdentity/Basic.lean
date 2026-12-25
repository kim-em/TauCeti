/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Calculus.BumpFunction.Average
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Function.Lp.Translation

import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth approximate identities in $`L^p`

Let $`\varphi` be a smooth bump function centred at the origin and normalized to have integral one.
This file defines the corresponding averaging operator on $`L^p` by the Bochner integral

$`f \mapsto \int \varphi(t) f(\cdot - t) \, dt`

as a continuous linear map of norm at most one, and proves that these operators converge strongly to
the identity when the outer radii of the bumps tend to zero. The result holds for
$`1 \le p < \infty`, for functions with values in an arbitrary real Banach space, and for every
additive Haar measure on a finite-dimensional real normed space.

The integral is taken directly in $`L^p`. This avoids choosing pointwise representatives:
translation is continuous in $`L^p`, so the average is a Bochner integral of a continuous compactly
supported $`L^p`-valued function. The proof is the standard approximate-identity estimate

$`\left\| \int \varphi(t) (f(\cdot - t) - f) \, dt \right\|_p \le \sup_{t \in \operatorname{supp} \varphi} \| f(\cdot - t) - f \|_p`.

This is the $`L^p` convergence input for mollification in Sobolev spaces.  Together with commutation
of mollification and weak differentiation, it approximates both the value and every weak derivative
by the same smooth kernel.

The averaging operator is represented almost everywhere by the classical convolution with the
normalized bump. This formula applies to every {name}`MeasureTheory.MemLp` representative, with no
global integrability or compact support assumption on the function.

At the infinite exponent, mollifications converge against integrable test fields through continuous
bilinear maps. This weak-star endpoint is obtained by transferring convolution to the test field and
using its strong $`L^1` convergence, not by claiming $`L^{\infty}` norm convergence. Local
finite-$`L^p` convergence only requires $`L^p` integrability on a positive thickening of the set
where convergence is measured.

## Main declarations

* {forward}`TauCeti.normedBumpLp`: averaging an $`L^p` function against a normalized smooth bump, as
  a continuous linear operator on $`L^p`.
* {forward}`TauCeti.normedBumpLp_apply`: the defining Bochner integral of that operator.
* {forward}`TauCeti.normedBumpLp_eq_normedBumpAverageL`: this operator is the normalized-bump
  average of the $`L^p` translation action.
* {forward}`TauCeti.normedBumpLp_eq_convolutionLp`: this operator is convolution with the normalized
  bump.
* {forward}`TauCeti.normedBumpLp_ae_eq_convolution`: its pointwise representative is the classical
  convolution with the normalized bump.
* {forward}`TauCeti.compLpL_normedBumpLp`: this operator commutes with postcomposition by a
  continuous linear map.
* {forward}`TauCeti.norm_normedBumpLp_le_one`: this averaging operator is an $`L^p` contraction.
* {forward}`TauCeti.tendsto_normedBumpLp`: normalized bumps whose radii shrink to zero converge
  strongly to the identity on $`L^p`.
* {forward}`TauCeti.tendsto_eLpNorm_normed_convolution_sub`: the same convergence for the classical
  convolution of a function in $`L^p` with these bumps.
* {forward}`TauCeti.tendsto_eLpNorm_apply_normed_convolution_sub`: for a continuous compactly
  supported function, the mollification error stays small in $`L^p` after applying a continuous
  field of operators.
* {forward}`ContinuousLinearMap.tendsto_integral_bilin_normed_convolution_top`: weak-star
  convergence for bounded fields tested against integrable fields through a continuous bilinear map.
* {forward}`TauCeti.tendsto_eLpNorm_normed_convolution_sub_restrict`: finite-$`L^p` convergence on a
  set from $`L^p` integrability on a positive thickening.
* {forward}`TauCeti.normed_convolution_ae_eq_indicator`: on a set $`s`, mollifying by a bump of
  outer radius at most $`\delta` agrees almost everywhere with mollifying the zero extension of the
  function from the $`\delta`-thickening of $`s`.
* {forward}`TauCeti.eLpNorm_normed_convolution_restrict_le`: mollification is local, its $`L^p` norm
  on a set is at most the $`L^p` norm of the function on a thickening by the outer radius.
* {forward}`TauCeti.enorm_LpToLpRestrictCLM_normedBumpLp_le`: the same locality for
  {forward (full := TauCeti.normedBumpLp)}`normedBumpLp`, with the norms of the restrictions to $`s`
  and to its thickening.
* {forward}`TauCeti.tendsto_eLpNorm_LpToLpRestrictCLM_normedBumpLp_sub`: for functions of time with
  values in $`L^p`, mollification by shrinking bumps preserves convergence in $`L^q(L^p(s))` on sets
  $`s`, given convergence on a thickening of $`s`.
* {forward}`TauCeti.exists_holderOnWith_eLpNorm_le_tendsto_eLpNorm_sub`: a function in $`L^p` on a
  measurable subset of a ball, $`2 \le p < \infty`, is the $`L^2` limit on that set of functions
  Hölder on the ball whose $`L^p` norms are at most its own.
* {forward}`TauCeti.tendsto_lintegral_enorm_normed_convolution_sub`: for an integrable function
  these convolutions converge in $`L^1`, written with lower Lebesgue integrals.
* {forward}`TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub`: for a locally integrable
  function these convolutions converge in $`L^1(K)` on every compact set $`K`.
* {forward}`TauCeti.tendsto_setLIntegral_enorm_normed_convolution_indicator_sub`: mollifying the
  zero extension of $`f` from $`U` converges to $`f` in $`L^1(V)` when $`\operatorname{closure}(V)`
  is compact and inside $`U`.
* {forward}`ContinuousLinearMap.tendsto_setLIntegral_enorm_bilin_normedBump_sub`: mollifying both
  factors of a bilinear product of $`L^p` and $`L^q` functions converges in $`L^1(W)` to the product
  of the limits.

## References

L. C. Evans, _Partial Differential Equations_, Chapter 5, §5.3.1; H. Brezis,
_Functional Analysis, Sobolev Spaces and Partial Differential Equations_, Proposition 4.21.

The pointwise representative formula follows the smoothing file of the $`L^2` compactness part
of LeanPool's Rellich–Kondrachov development, especially its smooth-function and $`L^2`
smoothing constructions, and Tau Ceti's
{module -checked}`TauCeti.RepresentationTheory.Compact.Convolution`, especially
{name (scope := "TauCeti.RepresentationTheory.Compact.Convolution")}`TauCeti.convolutionCLM_toLp_apply`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped Convolution ENNReal

namespace TauCeti

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {mu : Measure E} [mu.IsAddHaarMeasure] {p : ENNReal} [Fact (1 ≤ p)]

/-- Averaging an $`L^p` function against the normalized form of a smooth bump centred at zero, as a
continuous linear operator on $`L^p`.

The average is a Bochner integral in $`L^p`, so it is independent of all choices of pointwise
representative. The restriction $`p < \infty` ensures that translation is strongly continuous, hence
that the $`L^p`-valued integrand is integrable; that integrability is what makes the average
additive, and the operator is a contraction by {forward}`TauCeti.norm_normedBumpLp_le_one`.

Completeness of {lean}`F` is not part of the definition, exactly as for
{name}`MeasureTheory.average` and {name}`convolution`: the Bochner integral is formed in whatever
normed space is at hand, and it is $`0` unless that space is complete. So this operator is the
advertised average of the translates of its argument precisely when {lean}`F` is a Banach space,
which is the setting of {forward}`TauCeti.tendsto_normedBumpLp`; the contraction bound holds in
either case. -/
def normedBumpLp (hp : p ≠ ∞) (phi : ContDiffBump (0 : E))
    (mu : Measure E) [mu.IsAddHaarMeasure] : Lp F p mu →L[ℝ] Lp F p mu :=
  normedBumpAverageL phi mu (mu.translateLp p) (Measure.continuous_translateLp hp)

/-- The defining Bochner-integral formula for {name}`normedBumpLp`. -/
theorem normedBumpLp_apply (hp : p ≠ ∞) (phi : ContDiffBump (0 : E)) (f : Lp F p mu) :
    normedBumpLp hp phi mu f =
      ∫ t, phi.normed mu t • mu.translateLp p (-t) f ∂mu := by
  exact normedBumpAverageL_apply (F := Lp F p mu) phi mu (mu.translateLp p)
    (Measure.continuous_translateLp hp) f

/-- {name}`normedBumpLp` is the normalized-bump average of the $`L^p` translation action. -/
theorem normedBumpLp_eq_normedBumpAverageL (hp : p ≠ ∞) (phi : ContDiffBump (0 : E)) :
    normedBumpLp (F := F) hp phi mu =
      normedBumpAverageL (F := Lp F p mu) phi mu (mu.translateLp p)
        (Measure.continuous_translateLp hp) :=
  (rfl)

/-- Averaging against a normalized bump is convolution with the normalized bump, as an operator
on $`L^p`. -/
theorem normedBumpLp_eq_convolutionLp (hp : p ≠ ∞) (phi : ContDiffBump (0 : E)) :
    normedBumpLp (F := F) hp phi mu = convolutionLp hp (phi.normed mu) mu := by
  ext1 f
  rw [normedBumpLp_apply, convolutionLp_apply hp phi.integrable_normed]

/-- The $`L^p` approximate identity is represented almost everywhere by the usual pointwise
convolution of any {name}`MemLp` representative. -/
theorem normedBumpLp_ae_eq_convolution (hp : p ≠ ∞)
    (phi : ContDiffBump (0 : E)) {f : E → F} (hf : MemLp f p mu) :
    normedBumpLp hp phi mu (hf.toLp f) =ᵐ[mu] phi.normed mu ⋆[lsmul ℝ ℝ, mu] f := by
  rw [normedBumpLp_eq_convolutionLp]
  exact convolutionLp_ae_eq_convolution hp phi.integrable_normed hf

/-- Averaging against a normalized bump commutes with postcomposition by a continuous linear map
between Banach spaces. -/
theorem compLpL_normedBumpLp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace F] [CompleteSpace G] (hp : p ≠ ∞) (phi : ContDiffBump (0 : E))
    (L : F →L[ℝ] G) (f : Lp F p mu) :
    L.compLpL p mu (normedBumpLp hp phi mu f) = normedBumpLp hp phi mu (L.compLpL p mu f) :=
  normedBumpAverageL_comm _ _ _ _ _ _ _ L.compLpL_translateLp f

/-- Averaging against a normalized nonnegative bump does not increase the $`L^p` norm when
$`p < \infty`. -/
theorem norm_normedBumpLp_le_one (hp : p ≠ ∞) (phi : ContDiffBump (0 : E)) :
    ‖normedBumpLp (F := F) hp phi mu‖ ≤ 1 := by
  exact norm_normedBumpAverageL_le_one (F := Lp F p mu) phi mu (mu.translateLp p)
    (Measure.continuous_translateLp hp)

/-- Convolution with a normalized smooth bump does not increase the $`L^p` seminorm,
for $`1 \le p < \infty`. -/
theorem eLpNorm_normed_convolution_le (hp : p ≠ ∞)
    (phi : ContDiffBump (0 : E)) {f : E → F} (hf : MemLp f p mu) :
    eLpNorm (phi.normed mu ⋆[lsmul ℝ ℝ, mu] f) p mu ≤ eLpNorm f p mu := by
  have h := (normedBumpLp (F := F) hp phi mu).le_of_opNorm_le
    (norm_normedBumpLp_le_one hp phi) (hf.toLp f)
  have hn : ‖normedBumpLp hp phi mu (hf.toLp f)‖ ≤ ‖hf.toLp f‖ := by simpa using h
  calc eLpNorm (phi.normed mu ⋆[lsmul ℝ ℝ, mu] f) p mu =
      ‖normedBumpLp hp phi mu (hf.toLp f)‖ₑ := by
        rw [Lp.eNorm_def]
        exact eLpNorm_congr_ae (normedBumpLp_ae_eq_convolution hp phi hf).symm
    _ ≤ ‖hf.toLp f‖ₑ := by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hn
    _ = eLpNorm f p mu := by
        rw [Lp.eNorm_def]
        exact eLpNorm_congr_ae hf.coeFn_toLp

/-- *Smooth approximate identity in $`L^p`.* Let $`\operatorname{phi}(i)` be normalized smooth bumps
centred at zero. If their outer radii tend to zero, then averaging any $`f \in L^p` against these
bumps converges to {lean}`f` in the $`L^p` norm.

The hypothesis $`p < \infty` is used to obtain strong translation continuity in this general
setting, and {lean}`F` is assumed complete so that the $`L^p`-valued Bochner integral defining the
average is the limit of its approximating sums. No positivity or normalization hypotheses are
exposed because they are already supplied by {name}`ContDiffBump.normed`. -/
theorem tendsto_normedBumpLp [CompleteSpace F] {I : Type*} {l : Filter I}
    (hp : p ≠ ∞) {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0)) (f : Lp F p mu) :
    Tendsto (fun i ↦ normedBumpLp hp (phi i) mu f) l (nhds f) := by
  simpa only [normedBumpLp, Measure.translateLp_zero] using
    tendsto_normedBumpAverageL (F := Lp F p mu) hphi mu (mu.translateLp p)
      (Measure.continuous_translateLp hp) f

/-- Pairing mollifications of a bounded function with any integrable field through a
continuous bilinear map converges in norm. This is the $`L^1`–$`L^{\infty}` weak-star endpoint. -/
theorem _root_.ContinuousLinearMap.tendsto_integral_bilin_normed_convolution_top
    {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [CompleteSpace F]
    (B : G →L[ℝ] F →L[ℝ] H) {I : Type*} {l : Filter I}
    {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0))
    {a : E → G} (ha : Integrable a mu) {f : E → F} (hf : MemLp f ∞ mu) :
    Tendsto (fun i ↦ ∫ x, B (a x) (((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f) x) ∂mu)
      l (nhds (∫ x, B (a x) (f x) ∂mu)) := by
  -- Reflect the test field to express the pairing as convolution evaluated at zero.
  let b : E → F →L[ℝ] H := fun x ↦ B (a (-x))
  have hb : Integrable b mu := B.integrable_comp ha.comp_neg
  have hbmem : MemLp b 1 mu := memLp_one_iff_integrable.mpr hb
  have hfn : MemLp (fun x ↦ f (-x)) ∞ mu :=
    hf.comp_measurePreserving (Measure.measurePreserving_neg mu)
  let C := ContinuousLinearMap.id ℝ (F →L[ℝ] H)
  let L : Lp (F →L[ℝ] H) 1 mu →L[ℝ] H :=
    C.flip.lpPairing mu ∞ 1 (hfn.toLp (fun x ↦ f (-x)))
  have hL (v : Lp (F →L[ℝ] H) 1 mu) (g : E → F →L[ℝ] H) (hv : v =ᵐ[mu] g) :
      L v = ∫ x, g x (f (-x)) ∂mu := by
    dsimp only [L]
    rw [lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hfn.coeFn_toLp, hv] with x hx hx'
    simp only [flip_apply, hx, hx', C, id_apply]
  -- Strong L¹ convergence of the test field gives convergence through the L¹–L∞ pairing.
  have hlim := L.continuous.tendsto (hbmem.toLp b) |>.comp
    (tendsto_normedBumpLp ENNReal.one_ne_top hphi (hbmem.toLp b))
  have htarget : L (hbmem.toLp b) = ∫ x, B (a x) (f x) ∂mu := by
    rw [hL _ _ hbmem.coeFn_toLp]
    exact integral_neg_eq_self (fun x ↦ B (a x) (f x)) mu
  have hsource (i : I) : L (normedBumpLp ENNReal.one_ne_top (phi i) mu (hbmem.toLp b)) =
      ∫ x, B (a x) (((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f) x) ∂mu := by
    rw [hL _ _ (normedBumpLp_ae_eq_convolution ENNReal.one_ne_top (phi i) hbmem)]
    have hassoc := congrFun (convolution_assoc_of_integrable_of_ae_norm_le
      (lsmul ℝ ℝ).flip C C (lsmul ℝ ℝ)
      (fun g r v ↦ by simp [C]) hb (phi i).integrable_normed
      hf.aestronglyMeasurable (ae_le_lpNorm_exponent_top hf)) 0
    rw [convolution_flip] at hassoc
    have hpair : (b ⋆[C, mu] ((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f)) 0 =
        ∫ x, B (a x) (((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f) x) ∂mu := by
      rw [convolution_def]
      simpa only [zero_sub, b, C, id_apply] using integral_neg_eq_self (fun x ↦
        B (a x) (((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f) x)) mu
    simpa only [convolution_def, zero_sub, C, id_apply] using hassoc.trans hpair
  simpa only [Function.comp_def, hsource, htarget] using hlim

omit [Fact (1 ≤ p)] in
/-- Pairing an $`L^p` mollification with any fixed conjugate-$`L^q` field through a continuous
bilinear map converges in the Banach codomain, including the infinite exponent endpoint. -/
theorem _root_.ContinuousLinearMap.tendsto_integral_bilin_normed_convolution
    {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [CompleteSpace F]
    (B : G →L[ℝ] F →L[ℝ] H) {q : ℝ≥0∞} [p.HolderConjugate q]
    {I : Type*} {l : Filter I}
    {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0)) {a : E → G} (ha : MemLp a q mu)
    {f : E → F} (hf : MemLp f p mu) :
    Tendsto (fun i ↦ ∫ x, B (a x) (((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f) x) ∂mu)
      l (nhds (∫ x, B (a x) (f x) ∂mu)) := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  by_cases hp : p = ∞
  · subst p
    have hq : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
    subst q
    exact B.tendsto_integral_bilin_normed_convolution_top hphi
      (memLp_one_iff_integrable.mp ha) hf
  let L : Lp F p mu →L[ℝ] H := B.lpPairing mu q p (ha.toLp a)
  have hpair (g : Lp F p mu) (G : E → F) (hg : g =ᵐ[mu] G) :
      L g = ∫ x, B (a x) (G x) ∂mu := by
    dsimp only [L]
    rw [lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hg] with x hx hG
    simp only [hx, hG]
  have hlim := L.continuous.tendsto (hf.toLp f) |>.comp (tendsto_normedBumpLp hp hphi (hf.toLp f))
  have hpairphi (i : I) : L (normedBumpLp hp (phi i) mu (hf.toLp f)) =
      ∫ x, B (a x) (((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f) x) ∂mu :=
    hpair _ _ (normedBumpLp_ae_eq_convolution hp (phi i) hf)
  simpa only [Function.comp_def, hpairphi, hpair _ _ hf.coeFn_toLp] using hlim

omit [Fact (1 ≤ p)] in
/-- Pairing an $`L^p` mollification with any fixed conjugate-$`L^q` scalar coefficient converges
in the Banach codomain. The bump family and convergence filter are arbitrary. -/
theorem tendsto_integral_smul_normed_convolution [CompleteSpace F] {q : ℝ≥0∞}
    [p.HolderConjugate q] {I : Type*} {l : Filter I}
    {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0)) {a : E → ℝ} (ha : MemLp a q mu)
    {f : E → F} (hf : MemLp f p mu) :
    Tendsto (fun i ↦ ∫ x, a x • ((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f) x ∂mu)
      l (nhds (∫ x, a x • f x ∂mu)) :=
  (lsmul ℝ ℝ).tendsto_integral_bilin_normed_convolution hphi ha hf

/-- *Mollification converges in $`L^p`.* For $`f \in L^p` with $`1 \le p < \infty` and normalized
smooth bumps $`\operatorname{phi}(i)` centred at zero whose outer radii tend to zero, the classical
convolutions $`\operatorname{normed}(\operatorname{phi}(i), \mu) \star f` converge to {lean}`f` in
$`L^p`. This is {name}`TauCeti.tendsto_normedBumpLp` read on functions rather than on $`L^p`
classes. -/
theorem tendsto_eLpNorm_normed_convolution_sub [CompleteSpace F] {I : Type*} {l : Filter I}
    (hp : p ≠ ∞) {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0)) {f : E → F} (hf : MemLp f p mu) :
    Tendsto (fun i ↦ eLpNorm ((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f - f) p mu) l (nhds 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
    (tendsto_normedBumpLp hp hphi (hf.toLp f))).congr fun i ↦ eLpNorm_congr_ae ?_
  filter_upwards [normedBumpLp_ae_eq_convolution hp (phi i) hf, hf.coeFn_toLp]
    with x h₁ h₂
  rw [Pi.sub_apply, Pi.sub_apply, h₁, h₂]

open scoped Pointwise in
/-- The error of mollifying a continuous compactly supported {lean}`k`, after applying a continuous
operator field {lean}`b`, tends to zero in $`L^p`. -/
theorem tendsto_eLpNorm_apply_normed_convolution_sub [CompleteSpace F] {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (hp : p ≠ ∞) {b : E → F →L[ℝ] F'}
    (hb : Continuous b) {k : E → F} (hkc : HasCompactSupport k) (hk : Continuous k) {I : Type*}
    {l : Filter I} {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0)) :
    Tendsto (fun i ↦ eLpNorm (fun x ↦ b x (((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] k) x - k x)) p mu)
      l (nhds 0) := by
  -- Once `rOut ≤ 1` the error is supported in the compact set `closedBall 0 1 + tsupport k`,
  -- where `b` is bounded.
  set K' := closedBall (0 : E) 1 + tsupport k
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall 0 1).add hkc).exists_bound_of_continuousOn hb.continuousOn
  have hlim := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_normed_convolution_sub hp hphi
    (hk.memLp_of_hasCompactSupport hkc (μ := mu))) (Or.inr (ENNReal.ofReal_ne_top (r := C)))
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hphi.eventually (eventually_le_nhds one_pos)] with i hi
  have hconv : Continuous fun x ↦ ((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] k) x - k x :=
    ((phi i).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      (phi i).continuous_normed hk.locallyIntegrable).sub hk
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (hb.clm_apply hconv).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ K'
  · refine (le_opENorm _ _).trans (mul_le_mul_left ?_ _)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC x hx)
  · -- Off `K'` both `k` and its mollification vanish.
    have h0 : k x = 0 := image_eq_zero_of_notMem_tsupport fun hxk ↦
      hx ⟨0, mem_closedBall_self zero_le_one, x, hxk, zero_add x⟩
    have h0' : ((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] k) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hx' ↦ hx <| Set.add_subset_add
        (closedBall_subset_closedBall hi) subset_rfl
        ((phi i).tsupport_normed_convolution_subset hx')
    simp [h0, h0']

/-- *Mollification converges in $`L^1`.* For an integrable {lean}`f` and normalized smooth bumps
$`\operatorname{phi}(i)` centred at zero whose outer radii tend to zero,
$`\int \| \operatorname{normed}(\operatorname{phi}(i), \mu) \star f - f \| \to 0`. This is the case
$`p = 1` of {name}`TauCeti.tendsto_eLpNorm_normed_convolution_sub`, written with lower Lebesgue
integrals. -/
theorem tendsto_lintegral_enorm_normed_convolution_sub [CompleteSpace F] {I : Type*}
    {l : Filter I} {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0)) {f : E → F} (hf : Integrable f mu) :
    Tendsto (fun i ↦ ∫⁻ x, ‖((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f) x - f x‖ₑ ∂mu) l
      (nhds 0) := by
  have h := tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top hphi
    (memLp_one_iff_integrable.mpr hf)
  have hi (i : I) : Integrable ((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f - f) mu :=
    ((phi i).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hf).sub hf
  simp_rw [eLpNorm_one_eq_lintegral_eNorm (hi _).aestronglyMeasurable] at h
  exact h

/-- *Mollification is pointwise local.* Almost everywhere on {lean}`s`, the mollification of
{lean}`f` by a normalized bump of outer radius at most {lean}`δ` equals the mollification of the
indicator of {lean}`f` on the {lean}`δ`-thickening of {lean}`s`. -/
theorem normed_convolution_ae_eq_indicator (phi : ContDiffBump (0 : E)) {s : Set E}
    {δ : ℝ} (hδ : phi.rOut ≤ δ) (f : E → F) :
    phi.normed mu ⋆[lsmul ℝ ℝ, mu] f =ᵐ[mu.restrict s]
      phi.normed mu ⋆[lsmul ℝ ℝ, mu] (thickening δ s).indicator f := by
  filter_upwards [(ae_restrict_mem isClosed_closure.measurableSet).filter_mono
    (ae_mono (Measure.restrict_mono_set mu (subset_closure (s := s))))] with x hx
  refine (convolution_indicator_eq_of_forall_sub_mem _ fun y hy ↦ ?_).symm
  rw [phi.support_normed_eq, mem_ball_zero_iff] at hy
  rw [← thickening_closure]
  refine mem_thickening_iff.mpr ⟨x, hx, ?_⟩
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  exact hy.trans_le hδ

/-- *Mollification is local.* For $`1 \le p < \infty`, the mollification of {lean}`f` by a
normalized bump of outer radius at most {lean}`δ` has $`L^p` norm on {lean}`s` at most the $`L^p`
norm of {lean}`f` on the {lean}`δ`-thickening of {lean}`s`. -/
theorem eLpNorm_normed_convolution_restrict_le (hp : p ≠ ∞) (phi : ContDiffBump (0 : E))
    {s : Set E} {δ : ℝ} (hδ : phi.rOut ≤ δ) (f : E → F) :
    eLpNorm (phi.normed mu ⋆[lsmul ℝ ℝ, mu] f) p (mu.restrict s) ≤
      eLpNorm f p (mu.restrict (thickening δ s)) := by
  set t := thickening δ s
  have ht : MeasurableSet t := isOpen_thickening.measurableSet
  rcases eq_or_ne (eLpNorm f p (mu.restrict t)) ∞ with hfin | hfin
  · exact hfin ▸ le_top
  have hft : MemLp (t.indicator f) p mu :=
    (memLp_indicator_iff_restrict ht.nullMeasurableSet).2
      ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne').2 hfin.lt_top)
  calc _ = eLpNorm (phi.normed mu ⋆[lsmul ℝ ℝ, mu] t.indicator f) p (mu.restrict s) :=
        eLpNorm_congr_ae (normed_convolution_ae_eq_indicator phi hδ f)
    _ ≤ eLpNorm (phi.normed mu ⋆[lsmul ℝ ℝ, mu] t.indicator f) p mu :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ eLpNorm (t.indicator f) p mu := eLpNorm_normed_convolution_le hp phi hft
    _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict ht.nullMeasurableSet

/-- Mollifications converge in $`L^p(s)`, for $`1 \le p < \infty`, if the function belongs to $`L^p`
on a fixed positive thickening of {lean}`s`. Neither compactness of {lean}`s` nor global local
integrability is required. -/
theorem tendsto_eLpNorm_normed_convolution_sub_restrict [CompleteSpace F] {I : Type*}
    {l : Filter I} (hp : p ≠ ∞) {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0)) {f : E → F}
    {s : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hf : MemLp f p (mu.restrict (thickening δ s))) :
    Tendsto (fun i ↦ eLpNorm ((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f - f) p
      (mu.restrict s)) l (nhds 0) := by
  -- Small bumps only see the function on this fixed neighborhood.
  set t := thickening δ s
  have ht : MeasurableSet t := isOpen_thickening.measurableSet
  have hfs : MemLp (t.indicator f) p mu :=
    (memLp_indicator_iff_restrict ht.nullMeasurableSet).2 hf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_eLpNorm_normed_convolution_sub hp hphi hfs)
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hphi.eventually (gt_mem_nhds hδ)] with i hi
  have heq : ((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f - f) =ᵐ[mu.restrict s]
      ((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] t.indicator f - t.indicator f) := by
    filter_upwards [normed_convolution_ae_eq_indicator (phi i) hi.le f,
      (ae_restrict_mem isClosed_closure.measurableSet).filter_mono
        (ae_mono (Measure.restrict_mono_set mu (subset_closure (s := s))))] with x hconv hx
    have hxt : x ∈ t := by
      dsimp only [t]
      rw [← thickening_closure]
      exact self_subset_thickening hδ (closure s) hx
    rw [Pi.sub_apply, Pi.sub_apply, hconv, indicator_of_mem hxt]
  exact (eLpNorm_congr_ae heq).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- On {lean}`s`, the average of $`g \in L^p` against a normalized bump of outer radius at most
{lean}`δ` has norm at most that of {lean}`g` on the {lean}`δ`-thickening of {lean}`s`, for
$`1 \le p < \infty`. -/
theorem enorm_LpToLpRestrictCLM_normedBumpLp_le (hp : p ≠ ∞) (phi : ContDiffBump (0 : E))
    {s : Set E} {δ : ℝ} (hδ : phi.rOut ≤ δ) (g : Lp F p mu) :
    ‖LpToLpRestrictCLM E F ℝ mu p s (normedBumpLp hp phi mu g)‖ₑ ≤
      ‖LpToLpRestrictCLM E F ℝ mu p (thickening δ s) g‖ₑ := by
  have h := normedBumpLp_ae_eq_convolution hp phi (Lp.memLp g)
  rw [Lp.toLp_coeFn] at h
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℝ s _),
    eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℝ _ g), eLpNorm_congr_ae (ae_restrict_of_ae h)]
  exact eLpNorm_normed_convolution_restrict_le hp phi hδ g

/-- *Mollification preserves local convergence of functions of time.* Let $`u_i` and {lean}`u` be
functions on a measure space $`(T, \tau)` with values in $`L^p(E; F)`, $`1 \le p < \infty`, with
$`u_i` almost everywhere strongly measurable and $`u \in L^q(\tau; L^p(E; F))`, $`q < \infty`. If
the restrictions of $`u_i` to a positive thickening of {lean}`s` converge to those of {lean}`u` in
$`L^q(\tau; L^p)`, then so do the restrictions to {lean}`s` of the mollifications of $`u_i` by
normalized bumps whose outer radii tend to zero. -/
theorem tendsto_eLpNorm_LpToLpRestrictCLM_normedBumpLp_sub [CompleteSpace F] {T ι : Type*}
    [MeasurableSpace T] {τ : Measure T} {l : Filter ι} [l.IsCountablyGenerated] (hp : p ≠ ∞)
    {q : ℝ≥0∞} (hq : q ≠ ∞) {phi : ι → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0)) {u : ι → T → Lp F p mu}
    {u₀ : T → Lp F p mu} (hu_meas : ∀ i, AEStronglyMeasurable (u i) τ) (hu₀ : MemLp u₀ q τ)
    {s : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hu : Tendsto (fun i ↦ eLpNorm (fun t ↦ LpToLpRestrictCLM E F ℝ mu p (thickening δ s)
      (u i t - u₀ t)) q τ) l (nhds 0)) :
    Tendsto (fun i ↦ eLpNorm (fun t ↦ LpToLpRestrictCLM E F ℝ mu p s
      (normedBumpLp hp (phi i) mu (u i t) - u₀ t)) q τ) l (nhds 0) := by
  set R := LpToLpRestrictCLM E F ℝ mu p s
  -- At each time the mollifications of `u₀` converge to `u₀`, with error at most `2 ‖u₀‖`.
  have h₀ : Tendsto (fun i ↦ eLpNorm ((fun t ↦ R (normedBumpLp hp (phi i) mu (u₀ t))) -
      fun t ↦ R (u₀ t)) q τ) l (nhds 0) := by
    refine tendsto_eLpNorm_sub_of_ae_tendsto hq (.of_forall fun i ↦ ?_) hu₀ (C := 2)
      (.of_forall fun i ↦ .of_forall fun t ↦ ?_) (.of_forall fun t ↦ ?_)
    · exact (R.comp (normedBumpLp hp (phi i) mu)).continuous.comp_aestronglyMeasurable
        hu₀.aestronglyMeasurable
    · have h : ‖R (normedBumpLp hp (phi i) mu (u₀ t) - u₀ t)‖ ≤ 2 * ‖u₀ t‖ :=
        calc _ ≤ ‖normedBumpLp hp (phi i) mu (u₀ t) - u₀ t‖ := norm_Lp_toLp_restrict_le s _
          _ ≤ ‖normedBumpLp hp (phi i) mu (u₀ t)‖ + ‖u₀ t‖ := norm_sub_le _ _
          _ ≤ ‖u₀ t‖ + ‖u₀ t‖ := by
            gcongr
            exact ((normedBumpLp (F := F) hp (phi i) mu).le_of_opNorm_le
              (norm_normedBumpLp_le_one hp (phi i)) (u₀ t)).trans_eq (one_mul _)
          _ = 2 * ‖u₀ t‖ := (two_mul _).symm
      rw [← map_sub, ← ofReal_norm, ← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal h).trans_eq (by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.coe_ofNat])
    · exact (R.continuous.tendsto _).comp (tendsto_normedBumpLp hp hphi (u₀ t))
  -- The rest is at most the error on the thickening, once the outer radii are at most `δ`.
  have h₁ : ∀ᶠ i in l, eLpNorm (fun t ↦ R (normedBumpLp hp (phi i) mu (u i t - u₀ t))) q τ ≤
      eLpNorm (fun t ↦ LpToLpRestrictCLM E F ℝ mu p (thickening δ s) (u i t - u₀ t)) q τ := by
    filter_upwards [hphi.eventually (eventually_le_nhds hδ)] with i hi
    exact eLpNorm_mono_eNorm
      ((R.comp (normedBumpLp hp (phi i) mu)).continuous.comp_aestronglyMeasurable
        ((hu_meas i).sub hu₀.aestronglyMeasurable))
      fun t ↦ enorm_LpToLpRestrictCLM_normedBumpLp_le hp (phi i) hi _
  have hsum := ENNReal.Tendsto.const_mul ((tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hu (.of_forall fun _ ↦ zero_le) h₁).add h₀)
    (.inr (ENNReal.LpAddConst_lt_top q).ne)
  rw [add_zero, mul_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun i ↦ (eLpNorm_add_le' q).trans_eq' (congrArg (eLpNorm · q τ) ?_)
  ext1 t
  simp only [Pi.add_apply, Pi.sub_apply, map_sub]
  abel

/-- *Mollified data on a subset of a ball.* A function $`f \in L^p(s)`, $`2 \le p < \infty`, on a
measurable set {lean}`s` inside a ball, cut off outside {lean}`s` and mollified, gives functions
$`f_k \in L^2`, Hölder on the ball, with $`\|f_k\|_{L^p} \le \|f\|_{L^p(s)}` and $`f_k \to f` in
$`L^2(s)`. -/
theorem exists_holderOnWith_eLpNorm_le_tendsto_eLpNorm_sub [CompleteSpace F] (hp : 2 ≤ p)
    (hp_top : p ≠ ∞) {s : Set E} (hs : MeasurableSet s) {x₀ : E} {R : ℝ} (hsR : s ⊆ ball x₀ R)
    {f : E → F} (hf : MemLp f p (mu.restrict s)) :
    ∃ fk : ℕ → E → F, (∀ k, ∃ K, HolderOnWith K 2⁻¹ (fk k) (ball x₀ R)) ∧
      (∀ k, eLpNorm (fk k) p mu ≤ eLpNorm f p (mu.restrict s)) ∧ (∀ k, MemLp (fk k) 2 mu) ∧
      Tendsto (fun k ↦ eLpNorm (fk k - f) 2 (mu.restrict s)) atTop (nhds 0) := by
  have : IsFiniteMeasure (mu.restrict s) := isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsR))
  set g := s.indicator f
  have hgp : MemLp g p mu := (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 hf
  have hg2 : MemLp g 2 mu :=
    (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (hf.mono_exponent hp)
  set φ : ℕ → ContDiffBump (0 : E) := fun k ↦ ContDiffBump.shrinking one_pos k
  refine ⟨fun k ↦ (φ k).normed mu ⋆[lsmul ℝ ℝ, mu] g, fun k ↦ ?_,
    fun k ↦ (eLpNorm_normed_convolution_le hp_top (φ k) hgp).trans_eq
      (eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet),
    fun k ↦ (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      ((eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top (φ k) hg2).trans_lt hg2.eLpNorm_lt_top),
    ?_⟩
  · -- The mollifications are smooth, hence Hölder on the ball.
    have hsmooth : ContDiff ℝ 1 ((φ k).normed mu ⋆[lsmul ℝ ℝ, mu] g) :=
      (φ k).contDiff_normed_convolution (hg2.locallyIntegrable one_le_two)
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_holderOnWith_of_isCompact
      (hsmooth.locallyLipschitz.locallyLipschitzOn (s := univ)) (α := 2⁻¹) (by norm_num)
      (isCompact_closedBall x₀ R) (subset_univ _)
    exact ⟨K, hK.mono ball_subset_closedBall⟩
  -- On `s`, `fₖ - f = fₖ - g`, and `fₖ → g` in `L²`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hg2) (fun _ ↦ zero_le) fun k ↦ ?_
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem hs] with x hx
  simp only [Pi.sub_apply, g, φ, indicator_of_mem hx]

/-- *Mollification converges in $`L^1_{\mathrm{loc}}`.* For a locally integrable {lean}`f` and
normalized smooth bumps $`\operatorname{phi}(i)` centred at zero whose outer radii tend to zero, the
classical convolutions $`\operatorname{normed}(\operatorname{phi}(i), \mu) \star f` converge to
{lean}`f` in $`L^1(K)` for every compact set {lean}`K`. -/
theorem tendsto_setLIntegral_enorm_normed_convolution_sub [CompleteSpace F] {I : Type*}
    {l : Filter I} {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0)) {f : E → F} (hf : LocallyIntegrable f mu)
    {K : Set E} (hK : IsCompact K) :
    Tendsto (fun i ↦ ∫⁻ x in K, ‖((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] f) x - f x‖ₑ ∂mu) l
      (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_eLpNorm_normed_convolution_sub_restrict ENNReal.one_ne_top hphi one_pos
      ((memLp_one_iff_integrable.mpr (hf.integrableOn_isCompact hK.cthickening)).mono_measure
        (Measure.restrict_mono_set mu (thickening_subset_cthickening 1 K))))
    (.of_forall fun _ ↦ zero_le) (.of_forall fun _ ↦ lintegral_eNorm_le_eLpNorm_one)

/-- *Mollifying a zero extension converges on relatively compact subsets.* If the zero extension of
{lean}`f` from {lean}`U` is locally integrable, the classical convolutions of that extension with
normalized smooth bumps whose outer radii tend to zero converge to {lean}`f` in $`L^1(V)` for every
set {lean}`V` whose closure is compact and contained in {lean}`U`. -/
theorem tendsto_setLIntegral_enorm_normed_convolution_indicator_sub [CompleteSpace F] {I : Type*}
    {l : Filter I} {phi : I → ContDiffBump (0 : E)}
    (hphi : Tendsto (fun i ↦ (phi i).rOut) l (nhds 0)) {U : Set E} {f : E → F}
    (hf : LocallyIntegrable (U.indicator f) mu) {V : Set E} (hVc : IsCompact (closure V))
    (hVU : closure V ⊆ U) :
    Tendsto (fun i ↦ ∫⁻ x in V, ‖((phi i).normed mu ⋆[lsmul ℝ ℝ, mu] U.indicator f) x - f x‖ₑ
      ∂mu) l (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_setLIntegral_enorm_normed_convolution_sub hphi hf hVc) (fun _ ↦ zero_le)
    fun i ↦ (lintegral_mono_set subset_closure).trans (le_of_eq ?_)
  exact setLIntegral_congr_fun isClosed_closure.measurableSet fun x hx ↦ by
    rw [indicator_of_mem (hVU hx)]

section Bilinear

open scoped Topology

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- Mollifying both factors of a product by a shrinking normalized bump converges in $`L^1(W)` to
the product of their limits, when the limits are represented on {lean}`W` by the classes of
{lean}`U` and {lean}`V`. -/
theorem _root_.ContinuousLinearMap.tendsto_setLIntegral_enorm_bilin_normedBump_sub
    (B : F →L[ℝ] G →L[ℝ] H)
    {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    [ENNReal.HolderTriple p q r] (hp : p ≠ ⊤) (hq : q ≠ ⊤) [CompleteSpace F] [CompleteSpace G]
    {U : E → F} {V : E → G} (hU : MemLp U p mu) (hV : MemLp V q mu)
    {I : Type*} {l : Filter I} {φ : I → ContDiffBump (0 : E)}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    {W : Set E} (hWmu : mu W < ⊤) {f : E → F} {g : E → G}
    (hUae : hU.toLp U =ᵐ[mu.restrict W] f) (hVae : hV.toLp V =ᵐ[mu.restrict W] g) :
    Tendsto (fun i => ∫⁻ x in W,
      ‖B (((φ i).normed mu ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] U) x)
        ((((φ i).normed mu) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, mu] V) x) - B (f x) (g x)‖ₑ ∂mu)
      l (𝓝 0) :=
  tendsto_setLIntegral_enorm_bilin_sub (r := r) B hWmu
    (tendsto_normedBumpLp (mu := mu) hp hφ (hU.toLp U))
    (tendsto_normedBumpLp (mu := mu) hq hφ (hV.toLp V))
    (fun i => normedBumpLp_ae_eq_convolution hp (φ i) hU)
    hUae (fun i => normedBumpLp_ae_eq_convolution hq (φ i) hV) hVae

end Bilinear

end TauCeti
