/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.BesselPotentialSpace
public import TauCeti.Analysis.Pseudodifferential.Lp.CalderonZygmund
public import TauCeti.Analysis.Pseudodifferential.Symbol.UniformlySmoothing
import TauCeti.Analysis.Pseudodifferential.Frequency.BesselConjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform pseudodifferential operators on $`H^{s,p}`

Let $`a` be a symbol of order $`m` on $`\mathbb{R}^n`, with values in continuous
$`\mathbb{C}`-linear operators $`V \to W` between complex Hilbert spaces, whose estimates
$`\|\partial_x^\alpha \partial_\xi^\beta a(x, \xi)\| \le C_{\alpha,\beta} \langle\xi\rangle^{m - |\beta|}`
hold uniformly in the position ({name}`TauCeti.Symbol.IsUniform`), and let $`1 < p < \infty`. This
file proves that the operator
{name}`TauCeti.Symbol.quantizeUniformBesselPotentialSpace`, a map
$`H^{s,p}(\mathbb{R}^n; V) \to H^{s - m,p}(\mathbb{R}^n; W)` between
Mathlib's Bessel-potential spaces extends the left quantization $`\operatorname{Op}(a)` from
Schwartz functions, for every real $`s`
({forward}`TauCeti.Symbol.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM`). For
$`p = 2` this is the Sobolev mapping theorem
{name (scope := "TauCeti.Analysis.Pseudodifferential.UniformSobolev")}`TauCeti.Symbol.hasSobolevExtension_quantizeUniformCLM`;
for symbols with compact spatial support and finite-dimensional normed fibres it is
{name (full := TauCeti.Symbol.HasCompactSpatialSupport.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM)}`HasCompactSpatialSupport.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM`
in the namespace {name}`TauCeti.Symbol`. Uniform symbols of order $`0` include the smooth
operator-valued functions $`f` all of whose derivatives are bounded
({name}`TauCeti.Symbol.isUniform_ofSpatial_iff`), so each gives a bounded operator on every
$`H^{s,p}`; for finite-dimensional $`V` and $`W` this operator is multiplication by $`f`, by the
lemma
{name (full := TauCeti.Symbol.HasBesselPotentialSpaceExtension.toDistr_quantizeUniformBesselPotentialSpace_ofSpatial)}`toDistr_quantizeUniformBesselPotentialSpace_ofSpatial`
in the namespace {name}`TauCeti.Symbol.HasBesselPotentialSpaceExtension` applied to
{forward}`TauCeti.Symbol.IsUniform.hasBesselPotentialSpaceExtension`.

## The argument

Write $`J^t` for the Bessel multiplier, the Fourier multiplier with symbol $`\langle\zeta\rangle^t`,
so that the $`H^{r,p}` norm of a Schwartz function $`v` is the $`L^p` norm of $`J^r v`
({name}`SchwartzMap.norm_toBesselPotentialSpaceCLM_eq_eLpNorm`). Conjugation by Bessel multipliers
reduces the order to $`0`
({name}`TauCeti.Symbol.IsUniform.exists_besselMultiplier_comp_quantizeUniformCLM_eq`):

$`J^{s - m} \circ \operatorname{Op}(a) = \operatorname{Op}(b) \circ J^s`

on Schwartz space for a uniform symbol $`b` of order $`0`. The $`L^p` boundedness of
$`\operatorname{Op}(b)`, the Calderón–Zygmund theorem for pseudodifferential operators of order $`0`
({name}`TauCeti.Symbol.IsUniform.exists_eLpNorm_quantizeSchwartzValue_le_of_one_lt`), then gives
$`\|\operatorname{Op}(a) u\|_{H^{s - m,p}} \le C \|u\|_{H^{s,p}}`, and the operator extends by
density of the Schwartz functions.

## Main declarations

* {forward}`TauCeti.Symbol.IsUniform.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le`:
  the $`H^{s,p}` Schwartz estimate $`\|\operatorname{Op}(a) u\|_{H^{s - m,p}} \le C \|u\|_{H^{s,p}}`
  for $`1 < p < \infty`, and its form $`\|\operatorname{Op}(a) u\|_{H^{s,p}} \le C \|u\|_{H^{r,p}}`
  for $`s \le r - m`
  ({forward}`TauCeti.Symbol.IsUniform.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le_of_le`).
* {forward}`TauCeti.Symbol.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM`: the
  operator $`H^{s,p} \to H^{s - m,p}` extends $`\operatorname{Op}(a)` from Schwartz functions.
* {forward}`TauCeti.Symbol.IsUniform.hasBesselPotentialSpaceExtension`: equivalently, $`a` has the
  extension property {name}`TauCeti.Symbol.HasBesselPotentialSpaceExtension`. The lemmas in that
  namespace then give the linearity of the operator in the symbol
  ({name}`TauCeti.Symbol.HasBesselPotentialSpaceExtension.quantizeUniformBesselPotentialSpace_add`
  and the lemmas after it), its compatibility with raising the order, with the inclusions
  $`H^{s,p} \subseteq H^{r,p}`, with composition and across exponents, and the multiplication
  operators of symbols $`f(x)`.
* {forward}`TauCeti.Symbol.IsUniformlySmoothing.exists_comp_toBesselPotentialSpaceCLM_eq_quantizeUniformCLM`:
  the quantization of a uniformly smoothing symbol extends to a bounded operator
  $`H^{r,p} \to H^{\sigma,p}` for all real $`r` and $`\sigma`, the $`L^p` form of
  {name (scope := "TauCeti.Analysis.Pseudodifferential.UniformSobolev")}`TauCeti.Symbol.IsUniformlySmoothing.hasSobolevExtension_quantizeUniformCLM`.
* {forward}`TauCeti.Symbol.IsUniformlySmoothing.exists_toDistr_quantizeUniformBesselPotentialSpace_eq`,
  {forward}`TauCeti.Symbol.IsUniformlySmoothing.memSobolev_toDistr_quantizeUniformBesselPotentialSpace`:
  uniformly smoothing symbols between complex Hilbert spaces gain every order of $`H^{\cdot,p}`
  regularity ($`1 < p < \infty`).

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture II, §1
  ($`L^p` and $`H^{s,p}` mapping of operators of order $`m`).
* E. M. Stein, _Harmonic Analysis_, Princeton University Press, 1993, Chapter VI, §5.
-/

public section

noncomputable section

open MeasureTheory SchwartzMap
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ}

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- *The $`H^{s,p}` estimate on Schwartz functions.* For a uniform symbol {lean}`a` of order
{lean}`m` between complex Hilbert spaces and $`1 < p < \infty`,
$`\|\operatorname{Op}(a) u\|_{H^{s - m,p}} \le C \|u\|_{H^{s,p}}` for every Schwartz function $`u`.
-/
theorem IsUniform.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le
    {a : Symbol n V W m} (ha : a.IsUniform) (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ u : 𝓢(CoordinateSpace n, V),
      ‖toBesselPotentialSpaceCLM (s - m) p (quantizeUniformCLM a ha u)‖ ≤
        C * ‖toBesselPotentialSpaceCLM s p u‖ := by
  obtain ⟨b, hb, hab⟩ := ha.exists_besselMultiplier_comp_quantizeUniformCLM_eq s
  obtain ⟨C, hC⟩ := hb.exists_eLpNorm_quantizeSchwartzValue_le_of_one_lt hp hp_top
  refine ⟨C, fun u ↦ ?_⟩
  -- `J^{s - m} (Op(a) u) = Op(b) (J^s u)`, and `Op(b)` is bounded on `Lᵖ`.
  rw [norm_toBesselPotentialSpaceCLM_eq_eLpNorm, norm_toBesselPotentialSpaceCLM_eq_eLpNorm,
    ← ContinuousLinearMap.comp_apply, hab, ContinuousLinearMap.comp_apply, coe_quantizeUniformCLM]
  refine (ENNReal.toReal_mono ?_ (hC _)).trans_eq (by simp [ENNReal.toReal_mul])
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top
    (SchwartzMap.memLp _ p (zero_lt_one.trans hp).ne' volume).eLpNorm_ne_top

/-- *The $`H^{s,p}` estimate on Schwartz functions, into a lower order.* For a uniform symbol
{lean}`a` of order {lean}`m` between complex Hilbert spaces, $`1 < p < \infty` and real
$`s \le r - m`, $`\|\operatorname{Op}(a) u\|_{H^{s,p}} \le C \|u\|_{H^{r,p}}` for every Schwartz
function $`u`: $`\operatorname{Op}(a)` maps $`H^{r,p}` to $`H^{r - m,p}`, which embeds into
$`H^{s,p}`. -/
theorem IsUniform.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le_of_le
    {a : Symbol n V W m} (ha : a.IsUniform) {s r : ℝ} (hsr : s ≤ r - m) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C, ∀ u : 𝓢(CoordinateSpace n, V),
      ‖toBesselPotentialSpaceCLM s p (quantizeUniformCLM a ha u)‖ ≤
        C * ‖toBesselPotentialSpaceCLM r p u‖ := by
  obtain ⟨C, hC⟩ := ha.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le r hp hp_top
  refine ⟨‖BesselPotentialSpace.inclusion (E := CoordinateSpace n) (G := W) (p := p) hsr‖ * C,
    fun u ↦ ?_⟩
  rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hsr, mul_assoc]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (hC u) (norm_nonneg _))

variable {a : Symbol n V W m} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Mapping of uniform pseudodifferential operators on $`H^{s,p}`.* Let $`1 < p < \infty`. On a
Schwartz function {lean}`u`, the operator $`\operatorname{Op}(a) : H^{s,p} \to H^{s - m,p}` is the
Schwartz function $`\operatorname{Op}(a) u`. -/
@[simp]
theorem quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM (ha : a.IsUniform) (s : ℝ)
    (hp : 1 < p) (hp_top : p ≠ ∞) (u : 𝓢(CoordinateSpace n, V)) :
    a.quantizeUniformBesselPotentialSpace ha s p (toBesselPotentialSpaceCLM s p u) =
      toBesselPotentialSpaceCLM (s - m) p (quantizeUniformCLM a ha u) := by
  obtain ⟨C, hC⟩ := ha.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le s hp hp_top
  exact quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM_of_norm_le ha hp_top hC u

/-- For $`1 < p < \infty`, a uniform symbol between complex Hilbert spaces has the extension
property {name}`TauCeti.Symbol.HasBesselPotentialSpaceExtension`. -/
theorem IsUniform.hasBesselPotentialSpaceExtension (ha : a.IsUniform) (hp : 1 < p)
    (hp_top : p ≠ ∞) : a.HasBesselPotentialSpaceExtension ha p :=
  hasBesselPotentialSpaceExtension_iff.2 fun s ↦
    quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM ha s hp hp_top

/-- *Uniformly smoothing symbols gain every number of derivatives on $`H^{s,p}`.* Let
$`1 < p < \infty`. The quantization of a uniformly smoothing symbol extends from Schwartz functions
to a bounded operator $`H^{r,p} \to H^{\sigma,p}` for all real {lean}`r` and {lean}`σ`. -/
theorem IsUniformlySmoothing.exists_comp_toBesselPotentialSpaceCLM_eq_quantizeUniformCLM
    {q : Symbol n V W m} (hq : q.IsUniformlySmoothing) (hp : 1 < p) (hp_top : p ≠ ∞) (r σ : ℝ) :
    ∃ K : H^{r, p}(CoordinateSpace n, V) →L[ℂ] H^{σ, p}(CoordinateSpace n, W),
      K ∘L SchwartzMap.toBesselPotentialSpaceCLM r p =
        SchwartzMap.toBesselPotentialSpaceCLM σ p ∘L quantizeUniformCLM q hq.isUniform := by
  obtain ⟨q', hq', hqq'⟩ := isUniformlySmoothing_iff.1 hq (r - σ)
  refine ⟨BesselPotentialSpace.inclusion (by linarith) ∘L
    q'.quantizeUniformBesselPotentialSpace hq' r p, ContinuousLinearMap.ext fun u ↦ ?_⟩
  simp [quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM hq' r hp hp_top,
    quantizeUniformCLM_congr hq.isUniform hq' hqq'.symm]

/-- *Uniformly smoothing operators gain every number of derivatives on $`H^{s,p}`.* For complex
Hilbert spaces {lean}`V` and {lean}`W` and $`1 < p < \infty`, a uniformly smoothing symbol {lean}`a`
quantizes to a bounded operator $`T`, a continuous $`\mathbb{C}`-linear map from $`H^{r,p}` to
$`H^{s,p}`, agreeing with $`\operatorname{Op}(a)` on tempered distributions across all orders $`t`.
-/
theorem IsUniformlySmoothing.exists_toDistr_quantizeUniformBesselPotentialSpace_eq
    (ha : a.IsUniformlySmoothing) (r s : ℝ) (hp : 1 < p) (hp_top : p ≠ ∞) :
    ∃ T : H^{r, p}(CoordinateSpace n, V) →L[ℂ] H^{s, p}(CoordinateSpace n, W),
      ∀ {t : ℝ} {v : H^{t, p}(CoordinateSpace n, V)} {u : H^{r, p}(CoordinateSpace n, V)},
        v.toDistr = u.toDistr →
          (a.quantizeUniformBesselPotentialSpace ha.isUniform t p v).toDistr = (T u).toDistr :=
  ha.exists_toDistr_quantizeUniformBesselPotentialSpace_eq_of_forall r s hp_top
    fun _ _ hb ↦ hb.hasBesselPotentialSpaceExtension hp hp_top

/-- *Uniformly smoothing operators gain every order of regularity on $`H^{s,p}`.* For complex
Hilbert spaces {lean}`V` and {lean}`W` and $`1 < p < \infty`,
{lean}`(a.quantizeUniformBesselPotentialSpace ha.isUniform s p u).toDistr` belongs to $`H^{t,p}`
({name}`TemperedDistribution.MemSobolev` $`t` $`p`) for every real {lean}`t`. -/
theorem IsUniformlySmoothing.memSobolev_toDistr_quantizeUniformBesselPotentialSpace
    (ha : a.IsUniformlySmoothing) (s t : ℝ) (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : H^{s, p}(CoordinateSpace n, V)) :
    TemperedDistribution.MemSobolev t p
      (a.quantizeUniformBesselPotentialSpace ha.isUniform s p u).toDistr :=
  ha.memSobolev_toDistr_quantizeUniformBesselPotentialSpace_of_forall s t hp_top
    (fun _ _ hb ↦ hb.hasBesselPotentialSpaceExtension hp hp_top) u

end Symbol

end TauCeti
