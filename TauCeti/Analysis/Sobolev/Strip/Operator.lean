/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Fredholm.SemiFredholm
public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# First-order operators on $`L^2` jets of the strip and Peetre's argument

A first-order operator $`D \xi = M(\xi, \partial_s \xi, \partial_t \xi)` on sections
$`\xi : \mathbb{R} \times \mathbb{R} \to V` over the strip $`\mathbb{R} \times [0, 1]`, with an
essentially bounded coefficient field $`M` from $`\mathbb{R} \times \mathbb{R}` to the continuous
$`\mathbb{R}`-linear maps from $`V \times V \times V` to $`W`, acts on $`L^2` jets of the strip by
{forward_lean (ns := TauCeti.StripSobolev)}`TauCeti.jetOperator 2 stripMeasure M`, the
operator of {module}`TauCeti.Analysis.Sobolev.JetOperator` for the strip measure. It serves every
Sobolev space built from jets over the strip: the Sobolev space of the strip with boundary
conditions in {module -checked}`TauCeti.Analysis.Sobolev.Strip.Basic` and that of the cylinder
$`\mathbb{R} \times S^1`, whose fundamental domain is the strip, in
{module -checked}`TauCeti.Analysis.Sobolev.Cylinder`. This file proves the steps of Peetre's
argument that hold for any space $`S` of sections with square integrable jets
({name}`TauCeti.StripSobolev.HasLpJets` with exponent $`2`); each geometry supplies its own
semi-Fredholm estimate and its own Rellich theorem.

* The operator acts pointwise on $`L^2` jets ({name}`TauCeti.coeFn_jetOperator`), and on the jet of
  a section $`\xi` it is $`z \mapsto M(z)(\xi(z), \partial_s \xi(z), \partial_t \xi(z))`
  ({forward}`TauCeti.StripSobolev.jetOperator_jetLp_ae_eq`). It depends continuously on its
  coefficient field in $`L^{\infty}` ({name}`TauCeti.continuousOn_jetOperator`).
* *The pointwise step of Peetre's argument.* The semi-Fredholm estimate

  $`\int (\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2) \le C \left(\int \|D \xi\|^2 + \int_{[-T, T] \times [0, 1]} \|\xi\|^2\right)`

  for a single $`C^1` section vanishing for $`|s|` large bounds its jet
  ({forward}`TauCeti.StripSobolev.norm_jetLp_le_of_setIntegral_le`).
* *Peetre's argument.* If restriction to $`[-T, T] \times [0, 1]` is compact on
  $`\operatorname{jetClosure}(2, S)`, such bounds on the jets of the elements of $`S` give
  finite-dimensional kernel and closed range of the realization of $`D` on
  $`\operatorname{jetClosure}(2, S)`
  ({forward}`TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_comp_subtypeL_of_forall_norm_jetLp_le`
  and
  {forward}`TauCeti.StripSobolev.isClosed_range_jetOperator_comp_subtypeL_of_forall_norm_jetLp_le`),
  by {name}`ContinuousLinearMap.finiteDimensional_ker_of_compact_estimate`.
* *An estimate from below.* A global $`L^2` bound $`\int \|\xi\|^2 \le C' \int \|D \xi\|^2` bounds
  the restricted value ({forward}`TauCeti.StripSobolev.norm_restrictValue_jetLp_le`), and then the
  compact error term disappears:
  {forward}`TauCeti.StripSobolev.norm_le_mul_norm_jetOperator_comp_subtypeL_of_forall_norm_jetLp_le`.
* *Families.* Along a family of coefficient fields continuous in $`L^{\infty}` on a preconnected
  set, whose realizations on a complete subspace of $`L^2` jets all have finite-dimensional kernel
  and closed range, Fredholmness and the index are constant once one member is Fredholm
  ({forward}`TauCeti.StripSobolev.isFredholm_and_index_eq_of_isPreconnected`). This is the abstract
  stability {name}`ContinuousOn.isFredholm_of_isPreconnected`, which needs the target $`L^2` space
  to be a Hilbert space, so $`W` is an inner product space there. Convergence in $`L^{\infty}` along
  any filter follows from uniform closeness on the strip
  ({forward}`TauCeti.StripSobolev.tendsto_eLpNorm_sub_of_forall_dist_lt`), and in particular, for a
  real parameter, from a bound $`\operatorname{dist} (M y z) (M x z) \le |y - x| B` on the strip
  ({forward}`TauCeti.StripSobolev.tendsto_eLpNorm_sub_of_dist_le`).

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Appendix B,
  on the semi-Fredholm estimate.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the Fredholm theory of operators
  $`\partial s + J \partial t + S`.
* T. Kato, _Perturbation Theory for Linear Operators_, second edition, Chapter IV, §5.1, on the
  stability of the index.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Operator

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets 2 S]

/-- On the jet of an element {lean}`ξ` of a space of sections with square integrable jets, the
first-order operator of a coefficient field {lean}`M` is
$`z \mapsto M(z)(\xi(z), \partial_s \xi(z), \partial_t \xi(z))`. -/
theorem jetOperator_jetLp_ae_eq {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ stripMeasure)
    (ξ : S) :
    jetOperator 2 stripMeasure M (jetLp 2 S ξ) =ᵐ[stripMeasure]
      fun z ↦ M z (jet (ξ : ℝ × ℝ → V) z) := by
  filter_upwards [coeFn_jetOperator hM (jetLp 2 S ξ), coeFn_jetLp 2 ξ] with z h₁ h₂
  rw [h₁, h₂]

/-- The squared norm of the first-order operator of {lean}`M` on the jet of an element {lean}`ξ` of
a space of sections with square integrable jets is the integral of
$`\|M(\xi, \partial_s \xi, \partial_t \xi)\|^2` over the strip. -/
theorem sq_norm_jetOperator_jetLp {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ stripMeasure) (ξ : S) :
    ‖jetOperator 2 stripMeasure M (jetLp 2 S ξ)‖ ^ 2 =
      ∫ z, ‖M z (jet (ξ : ℝ × ℝ → V) z)‖ ^ 2 ∂stripMeasure := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae ((jetOperator_jetLp_ae_eq hM ξ).mono fun z hz ↦ by simp only [hz])

/-! ### Peetre's argument on a space of sections with square integrable jets

The steps below hold for any space $`S` of sections with square integrable jets: they produce
estimates on $`\operatorname{jetClosure}(2, S)` from estimates on the jets of the elements of $`S`.
The Sobolev spaces of the cylinder and of the strip with boundary conditions are both of the form
$`\operatorname{jetClosure}(2, S)`. -/

/-- If {lean}`a ^ 2 ≤ max C 0 * b ^ 2` with $`0 \le b`, then {lean}`a ≤ √(max C 0) * b`. -/
private theorem le_sqrt_max_mul_of_sq_le {a b C : ℝ} (hb : 0 ≤ b)
    (h : a ^ 2 ≤ max C 0 * b ^ 2) : a ≤ √(max C 0) * b := by
  rw [← Real.sqrt_sq hb, ← Real.sqrt_mul (le_max_right _ _)]
  exact Real.le_sqrt_of_sq_le h

/-- The squared $`L^2` norm of the jet of a $`C^1` element of {lean}`S` vanishing for $`|s| \ge R`
is at most its $`W^{1,2}` energy over $`[-R, R] \times [0, 1]`. -/
theorem sq_norm_jetLp_le_setIntegral {ξ : S} (hξ : ContDiff ℝ 1 (ξ : ℝ × ℝ → V))
    {R : ℝ} (hR : ∀ s t, R ≤ |s| → (ξ : ℝ × ℝ → V) (s, t) = 0) :
    ‖jetLp 2 S ξ‖ ^ 2 ≤ ∫ z in Icc (-R) R ×ˢ Icc (0 : ℝ) 1,
      (‖fderiv ℝ (ξ : ℝ × ℝ → V) z (1, 0)‖ ^ 2 + ‖fderiv ℝ (ξ : ℝ × ℝ → V) z (0, 1)‖ ^ 2 +
        ‖(ξ : ℝ × ℝ → V) z‖ ^ 2) :=
  (sq_norm_jetLp_le_integral ξ hξ).trans_eq (integral_strip_eq_setIntegral_of_jet_eq_zero hR
    fun _ ↦ norm_partialDeriv_sq_add_norm_sq_eq_zero_of_jet_eq_zero)

/-- *The pointwise step of Peetre's argument.* Let {lean}`ξ` be a $`C^1` element of a space
{lean}`S` of sections with square integrable jets, vanishing for $`|s| \ge R`, and suppose that the
first-order operator $`D \xi = M(\xi, \partial_s \xi, \partial_t \xi)` satisfies the semi-Fredholm
estimate

$`\int (\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2) \le C \left(\int \|D \xi\|^2 + \int_{[-T, T] \times [0, 1]} \|\xi\|^2\right)`

for {lean}`ξ`, the first two integrals over $`[-R, R] \times [0, 1]`. Then the jet $`f` of {lean}`ξ`
satisfies $`\|f\| \le \sqrt{C} (\|D f\| + \|f|_{[-T, T] \times [0, 1]}\|)`. -/
theorem norm_jetLp_le_of_setIntegral_le {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ stripMeasure) {C T R : ℝ} {ξ : S} (hξ : ContDiff ℝ 1 (ξ : ℝ × ℝ → V))
    (hR : ∀ s t, R ≤ |s| → (ξ : ℝ × ℝ → V) (s, t) = 0)
    (hest : ∫ z in Icc (-R) R ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ (ξ : ℝ × ℝ → V) z (1, 0)‖ ^ 2 +
        ‖fderiv ℝ (ξ : ℝ × ℝ → V) z (0, 1)‖ ^ 2 + ‖(ξ : ℝ × ℝ → V) z‖ ^ 2) ≤
      C * ((∫ z in Icc (-R) R ×ˢ Icc (0 : ℝ) 1, ‖M z (jet (ξ : ℝ × ℝ → V) z)‖ ^ 2) +
        ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖(ξ : ℝ × ℝ → V) z‖ ^ 2)) :
    ‖jetLp 2 S ξ‖ ≤
      √(max C 0) *
        (‖jetOperator 2 stripMeasure M (jetLp 2 S ξ)‖ + ‖restrictValue 2 T (jetLp 2 S ξ)‖) := by
  set x := ‖jetOperator 2 stripMeasure M (jetLp 2 S ξ)‖
  set y := ‖restrictValue 2 T (jetLp 2 S ξ)‖
  -- The squared norms of the two terms of the estimate as integrals.
  have hx : x ^ 2 = ∫ z in Icc (-R) R ×ˢ Icc (0 : ℝ) 1, ‖M z (jet (ξ : ℝ × ℝ → V) z)‖ ^ 2 := by
    rw [sq_norm_jetOperator_jetLp hM]
    exact integral_strip_eq_setIntegral_of_jet_eq_zero hR fun z hz ↦ by simp [hz]
  have hy : y ^ 2 = ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖(ξ : ℝ × ℝ → V) z‖ ^ 2 :=
    sq_norm_restrictValue_jetLp T ξ
  rw [← hx, ← hy] at hest
  refine le_sqrt_max_mul_of_sq_le (by positivity) ?_
  calc ‖jetLp 2 S ξ‖ ^ 2 ≤ C * (x ^ 2 + y ^ 2) := (sq_norm_jetLp_le_setIntegral hξ hR).trans hest
    _ ≤ max C 0 * (x ^ 2 + y ^ 2) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (x + y) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        nlinarith [norm_nonneg (jetOperator 2 stripMeasure M (jetLp 2 S ξ)),
          norm_nonneg (restrictValue 2 T (jetLp 2 S ξ))]

/-- An $`L^2` bound $`\int \|\xi\|^2 \le C' \int \|D \xi\|^2` over the strip, for a continuous
element {lean}`ξ` of a space {lean}`S` of sections with square integrable jets vanishing for
$`|s| \ge R`, bounds the restricted value of the jet of {lean}`ξ` by $`\sqrt{C}' \|D \xi\|`. -/
theorem norm_restrictValue_jetLp_le {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ stripMeasure) {C' : ℝ} (T : ℝ) {ξ : S} (hξ : Continuous (ξ : ℝ × ℝ → V))
    {R : ℝ} (hR : ∀ s t, R ≤ |s| → (ξ : ℝ × ℝ → V) (s, t) = 0)
    (hL2 : ∫ z, ‖(ξ : ℝ × ℝ → V) z‖ ^ 2 ∂stripMeasure ≤
      C' * ∫ z, ‖M z (jet (ξ : ℝ × ℝ → V) z)‖ ^ 2 ∂stripMeasure) :
    ‖restrictValue 2 T (jetLp 2 S ξ)‖ ≤
      √(max C' 0) * ‖jetOperator 2 stripMeasure M (jetLp 2 S ξ)‖ := by
  have hint := integrable_norm_sq_of_continuous hξ hR
  have hsub : ∫ z in Icc (-T) T ×ˢ Icc (0 : ℝ) 1, ‖(ξ : ℝ × ℝ → V) z‖ ^ 2 ≤
      ∫ z, ‖(ξ : ℝ × ℝ → V) z‖ ^ 2 ∂stripMeasure :=
    setIntegral_mono_set hint (Eventually.of_forall fun z ↦ by positivity)
      (Eventually.of_forall (prod_mono (subset_univ _) subset_rfl))
  refine le_sqrt_max_mul_of_sq_le (norm_nonneg _) ?_
  rw [sq_norm_restrictValue_jetLp, sq_norm_jetOperator_jetLp hM]
  refine hsub.trans (hL2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_))
  exact integral_nonneg fun z ↦ by positivity

/-- A bound $`\|f\| \le c (\|D f\| + \|f|_{[-T, T] \times [0, 1]}\|)` on the jets $`f` of the
elements of {lean}`S` extends to {lean}`jetClosure 2 S`, with the restricted value as a compact
error term. -/
private theorem norm_le_of_forall_norm_jetLp_le {M : ℝ × ℝ → V × V × V →L[ℝ] W} {c T : ℝ}
    (hest : ∀ ξ : S, ‖jetLp 2 S ξ‖ ≤
      c * (‖jetOperator 2 stripMeasure M (jetLp 2 S ξ)‖ + ‖restrictValue 2 T (jetLp 2 S ξ)‖))
    (x : jetClosure 2 S) :
    ‖x‖ ≤ c * ‖(jetOperator 2 stripMeasure M).comp (jetClosure 2 S).subtypeL x‖ +
      ‖(c • (restrictValue 2 T).comp (jetClosure 2 S).subtypeL) x‖ := by
  -- The estimate is a closed condition, and it holds on the jets of the elements of `S`.
  have hx := jetClosure_subset_of_isClosed
    (s := {f | ‖f‖ ≤ c * (‖jetOperator 2 stripMeasure M f‖ + ‖restrictValue 2 T f‖)})
    (isClosed_le continuous_norm (by fun_prop)) (by rintro _ ⟨ξ, rfl⟩; exact hest ξ) x.property
  simp only [mem_ofPred_eq] at hx
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, smul_apply, norm_smul,
    Real.norm_eq_abs, ← Submodule.norm_coe]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self c)
    (norm_nonneg (restrictValue 2 T (x : Lp (V × V × V) 2 stripMeasure)))]

/-- *Peetre's argument: finite-dimensional kernel.* Let {lean}`S` be a space of sections with square
integrable jets such that restriction to $`[-T, T] \times [0, 1]` is a compact operator on
{lean}`jetClosure 2 S`, as Rellich's theorem gives for the Sobolev spaces of the cylinder and the
strip. If the first-order operator $`D` of {lean}`M` satisfies
$`\|f\| \le c (\|D f\| + \|f|_{[-T, T] \times [0, 1]}\|)` on the jets $`f` of the elements of
{lean}`S`, then its realization on {lean}`jetClosure 2 S` has finite-dimensional kernel. -/
theorem finiteDimensional_ker_jetOperator_comp_subtypeL_of_forall_norm_jetLp_le
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} {c T : ℝ}
    (hK : IsCompactOperator ((restrictValue (V := V) 2 T).comp (jetClosure 2 S).subtypeL))
    (hest : ∀ ξ : S, ‖jetLp 2 S ξ‖ ≤
      c * (‖jetOperator 2 stripMeasure M (jetLp 2 S ξ)‖ + ‖restrictValue 2 T (jetLp 2 S ξ)‖)) :
    FiniteDimensional ℝ ((jetOperator 2 stripMeasure M).comp (jetClosure 2 S).subtypeL).ker :=
  ContinuousLinearMap.finiteDimensional_ker_of_compact_estimate _ (hK.smul c)
    (norm_le_of_forall_norm_jetLp_le hest)

/-- *Peetre's argument: closed range.* Under the hypotheses of
{name}`TauCeti.StripSobolev.finiteDimensional_ker_jetOperator_comp_subtypeL_of_forall_norm_jetLp_le`,
the realization on {lean}`jetClosure 2 S` of the first-order operator $`D` of {lean}`M` has closed
range. -/
theorem isClosed_range_jetOperator_comp_subtypeL_of_forall_norm_jetLp_le [CompleteSpace V]
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} {c T : ℝ}
    (hK : IsCompactOperator ((restrictValue (V := V) 2 T).comp (jetClosure 2 S).subtypeL))
    (hest : ∀ ξ : S, ‖jetLp 2 S ξ‖ ≤
      c * (‖jetOperator 2 stripMeasure M (jetLp 2 S ξ)‖ + ‖restrictValue 2 T (jetLp 2 S ξ)‖)) :
    IsClosed (((jetOperator 2 stripMeasure M).comp (jetClosure 2 S).subtypeL).range :
      Set (Lp W 2 stripMeasure)) :=
  ContinuousLinearMap.isClosed_range_of_compact_estimate _ (hK.smul c)
    (norm_le_of_forall_norm_jetLp_le hest)

/-- *An estimate from below on {lean}`jetClosure 2 S`.* Suppose that the first-order operator $`D`
of {lean}`M` satisfies $`\|f\| \le c (\|D f\| + \|f|_{[-T, T] \times [0, 1]}\|)` with $`0 \le c`,
and that it bounds the restricted value, $`\|f|_{[-T, T] \times [0, 1]}\| \le c' \|D f\|`, on the
jets $`f` of the elements of {lean}`S`. Then $`\|x\| \le c (1 + c') \|D x\|` for every {lean}`x` in
{lean}`jetClosure 2 S`. -/
theorem norm_le_mul_norm_jetOperator_comp_subtypeL_of_forall_norm_jetLp_le
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} {c c' T : ℝ} (hc : 0 ≤ c)
    (hest : ∀ ξ : S, ‖jetLp 2 S ξ‖ ≤
      c * (‖jetOperator 2 stripMeasure M (jetLp 2 S ξ)‖ + ‖restrictValue 2 T (jetLp 2 S ξ)‖))
    (hL2 : ∀ ξ : S,
      ‖restrictValue 2 T (jetLp 2 S ξ)‖ ≤ c' * ‖jetOperator 2 stripMeasure M (jetLp 2 S ξ)‖)
    (x : jetClosure 2 S) :
    ‖x‖ ≤ c * (1 + c') * ‖(jetOperator 2 stripMeasure M).comp (jetClosure 2 S).subtypeL x‖ := by
  -- The estimate is a closed condition, and it holds on the jets of the elements of `S`.
  refine jetClosure_subset_of_isClosed
    (s := {f | ‖f‖ ≤ c * (1 + c') * ‖jetOperator 2 stripMeasure M f‖})
    (isClosed_le continuous_norm (by fun_prop)) ?_ x.property
  rintro _ ⟨ξ, rfl⟩
  set d := ‖jetOperator 2 stripMeasure M (jetLp 2 S ξ)‖
  calc ‖jetLp 2 S ξ‖ ≤ c * (d + ‖restrictValue 2 T (jetLp 2 S ξ)‖) := hest ξ
    _ ≤ c * (d + c' * d) := by
        gcongr; exact hL2 ξ
    _ = c * (1 + c') * d := by ring

end Operator

/-- *Continuity in $`L^{\infty}` from uniform closeness on the strip.* Along a filter {lean}`l`, a
family of fields $`M \mu` on $`\mathbb{R} \times \mathbb{R}` that eventually become uniformly close
to {lean}`M x` on the strip $`\mathbb{R} \times [0, 1]`, with $`M \mu - M x` eventually a.e.
strongly measurable, tends to {lean}`M x` in $`L^{\infty}` of the strip. -/
theorem tendsto_eLpNorm_sub_of_forall_dist_lt {X E : Type*} [NormedAddCommGroup E]
    {M : X → ℝ × ℝ → E} {l : Filter X} {x : X}
    (hM : ∀ᶠ μ in l, AEStronglyMeasurable (M μ - M x) stripMeasure)
    (h : ∀ r > 0, ∀ᶠ μ in l, ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → dist (M μ z) (M x z) < r) :
    Tendsto (fun μ ↦ eLpNorm (M μ - M x) ∞ stripMeasure) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  filter_upwards [hM, h r (ENNReal.ofReal_pos.1 hr)] with μ hmeas hμ
  refine le_trans ?_ hrε.le
  rw [eLpNorm_exponent_top hmeas]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
  rw [Pi.sub_apply, ← dist_eq_norm]
  exact (hμ z hz.2).le

/-- *Continuity in $`L^{\infty}` from a Lipschitz bound on the strip.* A family of fields $`M(y)` on
$`\mathbb{R} \times \mathbb{R}`, indexed by a real parameter, with
$`\operatorname{dist} (M y z) (M x z) \le |y - x| B` on the strip $`\mathbb{R} \times [0, 1]` and
each $`M(y) - M(x)` a.e. strongly measurable, tends to {lean}`M x` in $`L^{\infty}` of the strip as
$`y \to x` within any set {lean}`s`. -/
theorem tendsto_eLpNorm_sub_of_dist_le {E : Type*} [NormedAddCommGroup E]
    {M : ℝ → ℝ × ℝ → E} {x B : ℝ} {s : Set ℝ}
    (hM : ∀ y, AEStronglyMeasurable (M y - M x) stripMeasure)
    (h : ∀ y (z : ℝ × ℝ), z.2 ∈ Icc (0 : ℝ) 1 → dist (M y z) (M x z) ≤ |y - x| * B) :
    Tendsto (fun y ↦ eLpNorm (M y - M x) ∞ stripMeasure) (𝓝[s] x) (𝓝 0) := by
  have hc : Continuous fun y : ℝ ↦ |y - x| * B := by fun_prop
  refine tendsto_eLpNorm_sub_of_forall_dist_lt (Eventually.of_forall hM) fun r hr ↦ ?_
  filter_upwards [nhdsWithin_le_nhds ((hc.tendsto' x 0 (by simp)).eventually (Iio_mem_nhds hr))]
    with y hy z hz
  exact (h y z hz).trans_lt hy

section Family

variable {X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [TopologicalSpace X]

/-- *Fredholmness and the index along families of first-order operators.* Let {lean}`M x` be
essentially bounded coefficient fields on the strip, depending continuously on {lean}`x` in
$`L^{\infty}` on a preconnected set {lean}`s`, and let {lean}`H` be a complete subspace of $`L^2`
jets, such as the Sobolev space of the cylinder or of the strip with boundary conditions. If the
realizations of the first-order operators $`D_x \xi = M(x)(\xi, \partial_s \xi, \partial_t \xi)` on
{lean}`H` all have finite-dimensional kernel and closed range, and $`D_{x_0}` is Fredholm for one
$`x_0 \in s`, then every $`D_x` with $`x \in s` is Fredholm, with the same index. -/
theorem isFredholm_and_index_eq_of_isPreconnected
    {H : Submodule ℝ (Lp (V × V × V) 2 stripMeasure)} [CompleteSpace H] {s : Set X}
    (hs : IsPreconnected s) {M : X → ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : ∀ x ∈ s, MemLp (M x) ∞ stripMeasure)
    (hcont : ∀ x ∈ s, Tendsto (fun y ↦ eLpNorm (M y - M x) ∞ stripMeasure) (𝓝[s] x) (𝓝 0))
    (hker : ∀ x ∈ s, FiniteDimensional ℝ ((jetOperator 2 stripMeasure (M x)).comp H.subtypeL).ker)
    (hrange : ∀ x ∈ s, IsClosed (((jetOperator 2 stripMeasure (M x)).comp H.subtypeL).range :
      Set (Lp W 2 stripMeasure)))
    {x₀ x : X} (hx₀ : x₀ ∈ s) (hx : x ∈ s)
    (h₀ : ((jetOperator 2 stripMeasure (M x₀)).comp H.subtypeL).IsFredholm) :
    ((jetOperator 2 stripMeasure (M x)).comp H.subtypeL).IsFredholm ∧
      ((jetOperator 2 stripMeasure (M x)).comp H.subtypeL).index =
        ((jetOperator 2 stripMeasure (M x₀)).comp H.subtypeL).index := by
  have hT : ContinuousOn (fun y ↦ (jetOperator 2 stripMeasure (M y)).comp H.subtypeL) s :=
    (continuousOn_jetOperator hM hcont).clm_comp continuousOn_const
  have hF : ∀ y ∈ s, ((jetOperator 2 stripMeasure (M y)).comp H.subtypeL).IsFredholm := fun y hy ↦
    hT.isFredholm_of_isPreconnected hker hrange hs hx₀ h₀ hy
  exact ⟨hF x hx, ContinuousOn.index_eq_of_isPreconnected hT hF hs hx hx₀⟩

end Family

end TauCeti.StripSobolev
