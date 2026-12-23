/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null
import scripts.DocRoles

set_option doc.verso true

/-!
# Almost-everywhere invariance and dominated convergence for projection-valued integrals

Let $`P` be a projection-valued measure on $`X` acting on a complex Hilbert space $`H`, with
diagonal measures $`\operatorname{diag}(P, \xi)`. The operator integral
{name}`TauCeti.ProjValMeasure.integral` $`(P, f) = \int f \, dP` of a bounded Borel symbol $`f`
satisfies the vector norm identity
{name (full := TauCeti.ProjValMeasure.norm_sq_integral_apply)}`ProjValMeasure.norm_sq_integral_apply`,
$`\|(\int f \, dP)(\xi)\|^2 = \int \|f(x)\|^2 \, d(\operatorname{diag}(P, \xi))(x)`. It identifies
the map $`f \mapsto (\int f \, dP)(\xi)` as an isometry from the symbols, with the $`L^2` norm of
$`\operatorname{diag}(P, \xi)`, into $`H`, and transfers scalar integration theory to the operator
integral:

* the integral only sees the symbol $`P`-almost everywhere, and in fact two symbols have the
  same integral exactly when they agree $`P`-almost everywhere;
* symbols eventually uniformly bounded $`\operatorname{diag}(P, \xi)`-almost everywhere and
  converging $`\operatorname{diag}(P, \xi)`-almost everywhere along a countably generated filter
  have integrals converging at $`\xi` by Lebesgue's dominated convergence theorem.

Strong convergence is the right conclusion here: the indicators of $`(0, 1 / (n + 1))` converge
pointwise to $`0` on $`\mathbb{R}`, but the norm of their integral is $`1` against any
projection-valued measure that charges every such interval.

## Main declarations

* {forward (full := TauCeti.ProjValMeasure.integral_eq_integral_iff)}`ProjValMeasure.integral_eq_integral_iff`:
  $`\int f \, dP = \int g \, dP` iff $`f = g` $`P`-almost everywhere.
* {forward (full := TauCeti.ProjValMeasure.integral_congr_ae)}`ProjValMeasure.integral_congr_ae`:
  symbols equal $`P`-almost everywhere have equal integrals.
* {forward (full := TauCeti.ProjValMeasure.tendsto_integral_apply_filter_of_dominated_convergence)}`ProjValMeasure.tendsto_integral_apply_filter_of_dominated_convergence`:
  eventually bounded $`\operatorname{diag}(P, \xi)`-almost everywhere convergence of symbols along a
  countably generated filter gives convergence of their integrals at $`\xi`.
* {forward (full := TauCeti.ProjValMeasure.tendsto_proj_apply_of_eventually_mem_iff)}`ProjValMeasure.tendsto_proj_apply_of_eventually_mem_iff`,
  {forward (full := TauCeti.ProjValMeasure.tendsto_proj_apply)}`ProjValMeasure.tendsto_proj_apply`,
  {forward (full := TauCeti.ProjValMeasure.tendsto_proj_apply_iUnion_of_monotone)}`ProjValMeasure.tendsto_proj_apply_iUnion_of_monotone`,
  and
  {forward (full := TauCeti.ProjValMeasure.tendsto_proj_norm_le_apply)}`ProjValMeasure.tendsto_proj_norm_le_apply`:
  strong convergence on $`\xi` of spectral projections along families whose membership eventually
  matches a measurable target set $`\operatorname{diag}(P, \xi)`-almost everywhere along a countably
  generated filter, families that eventually contain each point for
  $`\operatorname{diag}(P, \xi)`-almost every point along a countably generated filter, monotone
  families with measurable union along a preorder with countably generated {name}`Filter.atTop`, and
  norm sublevel sets.

## References

* W. Rudin, _Functional Analysis_, 2nd ed., McGraw–Hill, 1991, Theorem 12.21.
* K. Schmüdgen, _Unbounded Self-adjoint Operators on Hilbert Space_, Springer GTM 265, 2012,
  Section 4.2.
-/

public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The integral of {lean}`f` against {lean}`P` vanishes exactly when {lean}`f` vanishes
{lean}`P`-almost everywhere. -/
theorem integral_eq_zero_iff (P : ProjValMeasure X H) (f : BoundedBorelFunction X) :
    P.integral f = 0 ↔ ⇑f =ᶠ[P.ae] 0 := by
  simp only [ContinuousLinearMap.ext_iff, zero_apply, integral_apply_eq_zero_iff, EventuallyEq,
    P.eventually_ae_iff]

/-- Two bounded Borel symbols have the same integral against {lean}`P` exactly when they agree
{lean}`P`-almost everywhere. -/
theorem integral_eq_integral_iff (P : ProjValMeasure X H) (f g : BoundedBorelFunction X) :
    P.integral f = P.integral g ↔ ⇑f =ᶠ[P.ae] g := by
  rw [← sub_eq_zero, ← map_sub, integral_eq_zero_iff, FunLike.coe_sub]
  exact eventuallyEq_iff_sub.symm

/-- Bounded Borel symbols that agree {lean}`P`-almost everywhere have the same integral against
{lean}`P`. -/
theorem integral_congr_ae (P : ProjValMeasure X H) {f g : BoundedBorelFunction X}
    (h : ⇑f =ᶠ[P.ae] g) : P.integral f = P.integral g :=
  (P.integral_eq_integral_iff f g).2 h

/-- *Dominated convergence* for the integral against a projection-valued measure: if bounded Borel
symbols $`F(n)` are eventually bounded by a common constant {lean}`P.diag ξ`-almost everywhere along
a countably generated filter {lean}`l` and converge to {lean}`f` {lean}`P.diag ξ`-almost everywhere
along {lean}`l`, then their integrals at {lean}`ξ` converge to {lean}`P.integral f ξ`. -/
theorem tendsto_integral_apply_filter_of_dominated_convergence
    (P : ProjValMeasure X H) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → BoundedBorelFunction X} {f : BoundedBorelFunction X} {M : ℝ} (ξ : H)
    (h_bound : ∀ᶠ n in l, ∀ᵐ x ∂P.diag ξ, ‖F n x‖ ≤ M)
    (h_lim : ∀ᵐ x ∂P.diag ξ, Tendsto (fun n => F n x) l (𝓝 (f x))) :
    Tendsto (fun n => P.integral (F n) ξ) l (𝓝 (P.integral f ξ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  -- `‖(∫ F n dP - ∫ f dP) ξ‖ ^ 2 = ∫ ‖F n - f‖ ^ 2 d(P.diag ξ)`, which tends to `0` by scalar
  -- dominated convergence with the constant bound `(M + ‖f‖) ^ 2`.
  have hsq : Tendsto (fun n => ‖P.integral (F n) ξ - P.integral f ξ‖ ^ 2) l (𝓝 0) := by
    simp_rw [← sub_apply, ← map_sub, norm_sq_integral_apply,
      _root_.sub_apply]
    simpa using tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun _ => (M + ‖f‖) ^ 2)
      (Eventually.of_forall fun n =>
        (((F n).measurable.sub f.measurable).norm.pow_const 2).aestronglyMeasurable)
      (h_bound.mono fun n hn => by
        filter_upwards [hn] with x hx
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add hx (f.norm_coe_le_norm x))) 2)
      (integrable_const _)
      (h_lim.mono fun x hx => by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx).pow 2)
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- If a family of measurable sets $`B(i)` has membership eventually equivalent to membership in a
measurable set {lean}`A` {lean}`P.diag ξ`-almost everywhere along a countably generated filter
{lean}`l`, then the spectral projections {lean}`fun i => P.proj (B i) (hB i) ξ` converge to
{lean}`P.proj A hA ξ` along {lean}`l`. -/
theorem tendsto_proj_apply_of_eventually_mem_iff (P : ProjValMeasure X H) {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {B : ι → Set X} (hB : ∀ i, MeasurableSet (B i))
    {A : Set X} (hA : MeasurableSet A) (ξ : H)
    (hlim : ∀ᵐ t ∂P.diag ξ, ∀ᶠ i in l, (t ∈ B i ↔ t ∈ A)) :
    Tendsto (fun i => P.proj (B i) (hB i) ξ) l (𝓝 (P.proj A hA ξ)) := by
  let F : ι → BoundedBorelFunction X := fun i => BoundedBorelFunction.indicator (B i) (hB i) 1
  let G : BoundedBorelFunction X := BoundedBorelFunction.indicator A hA 1
  have hG_lim : ∀ᵐ t ∂P.diag ξ, Tendsto (fun i => F i t) l (𝓝 (G t)) := by
    filter_upwards [hlim] with t ht
    simpa only [F, G, BoundedBorelFunction.coe_indicator, FunLike.coe_one,
      Pi.one_def, tendsto_indicator_const_apply_iff_eventually] using ht
  have hlim' : Tendsto (fun i => P.integral (F i) ξ) l (𝓝 (P.integral G ξ)) :=
    P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1) ξ
      (Eventually.of_forall fun i => Eventually.of_forall fun t => by
        by_cases ht : t ∈ B i <;> simp [F, ht])
      hG_lim
  simpa only [F, G, P.integral_indicator] using hlim'

/-- If a family of measurable sets $`B(i)` eventually contains each point for
{lean}`P.diag ξ`-almost every point along a countably generated filter {lean}`l`, then the spectral
projections {lean}`fun i => P.proj (B i) (hB i) ξ` converge to {lean}`ξ` along {lean}`l`. -/
theorem tendsto_proj_apply (P : ProjValMeasure X H) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {B : ι → Set X} (hB : ∀ i, MeasurableSet (B i)) (ξ : H)
    (hcov : ∀ᵐ t ∂P.diag ξ, ∀ᶠ i in l, t ∈ B i) :
    Tendsto (fun i => P.proj (B i) (hB i) ξ) l (𝓝 ξ) := by
  simpa only [P.proj_univ, ContinuousLinearMap.id_apply] using
    P.tendsto_proj_apply_of_eventually_mem_iff hB MeasurableSet.univ ξ
      (hcov.mono fun t ht => ht.mono fun i hi => iff_true_intro hi)

/-- Along a monotone family of measurable sets indexed by a preorder with countably generated
{name}`atTop` whose union is measurable, the spectral projections converge strongly to the
projection of the union. -/
theorem tendsto_proj_apply_iUnion_of_monotone (P : ProjValMeasure X H) {ι : Type*}
    [Preorder ι] [IsCountablyGenerated (atTop : Filter ι)] {f : ι → Set X}
    (hf : ∀ i, MeasurableSet (f i)) (hU : MeasurableSet (⋃ i, f i)) (hmono : Monotone f)
    (ξ : H) :
    Tendsto (fun i => P.proj (f i) (hf i) ξ) atTop (𝓝 (P.proj (⋃ i, f i) hU ξ)) :=
  P.tendsto_proj_apply_of_eventually_mem_iff hf hU ξ
    (Eventually.of_forall fun t =>
      (tendsto_indicator_const_apply_iff_eventually atTop (1 : ℂ) t).1
        ((hmono.tendsto_indicator f (fun _ => (1 : ℂ)) t).mono_right (pure_le_nhds _)))

/-- For a measurable function {lean}`f`, the spectral projections
{lean}`fun M : ℝ => P.proj {t | ‖f t‖ ≤ M}` converge strongly to the identity on {lean}`H` as
$`M \to \infty`. -/
theorem tendsto_proj_norm_le_apply {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (P : ProjValMeasure X H) {f : X → E} (hf : Measurable f) (ξ : H) :
    Tendsto (fun M : ℝ => P.proj {t | ‖f t‖ ≤ M}
      (measurableSet_le hf.norm measurable_const) ξ) atTop (𝓝 ξ) :=
  P.tendsto_proj_apply (fun _ => measurableSet_le hf.norm measurable_const) ξ
    (Eventually.of_forall fun t => eventually_ge_atTop ‖f t‖)

end ProjValMeasure
end TauCeti
