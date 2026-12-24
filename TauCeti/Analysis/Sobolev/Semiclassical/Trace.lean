/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Semiclassical.Mixed
public import TauCeti.Analysis.Sobolev.Semiclassical.UniformlyLocal.Basic
public import TauCeti.Analysis.Sobolev.Semiclassical.UniformlyLocal.Mixed
public import TauCeti.Analysis.Sobolev.Trace.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.BumpFunction.Translates
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Traces of semiclassical Sobolev norms on hyperplanes

Let $`E` be a finite-dimensional real inner product space of dimension $`n`, so that
$`\mathbb{R} \times E`, with the Euclidean norm of {forward_lean}`WithLp 2 (ℝ × E)`, has dimension
$`n + 1`, and let $`h > 0` be a length scale. Restricting a function $`u` on $`\mathbb{R} \times E`
to the hyperplane $`\{a\} \times E` loses one derivative and no power of $`h` in the semiclassical
Sobolev norms $`\|\cdot\|_{k,h}` ({name}`TauCeti.semiclassicalSobolevNorm`): for $`u` compactly
supported of class $`C^{k+1}`,

$`\|u(a, \cdot)\|_{k,h} \le 2 \|u\|_{k+1,h}`

({forward}`TauCeti.semiclassicalSobolevNorm_hyperplane_le`), where the left side is the norm on
$`E`, against the volume normalized by $`h^{-n}`, and the right side the norm on
$`\mathbb{R} \times E`, against the volume normalized by $`h^{-(n+1)}`. The constant is independent
of $`h`, $`a` and $`u`.

The unscaled estimate at $`h = 1` is the sum over the orders $`i \le k` of the flat trace
inequalities $`\|D^i(u(a, \cdot))\|_2 \le \|D^i u\|_2 + \|D^{i+1} u\|_2`
({name}`TauCeti.lpNorm_iteratedFDeriv_hyperplane_le`); each order of $`u` through $`k + 1` occurs at
most twice. The semiclassical norm at scale $`h` is the unscaled norm of the dilation
$`u (h \cdot \cdot)` ({name}`TauCeti.semiclassicalSobolevNorm_eq_comp_smul`), and the restriction of
$`u` to $`\{a\} \times E`, dilated by $`h`, is the restriction of $`u (h \cdot \cdot)` to
$`\{a / h\} \times E`. The two normalizations $`h^{-n}` and $`h^{-(n+1)}` of the volume are exactly
what makes the estimate uniform: a function concentrated at scale $`h` near the hyperplane has
comparable norms on both sides.

The same holds for the uniformly local norms $`\|\cdot\|_{k,h,\eta}`
({name}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm`), with the cutoff $`\eta` restricted to
$`\{0\} \times E`. Localizing the trace about a centre $`x \in E` is tracing the localization of
$`u` about $`(a, x)`, because $`h^{-1} \cdot ((a, y) - (a, x)) = (0, h^{-1} \cdot (y - x))`
({forward}`TauCeti.semiclassicalSobolevNorm_localization_hyperplane_le`). Hence, when the
localizations of $`f` at order $`k + 1` are bounded, so are those of its trace at order $`k`
({forward}`TauCeti.bddAbove_semiclassicalSobolevNorm_localization_hyperplane`), and

$`\|f(a, \cdot)\|_{k,h,\eta(0, \cdot)} \le 2 \|f\|_{k+1,h,\eta}`

({forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm_hyperplane_le`), with no compact support
needed for $`f`.

The mixed norms $`\|\cdot\|_{j,h,V}` of a tube ({name}`Submodule.mixedSemiclassicalSobolevNorm`),
which weight derivatives along a normal subspace $`V` by $`h` and leave the horizontal ones
unscaled, have the same trace estimate. Take a subspace $`p` of $`\mathbb{R}`, so that the normal
subspace of the tube $`\mathbb{R} \times E` is the product $`p \times V`, the subspace
{forward_lean}`fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : Submodule ℝ ℝ) (V : Submodule ℝ E) ↦ (p.prod V).comap (WithLp.linearEquiv 2 ℝ (ℝ × E)).toLinearMap`
of {forward_lean}`WithLp 2 (ℝ × E)`: the coordinate cut by the hyperplane $`\{a\} \times E` is
normal for $`p = \top` and horizontal for $`p = \bot`. For $`u` compactly supported of class
$`C^{j+1}`,

$`\|u(a, \cdot)\|_{j,h,V} \le (j + 1) 2^{j+2} \|u\|_{j+1,h,p\times V}`

({forward}`Submodule.mixedSemiclassicalSobolevNorm_hyperplane_le`), uniformly in $`h`. The normal
dilation along $`p \times V` dilates each factor ({name}`Submodule.normalDilation_comap_prod`), so
dilating the restriction normally along $`V` restricts the normally dilated $`u` to the hyperplane
$`\{b\} \times E` with $`a = \operatorname{normalDilation}(p, h, b)`. The mixed norm at scale $`h`
is equivalent to the unscaled Sobolev norm of the normally dilated field, and the trace estimate at
scale one applies to that field.

The uniformly local mixed norms $`\|\cdot\|_{j,h,V,\eta}`
({name}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm`), which measure a field on every box
of normal size comparable to $`h` and horizontal size comparable to one, have the same trace
estimate, with the cutoff $`\eta` restricted to $`\{0\} \times E`. The normal dilation $`N` along
$`p \times V` fixes the hyperplane coordinate of a difference $`(a, y) - (a, x) = (0, y - x)`, so
$`N_{h^{-1}} ((a, y) - (a, x)) = (0, N_{h^{-1}} (y - x))`, and localizing the trace about $`x \in E`
is tracing the localization of $`f` about $`(a, x)`
({forward}`Submodule.mixedSemiclassicalSobolevNorm_localization_hyperplane_le`). Hence, when the
localizations of $`f` at order $`j + 1` are bounded, so are those of its trace at order $`j`
({forward}`Submodule.bddAbove_mixedSemiclassicalSobolevNorm_localization_hyperplane`), and

$`\|f(a, \cdot)\|_{j,h,V,\eta(0, \cdot)} \le (j + 1) 2^{j+2} \|f\|_{j+1,h,p\times V,\eta}`

({forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_hyperplane_le`), uniformly in $`h`,
with no compact support needed for $`f`.

These are the trace estimates for the semiclassical, uniformly local and mixed norms in which
Taubes measures the fields near a pseudoholomorphic curve, at the scale $`h = (2r)^{-1/2}`.

## Main results

* {forward}`TauCeti.semiclassicalSobolevNorm_hyperplane_le`: the trace estimate for the
  semiclassical norms, uniformly in $`h`.
* {forward}`TauCeti.semiclassicalSobolevNorm_localization_hyperplane_le`: centre by centre, the
  localization of the trace about $`x` is bounded by twice the $`(k + 1)`-norm of the localization
  of $`f` about $`(a, x)`.
* {forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm_hyperplane_le`: the trace estimate for
  the uniformly local norms.
* {forward}`Submodule.mixedSemiclassicalSobolevNorm_hyperplane_le`: the trace estimate for the mixed
  norms of a tube, uniformly in $`h`, across a normal or a horizontal coordinate.
* {forward}`Submodule.mixedSemiclassicalSobolevNorm_hyperplane_le_map_inrL2`,
  {forward}`Submodule.mixedSemiclassicalSobolevNorm_hyperplane_le_comap_sndₗ`: the tangent and
  normal cases with the normal subspaces expressed through the coordinate embedding and projection.
* {forward}`Submodule.mixedSemiclassicalSobolevNorm_localization_hyperplane_le`: centre by centre,
  the localization of the trace about $`x` is bounded by the $`(j + 1)`-norm of the localization of
  $`f` about $`(a, x)`.
* {forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_hyperplane_le`: the trace estimate
  for the uniformly local mixed norms of a tube, uniformly in $`h`, with its tangent and normal
  cases {forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_hyperplane_le_map_inrL2` and
  {forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_hyperplane_le_comap_sndₗ`.

## References

* M. Zworski, _Semiclassical Analysis_, Graduate Studies in Mathematics 138, American
  Mathematical Society, 2012 (semiclassical Sobolev spaces).
* L. C. Evans, _Partial Differential Equations_, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §5.5 (traces).
* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

namespace TauCeti

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {h : ℝ}

/-- The trace estimate at scale one: for {lean}`u` compactly supported of class $`C^{k+1}` on
$`\mathbb{R} \times E`, $`\|u(a, \cdot)\|_{k,1} \le 2 \|u\|_{k+1,1}`. -/
private theorem semiclassicalSobolevNorm_one_hyperplane_le {u : WithLp 2 (ℝ × E) → F}
    (hu : ContDiff ℝ (k + 1) u) (hsupp : HasCompactSupport u) (a : ℝ) :
    semiclassicalSobolevNorm k 1 (fun y : E ↦ u (WithLp.toLp 2 (a, y))) ≤
      2 * semiclassicalSobolevNorm (k + 1) 1 u := by
  simp only [semiclassicalSobolevNorm_one]
  refine (Finset.sum_le_sum fun i hi ↦ lpNorm_iteratedFDeriv_hyperplane_le
    (hu.of_le (by norm_cast; simpa using Finset.mem_range.1 hi)) hsupp a).trans ?_
  -- Each order through `k + 1` occurs at most twice in the sum of the trace inequalities.
  rw [Finset.sum_add_distrib, two_mul]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
    fun _ _ _ ↦ lpNorm_nonneg) ?_
  rw [Finset.sum_range_succ' (fun i ↦ lpNorm (iteratedFDeriv ℝ i u) 2 volume)]
  exact le_add_of_nonneg_right lpNorm_nonneg

/-- *The trace estimate for the semiclassical norms, uniformly in the scale.* For $`h > 0` and
{lean}`u` compactly supported of class $`C^{k+1}` on $`\mathbb{R} \times E`, the restriction of
{lean}`u` to the hyperplane $`\{a\} \times E` satisfies
$`\|u(a, \cdot)\|_{k,h} \le 2 \|u\|_{k+1,h}`. -/
theorem semiclassicalSobolevNorm_hyperplane_le {u : WithLp 2 (ℝ × E) → F}
    (hu : ContDiff ℝ (k + 1) u) (hsupp : HasCompactSupport u) (hh : 0 < h) (a : ℝ) :
    semiclassicalSobolevNorm k h (fun y : E ↦ u (WithLp.toLp 2 (a, y))) ≤
      2 * semiclassicalSobolevNorm (k + 1) h u := by
  have hres : ContDiff ℝ k fun y : E ↦ u (WithLp.toLp 2 (a, y)) :=
    (hu.of_le (by norm_cast; omega)).comp
      (WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
  -- Dilating the restriction to `{a} × E` by `h` restricts the dilation to `{a / h} × E`.
  have hdil : (fun y : E ↦ u (WithLp.toLp 2 (a, h • y))) =
      fun y ↦ u (h • WithLp.toLp 2 (a / h, y)) := by
    ext y
    rw [← WithLp.toLp_smul, Prod.smul_mk, smul_eq_mul, mul_div_cancel₀ a hh.ne']
  rw [semiclassicalSobolevNorm_eq_comp_smul hres hh, semiclassicalSobolevNorm_eq_comp_smul hu hh,
    hdil]
  exact semiclassicalSobolevNorm_one_hyperplane_le (hu.comp (contDiff_const_smul h))
    (hsupp.comp_smul hh.ne') (a / h)

variable {η : WithLp 2 (ℝ × E) → ℝ} {f : WithLp 2 (ℝ × E) → F}

/-- *The trace of a localization.* For $`h > 0` and {lean}`η`, {lean}`f` of class $`C^{k+1}` on
$`\mathbb{R} \times E` with {lean}`η` compactly supported, the localization about $`x \in E` of the
restriction of {lean}`f` to $`\{a\} \times E`, by the cutoff {lean}`η` restricted to
$`\{0\} \times E`, is the restriction of the localization of {lean}`f` about $`(a, x)`. Its norm
$`\|\cdot\|_{k,h}` is therefore at most twice the norm $`\|\cdot\|_{k+1,h}` of that localization. -/
theorem semiclassicalSobolevNorm_localization_hyperplane_le (hη : ContDiff ℝ (k + 1) η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ (k + 1) f) (hh : 0 < h) (a : ℝ) (x : E) :
    semiclassicalSobolevNorm k h
        (fun y : E ↦ η (WithLp.toLp 2 (0, h⁻¹ • (y - x))) • f (WithLp.toLp 2 (a, y))) ≤
      2 * semiclassicalSobolevNorm (k + 1) h
        fun z ↦ η (h⁻¹ • (z - WithLp.toLp 2 (a, x))) • f z := by
  have hloc : (fun y : E ↦ η (WithLp.toLp 2 (0, h⁻¹ • (y - x))) • f (WithLp.toLp 2 (a, y))) =
      fun y ↦
        η (h⁻¹ • (WithLp.toLp 2 (a, y) - WithLp.toLp 2 (a, x))) • f (WithLp.toLp 2 (a, y)) := by
    ext y
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero]
  rw [hloc]
  exact semiclassicalSobolevNorm_hyperplane_le ((hη.comp_inv_smul_sub h _).smul hf)
    (hηc.comp_inv_smul_sub hh.ne' _).smul_right hh a

/-- When the localizations of {lean}`f` at order $`k + 1` are bounded above, so are the
localizations at order {lean}`k` of its restriction to the hyperplane $`\{a\} \times E`, by the
cutoff {lean}`η` restricted to $`\{0\} \times E`. -/
theorem bddAbove_semiclassicalSobolevNorm_localization_hyperplane (hη : ContDiff ℝ (k + 1) η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ (k + 1) f) (hh : 0 < h)
    (hb : BddAbove (range fun x ↦
      semiclassicalSobolevNorm (k + 1) h fun y ↦ η (h⁻¹ • (y - x)) • f y)) (a : ℝ) :
    BddAbove (range fun x : E ↦ semiclassicalSobolevNorm k h
      fun y ↦ η (WithLp.toLp 2 (0, h⁻¹ • (y - x))) • f (WithLp.toLp 2 (a, y))) := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨2 * M, forall_mem_range.2 fun x ↦ ?_⟩
  exact (semiclassicalSobolevNorm_localization_hyperplane_le hη hηc hf hh a x).trans
    (mul_le_mul_of_nonneg_left (hM (mem_range_self _)) zero_le_two)

/-- *The trace estimate for the uniformly local norms, uniformly in the scale.* For $`h > 0`, a
compactly supported cutoff {lean}`η` of class $`C^{k+1}` on $`\mathbb{R} \times E` and {lean}`f` of
class $`C^{k+1}` whose localizations at order $`k + 1` are bounded above, the restriction of
{lean}`f` to the hyperplane $`\{a\} \times E` satisfies
$`\|f(a, \cdot)\|_{k,h,\eta(0, \cdot)} \le 2 \|f\|_{k+1,h,\eta}`. -/
theorem uniformlyLocalSemiclassicalSobolevNorm_hyperplane_le (hη : ContDiff ℝ (k + 1) η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ (k + 1) f) (hh : 0 < h)
    (hb : BddAbove (range fun x ↦
      semiclassicalSobolevNorm (k + 1) h fun y ↦ η (h⁻¹ • (y - x)) • f y)) (a : ℝ) :
    uniformlyLocalSemiclassicalSobolevNorm k h (fun y : E ↦ η (WithLp.toLp 2 (0, y)))
        (fun y ↦ f (WithLp.toLp 2 (a, y))) ≤
      2 * uniformlyLocalSemiclassicalSobolevNorm (k + 1) h η f :=
  uniformlyLocalSemiclassicalSobolevNorm_le fun x ↦
    (semiclassicalSobolevNorm_localization_hyperplane_le hη hηc hf hh a x).trans
      (mul_le_mul_of_nonneg_left
        (semiclassicalSobolevNorm_le_uniformlyLocalSemiclassicalSobolevNorm hb _) zero_le_two)

end TauCeti

/-! ### Traces of the mixed norms -/

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : Submodule ℝ E) (p : Submodule ℝ ℝ) {j : ℕ} {h : ℝ} {u : WithLp 2 (ℝ × E) → F}

/-- *The trace estimate for the mixed norms, uniformly in the scale.* Let {lean}`V` be a subspace of
{lean}`E` and {lean}`p` a subspace of $`\mathbb{R}`, so that $`p \times V` is the normal subspace of
the tube $`\mathbb{R} \times E`: the coordinate cut by the hyperplane is normal for $`p = \top` and
horizontal for $`p = \bot`. For $`h > 0` and {lean}`u` compactly supported of class $`C^{j+1}` on
$`\mathbb{R} \times E`, the restriction of {lean}`u` to the hyperplane $`\{a\} \times E` satisfies
$`\|u(a, \cdot)\|_{j,h,V} \le (j + 1) 2^{j+2} \|u\|_{j+1,h,p\times V}`. -/
theorem mixedSemiclassicalSobolevNorm_hyperplane_le (hu : ContDiff ℝ (j + 1) u)
    (hsupp : HasCompactSupport u) (hh : 0 < h) (a : ℝ) :
    V.mixedSemiclassicalSobolevNorm j h (fun y : E ↦ u (WithLp.toLp 2 (a, y))) ≤
      (j + 1) * 2 ^ (j + 2) *
        mixedSemiclassicalSobolevNorm
          ((p.prod V).comap (WithLp.linearEquiv 2 ℝ (ℝ × E)).toLinearMap) (j + 1) h u := by
  set W := (p.prod V).comap (WithLp.linearEquiv 2 ℝ (ℝ × E)).toLinearMap
  set U := u ∘ W.normalDilation h
  set b := p.normalDilation h⁻¹ a
  have hU : ContDiff ℝ (j + 1) U := hu.comp (W.normalDilation h).contDiff
  have hUc : HasCompactSupport U := by
    have he := (W.normalDilationEquiv hh.ne').toHomeomorph.isClosedEmbedding
    rw [ContinuousLinearEquiv.coe_toHomeomorph, coeFn_normalDilationEquiv] at he
    exact hsupp.comp_isClosedEmbedding he
  have hb : p.normalDilation h b = a := p.normalDilation_normalDilation_inv hh.ne' a
  -- Dilating the restriction normally along `V` restricts the dilation of `u` to `{b} × E`.
  have hdil : (fun y : E ↦ u (WithLp.toLp 2 (a, y))) ∘ V.normalDilation h =
      fun y ↦ U (WithLp.toLp 2 (b, y)) := by
    ext y
    simp only [Function.comp_apply, U, W, normalDilation_comap_prod, WithLp.toLp_fst,
      WithLp.toLp_snd, hb]
  have hres : ContDiff ℝ j fun y : E ↦ U (WithLp.toLp 2 (b, y)) :=
    (hU.of_le (by norm_cast; omega)).comp
      (WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
  have hresc : HasCompactSupport fun y : E ↦ U (WithLp.toLp 2 (b, y)) :=
    hUc.comp_isClosedEmbedding (WithLp.isClosedEmbedding_toLp_prodMk_left 2 b)
  have hle :=
    (V.memLp_mixedIteratedFDeriv_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation hh
      (j := j) (by
        rw [hdil]
        exact fun n hn ↦ hres.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hn)
          hresc)).2
  rw [hdil] at hle
  have hmix := (W.memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le hu
    (fun n hn _ _ ↦ W.memLp_mixedIteratedFDeriv
      (hu.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hn) hsupp) _) hh).2
  calc V.mixedSemiclassicalSobolevNorm j h (fun y : E ↦ u (WithLp.toLp 2 (a, y)))
      ≤ (j + 1) * TauCeti.semiclassicalSobolevNorm j 1 fun y : E ↦ U (WithLp.toLp 2 (b, y)) := hle
    _ ≤ (j + 1) * (2 * (2 ^ (j + 1) * W.mixedSemiclassicalSobolevNorm (j + 1) h u)) := by
        gcongr
        exact (TauCeti.semiclassicalSobolevNorm_hyperplane_le hU hUc one_pos b).trans
          (mul_le_mul_of_nonneg_left hmix zero_le_two)
    _ = (j + 1) * 2 ^ (j + 2) * W.mixedSemiclassicalSobolevNorm (j + 1) h u := by ring

/-- *The trace on a tangent hyperplane, uniformly in the scale.* Let {lean}`V` be a subspace of
{lean}`E`, read as the normal directions of $`\mathbb{R} \times E` through the vectors $`(0, v)`,
$`v \in V`, so that the first coordinate of $`\mathbb{R} \times E` is a tangent direction. For
$`h > 0` and {lean}`u` compactly supported of class $`C^{j+1}` on $`\mathbb{R} \times E`, the
restriction of {lean}`u` to the hyperplane $`\{a\} \times E` satisfies
$`\|u(a, \cdot)\|_{j,h,V} \le (j + 1) 2^{j+2} \|u\|_{j+1,h,V}`. The constant is independent of
{lean}`h`, {lean}`a` and {lean}`u`. -/
theorem mixedSemiclassicalSobolevNorm_hyperplane_le_map_inrL2 {u : WithLp 2 (ℝ × E) → F}
    (hu : ContDiff ℝ (j + 1) u) (hsupp : HasCompactSupport u) (hh : 0 < h) (a : ℝ) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ u (WithLp.toLp 2 (a, y))) ≤
      (j + 1) * 2 ^ (j + 2) *
        (V.map (WithLp.inrL2 ℝ ℝ E).toLinearMap).mixedSemiclassicalSobolevNorm (j + 1) h u := by
  simpa only [← V.map_inrL2_eq_comap_bot_prod] using
    V.mixedSemiclassicalSobolevNorm_hyperplane_le ⊥ hu hsupp hh a

/-- *The trace on a normal hyperplane, uniformly in the scale.* Let {lean}`V` be a subspace of
{lean}`E`, read as part of the normal directions of $`\mathbb{R} \times E` through the vectors
$`(s, v)`, $`v \in V`, so that the first coordinate of $`\mathbb{R} \times E` is a normal direction
too. For $`h > 0` and {lean}`u` compactly supported of class $`C^{j+1}` on $`\mathbb{R} \times E`,
the restriction of {lean}`u` to the hyperplane $`\{a\} \times E` satisfies
$`\|u(a, \cdot)\|_{j,h,V} \le (j + 1) 2^{j+2} \|u\|_{j+1,h,\mathbb{R} \times V}`. The constant is
independent of {lean}`h`, {lean}`a` and {lean}`u`; the normalizations of the volume, by
$`h^{\dim V}` on the left and by $`h^{\dim V + 1}` on the right, are those for which a field
concentrated at the scale {lean}`h` near the hyperplane has comparable norms on both sides. -/
theorem mixedSemiclassicalSobolevNorm_hyperplane_le_comap_sndₗ {u : WithLp 2 (ℝ × E) → F}
    (hu : ContDiff ℝ (j + 1) u) (hsupp : HasCompactSupport u) (hh : 0 < h) (a : ℝ) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ u (WithLp.toLp 2 (a, y))) ≤
      (j + 1) * 2 ^ (j + 2) *
        (V.comap (WithLp.sndₗ 2 ℝ ℝ E)).mixedSemiclassicalSobolevNorm (j + 1) h u := by
  simpa only [← V.comap_sndₗ_eq_comap_top_prod] using
    V.mixedSemiclassicalSobolevNorm_hyperplane_le ⊤ hu hsupp hh a

/-! ### Traces of the uniformly local mixed norms -/

variable {η : WithLp 2 (ℝ × E) → ℝ} {f : WithLp 2 (ℝ × E) → F}

/-- *The trace of a localization in a tube.* Let $`p \times V` be the normal subspace of the tube
$`\mathbb{R} \times E`, with normal dilations $`N`. For $`h > 0` and {lean}`η`, {lean}`f` of class
$`C^{j+1}` on $`\mathbb{R} \times E` with {lean}`η` compactly supported, the localization about
$`x \in E` of the restriction of {lean}`f` to $`\{a\} \times E`, by the cutoff {lean}`η` restricted
to $`\{0\} \times E`, is the restriction of the localization of {lean}`f` about $`(a, x)`. Its norm
$`\|\cdot\|_{j,h,V}` is therefore at most $`(j + 1) 2^{j+2}` times the norm
$`\|\cdot\|_{j+1,h,p\times V}` of that localization. -/
theorem mixedSemiclassicalSobolevNorm_localization_hyperplane_le (hη : ContDiff ℝ (j + 1) η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ (j + 1) f) (hh : 0 < h) (a : ℝ) (x : E) :
    V.mixedSemiclassicalSobolevNorm j h (fun y : E ↦
        η (WithLp.toLp 2 (0, V.normalDilation h⁻¹ (y - x))) • f (WithLp.toLp 2 (a, y))) ≤
      (j + 1) * 2 ^ (j + 2) *
        mixedSemiclassicalSobolevNorm
          ((p.prod V).comap (WithLp.linearEquiv 2 ℝ (ℝ × E)).toLinearMap) (j + 1) h fun z ↦
            η ((((p.prod V).comap (WithLp.linearEquiv 2 ℝ (ℝ × E)).toLinearMap).normalDilation
              h⁻¹) (z - WithLp.toLp 2 (a, x))) • f z := by
  set W := (p.prod V).comap (WithLp.linearEquiv 2 ℝ (ℝ × E)).toLinearMap
  -- The normal dilation fixes the vanishing hyperplane coordinate of `(a, y) - (a, x)`.
  have hloc : (fun y : E ↦
      η (WithLp.toLp 2 (0, V.normalDilation h⁻¹ (y - x))) • f (WithLp.toLp 2 (a, y))) =
        fun y ↦ η (W.normalDilation h⁻¹ (WithLp.toLp 2 (a, y) - WithLp.toLp 2 (a, x))) •
          f (WithLp.toLp 2 (a, y)) := by
    ext y
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, normalDilation_comap_prod, WithLp.toLp_fst,
      WithLp.toLp_snd, map_zero]
  obtain ⟨hc, hs⟩ := W.contDiff_and_hasCompactSupport_localization hη hηc hf hh.ne'
    (WithLp.toLp 2 (a, x))
  rw [hloc]
  exact V.mixedSemiclassicalSobolevNorm_hyperplane_le p hc hs hh a

/-- When the localizations of {lean}`f` at order $`j + 1` in the tube $`\mathbb{R} \times E` with
normal subspace $`p \times V` are bounded above, so are the localizations at order {lean}`j` of its
restriction to the hyperplane $`\{a\} \times E`, by the cutoff {lean}`η` restricted to
$`\{0\} \times E`. -/
theorem bddAbove_mixedSemiclassicalSobolevNorm_localization_hyperplane (hη : ContDiff ℝ (j + 1) η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ (j + 1) f) (hh : 0 < h)
    (hb : BddAbove (Set.range fun z ↦
      mixedSemiclassicalSobolevNorm
        ((p.prod V).comap (WithLp.linearEquiv 2 ℝ (ℝ × E)).toLinearMap) (j + 1) h fun y ↦
          η ((((p.prod V).comap (WithLp.linearEquiv 2 ℝ (ℝ × E)).toLinearMap).normalDilation
            h⁻¹) (y - z)) • f y)) (a : ℝ) :
    BddAbove (Set.range fun x : E ↦ V.mixedSemiclassicalSobolevNorm j h fun y ↦
      η (WithLp.toLp 2 (0, V.normalDilation h⁻¹ (y - x))) • f (WithLp.toLp 2 (a, y))) := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨(j + 1) * 2 ^ (j + 2) * M, Set.forall_mem_range.2 fun x ↦ ?_⟩
  exact (V.mixedSemiclassicalSobolevNorm_localization_hyperplane_le p hη hηc hf hh a x).trans
    (mul_le_mul_of_nonneg_left (hM (Set.mem_range_self _)) (by positivity))

/-- *The trace estimate for the uniformly local mixed norms, uniformly in the scale.* Let {lean}`V`
be a subspace of {lean}`E` and {lean}`p` a subspace of $`\mathbb{R}`, so that $`p \times V` is the
normal subspace of the tube $`\mathbb{R} \times E`. For $`h > 0`, a compactly supported cutoff
{lean}`η` of class $`C^{j+1}` on $`\mathbb{R} \times E` and {lean}`f` of class $`C^{j+1}` whose
localizations at order $`j + 1` are bounded above, the restriction of {lean}`f` to the hyperplane
$`\{a\} \times E` satisfies
$`\|f(a, \cdot)\|_{j,h,V,\eta(0, \cdot)} \le (j + 1) 2^{j+2} \|f\|_{j+1,h,p\times V,\eta}`. The
constant is independent of {lean}`h`, {lean}`a` and {lean}`f`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_hyperplane_le (hη : ContDiff ℝ (j + 1) η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ (j + 1) f) (hh : 0 < h)
    (hb : BddAbove (Set.range fun z ↦
      mixedSemiclassicalSobolevNorm
        ((p.prod V).comap (WithLp.linearEquiv 2 ℝ (ℝ × E)).toLinearMap) (j + 1) h fun y ↦
          η ((((p.prod V).comap (WithLp.linearEquiv 2 ℝ (ℝ × E)).toLinearMap).normalDilation
            h⁻¹) (y - z)) • f y)) (a : ℝ) :
    V.uniformlyLocalMixedSemiclassicalSobolevNorm j h (fun y : E ↦ η (WithLp.toLp 2 (0, y)))
        (fun y ↦ f (WithLp.toLp 2 (a, y))) ≤
      (j + 1) * 2 ^ (j + 2) *
        uniformlyLocalMixedSemiclassicalSobolevNorm
          ((p.prod V).comap (WithLp.linearEquiv 2 ℝ (ℝ × E)).toLinearMap) (j + 1) h η f :=
  V.uniformlyLocalMixedSemiclassicalSobolevNorm_le fun x ↦
    (V.mixedSemiclassicalSobolevNorm_localization_hyperplane_le p hη hηc hf hh a x).trans
      (mul_le_mul_of_nonneg_left
        (mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm _ hb _)
        (by positivity))

/-- *The uniformly local trace on a tangent hyperplane.* With {lean}`V` read as the normal
directions of $`\mathbb{R} \times E` through the vectors $`(0, v)`, $`v \in V`, so that the first
coordinate is tangent: for $`h > 0`, a compactly supported cutoff {lean}`η` of class $`C^{j+1}` and
{lean}`f` of class $`C^{j+1}` whose localizations at order $`j + 1` are bounded above,
$`\|f(a, \cdot)\|_{j,h,V,\eta(0, \cdot)} \le (j + 1) 2^{j+2} \|f\|_{j+1,h,V,\eta}`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_hyperplane_le_map_inrL2
    (hη : ContDiff ℝ (j + 1) η) (hηc : HasCompactSupport η) (hf : ContDiff ℝ (j + 1) f)
    (hh : 0 < h)
    (hb : BddAbove (Set.range fun z ↦
      (V.map (WithLp.inrL2 ℝ ℝ E).toLinearMap).mixedSemiclassicalSobolevNorm (j + 1) h fun y ↦
        η ((V.map (WithLp.inrL2 ℝ ℝ E).toLinearMap).normalDilation h⁻¹ (y - z)) • f y))
    (a : ℝ) :
    V.uniformlyLocalMixedSemiclassicalSobolevNorm j h (fun y : E ↦ η (WithLp.toLp 2 (0, y)))
        (fun y ↦ f (WithLp.toLp 2 (a, y))) ≤
      (j + 1) * 2 ^ (j + 2) *
        (V.map (WithLp.inrL2 ℝ ℝ E).toLinearMap).uniformlyLocalMixedSemiclassicalSobolevNorm
          (j + 1) h η f := by
  simpa only [← V.map_inrL2_eq_comap_bot_prod] using
    V.uniformlyLocalMixedSemiclassicalSobolevNorm_hyperplane_le ⊥ hη hηc hf hh
      (by simpa only [← V.map_inrL2_eq_comap_bot_prod] using hb) a

/-- *The uniformly local trace on a normal hyperplane.* With {lean}`V` read as part of the normal
directions of $`\mathbb{R} \times E` through the vectors $`(s, v)`, $`v \in V`, so that the first
coordinate is normal too: for $`h > 0`, a compactly supported cutoff {lean}`η` of class $`C^{j+1}`
and {lean}`f` of class $`C^{j+1}` whose localizations at order $`j + 1` are bounded above,
$`\|f(a, \cdot)\|_{j,h,V,\eta(0, \cdot)} \le (j + 1) 2^{j+2} \|f\|_{j+1,h,\mathbb{R} \times V,\eta}`.
-/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_hyperplane_le_comap_sndₗ
    (hη : ContDiff ℝ (j + 1) η) (hηc : HasCompactSupport η) (hf : ContDiff ℝ (j + 1) f)
    (hh : 0 < h)
    (hb : BddAbove (Set.range fun z ↦
      (V.comap (WithLp.sndₗ 2 ℝ ℝ E)).mixedSemiclassicalSobolevNorm (j + 1) h fun y ↦
        η ((V.comap (WithLp.sndₗ 2 ℝ ℝ E)).normalDilation h⁻¹ (y - z)) • f y))
    (a : ℝ) :
    V.uniformlyLocalMixedSemiclassicalSobolevNorm j h (fun y : E ↦ η (WithLp.toLp 2 (0, y)))
        (fun y ↦ f (WithLp.toLp 2 (a, y))) ≤
      (j + 1) * 2 ^ (j + 2) *
        (V.comap (WithLp.sndₗ 2 ℝ ℝ E)).uniformlyLocalMixedSemiclassicalSobolevNorm
          (j + 1) h η f := by
  simpa only [← V.comap_sndₗ_eq_comap_top_prod] using
    V.uniformlyLocalMixedSemiclassicalSobolevNorm_hyperplane_le ⊤ hη hηc hf hh
      (by simpa only [← V.comap_sndₗ_eq_comap_top_prod] using hb) a

end Submodule
