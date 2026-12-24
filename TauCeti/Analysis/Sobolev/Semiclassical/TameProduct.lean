/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Semiclassical.Mixed
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Basic
import TauCeti.Topology.Algebra.Support.Bilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# The tame product estimate for semiclassical Sobolev norms

Let $`E` be a finite-dimensional real inner product space, $`h \ge 0` a length scale and
$`L \colon F \to_{L[\mathbb{R}]} G \to_{L[\mathbb{R}]} H` a continuous bilinear map. The algebra
estimate of the semiclassical norms
({name}`TauCeti.exists_semiclassicalSobolevNorm_bilinear_le`) bounds $`\|L (f, g)\|_{k,h}` by the
product $`\|f\|_{k,h} \|g\|_{k,h}`, for $`2k > \dim E`. In an iteration that raises the order $`k`
one step at a time this is not enough: the nonlinear terms must be controlled _linearly_ in the
highest norm, with the other factor measured only in $`L^{\infty}`. This file proves this *tame*, or
*Moser*, form of the product estimate, with a constant independent of $`h`, in every dimension and
at every order $`k`: there is $`C \ge 0` with

$`\|L (f, g)\|_{k,h} \le C \|L\| (\|f\|_{\infty} \|g\|_{k,h} + \|f\|_{k,h} \|g\|_{\infty})`

for all compactly supported $`f` and $`g` of class $`C^k`
({forward}`TauCeti.exists_semiclassicalSobolevNorm_bilinear_le_tame`). The sup norms are
{name}`MeasureTheory.lpNorm` with exponent $`\infty`, which for continuous functions is the supremum
of the pointwise norms.

No dilation is needed: the Moser product estimate
$`\|D^i (L(f, g))\|_2 \le C \|L\| (\|f\|_\infty \|D^i g\|_2 + \|D^i f\|_2 \|g\|_\infty)`
({name}`TauCeti.exists_eLpNorm_iteratedFDeriv_bilinear_le`) is homogeneous in each order $`i`, so
weighting it by $`h^i` and summing over $`i \le k` gives the semiclassical estimate directly.

*Mixed norms.* For the mixed semiclassical norms of a tube, in which only the derivatives along a
normal subspace $`V` carry a factor $`h` ({name}`Submodule.mixedSemiclassicalSobolevNorm`), the same
estimate holds for $`h > 0`,

$`\|L (f, g)\|_{j,h,V} \le C \|L\| (\|f\|_{\infty} \|g\|_{j,h,V} + \|f\|_{j,h,V} \|g\|_{\infty})`

({forward}`Submodule.exists_mixedSemiclassicalSobolevNorm_bilinear_le_tame`). In the normal
coordinate rescaled by $`h` the mixed norm at scale $`h` is equivalent to the Sobolev norm at scale
one ({name}`Submodule.memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le`),
where the isotropic estimate applies, and the dilation changes neither products nor sup norms
({name}`Submodule.lpNorm_comp_normalDilation`).

These are the estimates by which quadratic terms, such as $`|f|^2 / h` or $`h |\nabla\sigma|^2` in
the rescaled Seiberg–Witten equations near a pseudoholomorphic curve, are absorbed in a finite
regularity ladder: with the sup norm of one factor already small, the product costs only a small
multiple of the highest norm of the other.

## Main results

* {forward}`TauCeti.exists_semiclassicalSobolevNorm_bilinear_le_tame`: the tame product estimate for
  the isotropic semiclassical norms, uniformly in $`h \ge 0`, and
  {forward}`TauCeti.exists_semiclassicalSobolevNorm_apply_apply_le_tame`, the same for one fixed
  bilinear map.
* {forward}`Submodule.exists_mixedSemiclassicalSobolevNorm_bilinear_le_tame`: the tame product
  estimate for the mixed semiclassical norms of a tube, uniformly in $`h > 0`.

## References

* J. Moser, *A rapidly convergent iteration method and non-linear partial differential equations
  I*, Ann. Scuola Norm. Sup. Pisa (3) 20 (1966), 265–315.
* M. E. Taylor, _Partial Differential Equations III_, 2nd ed., Springer, 2011, Chapter 13, §3.
* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

open MeasureTheory Module Finset
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace TauCeti

/-- *The tame product estimate for the semiclassical norms, uniformly in the scale.* For every order
{lean}`k` there is a constant $`C \ge 0` such that for every $`h \ge 0`, every continuous bilinear
map $`L`, from $`F` to the continuous $`\mathbb{R}`-linear maps from $`G` to $`H`, and all compactly
supported functions $`f : E \to F` and $`g : E \to G` of class $`C^k`,

$`\|L (f, g)\|_{k,h} \le C \|L\| (\|f\|_{\infty} \|g\|_{k,h} + \|f\|_{k,h} \|g\|_{\infty})`.

Unlike the algebra estimate {name}`TauCeti.exists_semiclassicalSobolevNorm_bilinear_le`, it needs no
lower bound on {lean}`k` and is linear in the norms of order {lean}`k`. The constant depends on
{lean}`E`, {lean}`F`, {lean}`G`, {lean}`H` and {lean}`k`, but not on $`h`, $`L`, $`f` or $`g`. -/
theorem exists_semiclassicalSobolevNorm_bilinear_le_tame (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → ∀ (L : F →L[ℝ] G →L[ℝ] H) (f : E → F) (g : E → G),
      ContDiff ℝ k f → HasCompactSupport f → ContDiff ℝ k g → HasCompactSupport g →
        semiclassicalSobolevNorm k h (fun x ↦ L (f x) (g x)) ≤
          C * ‖L‖ * (lpNorm f ∞ volume * semiclassicalSobolevNorm k h g +
            semiclassicalSobolevNorm k h f * lpNorm g ∞ volume) := by
  choose C hC₀ hC using fun i : ℕ ↦
    exists_lpNorm_iteratedFDeriv_bilinear_le (E := E) (F := F) (G := G) (H := H) (μ := volume)
      ENNReal.one_lt_two ENNReal.ofNat_ne_top i
  refine ⟨∑ i ∈ range (k + 1), C i, sum_nonneg fun i _ ↦ hC₀ i,
    fun h hh L f g hf hfc hg hgc ↦ ?_⟩
  set a := lpNorm f ∞ volume
  set b := lpNorm g ∞ volume
  set Df : ℕ → ℝ := fun i ↦ lpNorm (iteratedFDeriv ℝ i f) 2 volume
  set Dg : ℕ → ℝ := fun i ↦ lpNorm (iteratedFDeriv ℝ i g) 2 volume
  set S := ∑ i ∈ range (k + 1), C i
  have hS : ∀ i ∈ range (k + 1), C i ≤ S := fun i hi ↦
    single_le_sum (fun j _ ↦ hC₀ j) hi
  -- Each order contributes its Moser estimate, weighted by `hⁱ`, with `C i ≤ S`.
  have hterm (i : ℕ) (hi : i ∈ range (k + 1)) :
      h ^ i * lpNorm (iteratedFDeriv ℝ i fun x ↦ L (f x) (g x)) 2 volume ≤
        S * ‖L‖ * (a * (h ^ i * Dg i) + h ^ i * Df i * b) := by
    have hik : (i : ℕ∞) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hrhs : 0 ≤ ‖L‖ * (a * Dg i + Df i * b) := mul_nonneg (norm_nonneg L)
      (add_nonneg (mul_nonneg lpNorm_nonneg lpNorm_nonneg) (mul_nonneg lpNorm_nonneg lpNorm_nonneg))
    calc h ^ i * lpNorm (iteratedFDeriv ℝ i fun x ↦ L (f x) (g x)) 2 volume
        ≤ h ^ i * (C i * ‖L‖ * (a * Dg i + Df i * b)) :=
          mul_le_mul_of_nonneg_left (hC i L f g (hf.of_le (by exact_mod_cast hik)) hfc
            (hg.of_le (by exact_mod_cast hik)) hgc) (pow_nonneg hh i)
      _ ≤ h ^ i * (S * ‖L‖ * (a * Dg i + Df i * b)) := by
          rw [mul_assoc (C i), mul_assoc S]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hS i hi) hrhs)
            (pow_nonneg hh i)
      _ = S * ‖L‖ * (a * (h ^ i * Dg i) + h ^ i * Df i * b) := by ring
  rw [semiclassicalSobolevNorm_def, semiclassicalSobolevNorm_def, semiclassicalSobolevNorm_def]
  calc h ^ (-(finrank ℝ E : ℝ) / 2) *
        ∑ i ∈ range (k + 1), h ^ i * lpNorm (iteratedFDeriv ℝ i fun x ↦ L (f x) (g x)) 2 volume
      ≤ h ^ (-(finrank ℝ E : ℝ) / 2) *
          ∑ i ∈ range (k + 1), S * ‖L‖ * (a * (h ^ i * Dg i) + h ^ i * Df i * b) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) (Real.rpow_nonneg hh _)
    _ = S * ‖L‖ * (a * (h ^ (-(finrank ℝ E : ℝ) / 2) * ∑ i ∈ range (k + 1), h ^ i * Dg i) +
          h ^ (-(finrank ℝ E : ℝ) / 2) * (∑ i ∈ range (k + 1), h ^ i * Df i) * b) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul]
        ring

/-- The tame product estimate {name}`TauCeti.exists_semiclassicalSobolevNorm_bilinear_le_tame` for
one fixed continuous bilinear map {lean}`L`, with its operator norm absorbed into the constant. -/
theorem exists_semiclassicalSobolevNorm_apply_apply_le_tame (k : ℕ) (L : F →L[ℝ] G →L[ℝ] H) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → ∀ (f : E → F) (g : E → G),
      ContDiff ℝ k f → HasCompactSupport f → ContDiff ℝ k g → HasCompactSupport g →
        semiclassicalSobolevNorm k h (fun x ↦ L (f x) (g x)) ≤
          C * (lpNorm f ∞ volume * semiclassicalSobolevNorm k h g +
            semiclassicalSobolevNorm k h f * lpNorm g ∞ volume) := by
  obtain ⟨C, hC, hB⟩ := exists_semiclassicalSobolevNorm_bilinear_le_tame (E := E) (F := F)
    (G := G) (H := H) k
  exact ⟨C * ‖L‖, by positivity, fun h hh f g hf hfc hg hgc ↦ hB h hh L f g hf hfc hg hgc⟩

end TauCeti

namespace Submodule

variable (V : Submodule ℝ E) [V.HasOrthogonalProjection]

/-- *The tame product estimate for the mixed norms, uniformly in the scale.* For every order
{lean}`j` there is a constant $`C \ge 0` such that for every $`h > 0`, every continuous bilinear map
$`L`, from $`F` to the continuous $`\mathbb{R}`-linear maps from $`G` to $`H`, and all compactly
supported functions $`f : E \to F` and $`g : E \to G` of class $`C^j`,

$`\|L (f, g)\|_{j,h,V} \le C \|L\| (\|f\|_{\infty} \|g\|_{j,h,V} + \|f\|_{j,h,V} \|g\|_{\infty})`.

The constant depends on {lean}`E`, {lean}`F`, {lean}`G`, {lean}`H`, {lean}`V` and {lean}`j`, but not
on $`h`, $`L`, $`f` or $`g`. -/
theorem exists_mixedSemiclassicalSobolevNorm_bilinear_le_tame (j : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (L : F →L[ℝ] G →L[ℝ] H) (f : E → F) (g : E → G),
      ContDiff ℝ j f → HasCompactSupport f → ContDiff ℝ j g → HasCompactSupport g →
        V.mixedSemiclassicalSobolevNorm j h (fun x ↦ L (f x) (g x)) ≤
          C * ‖L‖ * (lpNorm f ∞ volume * V.mixedSemiclassicalSobolevNorm j h g +
            V.mixedSemiclassicalSobolevNorm j h f * lpNorm g ∞ volume) := by
  obtain ⟨C, hC, hCfg⟩ :=
    TauCeti.exists_semiclassicalSobolevNorm_bilinear_le_tame (E := E) (F := F) (G := G) (H := H) j
  refine ⟨(j + 1) * C * 2 ^ j, by positivity, fun h hh L f g hf hfc hg hgc ↦ ?_⟩
  -- Read every field in the normal coordinate rescaled by `h`, where the mixed norm at scale `h`
  -- is equivalent to the Sobolev norm at scale one; the dilation is a linear equivalence, so it
  -- preserves smoothness, compact support, products and sup norms.
  set δ := V.normalDilation h
  have hLfg : ContDiff ℝ j fun x ↦ L (f x) (g x) := L.isBoundedBilinearMap.contDiff.comp₂ hf hg
  have hLfgc : HasCompactSupport fun x ↦ L (f x) (g x) := hfc.clm_apply_apply_right L g
  obtain ⟨-, hle⟩ :=
    V.memLp_mixedIteratedFDeriv_and_mixedSemiclassicalSobolevNorm_le_of_comp_normalDilation
      (φ := fun x ↦ L (f x) (g x)) hh fun n hn ↦
        (hLfg.comp δ.contDiff).memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hn)
          (hLfgc.comp_normalDilation V hh.ne')
  obtain ⟨-, hfle⟩ :=
    V.memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le hf
      (fun n hn a _ ↦ V.memLp_mixedIteratedFDeriv_of_hasCompactSupport hn hf hfc a) hh
  obtain ⟨-, hgle⟩ :=
    V.memLp_iteratedFDeriv_comp_normalDilation_and_semiclassicalSobolevNorm_le hg
      (fun n hn a _ ↦ V.memLp_mixedIteratedFDeriv_of_hasCompactSupport hn hg hgc a) hh
  have hiso := hCfg 1 zero_le_one L (f ∘ δ) (g ∘ δ) (hf.comp δ.contDiff)
    (hfc.comp_normalDilation V hh.ne') (hg.comp δ.contDiff) (hgc.comp_normalDilation V hh.ne')
  -- The dilation is a linear equivalence, so it does not change sup norms.
  rw [V.lpNorm_comp_normalDilation f hh, V.lpNorm_comp_normalDilation g hh, ENNReal.toReal_top,
    div_zero, Real.rpow_zero, one_mul, one_mul] at hiso
  calc V.mixedSemiclassicalSobolevNorm j h (fun x ↦ L (f x) (g x))
      ≤ (j + 1) * TauCeti.semiclassicalSobolevNorm j 1 (fun x ↦ L ((f ∘ δ) x) ((g ∘ δ) x)) := hle
    _ ≤ (j + 1) * (C * ‖L‖ * (lpNorm f ∞ volume * (2 ^ j * V.mixedSemiclassicalSobolevNorm j h g) +
          2 ^ j * V.mixedSemiclassicalSobolevNorm j h f * lpNorm g ∞ volume)) := by
        refine mul_le_mul_of_nonneg_left (hiso.trans (mul_le_mul_of_nonneg_left ?_
          (by positivity))) (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hgle lpNorm_nonneg)
          (mul_le_mul_of_nonneg_right hfle lpNorm_nonneg)
    _ = (j + 1) * C * 2 ^ j * ‖L‖ * (lpNorm f ∞ volume * V.mixedSemiclassicalSobolevNorm j h g +
          V.mixedSemiclassicalSobolevNorm j h f * lpNorm g ∞ volume) := by ring

end Submodule
