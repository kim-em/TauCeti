/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Semiclassical.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.BumpFunction.Translates
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniformly local semiclassical Sobolev norms

Let $`E` be a finite-dimensional real inner product space of dimension $`n`, $`h > 0` a length scale
and $`\eta` a compactly supported real cutoff on $`E`. Localizing a function $`f` with values in a
real normed space to the ball of radius comparable to $`h` about a point $`x` gives
$`y \mapsto \eta (h^{-1} \cdot (y - x)) f(y)`, and the *uniformly local semiclassical Sobolev norm*
of $`f` is the supremum over all centres $`x` of the semiclassical norms $`\|\cdot\|_{k,h}`
({name}`TauCeti.semiclassicalSobolevNorm`) of these localizations:

$`\|f\|_{k,h,\eta} = \sup_x \|\eta (h^{-1} \cdot (\cdot - x)) f\|_{k,h}`

({forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm`). It measures the size of $`f` on every
ball of radius comparable to $`h`, in units of $`h`, against the volume normalized by $`h^{-n}`, and
it does not see how many such balls $`f` occupies. This is the norm of the rescaled linear and
nonlinear estimates near a pseudoholomorphic curve in Taubes's analysis of the large-parameter
Seiberg–Witten equations, at the scale $`h = (2r)^{-1/2}`: there the fields are close to plane
vortices on every ball of radius comparable to $`h` along the curve, while the curve has length of
order one.

The norm is invariant under negation, homogeneous and, when the localizations are bounded above,
subadditive ({forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm_neg`,
{forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm_const_smul`,
{forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm_add_le`). It is invariant under
translations of $`f` ({forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm_comp_sub`), and at
scale $`h` it is the norm at scale one of $`f (h \cdot \cdot)`
({forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm_eq_comp_smul`). For $`2k > n` and
real-valued functions it has the following properties, all with constants independent of $`h` and of
the centre:

* *Evaluation.* $`|\eta(0)| |f(x)| \le C \|\eta (h^{-1} \cdot (\cdot - x)) f\|_{k,h}`, hence
  $`|\eta(0)| |f(x)| \le C \|f\|_{k,h,\eta}`
  ({forward}`TauCeti.exists_norm_mul_norm_le_mul_semiclassicalSobolevNorm`,
  {forward}`TauCeti.exists_norm_mul_norm_le_mul_uniformlyLocalSemiclassicalSobolevNorm`).
* *Equivalence of cutoffs.* If $`\eta \ne 0`, then for every compactly supported $`\chi` of class
  $`C^k` the localizations by $`\chi` are bounded by $`C` times a bound for the localizations by
  $`\eta` ({forward}`TauCeti.exists_forall_semiclassicalSobolevNorm_le_mul`), so
  $`\|f\|_{k,h,\chi} \le C \|f\|_{k,h,\eta}`
  ({forward}`TauCeti.exists_uniformlyLocalSemiclassicalSobolevNorm_le_mul`). Any two nonzero
  compactly supported cutoffs of class $`C^k` thus define equivalent norms.
* *Multiplication.*
  $`\|\eta (h^{-1} \cdot (\cdot - x)) f g\|_{k,h} \le C \|\eta (h^{-1} \cdot (\cdot - x)) f\|_{k,h} M`
  whenever $`M` bounds all localizations of $`g` by $`\eta`
  ({forward}`TauCeti.exists_forall_semiclassicalSobolevNorm_mul_le_mul`), hence
  $`\|f g\|_{k,h,\eta} \le C \|f\|_{k,h,\eta} \|g\|_{k,h,\eta}`
  ({forward}`TauCeti.exists_uniformlyLocalSemiclassicalSobolevNorm_mul_le`).

Multiplication by a scalar function $`g` with the semiclassical bounds $`h^i \|D^i g\| \le B` for
$`i \le k` commutes with the localizations, so it is bounded on the uniformly local norm for every
$`k`, $`\|g \cdot f\|_{k,h,\eta} \le (k + 1) 2^k B \|f\|_{k,h,\eta}`
({forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm_smul_le`). A function $`f` with these
bounds itself has localizations bounded independently of $`h` and of the centre,
$`\|f\|_{k,h,\eta} \le (k + 1) 2^k B \|\eta\|_{k,1}`
({forward}`TauCeti.semiclassicalSobolevNorm_smul_le_mul_semiclassicalSobolevNorm_one`,
{forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm_le_mul_semiclassicalSobolevNorm_one`). For
a *gauge transformation*, a function $`u` with values in $`\mathbb{R}` or $`\mathbb{C}` and
$`\|u\| = 1`, the inverse {forward_lean}`ū` has derivatives of the same norms, so $`u` and
{forward_lean}`ū` both act boundedly and the uniformly local norms of $`f` and $`u \cdot f` are
equivalent with constant $`(k + 1) 2^k B`
({forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm_le_mul_smul_of_norm_eq_one`).

The equivalence of cutoffs writes $`\chi` as a finite combination $`\sum_a g_a \eta(\cdot - a)` of
translates of $`\eta` with compactly supported coefficients
({name}`TauCeti.exists_finset_forall_eq_sum_mul_comp_sub`). Placed at scale $`h` about $`x`, the
translate $`\eta(\cdot - a)` becomes the cutoff about $`x + h a`, and each coefficient becomes a
profile $`g_a (h^{-1} \cdot (\cdot - x))` whose semiclassical norm is $`\|g_a\|_{k,1}` for every
$`h` and $`x` ({name}`TauCeti.semiclassicalSobolevNorm_comp_inv_smul_sub`). The algebra estimate for
the semiclassical norms ({name}`TauCeti.exists_semiclassicalSobolevNorm_mul_le`) then bounds each
product. For the multiplication estimate, $`\eta` is the product of itself and a cutoff $`\chi`
equal to one on its support, so the localization of $`f g` by $`\eta` is the product of the
localizations of $`f` by $`\eta` and of $`g` by $`\chi`.

The norms are real-valued suprema: a supremum over centres is only meaningful when the
localized norms are bounded above, which the statements about $`\|\cdot\|_{k,h,\eta}` assume.

## Main definitions

* {forward}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm` applied to $`k`, $`h`, $`\eta` and $`f`
  (k, h, η, f): the norm $`\sup_x \|\eta (h^{-1} \cdot (\cdot - x)) f\|_{k,h}`.

## References

* M. Zworski, _Semiclassical Analysis_, Graduate Studies in Mathematics 138, American
  Mathematical Society, 2012 (semiclassical Sobolev spaces).
* T. Kato, _The Cauchy problem for quasi-linear symmetric hyperbolic systems_, Arch. Rational
  Mech. Anal. 58 (1975), 181–205 (uniformly local Sobolev spaces).
* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {h : ℝ} {η : E → ℝ} {f g : E → F}

/-- The *uniformly local semiclassical Sobolev norm* of order {lean}`k` at scale {lean}`h` with
cutoff {lean}`η`: the supremum over all centres $`x` of the semiclassical norms
$`\|\eta (h^{-1} \cdot (\cdot - x)) \cdot f\|_{k,h}` of the localizations of {lean}`f` to the balls
of radius comparable to {lean}`h`. It is meaningful when these norms are bounded above, and is then
their least upper bound; otherwise it is $`0`. -/
def uniformlyLocalSemiclassicalSobolevNorm (k : ℕ) (h : ℝ) (η : E → ℝ) (f : E → F) : ℝ :=
  ⨆ x : E, semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y

theorem uniformlyLocalSemiclassicalSobolevNorm_def (k : ℕ) (h : ℝ) (η : E → ℝ) (f : E → F) :
    uniformlyLocalSemiclassicalSobolevNorm k h η f =
      ⨆ x : E, semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y :=
  (rfl)

theorem uniformlyLocalSemiclassicalSobolevNorm_nonneg (k : ℕ) (hh : 0 ≤ h) (η : E → ℝ)
    (f : E → F) : 0 ≤ uniformlyLocalSemiclassicalSobolevNorm k h η f :=
  Real.iSup_nonneg fun _ ↦ semiclassicalSobolevNorm_nonneg k hh _

@[simp]
theorem uniformlyLocalSemiclassicalSobolevNorm_zero (k : ℕ) (h : ℝ) (η : E → ℝ) :
    uniformlyLocalSemiclassicalSobolevNorm k h η (0 : E → F) = 0 := by
  simp only [uniformlyLocalSemiclassicalSobolevNorm, Pi.zero_apply, smul_zero]
  rw [← Pi.zero_def, semiclassicalSobolevNorm_zero, ciSup_const]

/-- The uniformly local norm is invariant under negation. -/
@[simp]
theorem uniformlyLocalSemiclassicalSobolevNorm_neg (k : ℕ) (h : ℝ) (η : E → ℝ) (f : E → F) :
    uniformlyLocalSemiclassicalSobolevNorm k h η (-f) =
      uniformlyLocalSemiclassicalSobolevNorm k h η f := by
  refine iSup_congr fun x ↦ ?_
  conv_rhs => rw [← semiclassicalSobolevNorm_neg]
  congr 1
  ext y
  simp only [Pi.neg_apply, smul_neg]

/-- *Homogeneity of the uniformly local norm.* $`\|c f\|_{k,h,\eta} = |c| \|f\|_{k,h,\eta}`. -/
@[simp]
theorem uniformlyLocalSemiclassicalSobolevNorm_const_smul (k : ℕ) (h c : ℝ) (η : E → ℝ)
    (f : E → F) :
    uniformlyLocalSemiclassicalSobolevNorm k h η (c • f) =
      |c| * uniformlyLocalSemiclassicalSobolevNorm k h η f := by
  rw [uniformlyLocalSemiclassicalSobolevNorm, uniformlyLocalSemiclassicalSobolevNorm,
    Real.mul_iSup_of_nonneg (abs_nonneg c)]
  refine iSup_congr fun x ↦ ?_
  rw [← semiclassicalSobolevNorm_const_smul]
  congr 1
  ext y
  simp only [Pi.smul_apply]
  exact smul_comm _ _ _

/-- Each localization is bounded by the uniformly local norm, when the localizations are bounded
above. -/
theorem semiclassicalSobolevNorm_le_uniformlyLocalSemiclassicalSobolevNorm
    (hb : BddAbove (range fun x ↦ semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y))
    (x : E) :
    semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • f y) ≤
      uniformlyLocalSemiclassicalSobolevNorm k h η f :=
  le_ciSup hb x

/-- A common bound for all localizations bounds the uniformly local norm. -/
theorem uniformlyLocalSemiclassicalSobolevNorm_le {M : ℝ}
    (hM : ∀ x, semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • f y) ≤ M) :
    uniformlyLocalSemiclassicalSobolevNorm k h η f ≤ M :=
  ciSup_le hM

/-- *Translation invariance.* The uniformly local norm of $`f (\cdot - a)` is that of {lean}`f`. -/
@[simp]
theorem uniformlyLocalSemiclassicalSobolevNorm_comp_sub (k : ℕ) (h : ℝ) (η : E → ℝ) (f : E → F)
    (a : E) :
    uniformlyLocalSemiclassicalSobolevNorm k h η (fun y ↦ f (y - a)) =
      uniformlyLocalSemiclassicalSobolevNorm k h η f := by
  -- The localization of `f (· - a)` about `x` is the translate of the localization of `f` about
  -- `x - a`.
  have hloc (x : E) : semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • f (y - a)) =
      semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - (x - a))) • f y := by
    rw [← semiclassicalSobolevNorm_comp_sub k h (fun y ↦ η (h⁻¹ • (y - (x - a))) • f y) a]
    simp only [sub_sub_sub_cancel_right]
  simp only [uniformlyLocalSemiclassicalSobolevNorm, hloc]
  exact (Equiv.subRight a).iSup_comp (g := fun x ↦
    semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y)

/-- *The uniformly local norm at scale {lean}`h` is the norm at scale one of the dilated function.*
For {lean}`η` and {lean}`f` of class $`C^k` and $`h > 0`,
$`\|f\|_{k,h,\eta} = \|f (h \cdot \cdot)\|_{k,1,\eta}`. -/
theorem uniformlyLocalSemiclassicalSobolevNorm_eq_comp_smul (hη : ContDiff ℝ k η)
    (hf : ContDiff ℝ k f) (hh : 0 < h) :
    uniformlyLocalSemiclassicalSobolevNorm k h η f =
      uniformlyLocalSemiclassicalSobolevNorm k 1 η fun z ↦ f (h • z) := by
  have hloc (x : E) : semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • f y) =
      semiclassicalSobolevNorm k 1 fun z ↦ η ((1 : ℝ)⁻¹ • (z - h⁻¹ • x)) • f (h • z) := by
    rw [semiclassicalSobolevNorm_eq_comp_smul (f := fun y ↦ η (h⁻¹ • (y - x)) • f y)
      ((hη.comp_inv_smul_sub h x).smul hf) hh]
    congr 1
    ext z
    rw [smul_sub, inv_smul_smul₀ hh.ne', inv_one, one_smul]
  simp only [uniformlyLocalSemiclassicalSobolevNorm, hloc]
  exact Function.Surjective.iSup_comp (f := fun x : E ↦ h⁻¹ • x)
    (fun y ↦ ⟨h • y, inv_smul_smul₀ hh.ne' y⟩)
    fun y ↦ semiclassicalSobolevNorm k 1 fun z ↦ η ((1 : ℝ)⁻¹ • (z - y)) • f (h • z)

/-! ### Localizations -/

/-- A compactly supported function of class $`C^k` lies in the domain of the semiclassical norms:
its derivatives through order {lean}`k` are square integrable. -/
private theorem contDiff_and_memLp_of_hasCompactSupport {u : E → F} (hu : ContDiff ℝ k u)
    (hc : HasCompactSupport u) : ContDiff ℝ k u ∧ ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i u) 2 :=
  ⟨hu, fun _ hi ↦ hu.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hi) hc⟩

/-- For a compactly supported cutoff {lean}`η` of class $`C^k`, {lean}`f` of class $`C^k` and
$`h \ne 0`, each localization $`y \mapsto \eta (h^{-1} \cdot (y - x)) \cdot f y` is of class $`C^k`
with square-integrable derivatives through order {lean}`k`. -/
private theorem contDiff_and_memLp_localization (hη : ContDiff ℝ k η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ k f) (hh : h ≠ 0) (x : E) :
    ContDiff ℝ k (fun y ↦ η (h⁻¹ • (y - x)) • f y) ∧
      ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i fun y ↦ η (h⁻¹ • (y - x)) • f y) 2 :=
  contDiff_and_memLp_of_hasCompactSupport ((hη.comp_inv_smul_sub h x).smul hf)
    (hηc.comp_inv_smul_sub hh x).smul_right

/-- *The triangle inequality for the uniformly local norm.* For a compactly supported cutoff
{lean}`η` of class $`C^k`, $`h > 0` and {lean}`f`, {lean}`g` of class $`C^k` whose localizations are
bounded above, the localizations of $`f + g` are bounded above and
$`\|f + g\|_{k,h,\eta} \le \|f\|_{k,h,\eta} + \|g\|_{k,h,\eta}`. -/
theorem uniformlyLocalSemiclassicalSobolevNorm_add_le (hη : ContDiff ℝ k η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) (hh : 0 < h)
    (hbf : BddAbove (range fun x ↦ semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y))
    (hbg : BddAbove (range fun x ↦ semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • g y)) :
    BddAbove (range fun x ↦
        semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • (f + g) y) ∧
      uniformlyLocalSemiclassicalSobolevNorm k h η (f + g) ≤
        uniformlyLocalSemiclassicalSobolevNorm k h η f +
          uniformlyLocalSemiclassicalSobolevNorm k h η g := by
  have hle (x : E) : semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • (f + g) y) ≤
      uniformlyLocalSemiclassicalSobolevNorm k h η f +
        uniformlyLocalSemiclassicalSobolevNorm k h η g := by
    have hsplit : (fun y ↦ η (h⁻¹ • (y - x)) • (f + g) y) =
        (fun y ↦ η (h⁻¹ • (y - x)) • f y) + fun y ↦ η (h⁻¹ • (y - x)) • g y := by
      ext y
      simp only [Pi.add_apply, smul_add]
    obtain ⟨hlf, hmf⟩ := contDiff_and_memLp_localization hη hηc hf hh.ne' x
    rw [hsplit]
    exact (semiclassicalSobolevNorm_add_le hlf
      (contDiff_and_memLp_localization hη hηc hg hh.ne' x).1 hmf hh.le).trans
      (add_le_add (semiclassicalSobolevNorm_le_uniformlyLocalSemiclassicalSobolevNorm hbf x)
        (semiclassicalSobolevNorm_le_uniformlyLocalSemiclassicalSobolevNorm hbg x))
  exact ⟨⟨_, forall_mem_range.2 hle⟩, uniformlyLocalSemiclassicalSobolevNorm_le hle⟩

/-! ### Evaluation -/

/-- *Evaluation, uniformly in the scale.* If $`2k > \dim E`, there is a constant $`C \ge 0` such
that for every $`h > 0`, every compactly supported cutoff $`\eta` of class $`C^k`, every $`f` of
class $`C^k` and every point $`x`,
$`|\eta(0)| |f(x)| \le C \|\eta (h^{-1} \cdot (\cdot - x)) f\|_{k,h}`. -/
theorem exists_norm_mul_norm_le_mul_semiclassicalSobolevNorm (hk : finrank ℝ E < 2 * k) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ η f : E → ℝ, ContDiff ℝ k η → HasCompactSupport η →
      ContDiff ℝ k f → ∀ x,
        ‖η 0‖ * ‖f x‖ ≤ C * semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_mul_semiclassicalSobolevNorm (E := E) (F := ℝ) hk
  refine ⟨C, hC0, fun h hh η f hη hηc hf x ↦ ?_⟩
  obtain ⟨hloc, hm⟩ := contDiff_and_memLp_localization hη hηc hf hh.ne' x
  simpa [norm_mul] using hC h hh _ hloc hm x

/-- *Evaluation by the uniformly local norm.* If $`2k > \dim E`, there is a constant $`C \ge 0` such
that for every $`h > 0`, every compactly supported cutoff $`\eta` of class $`C^k` and every $`f` of
class $`C^k` whose localizations are bounded above, $`|\eta(0)| |f(x)| \le C \|f\|_{k,h,\eta}` at
every point. -/
theorem exists_norm_mul_norm_le_mul_uniformlyLocalSemiclassicalSobolevNorm
    (hk : finrank ℝ E < 2 * k) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ η f : E → ℝ, ContDiff ℝ k η → HasCompactSupport η →
      ContDiff ℝ k f →
      BddAbove (range fun x ↦ semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y) →
        ∀ x, ‖η 0‖ * ‖f x‖ ≤ C * uniformlyLocalSemiclassicalSobolevNorm k h η f := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_mul_norm_le_mul_semiclassicalSobolevNorm (E := E) hk
  refine ⟨C, hC0, fun h hh η f hη hηc hf hb x ↦ (hC h hh η f hη hηc hf x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (semiclassicalSobolevNorm_le_uniformlyLocalSemiclassicalSobolevNorm hb x) hC0

/-! ### Equivalence of cutoffs -/

/-- *Equivalence of cutoffs.* Let $`2k > \dim E`, and let $`\eta \ne 0` and {lean}`χ` be compactly
supported cutoffs of class $`C^k`. There is a constant $`C \ge 0` such that for every $`h > 0` and
every $`f` of class $`C^k`, if $`M` bounds all localizations
$`\|\eta (h^{-1} \cdot (\cdot - x)) f\|_{k,h}`, then $`C M` bounds all localizations
$`\|\chi (h^{-1} \cdot (\cdot - x)) f\|_{k,h}`. -/
theorem exists_forall_semiclassicalSobolevNorm_le_mul (hk : finrank ℝ E < 2 * k)
    (hη : ContDiff ℝ k η) (hηc : HasCompactSupport η) (hη0 : η ≠ 0) {χ : E → ℝ}
    (hχ : ContDiff ℝ k χ) (hχc : HasCompactSupport χ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ f : E → ℝ, ContDiff ℝ k f → ∀ M : ℝ,
      (∀ x, semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • f y) ≤ M) →
        ∀ x, semiclassicalSobolevNorm k h (fun y ↦ χ (h⁻¹ • (y - x)) • f y) ≤ C * M := by
  obtain ⟨s, g, hg, hsum⟩ := exists_finset_forall_eq_sum_mul_comp_sub hη hη0 hχ hχc
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_semiclassicalSobolevNorm_mul_le (E := E) hk
  have hg0 (a : E) : 0 ≤ C₀ * semiclassicalSobolevNorm k 1 (g a) :=
    mul_nonneg hC₀0 (semiclassicalSobolevNorm_nonneg k zero_le_one _)
  refine ⟨∑ a ∈ s, C₀ * semiclassicalSobolevNorm k 1 (g a), Finset.sum_nonneg fun a _ ↦ hg0 a,
    fun h hh f hf M hM x ↦ ?_⟩
  -- The coefficient profiles `u a` about `x` and the localizations `v a` of `f` about `x + h a`.
  set u : E → E → ℝ := fun a y ↦ g a (h⁻¹ • (y - x))
  set v : E → E → ℝ := fun a y ↦ η (h⁻¹ • (y - (x + h • a))) • f y
  have hsplit : (fun y ↦ χ (h⁻¹ • (y - x)) • f y) = fun y ↦ ∑ a ∈ s, (u a * v a) y := by
    ext y
    rw [smul_eq_mul, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [u, v, Pi.mul_apply, smul_eq_mul, sub_add_eq_sub_sub, smul_sub _ (y - x),
      inv_smul_smul₀ hh.ne']
    ring
  have hu (a) (ha : a ∈ s) : ContDiff ℝ k (u a) ∧ ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (u a)) 2 :=
    contDiff_and_memLp_of_hasCompactSupport ((hg a ha).1.comp_inv_smul_sub h x)
      ((hg a ha).2.comp_inv_smul_sub hh.ne' x)
  have hv (a) : ContDiff ℝ k (v a) ∧ ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i (v a)) 2 :=
    contDiff_and_memLp_localization hη hηc hf hh.ne' (x + h • a)
  have hprod (a) (ha : a ∈ s) := hC₀ h hh _ _ (hu a ha).1 (hv a).1 (hu a ha).2 (hv a).2
  rw [hsplit, Finset.sum_mul]
  refine (semiclassicalSobolevNorm_sum_le s (fun a ha ↦ (hu a ha).1.mul (hv a).1)
    (fun a ha ↦ (hprod a ha).1) hh.le).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  -- Each profile `u a` has the unit-scale norm of `g a`.
  have hua : semiclassicalSobolevNorm k h (u a) = semiclassicalSobolevNorm k 1 (g a) :=
    semiclassicalSobolevNorm_comp_inv_smul_sub (hg a ha).1 hh x
  calc semiclassicalSobolevNorm k h (u a * v a)
      ≤ C₀ * semiclassicalSobolevNorm k h (u a) * semiclassicalSobolevNorm k h (v a) :=
        (hprod a ha).2
    _ ≤ C₀ * semiclassicalSobolevNorm k 1 (g a) * M := by
        rw [hua]
        exact mul_le_mul_of_nonneg_left (hM (x + h • a)) (hg0 a)

/-- *Equivalence of uniformly local norms.* Let $`2k > \dim E`, and let $`\eta \ne 0` and {lean}`χ`
be compactly supported cutoffs of class $`C^k`. There is a constant $`C \ge 0` such that for every
$`h > 0` and every $`f` of class $`C^k` whose localizations by {lean}`η` are bounded above, the
localizations by {lean}`χ` are bounded above and $`\|f\|_{k,h,\chi} \le C \|f\|_{k,h,\eta}`. -/
theorem exists_uniformlyLocalSemiclassicalSobolevNorm_le_mul (hk : finrank ℝ E < 2 * k)
    (hη : ContDiff ℝ k η) (hηc : HasCompactSupport η) (hη0 : η ≠ 0) {χ : E → ℝ}
    (hχ : ContDiff ℝ k χ) (hχc : HasCompactSupport χ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ f : E → ℝ, ContDiff ℝ k f →
      BddAbove (range fun x ↦ semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y) →
        BddAbove (range fun x ↦ semiclassicalSobolevNorm k h fun y ↦ χ (h⁻¹ • (y - x)) • f y) ∧
          uniformlyLocalSemiclassicalSobolevNorm k h χ f ≤
            C * uniformlyLocalSemiclassicalSobolevNorm k h η f := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_semiclassicalSobolevNorm_le_mul hk hη hηc hη0 hχ hχc
  refine ⟨C, hC0, fun h hh f hf hb ↦ ?_⟩
  have hle := hC h hh f hf _ (semiclassicalSobolevNorm_le_uniformlyLocalSemiclassicalSobolevNorm hb)
  exact ⟨⟨_, forall_mem_range.2 hle⟩, uniformlyLocalSemiclassicalSobolevNorm_le hle⟩

/-! ### Multiplication -/

/-- *Multiplication, uniformly in the scale.* Let $`2k > \dim E` and let {lean}`η` be a compactly
supported cutoff of class $`C^k`. There is a constant $`C \ge 0` such that for every $`h > 0` and
all $`f` and $`g` of class $`C^k`, if $`M` bounds all localizations
$`\|\eta (h^{-1} \cdot (\cdot - x)) g\|_{k,h}`, then at every centre $`x`

$`\|\eta (h^{-1} \cdot (\cdot - x)) f g\|_{k,h} \le C \|\eta (h^{-1} \cdot (\cdot - x)) f\|_{k,h} M`.
-/
theorem exists_forall_semiclassicalSobolevNorm_mul_le_mul (hk : finrank ℝ E < 2 * k)
    (hη : ContDiff ℝ k η) (hηc : HasCompactSupport η) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ f g : E → ℝ, ContDiff ℝ k f → ContDiff ℝ k g → ∀ M : ℝ,
      (∀ x, semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • g y) ≤ M) →
        ∀ x, semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • (f y * g y)) ≤
          C * semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • f y) * M := by
  rcases eq_or_ne η 0 with rfl | hη0
  · exact ⟨0, le_rfl, fun h _ f g _ _ M _ x ↦ by simp [← Pi.zero_def]⟩
  -- A smooth bump `χ` equal to one on the support of `η`, so that `η χ = η`.
  obtain ⟨R, hR, hsub⟩ := hηc.isCompact.isBounded.subset_closedBall_lt 0 0
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  have hηχ (z : E) : η z * χ z = η z := by
    by_cases hz : z ∈ tsupport η
    · rw [χ.one_of_mem_closedBall (hsub hz), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hχ : ContDiff ℝ k χ := χ.contDiff
  have hχc : HasCompactSupport χ := χ.hasCompactSupport
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_semiclassicalSobolevNorm_le_mul hk hη hηc hη0 hχ hχc
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_semiclassicalSobolevNorm_mul_le (E := E) hk
  refine ⟨C₀ * C₁, mul_nonneg hC₀0 hC₁0, fun h hh f g hf hg M hM x ↦ ?_⟩
  -- The localization of `f g` by `η` is the product of those of `f` by `η` and of `g` by `χ`.
  have hsplit : (fun y ↦ η (h⁻¹ • (y - x)) • (f y * g y)) =
      (fun y ↦ η (h⁻¹ • (y - x)) • f y) * fun y ↦ χ (h⁻¹ • (y - x)) • g y := by
    ext y
    simp only [Pi.mul_apply, smul_eq_mul]
    linear_combination (-(f y * g y)) * hηχ (h⁻¹ • (y - x))
  obtain ⟨hlf, hmf⟩ := contDiff_and_memLp_localization hη hηc hf hh.ne' x
  obtain ⟨hlg, hmg⟩ := contDiff_and_memLp_localization hχ hχc hg hh.ne' x
  rw [hsplit]
  calc _ ≤ C₀ * semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • f y) *
        semiclassicalSobolevNorm k h (fun y ↦ χ (h⁻¹ • (y - x)) • g y) :=
        (hC₀ h hh _ _ hlf hlg hmf hmg).2
    _ ≤ C₀ * semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • f y) * (C₁ * M) :=
        mul_le_mul_of_nonneg_left (hC₁ h hh g hg M hM x)
          (mul_nonneg hC₀0 (semiclassicalSobolevNorm_nonneg k hh.le _))
    _ = C₀ * C₁ * semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • f y) * M := by
        ring

/-- *The uniformly local norms form an algebra, uniformly in the scale.* Let $`2k > \dim E` and let
{lean}`η` be a compactly supported cutoff of class $`C^k`. There is a constant $`C \ge 0` such that
for every $`h > 0` and all $`f` and $`g` of class $`C^k` whose localizations by {lean}`η` are
bounded above, the localizations of $`f g` are bounded above and
$`\|f g\|_{k,h,\eta} \le C \|f\|_{k,h,\eta} \|g\|_{k,h,\eta}`. -/
theorem exists_uniformlyLocalSemiclassicalSobolevNorm_mul_le (hk : finrank ℝ E < 2 * k)
    (hη : ContDiff ℝ k η) (hηc : HasCompactSupport η) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ f g : E → ℝ, ContDiff ℝ k f → ContDiff ℝ k g →
      BddAbove (range fun x ↦ semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y) →
      BddAbove (range fun x ↦ semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • g y) →
        BddAbove (range fun x ↦
            semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • (f y * g y)) ∧
          uniformlyLocalSemiclassicalSobolevNorm k h η (fun y ↦ f y * g y) ≤
            C * uniformlyLocalSemiclassicalSobolevNorm k h η f *
              uniformlyLocalSemiclassicalSobolevNorm k h η g := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_semiclassicalSobolevNorm_mul_le_mul hk hη hηc
  refine ⟨C, hC0, fun h hh f g hf hg hbf hbg ↦ ?_⟩
  have hle (x : E) : semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • (f y * g y)) ≤
      C * uniformlyLocalSemiclassicalSobolevNorm k h η f *
        uniformlyLocalSemiclassicalSobolevNorm k h η g :=
    (hC h hh f g hf hg _
      (semiclassicalSobolevNorm_le_uniformlyLocalSemiclassicalSobolevNorm hbg) x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (semiclassicalSobolevNorm_le_uniformlyLocalSemiclassicalSobolevNorm hbf x) hC0)
        (uniformlyLocalSemiclassicalSobolevNorm_nonneg k hh.le η g))
  exact ⟨⟨_, forall_mem_range.2 hle⟩, uniformlyLocalSemiclassicalSobolevNorm_le hle⟩

/-! ### Multipliers and gauge equivalence -/

section Multiplier

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {B : ℝ}

/-- *Multipliers with semiclassical $`C^k` bounds on the uniformly local norm.* Let {lean}`η` be a
compactly supported cutoff of class $`C^k`, $`h > 0`, and {lean}`g` a scalar function of class
$`C^k` with $`h^i \|D^i g\| \le B` everywhere for $`i \le k`, such as a gauge transformation or a
cutoff varying on the scale {lean}`h`. For {lean}`f` of class $`C^k` whose localizations are bounded
above, the localizations of $`g \cdot f` are bounded above and

$`\|g \cdot f\|_{k,h,\eta} \le (k + 1) 2^k B \|f\|_{k,h,\eta}`.

The constant depends only on {lean}`k` and {lean}`B`. -/
theorem uniformlyLocalSemiclassicalSobolevNorm_smul_le {g : E → 𝕜} (hη : ContDiff ℝ k η)
    (hηc : HasCompactSupport η) (hg : ContDiff ℝ k g) (hf : ContDiff ℝ k f) (hh : 0 < h)
    (hB : ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i g x‖ ≤ B)
    (hb : BddAbove (range fun x ↦ semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y)) :
    BddAbove (range fun x ↦
        semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • g y • f y) ∧
      uniformlyLocalSemiclassicalSobolevNorm k h η (fun y ↦ g y • f y) ≤
        (k + 1) * 2 ^ k * B * uniformlyLocalSemiclassicalSobolevNorm k h η f := by
  have hB0 : 0 ≤ (k + 1) * 2 ^ k * B :=
    mul_nonneg (by positivity) (nonneg_of_forall_pow_mul_norm_iteratedFDeriv_le hB 0)
  have hle (x : E) : semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • g y • f y) ≤
      (k + 1) * 2 ^ k * B * uniformlyLocalSemiclassicalSobolevNorm k h η f := by
    -- Multiplication by `g` commutes with the localization.
    have hcomm : (fun y ↦ η (h⁻¹ • (y - x)) • g y • f y) =
        fun y ↦ g y • η (h⁻¹ • (y - x)) • f y := funext fun y ↦ smul_comm _ _ _
    obtain ⟨hloc, hm⟩ := contDiff_and_memLp_localization hη hηc hf hh.ne' x
    rw [hcomm]
    exact (semiclassicalSobolevNorm_smul_le_of_le_left hg hloc hm hh hB).2.trans
      (mul_le_mul_of_nonneg_left
        (semiclassicalSobolevNorm_le_uniformlyLocalSemiclassicalSobolevNorm hb x) hB0)
  exact ⟨⟨_, forall_mem_range.2 hle⟩, uniformlyLocalSemiclassicalSobolevNorm_le hle⟩

/-- *The localizations of a function with semiclassical $`C^k` bounds.* Let {lean}`η` be a compactly
supported cutoff of class $`C^k` and $`h > 0`. If {lean}`f` is of class $`C^k` with
$`h^i \|D^i f\| \le B` everywhere for $`i \le k`, then at every centre {lean}`x`

$`\|\eta (h^{-1} \cdot (\cdot - x)) f\|_{k,h} \le (k + 1) 2^k B \|\eta\|_{k,1}`,

a bound independent of {lean}`h` and of the centre. -/
theorem semiclassicalSobolevNorm_smul_le_mul_semiclassicalSobolevNorm_one (hη : ContDiff ℝ k η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ k f) (hh : 0 < h)
    (hB : ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i f x‖ ≤ B) (x : E) :
    semiclassicalSobolevNorm k h (fun y ↦ η (h⁻¹ • (y - x)) • f y) ≤
      (k + 1) * 2 ^ k * B * semiclassicalSobolevNorm k 1 η := by
  obtain ⟨hηx, hηm⟩ := contDiff_and_memLp_of_hasCompactSupport (hη.comp_inv_smul_sub h x)
    (hηc.comp_inv_smul_sub hh.ne' x)
  rw [← semiclassicalSobolevNorm_comp_inv_smul_sub hη hh x]
  exact (semiclassicalSobolevNorm_smul_le_of_le_right hηx hf hηm hh hB).2

/-- *The uniformly local norm of a function with semiclassical $`C^k` bounds.* Let {lean}`η` be a
compactly supported cutoff of class $`C^k` and $`h > 0`. If {lean}`f` is of class $`C^k` with
$`h^i \|D^i f\| \le B` everywhere for $`i \le k`, then the localizations of {lean}`f` are bounded
above and $`\|f\|_{k,h,\eta} \le (k + 1) 2^k B \|\eta\|_{k,1}`, a bound independent of {lean}`h`. -/
theorem uniformlyLocalSemiclassicalSobolevNorm_le_mul_semiclassicalSobolevNorm_one
    (hη : ContDiff ℝ k η) (hηc : HasCompactSupport η) (hf : ContDiff ℝ k f) (hh : 0 < h)
    (hB : ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    BddAbove (range fun x ↦ semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y) ∧
      uniformlyLocalSemiclassicalSobolevNorm k h η f ≤
        (k + 1) * 2 ^ k * B * semiclassicalSobolevNorm k 1 η := by
  have hle := semiclassicalSobolevNorm_smul_le_mul_semiclassicalSobolevNorm_one hη hηc hf hh hB
  exact ⟨⟨_, forall_mem_range.2 hle⟩, uniformlyLocalSemiclassicalSobolevNorm_le hle⟩

end Multiplier

section Gauge

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {B : ℝ}

/-- *Gauge equivalence of the uniformly local norms.* Let {lean}`η` be a compactly supported cutoff
of class $`C^k`, $`h > 0`, and {lean}`u` a gauge transformation of class $`C^k`, a function with
$`\|u\| = 1` everywhere, with $`h^i \|D^i u\| \le B` for $`i \le k`. For {lean}`f` of class $`C^k`
such that the localizations of $`u \cdot f` are bounded above, the localizations of {lean}`f` are
bounded above and

$`\|f\|_{k,h,\eta} \le (k + 1) 2^k B \|u \cdot f\|_{k,h,\eta}`.

Together with the bound $`\|u \cdot f\|_{k,h,\eta} \le (k + 1) 2^k B \|f\|_{k,h,\eta}`
({name}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm_smul_le`), gauge transformations with
semiclassical $`C^k` bounds preserve the uniformly local norms up to a constant depending only on
{lean}`k` and {lean}`B`. -/
theorem uniformlyLocalSemiclassicalSobolevNorm_le_mul_smul_of_norm_eq_one {u : E → 𝕜}
    (hη : ContDiff ℝ k η) (hηc : HasCompactSupport η) (hu : ContDiff ℝ k u)
    (hu1 : ∀ x, ‖u x‖ = 1) (hf : ContDiff ℝ k f) (hh : 0 < h)
    (hB : ∀ i ≤ k, ∀ x, h ^ i * ‖iteratedFDeriv ℝ i u x‖ ≤ B)
    (hb : BddAbove (range fun x ↦
      semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • u y • f y)) :
    BddAbove (range fun x ↦ semiclassicalSobolevNorm k h fun y ↦ η (h⁻¹ • (y - x)) • f y) ∧
      uniformlyLocalSemiclassicalSobolevNorm k h η f ≤
        (k + 1) * 2 ^ k * B * uniformlyLocalSemiclassicalSobolevNorm k h η (fun y ↦ u y • f y) := by
  -- The inverse gauge is the conjugate `ū`, whose derivatives have the norms of those of `u`.
  have hu' : ContDiff ℝ k fun y ↦ conj (u y) := by
    simpa [Function.comp_def] using (RCLike.conjCLE (K := 𝕜)).contDiff.comp hu
  have hB' (i : ℕ) (hi : i ≤ k) (x : E) :
      h ^ i * ‖iteratedFDeriv ℝ i (fun y ↦ conj (u y)) x‖ ≤ B := by
    have e := (RCLike.conjLIE (K := 𝕜)).norm_iteratedFDeriv_comp_left u x i
    simp only [Function.comp_def, RCLike.conjLIE_apply] at e
    rw [e]
    exact hB i hi x
  have hinv (y : E) : conj (u y) • u y • f y = f y := by
    rw [smul_smul, RCLike.conj_mul, hu1, RCLike.ofReal_one, one_pow, one_smul]
  have := uniformlyLocalSemiclassicalSobolevNorm_smul_le (f := fun y ↦ u y • f y) hη hηc hu'
    (hu.smul hf) hh hB' hb
  simpa only [hinv] using this

end Gauge

end TauCeti
