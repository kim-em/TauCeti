/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Semiclassical.Mixed
public import TauCeti.Analysis.Sobolev.Semiclassical.UniformlyLocal.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniformly local mixed semiclassical Sobolev norms in a tube

Let $`E` be a finite-dimensional real inner product space and $`V` a subspace of $`E`, the normal
directions of a tube, with orthogonal complement $`V^\perp`, the horizontal directions. The mixed
semiclassical Sobolev norm $`\|f\|_{j,h,V}` ({name}`Submodule.mixedSemiclassicalSobolevNorm`)
weights each normal derivative by the scale $`h`, leaves the horizontal derivatives unscaled and
normalizes the volume by $`h^{\dim V}`. It measures the total size of a field concentrated at the
scale $`h` around a submanifold.

The *uniformly local* form of this norm measures the size of $`f` on every box of normal size
comparable to $`h` and horizontal size comparable to one, and not how many such boxes $`f` occupies.
With the normal dilation $`N_t` = {name}`Submodule.normalDilation` $`V` $`t`, which fixes $`V^\perp`
and multiplies $`V` by $`t`, and a compactly supported cutoff $`\eta`, the localization of $`f`
about a centre $`x` is $`y \mapsto \eta (N_{h^{-1}} (y - x)) f(y)`, and

$`\|f\|_{j,h,V,\eta} = \sup_x \|\eta (N_{h^{-1}} (\cdot - x)) f\|_{j,h,V}`

({forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm`). These are the norms of the
rescaled fields near a pseudoholomorphic curve in Taubes's analysis of the Seiberg–Witten equations
with a large parameter $`r`, at the scale $`h = (2r)^{-1/2}`: the fields are controlled on every box
of that shape along the curve, uniformly in $`h`, while the curve and its tube have size of order
one.

*Basic properties.* The norm is invariant under negation, homogeneous, subadditive for a compactly
supported cutoff of class $`C^j`, $`h > 0` and fields of class $`C^j` whose localizations are
bounded above, and invariant under translations of $`f`
({forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_neg`,
{forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_const_smul`,
{forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_add_le`,
{forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_comp_sub`).

*Rescaling.* Read in the normal coordinate rescaled by $`h`, the localization about $`x` at scale
$`h` is the localization of $`f \circ N_h` about $`N_{h^{-1}} x` at scale one
({forward}`Submodule.mixedSemiclassicalSobolevNorm_localization_eq`), so
$`\|f\|_{j,h,V,\eta} = \|f \circ N_h\|_{j,1,V,\eta}`
({forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_eq_comp_normalDilation`). At scale
one the mixed norm is equivalent to the ordinary Sobolev norm, so the uniformly local mixed norm at
scale $`h` is equivalent to the isotropic uniformly local norm at scale one of the dilated field
$`f \circ N_h` ({name}`TauCeti.uniformlyLocalSemiclassicalSobolevNorm`), with constants depending
only on $`j`
({forward (full := Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul_uniformlyLocalSemiclassicalSobolevNorm)}`uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul_uniformlyLocalSemiclassicalSobolevNorm`,
{forward (full := Submodule.uniformlyLocalSemiclassicalSobolevNorm_le_mul_uniformlyLocalMixedSemiclassicalSobolevNorm)}`uniformlyLocalSemiclassicalSobolevNorm_le_mul_uniformlyLocalMixedSemiclassicalSobolevNorm`).
Through this equivalence the estimates for the isotropic norms transfer, and for $`2j > \dim E` and
real-valued functions they hold with constants independent of $`h` and of the centre:

* *Evaluation.* $`|\eta(0)| |f(x)| \le C \|\eta (N_{h^{-1}} (\cdot - x)) f\|_{j,h,V}`, hence
  $`|\eta(0)| |f(x)| \le C \|f\|_{j,h,V,\eta}`
  ({forward}`Submodule.exists_norm_mul_norm_le_mul_mixedSemiclassicalSobolevNorm`,
  {forward}`Submodule.exists_norm_mul_norm_le_mul_uniformlyLocalMixedSemiclassicalSobolevNorm`).
* *Equivalence of cutoffs.* For compactly supported cutoffs $`\eta \ne 0` and $`\chi` of class
  $`C^j`, $`\|f\|_{j,h,V,\chi} \le C \|f\|_{j,h,V,\eta}`
  ({forward}`Submodule.exists_forall_mixedSemiclassicalSobolevNorm_le_mul`,
  {forward}`Submodule.exists_uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul`).
* *Multiplication.* $`\|f g\|_{j,h,V,\eta} \le C \|f\|_{j,h,V,\eta} \|g\|_{j,h,V,\eta}`
  ({forward}`Submodule.exists_forall_mixedSemiclassicalSobolevNorm_mul_le_mul`,
  {forward}`Submodule.exists_uniformlyLocalMixedSemiclassicalSobolevNorm_mul_le`).

Multiplication by a scalar function $`g` with the mixed bounds
$`h^{n - a} \|\partial^{a, n - a} g\| \le B` for $`a \le n \le j`, such as a cutoff or a gauge
transformation varying on the scale $`h` in the normal directions and on the scale one along the
tube, commutes with the localizations, so it is bounded,
$`\|g \cdot f\|_{j,h,V,\eta} \le (j + 1)^2 8^j B \|f\|_{j,h,V,\eta}`, in every dimension and for
every $`j` ({forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_smul_le`), and a gauge
transformation $`u`, $`\|u\| = 1`, with these bounds preserves the norm up to the same constant
({forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul_smul_of_norm_eq_one`). A
function $`f` with these bounds itself has localizations bounded independently of $`h` and of the
centre, $`\|f\|_{j,h,V,\eta} \le (j + 1)^2 8^j B \|\eta\|_{j,1,V}`
({forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul_mixedSemiclassicalSobolevNorm_one`).

The norms are real-valued suprema: a supremum over centres is only meaningful when the localized
norms are bounded above, which the statements about $`\|\cdot\|_{j,h,V,\eta}` assume.

## Main definitions

* {forward}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm`: applied to $`V`, $`j`, $`h`,
  $`\eta` and $`f`, the norm $`\sup_x \|\eta (N_{h^{-1}} (\cdot - x)) f\|_{j,h,V}`.

## References

* T. Kato, _The Cauchy problem for quasi-linear symmetric hyperbolic systems_, Arch. Rational
  Mech. Anal. 58 (1975), 181–205 (uniformly local Sobolev spaces).
* C. H. Taubes, _Gr ⇒ SW: from pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace Submodule

open MeasureTheory Module Set TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : Submodule ℝ E) [V.HasOrthogonalProjection] {j : ℕ} {h : ℝ} {η : E → ℝ} {f g : E → F}

/-- The *uniformly local mixed semiclassical Sobolev norm* of order {lean}`j` at scale {lean}`h`
along the normal subspace {lean}`V` with cutoff {lean}`η`: the supremum over all centres $`x` of the
mixed norms $`\|\eta (N_{h^{-1}} (\cdot - x)) \cdot f\|_{j,h,V}` of the localizations of {lean}`f`
to the boxes of normal size comparable to {lean}`h` and horizontal size comparable to one, where
$`N_t = \operatorname{normalDilation}(V, t)`. It is meaningful when these norms are bounded above,
and is then their least upper bound; otherwise it is $`0`. -/
def uniformlyLocalMixedSemiclassicalSobolevNorm (j : ℕ) (h : ℝ) (η : E → ℝ) (f : E → F) : ℝ :=
  ⨆ x : E, V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y

theorem uniformlyLocalMixedSemiclassicalSobolevNorm_def (j : ℕ) (h : ℝ) (η : E → ℝ) (f : E → F) :
    V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f =
      ⨆ x : E, V.mixedSemiclassicalSobolevNorm j h fun y ↦
        η (V.normalDilation h⁻¹ (y - x)) • f y :=
  (rfl)

theorem uniformlyLocalMixedSemiclassicalSobolevNorm_nonneg (j : ℕ) (hh : 0 ≤ h) (η : E → ℝ)
    (f : E → F) : 0 ≤ V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f :=
  Real.iSup_nonneg fun _ ↦ V.mixedSemiclassicalSobolevNorm_nonneg j hh _

@[simp]
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_zero (j : ℕ) (h : ℝ) (η : E → ℝ) :
    V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (0 : E → F) = 0 := by
  simp only [uniformlyLocalMixedSemiclassicalSobolevNorm, Pi.zero_apply, smul_zero]
  rw [← Pi.zero_def, mixedSemiclassicalSobolevNorm_zero, ciSup_const]

/-- The uniformly local mixed norm is invariant under negation. -/
@[simp]
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_neg (j : ℕ) (h : ℝ) (η : E → ℝ) (f : E → F) :
    V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (-f) =
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f := by
  refine iSup_congr fun x ↦ ?_
  rw [← V.mixedSemiclassicalSobolevNorm_neg j h (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y)]
  congr 1
  ext y
  simp only [Pi.neg_apply, smul_neg]

/-- *Homogeneity of the uniformly local mixed norm.*
$`\|c f\|_{j,h,V,\eta} = |c| \|f\|_{j,h,V,\eta}`. -/
@[simp]
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_const_smul (j : ℕ) (h c : ℝ) (η : E → ℝ)
    (f : E → F) :
    V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (c • f) =
      |c| * V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f := by
  rw [uniformlyLocalMixedSemiclassicalSobolevNorm, uniformlyLocalMixedSemiclassicalSobolevNorm,
    Real.mul_iSup_of_nonneg (abs_nonneg c)]
  refine iSup_congr fun x ↦ ?_
  rw [← mixedSemiclassicalSobolevNorm_const_smul]
  congr 1
  ext y
  simp only [Pi.smul_apply]
  exact smul_comm _ _ _

/-- Each localization is bounded by the uniformly local mixed norm, when the localizations are
bounded above. -/
theorem mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y))
    (x : E) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ≤
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f :=
  le_ciSup hb x

/-- A common bound for all localizations bounds the uniformly local mixed norm. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_le {M : ℝ}
    (hM : ∀ x, V.mixedSemiclassicalSobolevNorm j h
      (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ≤ M) :
    V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f ≤ M :=
  ciSup_le hM

/-- *Translation invariance.* The uniformly local mixed norm of $`f (\cdot - a)` is that of
{lean}`f`. -/
@[simp]
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_comp_sub (j : ℕ) (h : ℝ) (η : E → ℝ)
    (f : E → F) (a : E) :
    V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (fun y ↦ f (y - a)) =
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f := by
  -- The localization of `f (· - a)` about `x` is the translate of the localization of `f` about
  -- `x - a`.
  have hloc (x : E) : V.mixedSemiclassicalSobolevNorm j h
      (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f (y - a)) =
        V.mixedSemiclassicalSobolevNorm j h fun y ↦
          η (V.normalDilation h⁻¹ (y - (x - a))) • f y := by
    rw [← V.mixedSemiclassicalSobolevNorm_comp_sub j h
      (fun y ↦ η (V.normalDilation h⁻¹ (y - (x - a))) • f y) a]
    simp only [sub_sub_sub_cancel_right]
  simp only [uniformlyLocalMixedSemiclassicalSobolevNorm, hloc]
  exact (Equiv.subRight a).iSup_comp (g := fun x ↦
    V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y)

/-! ### Rescaling -/

/-- *The localizations read in the rescaled normal coordinate.* For $`h > 0`, the localization of
{lean}`f` about {lean}`x` at scale {lean}`h` has the mixed norm at scale one of the localization of
$`f \circ N_h` about $`N_{h^{-1}} x` at scale one, where
$`N_t = \operatorname{normalDilation}(V, t)`. No smoothness of {lean}`η` or {lean}`f` is needed. -/
theorem mixedSemiclassicalSobolevNorm_localization_eq (j : ℕ) (η : E → ℝ) (f : E → F)
    (hh : 0 < h) (x : E) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) =
      V.mixedSemiclassicalSobolevNorm j 1 fun y ↦
        η (y - V.normalDilation h⁻¹ x) • f (V.normalDilation h y) := by
  rw [V.mixedSemiclassicalSobolevNorm_eq_comp_normalDilation j _ hh]
  congr 1
  ext y
  rw [Function.comp_apply, map_sub, V.normalDilation_inv_normalDilation hh.ne']

/-- *The uniformly local mixed norm at scale {lean}`h` is the norm at scale one of the normally
dilated field.* For $`h > 0`, $`\|f\|_{j,h,V,\eta} = \|f \circ N_h\|_{j,1,V,\eta}`, where
$`N_h = \operatorname{normalDilation}(V, h)`. No smoothness of {lean}`η` or {lean}`f` is needed. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_eq_comp_normalDilation (j : ℕ) (η : E → ℝ)
    (f : E → F) (hh : 0 < h) :
    V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f =
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j 1 η (f ∘ V.normalDilation h) := by
  have hloc (x : E) :
      V.mixedSemiclassicalSobolevNorm j h (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) =
        V.mixedSemiclassicalSobolevNorm j 1 fun y ↦
          η (V.normalDilation 1⁻¹ (y - V.normalDilation h⁻¹ x)) •
            (f ∘ V.normalDilation h) y := by
    rw [V.mixedSemiclassicalSobolevNorm_localization_eq j η f hh x]
    simp only [inv_one, normalDilation_one, ContinuousLinearMap.id_apply, Function.comp_apply]
  simp only [uniformlyLocalMixedSemiclassicalSobolevNorm, hloc]
  have := (V.normalDilationEquiv (inv_ne_zero hh.ne')).surjective.iSup_comp fun x ↦
    V.mixedSemiclassicalSobolevNorm j 1 fun y ↦
      η (V.normalDilation 1⁻¹ (y - x)) • (f ∘ V.normalDilation h) y
  simpa only [coeFn_normalDilationEquiv] using this

/-! ### Comparison with the isotropic uniformly local norms -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a compactly supported cutoff {lean}`η` of class $`C^j`, {lean}`f` of class $`C^j` and
$`h \ne 0`, each localization $`y \mapsto \eta (N_{h^{-1}} (y - x)) \cdot f y` is of class $`C^j`
with compact support. -/
theorem contDiff_and_hasCompactSupport_localization (hη : ContDiff ℝ j η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ j f) (hh : h ≠ 0) (x : E) :
    ContDiff ℝ j (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ∧
      HasCompactSupport fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y := by
  have hc : HasCompactSupport fun y ↦ η (V.normalDilation h⁻¹ (y - x)) := by
    convert hηc.comp_homeomorph
      ((Homeomorph.subRight x).trans (V.normalDilationEquiv (inv_ne_zero hh)).toHomeomorph) using 1
    ext y
    simp
  exact ⟨(hη.comp ((V.normalDilation h⁻¹).contDiff.comp (contDiff_id.sub contDiff_const))).smul hf,
    hc.smul_right⟩

/-- For a compactly supported cutoff {lean}`η` of class $`C^j`, {lean}`f` of class $`C^j` and
$`h \ne 0`, each localization $`y \mapsto \eta (N_{h^{-1}} (y - x)) \cdot f y` is of class $`C^j`
with square-integrable mixed derivatives through total order {lean}`j`. -/
theorem contDiff_and_memLp_localization (hη : ContDiff ℝ j η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ j f) (hh : h ≠ 0) (x : E) :
    ContDiff ℝ j (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ∧
      ∀ n ≤ j, ∀ a ≤ n, MemLp (V.mixedIteratedFDeriv n a fun y ↦
        η (V.normalDilation h⁻¹ (y - x)) • f y) 2 := by
  obtain ⟨hl, hc⟩ := V.contDiff_and_hasCompactSupport_localization hη hηc hf hh x
  exact ⟨hl, fun n hn a _ ↦ V.memLp_mixedIteratedFDeriv
    (hl.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hn) hc) a⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- At scale one, the isotropic localization
$`y \mapsto \eta ((1 : \mathbb{R})^{-1} \cdot (y - x')) \cdot f y` is
$`y \mapsto \eta (y - x') \cdot f y`. -/
private theorem localization_one (η : E → ℝ) (f : E → F) (x' : E) :
    (fun y ↦ η ((1 : ℝ)⁻¹ • (y - x')) • f y) = fun y ↦ η (y - x') • f y := by
  simp only [inv_one, one_smul]

/-- *The localizations are controlled by isotropic localizations of the dilated field.* For a
compactly supported cutoff {lean}`η` of class $`C^j`, {lean}`f` of class $`C^j` and $`h > 0`, the
localization of {lean}`f` about {lean}`x` at scale {lean}`h` along {lean}`V` is bounded by $`j + 1`
times the localization of $`f \circ N_h` about $`N_{h^{-1}} x` in the isotropic semiclassical norm
at scale one. -/
theorem mixedSemiclassicalSobolevNorm_localization_le_mul (hη : ContDiff ℝ j η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ j f) (hh : 0 < h) (x : E) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ≤
      (j + 1) * semiclassicalSobolevNorm j 1 fun y ↦
        η ((1 : ℝ)⁻¹ • (y - V.normalDilation h⁻¹ x)) • f (V.normalDilation h y) := by
  obtain ⟨hl, hc⟩ := V.contDiff_and_hasCompactSupport_localization hη hηc
    (hf.comp (V.normalDilation h).contDiff) one_ne_zero (V.normalDilation h⁻¹ x)
  simp only [inv_one, normalDilation_one, ContinuousLinearMap.id_apply, Function.comp_apply]
    at hl hc
  rw [V.mixedSemiclassicalSobolevNorm_localization_eq j η f hh x, localization_one]
  exact V.mixedSemiclassicalSobolevNorm_one_le_mul_semiclassicalSobolevNorm_one fun n hn ↦
    hl.memLp_iteratedFDeriv_of_hasCompactSupport (by exact_mod_cast hn) hc

/-- *The isotropic localizations of the dilated field are controlled by the localizations.* For a
compactly supported cutoff {lean}`η` of class $`C^j`, {lean}`f` of class $`C^j` and $`h > 0`, the
localization of $`f \circ N_h` about $`N_{h^{-1}} x` in the isotropic semiclassical norm at scale
one is bounded by $`2^j` times the localization of {lean}`f` about {lean}`x` at scale {lean}`h`
along {lean}`V`. -/
theorem semiclassicalSobolevNorm_localization_le_mul (hη : ContDiff ℝ j η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ j f) (hh : 0 < h) (x : E) :
    semiclassicalSobolevNorm j 1
        (fun y ↦ η ((1 : ℝ)⁻¹ • (y - V.normalDilation h⁻¹ x)) • f (V.normalDilation h y)) ≤
      2 ^ j * V.mixedSemiclassicalSobolevNorm j h
        (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) := by
  obtain ⟨hl, hm⟩ := V.contDiff_and_memLp_localization hη hηc
    (hf.comp (V.normalDilation h).contDiff) one_ne_zero (V.normalDilation h⁻¹ x)
  simp only [inv_one, normalDilation_one, ContinuousLinearMap.id_apply, Function.comp_apply]
    at hl hm
  rw [V.mixedSemiclassicalSobolevNorm_localization_eq j η f hh x, localization_one]
  exact (V.memLp_iteratedFDeriv_and_semiclassicalSobolevNorm_one_le hl hm).2

/-- *The uniformly local mixed norm is controlled by the isotropic one of the dilated field.* For a
compactly supported cutoff {lean}`η` of class $`C^j`, {lean}`f` of class $`C^j` and $`h > 0`, if the
isotropic localizations of $`f \circ N_h` at scale one are bounded above, so are the localizations
of {lean}`f` at scale {lean}`h` along {lean}`V`, and
$`\|f\|_{j,h,V,\eta} \le (j + 1) \|f \circ N_h\|_{j,1,\eta}`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul_uniformlyLocalSemiclassicalSobolevNorm
    (hη : ContDiff ℝ j η) (hηc : HasCompactSupport η) (hf : ContDiff ℝ j f) (hh : 0 < h)
    (hb : BddAbove (range fun x ↦ semiclassicalSobolevNorm j 1 fun y ↦
      η ((1 : ℝ)⁻¹ • (y - x)) • (f ∘ V.normalDilation h) y)) :
    BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ∧
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f ≤
        (j + 1) * uniformlyLocalSemiclassicalSobolevNorm j 1 η (f ∘ V.normalDilation h) := by
  have hle (x : E) : V.mixedSemiclassicalSobolevNorm j h
      (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ≤
        (j + 1) * uniformlyLocalSemiclassicalSobolevNorm j 1 η (f ∘ V.normalDilation h) :=
    (V.mixedSemiclassicalSobolevNorm_localization_le_mul hη hηc hf hh x).trans
      (mul_le_mul_of_nonneg_left
        (semiclassicalSobolevNorm_le_uniformlyLocalSemiclassicalSobolevNorm hb _) (by positivity))
  exact ⟨⟨_, forall_mem_range.2 hle⟩, V.uniformlyLocalMixedSemiclassicalSobolevNorm_le hle⟩

/-- If {lean}`M` bounds all localizations of {lean}`f` at scale {lean}`h` along {lean}`V`, then
$`2^j M` bounds all isotropic localizations of $`f \circ N_h` at scale one. -/
private theorem semiclassicalSobolevNorm_localization_le_of_forall (hη : ContDiff ℝ j η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ j f) (hh : 0 < h) {M : ℝ}
    (hM : ∀ x, V.mixedSemiclassicalSobolevNorm j h
      (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ≤ M) (x' : E) :
    semiclassicalSobolevNorm j 1
        (fun y ↦ η ((1 : ℝ)⁻¹ • (y - x')) • (f ∘ V.normalDilation h) y) ≤ 2 ^ j * M := by
  have := V.semiclassicalSobolevNorm_localization_le_mul hη hηc hf hh (V.normalDilation h x')
  rw [V.normalDilation_inv_normalDilation hh.ne'] at this
  exact this.trans (mul_le_mul_of_nonneg_left (hM _) (by positivity))

/-- *The isotropic uniformly local norm of the dilated field is controlled by the uniformly local
mixed norm.* For a compactly supported cutoff {lean}`η` of class $`C^j`, {lean}`f` of class $`C^j`
and $`h > 0`, if the localizations of {lean}`f` at scale {lean}`h` along {lean}`V` are bounded
above, so are the isotropic localizations of $`f \circ N_h` at scale one, and
$`\|f \circ N_h\|_{j,1,\eta} \le 2^j \|f\|_{j,h,V,\eta}`. -/
theorem uniformlyLocalSemiclassicalSobolevNorm_le_mul_uniformlyLocalMixedSemiclassicalSobolevNorm
    (hη : ContDiff ℝ j η) (hηc : HasCompactSupport η) (hf : ContDiff ℝ j f) (hh : 0 < h)
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y)) :
    BddAbove (range fun x ↦ semiclassicalSobolevNorm j 1 fun y ↦
        η ((1 : ℝ)⁻¹ • (y - x)) • (f ∘ V.normalDilation h) y) ∧
      uniformlyLocalSemiclassicalSobolevNorm j 1 η (f ∘ V.normalDilation h) ≤
        2 ^ j * V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f := by
  have hle (x' : E) : semiclassicalSobolevNorm j 1
      (fun y ↦ η ((1 : ℝ)⁻¹ • (y - x')) • (f ∘ V.normalDilation h) y) ≤
        2 ^ j * V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f :=
    V.semiclassicalSobolevNorm_localization_le_of_forall hη hηc hf hh
      (V.mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm hb) x'
  exact ⟨⟨_, forall_mem_range.2 hle⟩, uniformlyLocalSemiclassicalSobolevNorm_le hle⟩

/-! ### Subadditivity and evaluation -/

/-- *The triangle inequality for the uniformly local mixed norm.* For a compactly supported cutoff
{lean}`η` of class $`C^j`, $`h > 0` and {lean}`f`, {lean}`g` of class $`C^j` whose localizations are
bounded above, the localizations of $`f + g` are bounded above and
$`\|f + g\|_{j,h,V,\eta} \le \|f\|_{j,h,V,\eta} + \|g\|_{j,h,V,\eta}`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_add_le (hη : ContDiff ℝ j η)
    (hηc : HasCompactSupport η) (hf : ContDiff ℝ j f) (hg : ContDiff ℝ j g) (hh : 0 < h)
    (hbf : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y))
    (hbg : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • g y)) :
    BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • (f + g) y) ∧
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (f + g) ≤
        V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f +
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η g := by
  have hle (x : E) : V.mixedSemiclassicalSobolevNorm j h
      (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • (f + g) y) ≤
        V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f +
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η g := by
    have hsplit : (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • (f + g) y) =
        (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) +
          fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • g y := by
      ext y
      simp only [Pi.add_apply, smul_add]
    obtain ⟨hlf, hmf⟩ := V.contDiff_and_memLp_localization hη hηc hf hh.ne' x
    rw [hsplit]
    exact (V.mixedSemiclassicalSobolevNorm_add_le hlf
      (V.contDiff_and_memLp_localization hη hηc hg hh.ne' x).1 hmf hh.le).trans
      (add_le_add
        (V.mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm hbf x)
        (V.mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm hbg x))
  exact ⟨⟨_, forall_mem_range.2 hle⟩, V.uniformlyLocalMixedSemiclassicalSobolevNorm_le hle⟩

/-- *Evaluation, uniformly in the scale.* If $`2j > \dim E`, there is a constant $`C \ge 0` such
that for every $`h > 0`, every compactly supported cutoff $`\eta` of class $`C^j`, every $`f` of
class $`C^j` and every point $`x`,
$`|\eta(0)| |f(x)| \le C \|\eta (N_{h^{-1}} (\cdot - x)) f\|_{j,h,V}`. -/
theorem exists_norm_mul_norm_le_mul_mixedSemiclassicalSobolevNorm (hj : finrank ℝ E < 2 * j) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ η f : E → ℝ, ContDiff ℝ j η → HasCompactSupport η →
      ContDiff ℝ j f → ∀ x, ‖η 0‖ * ‖f x‖ ≤
        C * V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y := by
  obtain ⟨C, hC0, hC⟩ := V.exists_norm_le_mul_mixedSemiclassicalSobolevNorm hj
  refine ⟨C, hC0, fun h hh η f hη hηc hf x ↦ ?_⟩
  obtain ⟨hl, hm⟩ := V.contDiff_and_memLp_localization hη hηc hf hh.ne' x
  have := hC h hh _ hl hm x
  rwa [sub_self, map_zero, smul_eq_mul, norm_mul] at this

/-- *Evaluation by the uniformly local mixed norm.* If $`2j > \dim E`, there is a constant
$`C \ge 0` such that for every $`h > 0`, every compactly supported cutoff $`\eta` of class $`C^j`
and every $`f` of class $`C^j` whose localizations are bounded above,
$`|\eta(0)| |f(x)| \le C \|f\|_{j,h,V,\eta}` at every point. -/
theorem exists_norm_mul_norm_le_mul_uniformlyLocalMixedSemiclassicalSobolevNorm
    (hj : finrank ℝ E < 2 * j) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ η f : E → ℝ, ContDiff ℝ j η → HasCompactSupport η →
      ContDiff ℝ j f → BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) →
        ∀ x, ‖η 0‖ * ‖f x‖ ≤ C * V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f := by
  obtain ⟨C, hC0, hC⟩ := V.exists_norm_mul_norm_le_mul_mixedSemiclassicalSobolevNorm hj
  refine ⟨C, hC0, fun h hh η f hη hηc hf hb x ↦ (hC h hh η f hη hηc hf x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (V.mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm hb x) hC0

/-! ### Equivalence of cutoffs and multiplication -/

/-- *Equivalence of cutoffs.* Let $`2j > \dim E`, and let $`\eta \ne 0` and {lean}`χ` be compactly
supported cutoffs of class $`C^j`. There is a constant $`C \ge 0` such that for every $`h > 0` and
every $`f` of class $`C^j`, if $`M` bounds all localizations
$`\|\eta (N_{h^{-1}} (\cdot - x)) f\|_{j,h,V}`, then $`C M` bounds all localizations
$`\|\chi (N_{h^{-1}} (\cdot - x)) f\|_{j,h,V}`. -/
theorem exists_forall_mixedSemiclassicalSobolevNorm_le_mul (hj : finrank ℝ E < 2 * j)
    (hη : ContDiff ℝ j η) (hηc : HasCompactSupport η) (hη0 : η ≠ 0) {χ : E → ℝ}
    (hχ : ContDiff ℝ j χ) (hχc : HasCompactSupport χ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ f : E → ℝ, ContDiff ℝ j f → ∀ M : ℝ,
      (∀ x, V.mixedSemiclassicalSobolevNorm j h
        (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ≤ M) →
        ∀ x, V.mixedSemiclassicalSobolevNorm j h
          (fun y ↦ χ (V.normalDilation h⁻¹ (y - x)) • f y) ≤ C * M := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_semiclassicalSobolevNorm_le_mul hj hη hηc hη0 hχ hχc
  refine ⟨(j + 1) * C * 2 ^ j, by positivity, fun h hh f hf M hM x ↦ ?_⟩
  -- Pass to the isotropic localizations of the dilated field at scale one, where the cutoffs are
  -- equivalent, and back.
  have hχx := hC 1 one_pos _ (hf.comp (V.normalDilation h).contDiff) _
    (V.semiclassicalSobolevNorm_localization_le_of_forall hη hηc hf hh hM) (V.normalDilation h⁻¹ x)
  calc _ ≤ (j + 1) * semiclassicalSobolevNorm j 1 (fun y ↦
          χ ((1 : ℝ)⁻¹ • (y - V.normalDilation h⁻¹ x)) • f (V.normalDilation h y)) :=
        V.mixedSemiclassicalSobolevNorm_localization_le_mul hχ hχc hf hh x
    _ ≤ (j + 1) * (C * (2 ^ j * M)) := mul_le_mul_of_nonneg_left hχx (by positivity)
    _ = (j + 1) * C * 2 ^ j * M := by ring

/-- *Equivalence of uniformly local mixed norms.* Let $`2j > \dim E`, and let $`\eta \ne 0` and
{lean}`χ` be compactly supported cutoffs of class $`C^j`. There is a constant $`C \ge 0` such that
for every $`h > 0` and every $`f` of class $`C^j` whose localizations by {lean}`η` are bounded
above, the localizations by {lean}`χ` are bounded above and
$`\|f\|_{j,h,V,\chi} \le C \|f\|_{j,h,V,\eta}`. -/
theorem exists_uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul (hj : finrank ℝ E < 2 * j)
    (hη : ContDiff ℝ j η) (hηc : HasCompactSupport η) (hη0 : η ≠ 0) {χ : E → ℝ}
    (hχ : ContDiff ℝ j χ) (hχc : HasCompactSupport χ) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ f : E → ℝ, ContDiff ℝ j f →
      BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) →
        BddAbove (range fun x ↦
          V.mixedSemiclassicalSobolevNorm j h fun y ↦ χ (V.normalDilation h⁻¹ (y - x)) • f y) ∧
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h χ f ≤
            C * V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f := by
  obtain ⟨C, hC0, hC⟩ := V.exists_forall_mixedSemiclassicalSobolevNorm_le_mul hj hη hηc hη0 hχ hχc
  refine ⟨C, hC0, fun h hh f hf hb ↦ ?_⟩
  have hle := hC h hh f hf _
    (V.mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm hb)
  exact ⟨⟨_, forall_mem_range.2 hle⟩, V.uniformlyLocalMixedSemiclassicalSobolevNorm_le hle⟩

/-- *Multiplication, uniformly in the scale.* Let $`2j > \dim E` and let {lean}`η` be a compactly
supported cutoff of class $`C^j`. There is a constant $`C \ge 0` such that for every $`h > 0` and
all $`f` and $`g` of class $`C^j`, if $`M` bounds all localizations
$`\|\eta (N_{h^{-1}} (\cdot - x)) g\|_{j,h,V}`, then at every centre $`x`

$`\|\eta (N_{h^{-1}} (\cdot - x)) f g\|_{j,h,V} \le C \|\eta (N_{h^{-1}} (\cdot - x)) f\|_{j,h,V} M`.
-/
theorem exists_forall_mixedSemiclassicalSobolevNorm_mul_le_mul (hj : finrank ℝ E < 2 * j)
    (hη : ContDiff ℝ j η) (hηc : HasCompactSupport η) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ f g : E → ℝ, ContDiff ℝ j f → ContDiff ℝ j g → ∀ M : ℝ,
      (∀ x, V.mixedSemiclassicalSobolevNorm j h
        (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • g y) ≤ M) →
        ∀ x, V.mixedSemiclassicalSobolevNorm j h
            (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • (f y * g y)) ≤
          C * V.mixedSemiclassicalSobolevNorm j h
            (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) * M := by
  obtain ⟨C, hC0, hC⟩ := exists_forall_semiclassicalSobolevNorm_mul_le_mul hj hη hηc
  refine ⟨(j + 1) * C * 4 ^ j, by positivity, fun h hh f g hf hg M hM x ↦ ?_⟩
  have hM0 : 0 ≤ M := (V.mixedSemiclassicalSobolevNorm_nonneg j hh.le _).trans (hM 0)
  -- Pass to the isotropic localizations of the dilated fields at scale one, where the product
  -- estimate holds, and back.
  have hfgx := hC 1 one_pos _ _ (hf.comp (V.normalDilation h).contDiff)
    (hg.comp (V.normalDilation h).contDiff) _
    (V.semiclassicalSobolevNorm_localization_le_of_forall hη hηc hg hh hM) (V.normalDilation h⁻¹ x)
  have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  calc _ ≤ (j + 1) * semiclassicalSobolevNorm j 1 (fun y ↦
          η ((1 : ℝ)⁻¹ • (y - V.normalDilation h⁻¹ x)) •
            (f (V.normalDilation h y) * g (V.normalDilation h y))) :=
        V.mixedSemiclassicalSobolevNorm_localization_le_mul (f := fun y ↦ f y * g y) hη hηc
          (hf.mul hg) hh x
    _ ≤ (j + 1) * (C * semiclassicalSobolevNorm j 1 (fun y ↦
          η ((1 : ℝ)⁻¹ • (y - V.normalDilation h⁻¹ x)) • f (V.normalDilation h y)) *
            (2 ^ j * M)) := mul_le_mul_of_nonneg_left hfgx (by positivity)
    _ ≤ (j + 1) * (C * (2 ^ j * V.mixedSemiclassicalSobolevNorm j h
          (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y)) * (2 ^ j * M)) := by
        gcongr
        exact V.semiclassicalSobolevNorm_localization_le_mul hη hηc hf hh x
    _ = _ := by rw [h4]; ring

/-- *The uniformly local mixed norms form an algebra, uniformly in the scale.* Let $`2j > \dim E`
and let {lean}`η` be a compactly supported cutoff of class $`C^j`. There is a constant $`C \ge 0`
such that for every $`h > 0` and all $`f` and $`g` of class $`C^j` whose localizations by {lean}`η`
are bounded above, the localizations of $`f g` are bounded above and
$`\|f g\|_{j,h,V,\eta} \le C \|f\|_{j,h,V,\eta} \|g\|_{j,h,V,\eta}`. -/
theorem exists_uniformlyLocalMixedSemiclassicalSobolevNorm_mul_le (hj : finrank ℝ E < 2 * j)
    (hη : ContDiff ℝ j η) (hηc : HasCompactSupport η) :
    ∃ C, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ f g : E → ℝ, ContDiff ℝ j f → ContDiff ℝ j g →
      BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) →
      BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • g y) →
        BddAbove (range fun x ↦ V.mixedSemiclassicalSobolevNorm j h fun y ↦
            η (V.normalDilation h⁻¹ (y - x)) • (f y * g y)) ∧
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (fun y ↦ f y * g y) ≤
            C * V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f *
              V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η g := by
  obtain ⟨C, hC0, hC⟩ := V.exists_forall_mixedSemiclassicalSobolevNorm_mul_le_mul hj hη hηc
  refine ⟨C, hC0, fun h hh f g hf hg hbf hbg ↦ ?_⟩
  have hle (x : E) : V.mixedSemiclassicalSobolevNorm j h
      (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • (f y * g y)) ≤
        C * V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f *
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η g :=
    (hC h hh f g hf hg _
      (V.mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm hbg) x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (V.mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm hbf x) hC0)
        (V.uniformlyLocalMixedSemiclassicalSobolevNorm_nonneg j hh.le η g))
  exact ⟨⟨_, forall_mem_range.2 hle⟩, V.uniformlyLocalMixedSemiclassicalSobolevNorm_le hle⟩

/-! ### Multipliers and gauge equivalence -/

section Multiplier

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {B : ℝ}

/-- *Multipliers with mixed semiclassical bounds on the uniformly local mixed norm.* Let {lean}`η`
be a compactly supported cutoff of class $`C^j`, $`h > 0`, and {lean}`g` a scalar function of class
$`C^j` with $`h^{n - a} \|\partial^{a, n - a} g\| \le B` everywhere for $`a \le n \le j`, such as a
cutoff or a gauge transformation varying on the scale {lean}`h` in the normal directions and on the
scale one along the tube. For {lean}`f` of class $`C^j` whose localizations are bounded above, the
localizations of $`g \cdot f` are bounded above and

$`\|g \cdot f\|_{j,h,V,\eta} \le (j + 1)^2 8^j B \|f\|_{j,h,V,\eta}`.

The constant depends only on {lean}`j` and {lean}`B`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_smul_le {g : E → 𝕜} (hη : ContDiff ℝ j η)
    (hηc : HasCompactSupport η) (hg : ContDiff ℝ j g) (hf : ContDiff ℝ j f) (hh : 0 < h)
    (hB : ∀ n ≤ j, ∀ a ≤ n, ∀ x, h ^ (n - a) * ‖V.mixedIteratedFDeriv n a g x‖ ≤ B)
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y)) :
    BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • g y • f y) ∧
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (fun y ↦ g y • f y) ≤
        (j + 1) ^ 2 * 8 ^ j * B * V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f := by
  have hB0 : 0 ≤ (j + 1) ^ 2 * 8 ^ j * B :=
    mul_nonneg (by positivity) (V.nonneg_of_forall_pow_mul_norm_mixedIteratedFDeriv_le hB)
  have hle (x : E) : V.mixedSemiclassicalSobolevNorm j h
      (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • g y • f y) ≤
        (j + 1) ^ 2 * 8 ^ j * B * V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f := by
    -- Multiplication by `g` commutes with the localization.
    have hcomm : (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • g y • f y) =
        fun y ↦ g y • η (V.normalDilation h⁻¹ (y - x)) • f y := funext fun y ↦ smul_comm _ _ _
    obtain ⟨hl, hm⟩ := V.contDiff_and_memLp_localization hη hηc hf hh.ne' x
    rw [hcomm]
    exact (V.mixedSemiclassicalSobolevNorm_smul_le_of_le_left hg hl hm hh hB).2.trans
      (mul_le_mul_of_nonneg_left
        (V.mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm hb x) hB0)
  exact ⟨⟨_, forall_mem_range.2 hle⟩, V.uniformlyLocalMixedSemiclassicalSobolevNorm_le hle⟩

/-- *The localizations of a function with mixed semiclassical bounds.* Let {lean}`η` be a compactly
supported cutoff of class $`C^j` and $`h > 0`. If {lean}`f` is of class $`C^j` with
$`h^{n - a} \|\partial^{a, n - a} f\| \le B` everywhere for $`a \le n \le j`, then at every centre
{lean}`x`

$`\|\eta (N_{h^{-1}} (\cdot - x)) f\|_{j,h,V} \le (j + 1)^2 8^j B \|\eta\|_{j,1,V}`,

a bound independent of {lean}`h` and of the centre. -/
theorem mixedSemiclassicalSobolevNorm_localization_le_mul_mixedSemiclassicalSobolevNorm_one
    (hη : ContDiff ℝ j η) (hηc : HasCompactSupport η) (hf : ContDiff ℝ j f) (hh : 0 < h)
    (hB : ∀ n ≤ j, ∀ a ≤ n, ∀ x, h ^ (n - a) * ‖V.mixedIteratedFDeriv n a f x‖ ≤ B) (x : E) :
    V.mixedSemiclassicalSobolevNorm j h (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ≤
      (j + 1) ^ 2 * 8 ^ j * B * V.mixedSemiclassicalSobolevNorm j 1 η := by
  -- The profile `η (N_{h⁻¹} (· - x))` has the mixed norm at scale `h` of `η` at scale one.
  obtain ⟨hl, hm⟩ := V.contDiff_and_memLp_localization hη hηc (contDiff_const (c := (1 : ℝ)))
    hh.ne' x
  simp only [smul_eq_mul, mul_one] at hl hm
  have hprof : V.mixedSemiclassicalSobolevNorm j h (fun y ↦ η (V.normalDilation h⁻¹ (y - x))) =
      V.mixedSemiclassicalSobolevNorm j 1 η := by
    simpa only [smul_eq_mul, mul_one, Pi.one_apply,
      V.mixedSemiclassicalSobolevNorm_comp_sub j 1 η (V.normalDilation h⁻¹ x)] using
      V.mixedSemiclassicalSobolevNorm_localization_eq j η (1 : E → ℝ) hh x
  rw [← hprof]
  exact (V.mixedSemiclassicalSobolevNorm_smul_le_of_le_right hl hf hm hh hB).2

/-- *The uniformly local mixed norm of a function with mixed semiclassical bounds.* Let {lean}`η` be
a compactly supported cutoff of class $`C^j` and $`h > 0`. If {lean}`f` is of class $`C^j` with
$`h^{n - a} \|\partial^{a, n - a} f\| \le B` everywhere for $`a \le n \le j`, then the localizations
of {lean}`f` are bounded above and $`\|f\|_{j,h,V,\eta} \le (j + 1)^2 8^j B \|\eta\|_{j,1,V}`, a
bound independent of {lean}`h`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul_mixedSemiclassicalSobolevNorm_one
    (hη : ContDiff ℝ j η) (hηc : HasCompactSupport η) (hf : ContDiff ℝ j f) (hh : 0 < h)
    (hB : ∀ n ≤ j, ∀ a ≤ n, ∀ x, h ^ (n - a) * ‖V.mixedIteratedFDeriv n a f x‖ ≤ B) :
    BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ∧
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f ≤
        (j + 1) ^ 2 * 8 ^ j * B * V.mixedSemiclassicalSobolevNorm j 1 η := by
  have hle :=
    V.mixedSemiclassicalSobolevNorm_localization_le_mul_mixedSemiclassicalSobolevNorm_one hη hηc
      hf hh hB
  exact ⟨⟨_, forall_mem_range.2 hle⟩, V.uniformlyLocalMixedSemiclassicalSobolevNorm_le hle⟩

end Multiplier

section Gauge

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F] {B : ℝ}

/-- *Gauge equivalence of the uniformly local mixed norms.* Let {lean}`η` be a compactly supported
cutoff of class $`C^j`, $`h > 0`, and {lean}`u` a gauge transformation of class $`C^j`, a function
with $`\|u\| = 1` everywhere, with $`h^{n - a} \|\partial^{a, n - a} u\| \le B` for
$`a \le n \le j`. For {lean}`f` of class $`C^j` such that the localizations of $`u \cdot f` are
bounded above, the localizations of {lean}`f` are bounded above and

$`\|f\|_{j,h,V,\eta} \le (j + 1)^2 8^j B \|u \cdot f\|_{j,h,V,\eta}`.

Together with {name}`Submodule.uniformlyLocalMixedSemiclassicalSobolevNorm_smul_le`, gauge
transformations with mixed semiclassical bounds preserve the uniformly local mixed norms up to a
constant depending only on {lean}`j` and {lean}`B`. -/
theorem uniformlyLocalMixedSemiclassicalSobolevNorm_le_mul_smul_of_norm_eq_one {u : E → 𝕜}
    (hη : ContDiff ℝ j η) (hηc : HasCompactSupport η) (hu : ContDiff ℝ j u)
    (hu1 : ∀ x, ‖u x‖ = 1) (hf : ContDiff ℝ j f) (hh : 0 < h)
    (hB : ∀ n ≤ j, ∀ a ≤ n, ∀ x, h ^ (n - a) * ‖V.mixedIteratedFDeriv n a u x‖ ≤ B)
    (hb : BddAbove (range fun x ↦
      V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • u y • f y)) :
    BddAbove (range fun x ↦
        V.mixedSemiclassicalSobolevNorm j h fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ∧
      V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η f ≤
        (j + 1) ^ 2 * 8 ^ j * B *
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (fun y ↦ u y • f y) := by
  have hB0 : 0 ≤ (j + 1) ^ 2 * 8 ^ j * B :=
    mul_nonneg (by positivity) (V.nonneg_of_forall_pow_mul_norm_mixedIteratedFDeriv_le hB)
  have hle (x : E) : V.mixedSemiclassicalSobolevNorm j h
      (fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • f y) ≤
        (j + 1) ^ 2 * 8 ^ j * B *
          V.uniformlyLocalMixedSemiclassicalSobolevNorm j h η (fun y ↦ u y • f y) := by
    -- The gauge commutes with the localization.
    have hcomm : (fun y ↦ u y • η (V.normalDilation h⁻¹ (y - x)) • f y) =
        fun y ↦ η (V.normalDilation h⁻¹ (y - x)) • u y • f y := funext fun y ↦ smul_comm _ _ _
    obtain ⟨hl, -⟩ := V.contDiff_and_memLp_localization hη hηc hf hh.ne' x
    have hum := (V.contDiff_and_memLp_localization (f := fun y ↦ u y • f y) hη hηc
      (hu.smul hf) hh.ne' x).2
    rw [← hcomm] at hum
    have := (V.mixedSemiclassicalSobolevNorm_le_mul_smul_of_norm_eq_one hu hu1 hl hum hh hB).2
    rw [hcomm] at this
    exact this.trans (mul_le_mul_of_nonneg_left
      (V.mixedSemiclassicalSobolevNorm_le_uniformlyLocalMixedSemiclassicalSobolevNorm hb x) hB0)
  exact ⟨⟨_, forall_mem_range.2 hle⟩, V.uniformlyLocalMixedSemiclassicalSobolevNorm_le hle⟩

end Gauge

end Submodule
