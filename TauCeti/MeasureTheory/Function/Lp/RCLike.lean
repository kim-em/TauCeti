/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.RCLike.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Real and imaginary parts in {name (full := MeasureTheory.Lp)}`Lp` over an {name}`RCLike` field

Every $`f` in {forward_lean (ns := MeasureTheory)}`Lp 𝕜 p μ` over a real or complex field
$`\mathbb{k}` decomposes into its real and imaginary parts in
{forward_lean (ns := MeasureTheory.Lp)}`Lp ℝ p μ` via {name}`ContinuousLinearMap.compLp` of
{name}`RCLike.reCLM`, {name}`ContinuousLinearMap.compLp` of {name}`RCLike.imCLM`, and
{name}`ContinuousLinearMap.compLp` of {name}`RCLike.ofRealCLM`
({forward}`MeasureTheory.Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM`), and the
parts of $`c \cdot f` are computed by {forward}`MeasureTheory.Lp.reCLM_compLp_smul` and
{forward}`MeasureTheory.Lp.imCLM_compLp_smul`. The maps {name}`ContinuousLinearMap.compLp` of
{name}`RCLike.reCLM` and {name}`ContinuousLinearMap.compLp` of {name}`RCLike.imCLM` are
norm-nonincreasing and {name}`ContinuousLinearMap.compLp` of {name}`RCLike.ofRealCLM` is isometric.
Consequently, any $`\mathbb{k}`-linear map
$`T : \operatorname{Lp}(\mathbb{k}, p, \mu) \to \operatorname{Lp}(\mathbb{k}, q, \nu)` ($`1 \le q`)
that intertwines an operator
$`T_0 : \operatorname{Lp}(\mathbb{R}, p, \mu) \to \operatorname{Lp}(\mathbb{R}, q, \nu)` of norm at
most $`C` along {name}`ContinuousLinearMap.compLp` of {name}`RCLike.ofRealCLM` satisfies
$`\|T(f)\| \le 2 \cdot C \cdot \|f\|`
({forward}`TauCeti.norm_apply_le_two_mul_of_compLp_ofRealCLM`).

In $`L^2` the cast preserves inner products,
$`\langle f, g \rangle_{\mathbb{k}} = \langle f, g \rangle_{\mathbb{R}}` for real $`f` and $`g`
({forward}`MeasureTheory.Lp.inner_ofRealCLM_compLp`), and the real and imaginary parts of the inner
product of a cast real $`f` with $`w : L^2 \mathbb{k}` are the inner products of $`f` with the real
and imaginary parts of $`w` ({forward}`MeasureTheory.Lp.re_inner_ofRealCLM_compLp`,
{forward}`MeasureTheory.Lp.im_inner_ofRealCLM_compLp`). Over $`\mathbb{C}`, the real part of the
inner product of $`f + i g` and $`f' + i g'` is $`\langle f, f' \rangle + \langle g, g' \rangle`
({forward}`MeasureTheory.Lp.re_inner_ofRealCLM_compLp_add_I_smul`).

Over $`\mathbb{C}`, {forward}`MeasureTheory.Lp.ofRealCLM` is the inclusion
{forward_lean (ns := MeasureTheory.Lp)}`Lp.ofRealLI ℂ p μ` of real functions, real-linear for the
real structure {name}`NormedSpace.complexToReal` of the complex normed space
{forward_lean (ns := MeasureTheory.Lp)}`Lp ℂ p μ`.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Lp

variable {α 𝕜 : Type*} {_ : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜] {p : ℝ≥0∞}

/-- Real and imaginary part decomposition in {lean}`Lp 𝕜 p μ`: casting the real and imaginary parts
of {lean}`f` back from {lean}`Lp ℝ p μ` recovers {lean}`f`. -/
theorem ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM (f : Lp 𝕜 p μ) :
    (RCLike.ofRealCLM (K := 𝕜)).compLp ((RCLike.reCLM (K := 𝕜)).compLp f) +
      (RCLike.I : 𝕜) •
        (RCLike.ofRealCLM (K := 𝕜)).compLp ((RCLike.imCLM (K := 𝕜)).compLp f) = f := by
  let ofRealLp : Lp ℝ p μ → Lp 𝕜 p μ := (RCLike.ofRealCLM (K := 𝕜)).compLp
  let reLp := (RCLike.reCLM (K := 𝕜)).compLp f
  let imLp := (RCLike.imCLM (K := 𝕜)).compLp f
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (ofRealLp reLp) ((RCLike.I : 𝕜) • ofRealLp imLp),
    Lp.coeFn_smul (RCLike.I : 𝕜) (ofRealLp imLp),
    (RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp reLp, (RCLike.reCLM (K := 𝕜)).coeFn_compLp f,
    (RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp imLp, (RCLike.imCLM (K := 𝕜)).coeFn_compLp f]
    with x hadd hsmul hu hre hv him
  dsimp only [ofRealLp, reLp, imLp] at hadd hsmul hu hv ⊢
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hu, hre, hv, him]
  simp only [RCLike.ofRealCLM_apply, RCLike.reCLM_apply, RCLike.imCLM_apply]
  rw [mul_comm, RCLike.re_add_im]

/-- The real part of $`c \cdot f` in {lean}`Lp 𝕜 p μ` is {lean}`RCLike.re c` times the real part of
{lean}`f` minus $`\operatorname{im} c` times its imaginary part. -/
theorem reCLM_compLp_smul (c : 𝕜) (f : Lp 𝕜 p μ) :
    (RCLike.reCLM (K := 𝕜)).compLp (c • f) =
      RCLike.re c • (RCLike.reCLM (K := 𝕜)).compLp f -
        RCLike.im c • (RCLike.imCLM (K := 𝕜)).compLp f := by
  refine Lp.ext ?_
  filter_upwards [(RCLike.reCLM (K := 𝕜)).coeFn_compLp (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_sub (RCLike.re c • (RCLike.reCLM (K := 𝕜)).compLp f)
      (RCLike.im c • (RCLike.imCLM (K := 𝕜)).compLp f),
    Lp.coeFn_smul (RCLike.re c) ((RCLike.reCLM (K := 𝕜)).compLp f),
    Lp.coeFn_smul (RCLike.im c) ((RCLike.imCLM (K := 𝕜)).compLp f),
    (RCLike.reCLM (K := 𝕜)).coeFn_compLp f, (RCLike.imCLM (K := 𝕜)).coeFn_compLp f]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [*, Pi.sub_apply, Pi.smul_apply]
  simp [RCLike.mul_re]

/-- The imaginary part of $`c \cdot f` in {lean}`Lp 𝕜 p μ` is {lean}`RCLike.re c` times the
imaginary part of {lean}`f` plus $`\operatorname{im} c` times its real part. -/
theorem imCLM_compLp_smul (c : 𝕜) (f : Lp 𝕜 p μ) :
    (RCLike.imCLM (K := 𝕜)).compLp (c • f) =
      RCLike.re c • (RCLike.imCLM (K := 𝕜)).compLp f +
        RCLike.im c • (RCLike.reCLM (K := 𝕜)).compLp f := by
  refine Lp.ext ?_
  filter_upwards [(RCLike.imCLM (K := 𝕜)).coeFn_compLp (c • f), Lp.coeFn_smul c f,
    Lp.coeFn_add (RCLike.re c • (RCLike.imCLM (K := 𝕜)).compLp f)
      (RCLike.im c • (RCLike.reCLM (K := 𝕜)).compLp f),
    Lp.coeFn_smul (RCLike.re c) ((RCLike.imCLM (K := 𝕜)).compLp f),
    Lp.coeFn_smul (RCLike.im c) ((RCLike.reCLM (K := 𝕜)).compLp f),
    (RCLike.reCLM (K := 𝕜)).coeFn_compLp f, (RCLike.imCLM (K := 𝕜)).coeFn_compLp f]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [*, Pi.add_apply, Pi.smul_apply]
  simp [RCLike.mul_im]

/-- Taking the real part in {lean}`Lp 𝕜 p μ` does not increase the norm. -/
theorem norm_reCLM_compLp_le (f : Lp 𝕜 p μ) : ‖(RCLike.reCLM (K := 𝕜)).compLp f‖ ≤ ‖f‖ := by
  simpa using (RCLike.reCLM (K := 𝕜)).norm_compLp_le f

/-- Taking the imaginary part in {lean}`Lp 𝕜 p μ` does not increase the norm. -/
theorem norm_imCLM_compLp_le (f : Lp 𝕜 p μ) : ‖(RCLike.imCLM (K := 𝕜)).compLp f‖ ≤ ‖f‖ := by
  have him : ‖(RCLike.imCLM : StrongDual ℝ 𝕜)‖ ≤ 1 :=
    (RCLike.imCLM (K := 𝕜)).opNorm_le_bound zero_le_one fun z ↦ by
      simpa using RCLike.abs_im_le_norm z
  have hf0 : 0 ≤ ‖f‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  exact ((RCLike.imCLM (K := 𝕜)).norm_compLp_le f).trans (mul_le_of_le_one_left hf0 him)

/-- Embedding {lean}`Lp ℝ p μ` into {lean}`Lp 𝕜 p μ` via {name}`RCLike.ofRealCLM` preserves the
norm. -/
@[simp]
theorem norm_ofRealCLM_compLp (g : Lp ℝ p μ) : ‖(RCLike.ofRealCLM (K := 𝕜)).compLp g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [(RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp g] with x hx
  simp [hx]

/-- Casting real functions into $`L^2 \mathbb{k}` preserves their inner product. -/
@[simp]
theorem inner_ofRealCLM_compLp (f g : Lp ℝ 2 μ) :
    ⟪(RCLike.ofRealCLM (K := 𝕜)).compLp f, (RCLike.ofRealCLM (K := 𝕜)).compLp g⟫_𝕜 =
      (⟪f, g⟫_ℝ : 𝕜) := by
  rw [L2.inner_def, L2.inner_def, ← integral_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [(RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp f,
    (RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp g] with x hf hg
  simp [hf, hg, mul_comm]

/-- The real part of the inner product in $`L^2 \mathbb{k}` of a cast real function {lean}`f` with
{lean}`w` is the inner product in $`L^2 \mathbb{R}` of {lean}`f` with the real part of {lean}`w`. -/
theorem re_inner_ofRealCLM_compLp (f : Lp ℝ 2 μ) (w : Lp 𝕜 2 μ) :
    RCLike.re ⟪(RCLike.ofRealCLM (K := 𝕜)).compLp f, w⟫_𝕜 =
      ⟪f, (RCLike.reCLM (K := 𝕜)).compLp w⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [(RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp f,
    (RCLike.reCLM (K := 𝕜)).coeFn_compLp w] with x hf hw
  simp [hf, hw, mul_comm]

/-- The imaginary part of the inner product in $`L^2 \mathbb{k}` of a cast real function {lean}`f`
with {lean}`w` is the inner product in $`L^2 \mathbb{R}` of {lean}`f` with the imaginary part of
{lean}`w`. -/
theorem im_inner_ofRealCLM_compLp (f : Lp ℝ 2 μ) (w : Lp 𝕜 2 μ) :
    RCLike.im ⟪(RCLike.ofRealCLM (K := 𝕜)).compLp f, w⟫_𝕜 =
      ⟪f, (RCLike.imCLM (K := 𝕜)).compLp w⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, ← integral_im (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [(RCLike.ofRealCLM (K := 𝕜)).coeFn_compLp f,
    (RCLike.imCLM (K := 𝕜)).coeFn_compLp w] with x hf hw
  simp [hf, hw, mul_comm]

/-- The real part of the inner product in complex $`L^2` of $`f + i g` and $`f' + i g'`, for real
$`f, g, f', g'`, is $`\langle f, f' \rangle + \langle g, g' \rangle`. -/
theorem re_inner_ofRealCLM_compLp_add_I_smul (f g f' g' : Lp ℝ 2 μ) :
    RCLike.re ⟪(RCLike.ofRealCLM (K := ℂ)).compLp f +
        Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp g,
      (RCLike.ofRealCLM (K := ℂ)).compLp f' +
        Complex.I • (RCLike.ofRealCLM (K := ℂ)).compLp g'⟫_ℂ =
      ⟪f, f'⟫_ℝ + ⟪g, g'⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_ofRealCLM_compLp]
  simp

section Complex

variable (p) in
/-- The inclusion {lean}`Lp.ofRealLI ℂ p μ : Lp ℝ p μ → Lp ℂ p μ` of real functions as a continuous
real-linear map, for the real structure of the complex normed space {lean}`Lp ℂ p μ` regarded as a
real one ({name}`NormedSpace.complexToReal`). Instance search finds instead the structure of
{name}`Lp` of the real normed space $`\mathbb{C}`, for which {name}`Lp.ofRealLI` is stated; the two
are equal but not reducibly so. Constructions taking real-linear maps into a complex normed space,
such as complex interpolation of real couples, use {name}`NormedSpace.complexToReal`. -/
def ofRealCLM (μ : Measure α) [Fact (1 ≤ p)] :
    letI : Module ℝ (Lp ℂ p μ) := NormedSpace.complexToReal.toModule
    Lp ℝ p μ →L[ℝ] Lp ℂ p μ :=
  (ofRealLI ℂ p μ).toContinuousLinearMap

/-- {name}`Lp.ofRealCLM` is {lean}`Lp.ofRealLI ℂ` on functions. -/
@[simp]
theorem ofRealCLM_apply [Fact (1 ≤ p)] (f : Lp ℝ p μ) : ofRealCLM p μ f = ofRealLI ℂ p μ f :=
  (rfl)

end Complex

end MeasureTheory.Lp

namespace TauCeti

open MeasureTheory

/-- If a {lean}`𝕜`-linear map
$`T : \operatorname{Lp}(\mathbb{k}, p, \mu) \to \operatorname{Lp}(\mathbb{k}, q, \nu)` ($`1 \le q`)
intertwines $`T_0 : \operatorname{Lp}(\mathbb{R}, p, \mu) \to \operatorname{Lp}(\mathbb{R}, q, \nu)`
along {name}`ContinuousLinearMap.compLp` of {name}`RCLike.ofRealCLM` and
{lean}`∀ g, ‖T₀ g‖ ≤ C * ‖g‖` ($`0 \le C`), then {lean}`‖T f‖ ≤ 2 * C * ‖f‖`. -/
theorem norm_apply_le_two_mul_of_compLp_ofRealCLM
    {α β 𝕜 : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {ν : Measure β} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    {M : Type*} [FunLike M (Lp 𝕜 p μ) (Lp 𝕜 q ν)] [LinearMapClass M 𝕜 (Lp 𝕜 p μ) (Lp 𝕜 q ν)]
    (T : M) (T₀ : Lp ℝ p μ → Lp ℝ q ν)
    (hcomm : ∀ g : Lp ℝ p μ,
      T ((RCLike.ofRealCLM (K := 𝕜)).compLp g) = (RCLike.ofRealCLM (K := 𝕜)).compLp (T₀ g))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ g : Lp ℝ p μ, ‖T₀ g‖ ≤ C * ‖g‖) (f : Lp 𝕜 p μ) :
    ‖T f‖ ≤ 2 * C * ‖f‖ := by
  let reLp := (RCLike.reCLM (K := 𝕜)).compLp f
  let imLp := (RCLike.imCLM (K := 𝕜)).compLp f
  conv_lhs => rw [← Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM f]
  rw [map_add, map_smul, hcomm, hcomm]
  calc ‖(RCLike.ofRealCLM (K := 𝕜)).compLp (T₀ reLp) +
          (RCLike.I : 𝕜) • (RCLike.ofRealCLM (K := 𝕜)).compLp (T₀ imLp)‖
      ≤ ‖(RCLike.ofRealCLM (K := 𝕜)).compLp (T₀ reLp)‖ +
          ‖(RCLike.I : 𝕜) • (RCLike.ofRealCLM (K := 𝕜)).compLp (T₀ imLp)‖ := norm_add_le _ _
    _ ≤ ‖T₀ reLp‖ + 1 * ‖T₀ imLp‖ := by
        rw [Lp.norm_ofRealCLM_compLp, norm_smul, Lp.norm_ofRealCLM_compLp]
        gcongr
        exact RCLike.norm_I_le_one
    _ ≤ C * ‖reLp‖ + 1 * (C * ‖imLp‖) := by gcongr <;> exact hC _
    _ ≤ C * ‖f‖ + 1 * (C * ‖f‖) := by
        gcongr
        · exact Lp.norm_reCLM_compLp_le f
        · exact Lp.norm_imCLM_compLp_le f
    _ = 2 * C * ‖f‖ := by ring

end TauCeti
