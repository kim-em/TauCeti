/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.BumpFunction
public import TauCeti.Analysis.Calculus.FDeriv.NormComparison
public import TauCeti.Analysis.Convex.Segment
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Negative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.RealSmooth
import scripts.DocRoles

set_option doc.verso true

/-!
# Untwisting a transverse zero of a section

Let $`L \to X` be a complex line bundle over a Riemann surface whose underlying real bundle is
smooth, and let $`\sigma` be a smooth section of $`L` with a transverse zero at $`x`. Read in the
chart $`\varphi` of $`X` at $`x` and the chart of $`L` at $`x`, the section is a function $`g` of
$`w = \varphi z` vanishing at $`p = \varphi x`. Its zero is positive when the real derivative of
$`g` at $`p` is close to a complex linear map $`u \mapsto u c`, and negative when it is close to a
conjugate linear map $`u \mapsto \operatorname{conj}(u) c`, in the sense that
$`\|g w - c u\| < \|c\| \|u\|`, respectively $`\|g w - c \operatorname{conj}(u)\| < \|c\| \|u\|`,
for $`u = w - p \ne 0` small.

Twisting $`L` at a positive zero by $`-x`, and at a negative zero by $`x`, removes the zero: this
file constructs a smooth section of the twist $`L(\mp x)` with no zero near $`x` which agrees with
$`\sigma` away from a small neighbourhood of $`x` ({forward}`TauCeti.exists_untwist_section`).

The twisted section reads $`g / u` in the chart of $`L(-x)` at $`x`, and $`u g` in that of $`L(x)`.
Near a positive zero, $`g / u` lies in the open disc of radius $`\|c\|` about $`c`; near a negative
zero, $`u g` is $`\|u\|^2` times a point of that disc, because
$`u \operatorname{conj}(u) = \|u\|^2`. In both cases the segment from the twisted reading to the
constant $`c` avoids $`0`, so interpolating with a smooth bump function $`f` that is $`1` near $`x`
({forward}`TauCeti.untwistSection`) gives a section which is the constant $`c` near $`x`, hence
smooth there, and has no zero on the support of $`f`. Off the support of $`f` it is the twist of
$`\sigma`, whose only zero near $`x` was $`x` itself.

In the proof of the Riemann–Roch formula for real Cauchy–Riemann operators (McDuff–Salamon, Theorem
C.1.10), a smooth line bundle $`L` is twisted at the zeros of a generic section $`\sigma`, by
$`-x_i` at the positive and by $`x_i` at the negative zeros. Untwisting the zeros one at a time
gives a nowhere-zero section of the resulting twist, which is therefore trivial.

## Main definitions

* {forward}`TauCeti.untwistSection`: the interpolation, with weight $`f`, between the twist of a
  section and the section which is constant in the chart of the twist at $`x`.

## Main results

* {forward}`TauCeti.trivializationAt_untwistSection_ne_zero`: under the estimate, the interpolation
  has no zero off $`x` (by {name}`TauCeti.zero_notMem_segment_of_norm_sub_smul_lt`).
* {forward}`TauCeti.contMDiff_untwistSection`: the interpolation is smooth when $`f` is a smooth
  function equal to $`1` near $`x` and supported in the chart of the twist at $`x`.
* {forward}`TauCeti.exists_untwist_section`: untwisting a zero satisfying the estimate above.
* {forward}`TauCeti.exists_untwist_section_of_isSignedTransverseZero`: untwisting a zero of sign
  $`s` ({name}`TauCeti.IsSignedTransverseZero`), positive in $`L(-x)` and negative in $`L(x)`, from
  the derivative of the chart reading.
* {forward}`TauCeti.preferredChartReading_eventuallyEq_of_pointTwistDiv`: away from $`x`, the chart
  reading of a section of $`E(\pm x)` is that of its image in $`E` under
  {name (full := TauCeti.pointTwistDiv)}`pointTwistDiv`, so untwisting at $`x` leaves the readings
  at other points unchanged.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Theorem C.1.10.
-/

public section

noncomputable section

open Bundle Set Topology Filter ComplexConjugate
open scoped Manifold ContDiff

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {L : X → Type*} [∀ z, AddCommGroup (L z)] [∀ z, Module ℂ (L z)]
  [∀ z, TopologicalSpace (L z)] [TopologicalSpace (TotalSpace ℂ L)]
  [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]

local instance instVectorBundleRealUntwist {L : X → Type*} [∀ z, AddCommGroup (L z)]
    [∀ z, Module ℂ (L z)] [∀ z, Module ℝ (L z)] [∀ z, IsScalarTower ℝ ℂ (L z)]
    [∀ z, TopologicalSpace (L z)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L] : VectorBundle ℝ ℂ L :=
  VectorBundle.restrictScalars ℝ ℂ ℂ L

local instance instVectorBundleRealSignedPointTwistCoreUntwist (x : X) (s : Bool) :
    VectorBundle ℝ ℂ (signedPointTwistCore ℂ L x s).Fiber :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

/-! ### The interpolating section -/

variable (L) in
/-- The section of the signed point twist $`L(\pm x)` interpolating, with weight {lean}`1 - f z`,
the section {lean}`σ` of {lean}`L` read in the preferred chart of {lean}`L` at {lean}`z`, which is
the twist of {lean}`σ` off {lean}`x`, and, with weight {lean}`f z`, the section which is the
constant {lean}`c` in the chart of the twist at {lean}`x`. -/
def untwistSection (x : X) (s : Bool) (σ : ∀ z, L z) (f : X → ℝ) (c : ℂ) (z : X) :
    (signedPointTwistCore ℂ L x s).Fiber z :=
  -- The fibre of a `VectorBundleCore` is its model fibre `ℂ` by definition, so the coordinate of
  -- `σ z` in the preferred chart of `L` at `z` is a vector of the twist: the twist of `σ`.
  (1 - f z) • (show (signedPointTwistCore ℂ L x s).Fiber z from
      (trivializationAt ℂ L z ⟨z, σ z⟩).2) +
    f z • (trivializationAt ℂ (signedPointTwistCore ℂ L x s).Fiber x).symm z c

/-- Where {lean}`f` vanishes, the interpolating section is the twist of {lean}`σ`. -/
theorem untwistSection_of_eq_zero {x z : X} {s : Bool} {σ : ∀ z, L z} {f : X → ℝ} {c : ℂ}
    (hf : f z = 0) :
    untwistSection L x s σ f c z = (trivializationAt ℂ L z ⟨z, σ z⟩).2 := by
  simp only [untwistSection, hf, sub_zero, zero_smul, add_zero]
  exact one_smul ℝ _

/-- Away from {lean}`x`, where {lean}`f` vanishes, the interpolating section is {lean}`σ`, read in
{lean}`L` through {name}`pointTwistDiv`. -/
theorem pointTwistDiv_untwistSection_of_eq_zero {x z : X} {s : Bool} {σ : ∀ z, L z} {f : X → ℝ}
    {c : ℂ} (hf : f z = 0) (hzx : z ≠ x) :
    pointTwistDiv ℂ L x z (untwistSection L x s σ f c z) = σ z := by
  rw [untwistSection_of_eq_zero hf, pointTwistDiv_apply_of_ne hzx]
  exact (trivializationAt ℂ L z).symm_apply_apply_mk (mem_baseSet_trivializationAt ℂ L z) _

/-- In the chart of the twist at {lean}`x`, the interpolating section reads as the interpolation of
the reading of the twist of {lean}`σ` and the constant {lean}`c`. -/
theorem trivializationAt_untwistSection {x z : X} {s : Bool} {σ : ∀ z, L z} {f : X → ℝ} {c : ℂ}
    (hz : z ∈ (trivializationAt ℂ (signedPointTwistCore ℂ L x s).Fiber x).baseSet) :
    (trivializationAt ℂ (signedPointTwistCore ℂ L x s).Fiber x
        ⟨z, untwistSection L x s σ f c z⟩).2 =
      (1 - f z) • (trivializationAt ℂ (signedPointTwistCore ℂ L x s).Fiber x
        ⟨z, (trivializationAt ℂ L z ⟨z, σ z⟩).2⟩).2 + f z • c := by
  have hlin := (trivializationAt ℂ (signedPointTwistCore ℂ L x s).Fiber x).linear ℝ hz
  rw [untwistSection, hlin.map_add, hlin.map_smul, hlin.map_smul,
    (trivializationAt ℂ (signedPointTwistCore ℂ L x s).Fiber x).apply_mk_symm hz]

/-! ### Smoothness -/

section Smooth

variable {n : ℕ∞ω} [∀ z, Module ℝ (L z)] [∀ z, IsScalarTower ℝ ℂ (L z)] [IsManifold 𝓘(ℂ) n X]
  [ContMDiffVectorBundle n ℂ L 𝓘(ℝ, ℂ)]

/-- *The interpolating section is smooth.* If {lean}`σ` is a real-$`C^n` section of {lean}`L` and
{lean}`f` is a real-$`C^n` function equal to $`1` near {lean}`x` whose support has closure in the
chart of the twist at {lean}`x`, then the interpolating section is a real-$`C^n` section of the
twist. Near {lean}`x` it is the constant {lean}`c` in the chart of the twist; away from {lean}`x`
the twist of {lean}`σ` is $`C^n`. -/
theorem contMDiff_untwistSection {x : X} {s : Bool} {σ : ∀ z, L z} {f : X → ℝ} {c : ℂ}
    (hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n fun z ↦ TotalSpace.mk' ℂ z (σ z))
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) n f) (hf₁ : f =ᶠ[𝓝 x] 1)
    (hfs : tsupport f ⊆ (trivializationAt ℂ (signedPointTwistCore ℂ L x s).Fiber x).baseSet) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n
      fun z ↦ TotalSpace.mk' ℂ z (untwistSection L x s σ f c z) := by
  have : T1Space X := ChartedSpace.t1Space ℂ X
  set e := trivializationAt ℂ (signedPointTwistCore ℂ L x s).Fiber x
  set t : ∀ z, (signedPointTwistCore ℂ L x s).Fiber z := fun z ↦
    (trivializationAt ℂ L z ⟨z, σ z⟩).2
  intro z₀
  -- A section vanishing near `z₀` is `C^n` there.
  have hzero {τ : ∀ z, (signedPointTwistCore ℂ L x s).Fiber z} (h : ∀ᶠ z in 𝓝 z₀, τ z = 0) :
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n (fun z ↦ TotalSpace.mk' ℂ z (τ z)) z₀ :=
    (contMDiffAt_zeroSection ℝ _).congr_of_eventuallyEq (h.mono fun z hz ↦ by
      simp [hz, Bundle.zeroSection])
  -- The first summand: the twist of `σ` is `C^n` off `x`, and its weight vanishes near `x`.
  have h₁ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n
      (fun z ↦ TotalSpace.mk' ℂ z (((1 - f) • t) z)) z₀ := by
    by_cases hz₀ : z₀ = x
    · subst hz₀
      refine hzero ?_
      filter_upwards [hf₁] with z hz
      simp [hz]
    · refine (contMDiffAt_const.sub (hf z₀)).smul_section
        ((contMDiffAt_signedPointTwist_section_iff_of_ne_real hz₀).2
          ((hσ z₀).congr_of_eventuallyEq ?_))
      filter_upwards [isOpen_compl_singleton.mem_nhds hz₀] with z hz
      rw [pointTwistDiv_apply_of_ne hz]
      exact congrArg _
        ((trivializationAt ℂ L z).symm_apply_apply_mk (mem_baseSet_trivializationAt ℂ L z) _)
  -- The second summand: constant in the chart `e`, with weight supported in its domain.
  have h₂ : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) n
      (fun z ↦ TotalSpace.mk' ℂ z ((f • fun z ↦ e.symm z c) z)) z₀ := by
    by_cases hz₀ : z₀ ∈ e.baseSet
    · refine (hf z₀).smul_section ((e.contMDiffAt_section_iff hz₀).2
        ((contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_))
      filter_upwards [e.open_baseSet.mem_nhds hz₀] with z hz
      exact congrArg Prod.snd (e.apply_mk_symm hz c)
    · refine hzero ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz₀ (hfs h)] with z hz
      simp [hz]
  exact h₁.add_section h₂

end Smooth

/-! ### Untwisting -/

/-- The reading $`a g` of the twist of a section lies in the open disc of radius $`\mu \|c\|` about
$`\mu c` when {lean}`g` lies in the open disc of radius $`\|c\| \|d\|` about $`d c` and
$`a d = \mu > 0`: this is $`a (g - d c)` rescaled. For the twist $`L(-x)` it is used with
$`a = u^{-1}`, $`d = u`, $`\mu = 1`, and for $`L(x)` with $`a = u`, $`d = \operatorname{conj}(u)`,
$`\mu = \|u\|^2`. -/
private theorem norm_mul_sub_smul_lt {a d g c : ℂ} {μ : ℝ} (hμ : 0 < μ) (had : a * d = μ)
    (h : ‖g - d * c‖ < ‖c‖ * ‖d‖) : ‖a * g - μ • c‖ < μ * ‖c‖ := by
  have ha : 0 < ‖a‖ :=
    norm_pos_iff.2 (left_ne_zero_of_mul (by rw [had]; exact_mod_cast hμ.ne'))
  have hn : ‖a‖ * ‖d‖ = μ := by
    rw [← norm_mul, had, Complex.norm_real, Real.norm_of_nonneg hμ.le]
  have e : a * g - μ • c = a * (g - d * c) := by
    rw [Complex.real_smul, ← had]
    ring
  rw [e, norm_mul, ← hn]
  exact (mul_lt_mul_of_pos_left h ha).trans_eq (by ring)

section Untwist

/-- *The interpolating section has no zero off {lean}`x`.* At a point $`z \ne x` of the chart of the
twist at {lean}`x`, with chart coordinate $`w = \varphi z` and $`u = w - \varphi x`, suppose the
chart reading $`g` of {lean}`σ` satisfies $`\|g w - c u\| < \|c\| \|u\|` for the twist $`L(-x)`, or
$`\|g w - c \operatorname{conj}(u)\| < \|c\| \|u\|` for the twist $`L(x)`. Then for every weight
{lean}`f z ∈ [0, 1]` the interpolating section is nonzero at {lean}`z`. -/
theorem trivializationAt_untwistSection_ne_zero {x z : X} {s : Bool} {σ : ∀ z, L z}
    {f : X → ℝ} {c : ℂ}
    (hz : z ∈ (trivializationAt ℂ (signedPointTwistCore ℂ L x s).Fiber x).baseSet) (hzx : z ≠ x)
    (hf₀ : 0 ≤ f z) (hf₁ : f z ≤ 1)
    (hg : ‖preferredChartReading ℂ ℂ σ x (chartAt ℂ x z) -
      (if s then conj (chartAt ℂ x z - chartAt ℂ x x) else chartAt ℂ x z - chartAt ℂ x x) * c‖ <
        ‖c‖ * ‖chartAt ℂ x z - chartAt ℂ x x‖) :
    (trivializationAt ℂ (signedPointTwistCore ℂ L x s).Fiber x
      ⟨z, untwistSection L x s σ f c z⟩).2 ≠ 0 := by
  have hzs := mem_chart_source_of_mem_signedPointTwistCore_trivializationAt_baseSet hz
  rw [trivializationAt_untwistSection hz]
  rw [signedPointTwistCore_trivializationAt_self] at hz ⊢
  have hu : 0 < ‖chartAt ℂ x z - chartAt ℂ x x‖ := by
    rw [← pointTwistCoord_apply]
    exact norm_pos_iff.2 (pointTwistCoord_ne_zero hzs hzx)
  rw [signedPointTwistCore_localTriv_trivializationAt_of_ne hz hzx,
    ← preferredChartReading_chartAt ℂ ℂ σ hzs]
  set g := preferredChartReading ℂ ℂ σ x (chartAt ℂ x z)
  set u := chartAt ℂ x z - chartAt ℂ x x
  have hu₀ : u ≠ 0 := norm_pos_iff.1 hu
  -- With weights `1 - f z` and `f z`, the value lies on the segment from the reading to `c`.
  refine fun h ↦ zero_notMem_segment_of_norm_sub_smul_lt (μ := ‖u‖ ^ (if s then 2 else 0)) ?_
    ⟨1 - f z, f z, by linarith, hf₀, by ring, h⟩
  cases s
  · -- In `L(-x)` the twist of `σ` reads `u⁻¹ g`, in the disc of radius `‖c‖` about `c`.
    simp only [Bool.false_eq_true, ite_false, pow_zero] at hg ⊢
    simp only [signedPointTwistFactor_false, pointTwistFactor_true_false, pointTwistCoord_apply,
      smul_eq_mul]
    exact norm_mul_sub_smul_lt one_pos (by rw [inv_mul_cancel₀ hu₀, Complex.ofReal_one]) hg
  · -- In `L(x)` it reads `u g`, which is `‖u‖²` times a point of that disc.
    simp only [ite_true] at hg ⊢
    simp only [signedPointTwistFactor_true, pointTwistFactor_false_true, pointTwistCoord_apply,
      smul_eq_mul]
    exact norm_mul_sub_smul_lt (pow_pos hu 2)
      (by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]) (by rwa [Complex.norm_conj])

variable [∀ z, Module ℝ (L z)] [∀ z, IsScalarTower ℝ ℂ (L z)] [T2Space X] [IsManifold 𝓘(ℂ) ∞ X]
  [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, ℂ)]

/-- *Untwisting a zero.* Let {lean}`σ` be a smooth section of a smooth complex line bundle {lean}`L`
over a Riemann surface, and {lean}`V` a neighbourhood of {lean}`x` containing no zero of {lean}`σ`
other than {lean}`x`. Suppose that, read in the charts at {lean}`x`, $`\|g w - c u\| < \|c\| \|u\|`
(for {lean}`s = false`) or $`\|g w - c \operatorname{conj}(u)\| < \|c\| \|u\|` (for
{lean}`s = true`) for $`u = w - \varphi x \ne 0` small. Then the signed point twist $`L(-x)` (for
{lean}`s = false`), respectively $`L(x)` (for {lean}`s = true`), has a smooth section with no zero
in {lean}`V`, which outside {lean}`V` is {lean}`σ`, read in {lean}`L` through {name}`pointTwistDiv`.
-/
theorem exists_untwist_section {x : X} {σ : ∀ z, L z}
    (hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun z ↦ TotalSpace.mk' ℂ z (σ z))
    {V : Set X} (hV : V ∈ 𝓝 x) (hVσ : ∀ z ∈ V, σ z = 0 → z = x) (s : Bool) {c : ℂ}
    (hg : ∀ᶠ w in 𝓝[≠] chartAt ℂ x x, ‖preferredChartReading ℂ ℂ σ x w -
      (if s then conj (w - chartAt ℂ x x) else w - chartAt ℂ x x) * c‖ <
        ‖c‖ * ‖w - chartAt ℂ x x‖) :
    ∃ τ : ∀ z, (signedPointTwistCore ℂ L x s).Fiber z,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun z ↦ TotalSpace.mk' ℂ z (τ z)) ∧
        (∀ z ∈ V, τ z ≠ 0) ∧ ∀ z ∉ V, pointTwistDiv ℂ L x z (τ z) = σ z := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := IsManifold.restrictScalars ℝ ‹_›
  set e := trivializationAt ℂ (signedPointTwistCore ℂ L x s).Fiber x
  have hc : c ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw⟩ := hg.exists
    simp only [mul_zero, sub_zero, norm_zero, zero_mul] at hw
    exact (norm_nonneg _).not_gt hw
  rw [eventually_nhdsWithin_iff] at hg
  -- A bump function `f` at `x` supported where the estimate holds, in `V` and in the chart `e`.
  have hS : e.baseSet ∩ V ∩ chartAt ℂ x ⁻¹' {w | w ∈ ({chartAt ℂ x x}ᶜ : Set ℂ) →
      ‖preferredChartReading ℂ ℂ σ x w -
        (if s then conj (w - chartAt ℂ x x) else w - chartAt ℂ x x) * c‖ <
          ‖c‖ * ‖w - chartAt ℂ x x‖} ∈ 𝓝 x :=
    inter_mem (inter_mem (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ _ x)) hV)
      ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x) hg)
  obtain ⟨f, -, hfS⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ)) x).mem_iff.1 hS
  have hx : x ∈ V := mem_of_mem_nhds hV
  refine ⟨untwistSection L x s σ f c, contMDiff_untwistSection hσ f.contMDiff f.eventuallyEq_one
    (hfS.trans (inter_subset_left.trans inter_subset_left)), fun z hz hτ ↦ ?_, fun z hz ↦ ?_⟩
  · by_cases hfz : f z = 0
    · -- Off the support of `f` the section is the twist of `σ`, which vanishes only at `x`.
      have hzx : z ≠ x := by rintro rfl; exact one_ne_zero (f.eq_one ▸ hfz)
      refine hzx (hVσ z hz ?_)
      rw [← pointTwistDiv_untwistSection_of_eq_zero (L := L) (σ := σ) (s := s) (c := c) hfz hzx, hτ]
      exact map_zero _
    · obtain ⟨⟨hze, -⟩, hzg⟩ := hfS (subset_tsupport _ hfz)
      have h0 : (e ⟨z, untwistSection L x s σ f c z⟩).2 = 0 := by
        rw [hτ]
        exact congrArg Prod.snd (e.zeroSection ℝ hze)
      by_cases hzx : z = x
      · subst hzx
        rw [trivializationAt_untwistSection hze, f.eq_one] at h0
        simp [hc] at h0
      · have hzs := mem_chart_source_of_mem_signedPointTwistCore_trivializationAt_baseSet hze
        exact trivializationAt_untwistSection_ne_zero hze hzx f.nonneg f.le_one
          (hzg fun h ↦ hzx ((chartAt ℂ x).injOn hzs (mem_chart_source ℂ x) h)) h0
  · have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hfS h).1.2
    exact pointTwistDiv_untwistSection_of_eq_zero hfz fun h ↦ hz (h ▸ hx)

/-- *Untwisting a transverse zero.* Let {lean}`σ` be a smooth section of {lean}`L` vanishing at
{lean}`x`, and {lean}`V` a neighbourhood of {lean}`x` containing no other zero of {lean}`σ`. If
{lean}`x` is transverse of sign {lean}`s`, that is, the real derivative $`D` of the chart reading of
{lean}`σ` at {lean}`x` is within $`\|c\|` of $`u \mapsto u c` ({lean}`s = false`, a positive zero)
or of $`u \mapsto \operatorname{conj}(u) c` ({lean}`s = true`, a negative zero), then the signed
point twist $`L(-x)` ({lean}`s = false`), respectively $`L(x)` ({lean}`s = true`), has a smooth
section with no zero in {lean}`V`, which outside {lean}`V` is {lean}`σ`, read in {lean}`L` through
{name}`pointTwistDiv`. -/
theorem exists_untwist_section_of_isSignedTransverseZero {x : X} {σ : ∀ z, L z}
    (hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ fun z ↦ TotalSpace.mk' ℂ z (σ z))
    (hσx : σ x = 0) {V : Set X} (hV : V ∈ 𝓝 x) (hVσ : ∀ z ∈ V, σ z = 0 → z = x) {s : Bool}
    (hx : IsSignedTransverseZero σ x s) :
    ∃ τ : ∀ z, (signedPointTwistCore ℂ L x s).Fiber z,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (fun z ↦ TotalSpace.mk' ℂ z (τ z)) ∧
        (∀ z ∈ V, τ z ≠ 0) ∧ ∀ z ∉ V, pointTwistDiv ℂ L x z (τ z) = σ z := by
  obtain ⟨D, c, hD, hDc⟩ := isSignedTransverseZero_iff.1 hx
  refine exists_untwist_section hσ hV hVσ s (c := c) ?_
  filter_upwards [hD.eventually_norm_sub_sub_apply_lt hDc] with w hw
  cases s <;>
  simpa only [preferredChartReading_chartAt_self ℂ ℂ ℂ hσx, sub_zero,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, ite_true, ite_false,
    Bool.false_eq_true] using hw

end Untwist

/-! ### Chart readings away from the twist point -/

section ChartReading

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : X → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
  [∀ z, TopologicalSpace (E z)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]

/-- Away from {lean}`x`, the chart reading at {lean}`y` of a section {lean}`τ` of the signed point
twist $`E(\pm x)` is that of its image in {lean}`E` under {name}`pointTwistDiv`: if this image is
{lean}`σ` near {lean}`y`, the two readings agree near the chart coordinate of {lean}`y`. -/
theorem preferredChartReading_eventuallyEq_of_pointTwistDiv {x y : X} {s : Bool}
    (hyx : y ≠ x) {τ : ∀ z, (signedPointTwistCore F E x s).Fiber z} {σ : ∀ z, E z}
    (h : ∀ᶠ z in 𝓝 y, pointTwistDiv F E x z (τ z) = σ z) :
    preferredChartReading ℂ F τ y =ᶠ[𝓝 (chartAt ℂ y y)] preferredChartReading ℂ F σ y := by
  have hb : (signedPointTwistCore F E x s).baseSet (y, false) ∈ 𝓝 y :=
    ((signedPointTwistCore F E x s).isOpen_baseSet _).mem_nhds
      (mem_signedPointTwistCore_baseSet.2 ⟨mem_baseSet_trivializationAt F E y, by simpa using hyx⟩)
  filter_upwards [(chartAt ℂ y).tendsto_symm (mem_chart_source ℂ y) (h.and hb)] with w hw
  rw [preferredChartReading_apply, preferredChartReading_apply,
    signedPointTwistCore_trivializationAt_of_ne hyx, ← hw.1]
  exact (trivializationAt_pointTwistDiv hw.2 _).symm

end ChartReading

end TauCeti
