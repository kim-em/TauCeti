/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.L1Space.ProjectiveTensor
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Indicator
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending operators on scalar $`L^1` to Bochner spaces

Let $`T : L^1(\mu) \to L^q(\nu)` be a bounded operator between scalar Lebesgue spaces,
$`1 \le q \le \infty`, over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, with arbitrary measures
$`\mu` and $`\nu`. For every Banach space $`X` there is a unique bounded operator

$`T_X : L^1(\mu; X) \to L^q(\nu; X)`

acting on elementary tensors by $`T_X (\varphi \otimes x) = (T \varphi) \otimes x`, where
$`\varphi \otimes x` is the class of $`s \mapsto \varphi(s) x`. It satisfies $`\|T_X\| \le \|T\|`,
with equality when $`X \ne 0`. No positivity of $`T` is needed: this is special to the source
exponent $`1`. Since Bochner $`L^1(\mu; X)` is the completed projective tensor product
$`L^1(\mu) \mathbin{\hat{\otimes}_\pi} X` ({name}`TauCeti.lpOneTensorEquiv`), the operator $`T_X` is
the map induced, by the universal property of that tensor product, by the bounded bilinear map
$`(\varphi, x) \mapsto (T \varphi) \otimes x`.

The construction is natural in the fibre: $`T_X` commutes with every bounded operator $`X \to Y`
acting pointwise. At $`q = \infty`, if $`T` takes values in the classes supported on a σ-finite set
({name}`TauCeti.linftySigma`), then so does $`T_X`.

## Main declarations

* {forward}`ContinuousLinearMap.lpOneTensorExtension`: the extension $`T_X` of $`T` to $`X`-valued
  functions.
* {forward}`ContinuousLinearMap.lpOneTensorExtension_toSpanSingleton_compLp`:
  $`T_X (\varphi \otimes x) = (T \varphi) \otimes x`.
* {forward}`ContinuousLinearMap.eq_lpOneTensorExtension_iff`: $`T_X` is the only bounded operator
  with this property.
* {forward}`ContinuousLinearMap.norm_lpOneTensorExtension_le` and
  {forward}`ContinuousLinearMap.norm_lpOneTensorExtension`: $`\|T_X\| \le \|T\|`, with equality for
  a nonzero fibre.
* {forward}`ContinuousLinearMap.compLpL_comp_lpOneTensorExtension`: naturality in the fibre.
* {forward}`ContinuousLinearMap.lpOneTensorExtension_id`,
  {forward}`ContinuousLinearMap.lpOneTensorExtension_comp`: functoriality in the operator.
* {forward}`ContinuousLinearMap.lpOneTensorExtension_mem_linftySigma`: preservation of σ-finite
  support at $`q = \infty`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, Theorem 2.1.3.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ENNReal TensorProduct

namespace ContinuousLinearMap

variable {𝕜 S R X Y : Type*} [RCLike 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
  [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [IsScalarTower ℝ 𝕜 Y]
  [CompleteSpace Y]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

variable (X) in
/-- The extension $`T_X : L^1(\mu; X) \to L^q(\nu; X)` of a bounded operator
$`T : L^1(\mu) \to L^q(\nu)` to {lean}`X`-valued functions. It is the unique bounded operator
sending the class of $`s \mapsto \varphi(s) x` to the class of $`t \mapsto (T \varphi)(t) x`
({forward}`ContinuousLinearMap.eq_lpOneTensorExtension_iff`), and $`\|T_X\| \le \|T\|`. -/
def lpOneTensorExtension (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν) : Lp X 1 μ →L[𝕜] Lp X q ν :=
  CompletedProjectiveTensor.liftIsometry 𝕜 (Lp 𝕜 1 μ) X (Lp X q ν)
      (((lsmul 𝕜 𝕜).flip.compLpL₂ q ν).flip ∘L T) ∘L
    ((lpOneTensorEquiv 𝕜 X μ).symm.toContinuousLinearEquiv : Lp X 1 μ →L[𝕜] _)

/-- *The tensor identity.* The extension sends the class of $`s \mapsto \varphi(s) x` to the class
of $`t \mapsto (T \varphi)(t) x`. -/
@[simp]
theorem lpOneTensorExtension_toSpanSingleton_compLp (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν)
    (φ : Lp 𝕜 1 μ) (x : X) :
    T.lpOneTensorExtension X ((toSpanSingleton 𝕜 x).compLp φ) =
      (toSpanSingleton 𝕜 x).compLp (T φ) := by
  rw [← lpOneTensorEquiv_coe_tmul]
  simp [lpOneTensorExtension, -lpOneTensorEquiv_coe_tmul,
    CompletedProjectiveTensor.liftIsometry_coe, ProjectiveTensor.liftIsometry_apply_tmul]

/-- The extension sends the indicator class $`𝟙_A x` to the class of $`t \mapsto (T 𝟙_A)(t) x`. -/
@[simp]
theorem lpOneTensorExtension_indicatorConstLp (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν) {A : Set S}
    (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (x : X) :
    T.lpOneTensorExtension X (indicatorConstLp 1 hA hμA x) =
      (toSpanSingleton 𝕜 x).compLp (T (indicatorConstLp 1 hA hμA (1 : 𝕜))) := by
  rw [← lpOneTensorExtension_toSpanSingleton_compLp, compLp_indicatorConstLp,
    toSpanSingleton_apply, one_smul]

/-- *Uniqueness.* A bounded operator $`U : L^1(\mu; X) \to L^q(\nu; X)` is the extension of
{lean}`T` exactly when it sends the class of $`s \mapsto \varphi(s) x` to the class of
$`t \mapsto (T \varphi)(t) x` for all $`\varphi` and $`x`. -/
theorem eq_lpOneTensorExtension_iff (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν)
    (U : Lp X 1 μ →L[𝕜] Lp X q ν) :
    U = T.lpOneTensorExtension X ↔
      ∀ (φ : Lp 𝕜 1 μ) (x : X),
        U ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ) := by
  refine ⟨fun h φ x ↦ by rw [h, lpOneTensorExtension_toSpanSingleton_compLp], fun h ↦ ?_⟩
  refine ext_indicatorConstLp ENNReal.one_ne_top fun A hA hμA x ↦ ?_
  rw [lpOneTensorExtension_indicatorConstLp, ← h, compLp_indicatorConstLp, toSpanSingleton_apply,
    one_smul]

/-- The extension of {lean}`T` has norm at most $`\|T\|`. -/
theorem norm_lpOneTensorExtension_le (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν) :
    ‖T.lpOneTensorExtension X‖ ≤ ‖T‖ := by
  rw [lpOneTensorExtension, opNorm_comp_linearIsometryEquiv, LinearIsometryEquiv.norm_map]
  refine (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [opNorm_flip]
  exact (norm_compLpL₂_le _).trans ((opNorm_flip _).trans_le opNorm_lsmul_le)

/-- *The extension is isometric* on a nonzero fibre: $`\|T_X\| = \|T\|`. -/
@[simp]
theorem norm_lpOneTensorExtension [Nontrivial X] (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν) :
    ‖T.lpOneTensorExtension X‖ = ‖T‖ := by
  refine le_antisymm (norm_lpOneTensorExtension_le T) (opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_)
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  refine le_of_mul_le_mul_right ?_ hx'
  rw [← Lp.norm_toSpanSingleton_compLp, ← lpOneTensorExtension_toSpanSingleton_compLp, mul_assoc,
    ← Lp.norm_toSpanSingleton_compLp]
  exact le_opNorm _ _

/-- *Naturality in the fibre.* Extending {lean}`T` commutes with every bounded operator
$`L : X \to Y` acting pointwise. -/
theorem compLpL_comp_lpOneTensorExtension (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν) (L : X →L[𝕜] Y) :
    L.compLpL q ν ∘L T.lpOneTensorExtension X = T.lpOneTensorExtension Y ∘L L.compLpL 1 μ := by
  refine ext_indicatorConstLp ENNReal.one_ne_top fun A hA hμA x ↦ ?_
  simp only [comp_apply, compLpL_apply, compLp_indicatorConstLp,
    lpOneTensorExtension_indicatorConstLp, compLp_compLp, comp_toSpanSingleton]

omit [Fact (1 ≤ q)] in
/-- The extension of the identity of $`L^1(\mu)` is the identity of $`L^1(\mu; X)`. -/
@[simp]
theorem lpOneTensorExtension_id :
    (ContinuousLinearMap.id 𝕜 (Lp 𝕜 1 μ)).lpOneTensorExtension X =
      ContinuousLinearMap.id 𝕜 (Lp X 1 μ) :=
  ((eq_lpOneTensorExtension_iff _ _).2 fun _ _ ↦ rfl).symm

/-- Extending an operator to its scalar fibre leaves it unchanged. -/
@[simp]
theorem lpOneTensorExtension_self (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν) :
    T.lpOneTensorExtension 𝕜 = T := by
  symm
  apply (T.eq_lpOneTensorExtension_iff T).2
  intro f z
  have hspan : toSpanSingleton 𝕜 z = z • ContinuousLinearMap.id 𝕜 𝕜 := by
    ext
    simp [mul_comm]
  simp [hspan, smul_compLp]

/-- *Functoriality.* The extension of a composite $`T \circ T_1`, with
$`T_1 : L^1(\mu') \to L^1(\mu)`, is the composite of the extensions. -/
theorem lpOneTensorExtension_comp {S' : Type*} [MeasurableSpace S'] {μ' : Measure S'}
    (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 q ν) (T₁ : Lp 𝕜 1 μ' →L[𝕜] Lp 𝕜 1 μ) :
    (T ∘L T₁).lpOneTensorExtension X = T.lpOneTensorExtension X ∘L T₁.lpOneTensorExtension X :=
  ((eq_lpOneTensorExtension_iff _ _).2 fun _ _ ↦ by simp).symm

/-- At $`q = \infty`, if {lean}`T` takes values in the classes supported on a σ-finite set, then so
does its extension. -/
theorem lpOneTensorExtension_mem_linftySigma (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 ∞ ν)
    (hT : ∀ φ, T φ ∈ linftySigma 𝕜 𝕜 ν) (f : Lp X 1 μ) :
    T.lpOneTensorExtension X f ∈ linftySigma 𝕜 X ν := by
  refine Lp.induction ENNReal.one_ne_top (fun f ↦ T.lpOneTensorExtension X f ∈ linftySigma 𝕜 X ν)
    (fun x A hA hμA ↦ ?_) (fun f g _ _ _ hf hg ↦ ?_)
    (isClosed_linftySigma.preimage (T.lpOneTensorExtension X).continuous) f
  · rw [Lp.simpleFunc.coe_indicatorConst, lpOneTensorExtension_indicatorConstLp]
    exact (toSpanSingleton 𝕜 x).compLp_mem_linftySigma (hT _)
  · rw [map_add]
    exact add_mem hf hg

end ContinuousLinearMap
