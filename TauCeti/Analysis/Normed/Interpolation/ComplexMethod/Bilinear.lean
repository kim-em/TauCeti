/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.InterValued
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Bilinear complex interpolation

Let $`(X_0, X_1)`, $`(Y_0, Y_1)` and $`(Z_0, Z_1)` be Banach couples and $`0 \le \theta \le 1`.
Calderón's bilinear interpolation theorem (Bergh–Löfström, Theorem 4.4.1) says that a bounded
bilinear map $`T : (X_0 \cap X_1) \times (Y_0 \cap Y_1) \to Z_0 \cap Z_1` of the intersections with
the two endpoint bounds

$`\|T x y\|_{Z_0} \le M_0 \|x\|_{X_0} \|y\|_{Y_0}`,
$`\|T x y\|_{Z_1} \le M_1 \|x\|_{X_1} \|y\|_{Y_1}`

extends to a bounded bilinear map
$`[X_0, X_1]_{\theta} \times [Y_0, Y_1]_{\theta} \to [Z_0, Z_1]_{\theta}` of norm at most
$`M_0^{1 - \theta} \cdot M_1^{\theta}`. The extension is
$`\operatorname{bilin}(\theta, T)`.

The typical application is to pointwise products. Pointwise multiplication is bounded
$`H^{k,p} \times H^{k,p} \to H^{k,p}` on the Bessel-potential spaces of integer order $`k` with
$`k p > n`; interpolating two such endpoints $`(k_0, p_0)` and $`(k_1, p_1)` through the
identification $`[H^{k_0,p_0}, H^{k_1,p_1}]_{\theta} = H^{s,p}` gives the product on the spaces
$`H^{s,p}` of fractional order in between.

## Main results

* {forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.bilin`: the bilinear map of complex
  interpolation spaces induced by a bilinear map of the intersections.
* {forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.bilin_ofInter_ofInter`: it extends the
  bilinear map of the intersections.
* {forward}`TauCeti.CompatibleCouple.ComplexMethodSpace.opNorm_bilin_le`: *Calderón's bilinear
  interpolation theorem*, the norm bound $`M_0^{1 - \theta} \cdot M_1^{\theta}`.

## The argument

The key estimate is
$`\|T(x, y)\|_{\theta} \le M_0^{1 - \theta} \cdot M_1^{\theta} \cdot \|x\|_{\theta} \cdot \|y\|_{\theta}`
on the intersections. At $`\theta = 0` and $`\theta = 1` it is an endpoint bound, since there the
$`\theta` norm of an element of the intersection is its $`X_0` or $`X_1` norm. For
$`0 < \theta < 1`, by
{name}`TauCeti.CompatibleCouple.ComplexMethodSpace.exists_inter_of_norm_ofInter_lt`, $`x` and $`y`
are the values at $`\theta` of bounded holomorphic functions $`\Phi` and {forward_lean}`Χ` on the
strip, with values in the intersections and boundary values of norm less than $`r > \|x\|_{\theta}`
and $`s > \|y\|_{\theta}`. Then $`z \mapsto T(\Phi(z), \mathrm{X}(z))` is an admissible function of
$`(Z_0, Z_1)`, and on the boundary line $`\operatorname{re} z = j` its norm in $`Z_j` is at most
$`M_j r s`. After multiplication by the scalar function
{forward_lean}`TauCeti.Complex.HadamardThreeLines.scaleFactor M₀ M₁`, of modulus $`M_j^{-1}` on the
line $`\operatorname{re} z = j`, both boundary bounds become $`r s`, and the value at $`\theta`
gives the estimate. Since the intersection is dense in each complex interpolation space
({name}`TauCeti.CompatibleCouple.ComplexMethodSpace.denseRange_ofInter`), the estimate extends $`T`
one variable at a time.

## References

* A.-P. Calderón, _Intermediate spaces and interpolation, the complex method_, Studia Math. 24
  (1964), 113–190 (multilinear interpolation).
* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223, Springer,
  1976, Theorem 4.4.1.
-/

public noncomputable section

open Bornology Complex Complex.HadamardThreeLines Filter Set Topology
open TauCeti.Complex.HadamardThreeLines
open scoped BoundedContinuousFunction

namespace TauCeti.CompatibleCouple

variable {X₀ X₁ V Y₀ Y₁ W Z₀ Z₁ U : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀] [NormedAddCommGroup Z₁] [NormedSpace ℂ Z₁]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [ContinuousAdd U] [T1Space U]
  {C : CompatibleCouple ℂ X₀ X₁ V} {D : CompatibleCouple ℂ Y₀ Y₁ W}
  {E : CompatibleCouple ℂ Z₀ Z₁ U}

namespace ComplexMethodSpace

/-- *The strip function of a product.* Let {lean}`T` be a bilinear map of the intersections with
endpoint bounds $`M_0, M_1 > 0`, and let {lean}`Φ` and {lean}`Χ` be bounded holomorphic functions on
the strip with values in the intersections, whose boundary values have norm at most {lean}`r` and
{lean}`s`. Then {lean}`fun z => scaleFactor M₀ M₁ z • T (Φ z) (Χ z)` is a bounded-boundary strip
function of $`(Z_0, Z_1)` whose traces have norm at most $`r \cdot s`. -/
private theorem exists_isBoundedStripFunction_scaleFactor_smul_apply
    (T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter) {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h₀ : ∀ x y, ‖E.interFst (T x y)‖ ≤ M₀ * (‖C.interFst x‖ * ‖D.interFst y‖))
    (h₁ : ∀ x y, ‖E.interSnd (T x y)‖ ≤ M₁ * (‖C.interSnd x‖ * ‖D.interSnd y‖))
    {Φ : ℂ → C.inter} {Χ : ℂ → D.inter} (hΦ : DiffContOnCl ℂ Φ (verticalStrip 0 1))
    (hΧ : DiffContOnCl ℂ Χ (verticalStrip 0 1)) (hΦb : IsBounded (Φ '' verticalClosedStrip 0 1))
    (hΧb : IsBounded (Χ '' verticalClosedStrip 0 1)) {r s : ℝ}
    (hΦ₀ : ∀ t : ℝ, ‖C.interFst (Φ (t * I))‖ ≤ r)
    (hΦ₁ : ∀ t : ℝ, ‖C.interSnd (Φ (1 + t * I))‖ ≤ r)
    (hΧ₀ : ∀ t : ℝ, ‖D.interFst (Χ (t * I))‖ ≤ s)
    (hΧ₁ : ∀ t : ℝ, ‖D.interSnd (Χ (1 + t * I))‖ ≤ s) :
    ∃ g : (ℝ →ᵇ Z₀) × (ℝ →ᵇ Z₁), E.IsBoundedStripFunction
      (fun z ↦ scaleFactor M₀ M₁ z • E.fstToSum (E.interFst (T (Φ z) (Χ z)))) g ∧
        ‖g‖ ≤ r * s := by
  set σ := scaleFactor M₀ M₁
  have hσ := differentiable_scaleFactor M₀ M₁
  have hr : 0 ≤ r := (norm_nonneg _).trans (hΦ₀ 0)
  have hs : 0 ≤ s := (norm_nonneg _).trans (hΧ₀ 0)
  -- the product `P z = T (Φ z) (Χ z)`, holomorphic on the strip with values in the intersection
  set P : ℂ → E.inter := fun z ↦ T (Φ z) (Χ z)
  have hP : DiffContOnCl ℂ P (verticalStrip 0 1) := by
    refine ⟨?_, ?_⟩
    · exact (T.differentiable.comp_differentiableOn hΦ.differentiableOn).clm_apply
        hΧ.differentiableOn
    · exact (T.continuous.comp_continuousOn hΦ.continuousOn).clm_apply hΧ.continuousOn
  have hPc : ContinuousOn P (verticalClosedStrip 0 1) :=
    closure_verticalStrip zero_lt_one ▸ hP.continuousOn
  have hc₀ : Continuous fun t : ℝ ↦ σ (t * I) • E.interFst (P (t * I)) :=
    (hσ.continuous.comp (by fun_prop)).smul
      (E.interFst.continuous.comp (hPc.comp_continuous (by fun_prop) fun t ↦ by simp))
  have hc₁ : Continuous fun t : ℝ ↦ σ (1 + t * I) • E.interSnd (P (1 + t * I)) :=
    (hσ.continuous.comp (by fun_prop)).smul
      (E.interSnd.continuous.comp (hPc.comp_continuous (by fun_prop) fun t ↦ by simp))
  have hb₀ (t : ℝ) : ‖σ (t * I) • E.interFst (P (t * I))‖ ≤ r * s := by
    rw [norm_smul, norm_scaleFactor_mul_I hM₀, inv_mul_le_iff₀ hM₀]
    exact (h₀ _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hΦ₀ t) (hΧ₀ t) (norm_nonneg _) hr) hM₀.le)
  have hb₁ (t : ℝ) : ‖σ (1 + t * I) • E.interSnd (P (1 + t * I))‖ ≤ r * s := by
    rw [norm_smul, norm_scaleFactor_one_add_mul_I hM₁, inv_mul_le_iff₀ hM₁]
    exact (h₁ _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hΦ₁ t) (hΧ₁ t) (norm_nonneg _) hr) hM₁.le)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hΦb
  obtain ⟨N, hN⟩ := isBounded_iff_forall_norm_le.1 hΧb
  have hPM : ∀ z ∈ verticalClosedStrip 0 1, ‖E.fstToSum (E.interFst (P z))‖ ≤ M₀ * (M * N) :=
    fun z hz ↦ ((E.norm_fstToSum_le _).trans (h₀ _ _)).trans <| mul_le_mul_of_nonneg_left
      (mul_le_mul ((C.norm_interFst_le _).trans (hM _ (mem_image_of_mem _ hz)))
        ((D.norm_interFst_le _).trans (hN _ (mem_image_of_mem _ hz))) (norm_nonneg _)
        ((norm_nonneg _).trans (hM _ (mem_image_of_mem _ hz)))) hM₀.le
  refine ⟨(.ofNormedAddCommGroup _ hc₀ _ hb₀, .ofNormedAddCommGroup _ hc₁ _ hb₁),
    ⟨hσ.diffContOnCl.smul ((E.fstToSum ∘L E.interFst).differentiable.comp_diffContOnCl hP),
      isBounded_iff_forall_norm_le.2 ⟨Real.exp (|Real.log M₀| + |Real.log M₁|) * (M₀ * (M * N)),
        ?_⟩, fun t ↦ ?_, fun t ↦ ?_⟩,
    norm_prod_le_iff.2
      ⟨BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc₀ (mul_nonneg hr hs) hb₀,
        BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc₁ (mul_nonneg hr hs) hb₁⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [norm_smul]
    exact mul_le_mul (norm_scaleFactor_le hz) (hPM z hz) (norm_nonneg _) (by positivity)
  · rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, map_smul]
  · rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, map_smul, E.fstToSum_interFst]

variable [ContinuousAdd V] [T1Space V] [ContinuousAdd W] [T1Space W]
  [CompleteSpace X₀] [CompleteSpace X₁] [CompleteSpace Y₀] [CompleteSpace Y₁]

/-- The estimate
$`\|T(x, y)\|_{\theta} \le M_0^{1 - \theta} \cdot M_1^{\theta} \cdot \|x\|_{\theta} \cdot \|y\|_{\theta}`
for $`0 < \theta < 1` and strictly positive bounds. -/
private theorem norm_ofInter_apply_le_of_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter) {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h₀ : ∀ x y, ‖E.interFst (T x y)‖ ≤ M₀ * (‖C.interFst x‖ * ‖D.interFst y‖))
    (h₁ : ∀ x y, ‖E.interSnd (T x y)‖ ≤ M₁ * (‖C.interSnd x‖ * ‖D.interSnd y‖))
    (x : C.inter) (y : D.inter) :
    ‖ofInter θ (T x y)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * (‖ofInter θ x‖ * ‖ofInter θ y‖) := by
  have hθI : θ ∈ Icc 0 1 := Ioo_subset_Icc_self hθ
  set K := M₀ ^ (1 - θ) * M₁ ^ θ
  -- the estimate with `‖x‖_θ + ε` and `‖y‖_θ + ε`, from the strip function of a product
  have key (ε : ℝ) (hε : 0 < ε) :
      ‖ofInter θ (T x y)‖ ≤ K * ((‖ofInter θ x‖ + ε) * (‖ofInter θ y‖ + ε)) := by
    obtain ⟨Φ, hΦ, hΦb, hΦθ, hΦ₀, hΦ₁⟩ :=
      exists_inter_of_norm_ofInter_lt hθ (lt_add_of_pos_right ‖ofInter θ x‖ hε)
    obtain ⟨Χ, hΧ, hΧb, hΧθ, hΧ₀, hΧ₁⟩ :=
      exists_inter_of_norm_ofInter_lt hθ (lt_add_of_pos_right ‖ofInter θ y‖ hε)
    obtain ⟨g, hg, hgn⟩ := exists_isBoundedStripFunction_scaleFactor_smul_apply T hM₀ hM₁ h₀ h₁
      hΦ hΧ hΦb hΧb (fun t ↦ (hΦ₀ t).le) (fun t ↦ (hΦ₁ t).le) (fun t ↦ (hΧ₀ t).le)
      (fun t ↦ (hΧ₁ t).le)
    have hn := norm_le_of_isBoundedStripFunction hθI hg
      (u := scaleFactor M₀ M₁ θ • ofInter θ (T x y)) (by simp [toSum_ofInter hθI, hΦθ, hΧθ])
    rw [norm_smul] at hn
    calc ‖ofInter θ (T x y)‖
        = K * (‖scaleFactor M₀ M₁ θ‖ * ‖ofInter θ (T x y)‖) := by
          rw [← mul_assoc, mul_comm K, norm_scaleFactor_mul_rpow hM₀ hM₁ θ, one_mul]
      _ ≤ K * ((‖ofInter θ x‖ + ε) * (‖ofInter θ y‖ + ε)) :=
          mul_le_mul_of_nonneg_left (hn.trans hgn) (by positivity)
  have hlim : Tendsto (fun ε : ℝ ↦ K * ((‖ofInter θ x‖ + ε) * (‖ofInter θ y‖ + ε))) (𝓝[>] 0)
      (𝓝 (K * (‖ofInter θ x‖ * ‖ofInter θ y‖))) :=
    ((by fun_prop : Continuous fun ε : ℝ ↦
      K * ((‖ofInter θ x‖ + ε) * (‖ofInter θ y‖ + ε))).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

/-- The estimate
$`\|T(x, y)\|_{\theta} \le M_0^{1 - \theta} \cdot M_1^{\theta} \cdot \|x\|_{\theta} \cdot \|y\|_{\theta}`
on the intersections. -/
private theorem norm_ofInter_apply_le {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter) {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ x y, ‖E.interFst (T x y)‖ ≤ M₀ * (‖C.interFst x‖ * ‖D.interFst y‖))
    (h₁ : ∀ x y, ‖E.interSnd (T x y)‖ ≤ M₁ * (‖C.interSnd x‖ * ‖D.interSnd y‖))
    (x : C.inter) (y : D.inter) :
    ‖ofInter θ (T x y)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * (‖ofInter θ x‖ * ‖ofInter θ y‖) := by
  -- at the endpoints the `θ` norm on the intersection is the `X₀` or `X₁` norm
  rcases hθ.1.eq_or_lt with rfl | hθ₀
  · simpa using h₀ x y
  rcases hθ.2.eq_or_lt with rfl | hθ₁
  · simpa using h₁ x y
  -- in between, the bounds `M₀ + ε` and `M₁ + ε` are strictly positive for `ε > 0`
  exact le_rpow_mul_rpow_mul_of_forall_pos hθ fun ε hε ↦
    norm_ofInter_apply_le_of_pos ⟨hθ₀, hθ₁⟩ T (by linarith) (by linarith)
      (fun x y ↦ (h₀ x y).trans (by gcongr; linarith))
      (fun x y ↦ (h₁ x y).trans (by gcongr; linarith)) x y

variable [CompleteSpace Z₀] [CompleteSpace Z₁]

omit [CompleteSpace X₀] [CompleteSpace X₁] [CompleteSpace Y₀] [CompleteSpace Y₁] in
/-- For fixed $`x \in X_0 \cap X_1`, the extension of $`y \mapsto T x y` from $`Y_0 \cap Y_1` to
$`[Y_0, Y_1]_{\theta}`. -/
private def bilinRight (θ : ℝ) (T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter) (x : C.inter) :
    D.ComplexMethodSpace θ →L[ℂ] E.ComplexMethodSpace θ :=
  (ofInter θ ∘L T x).toLinearMap.extendOfNorm (ofInter θ).toLinearMap

omit [CompleteSpace X₀] [CompleteSpace X₁] in
private theorem bilinRight_ofInter {θ : ℝ} {T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter} {K : ℝ}
    (hK : ∀ x y, ‖ofInter θ (T x y)‖ ≤ K * ‖ofInter θ x‖ * ‖ofInter θ y‖) (x : C.inter)
    (y : D.inter) : bilinRight θ T x (ofInter θ y) = ofInter θ (T x y) :=
  LinearMap.extendOfNorm_eq (denseRange_ofInter (C := D) θ) ⟨_, hK x⟩ y

omit [CompleteSpace X₀] [CompleteSpace X₁] in
/-- Under a bound $`\|T x y\|_{\theta} \le K \|x\|_{\theta} \|y\|_{\theta}` on the intersections,
{lean}`fun x => bilinRight θ T x` is linear. -/
private def bilinLeft {θ : ℝ} (T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter)
    (hT : ∃ K, ∀ x y, ‖ofInter θ (T x y)‖ ≤ K * ‖ofInter θ x‖ * ‖ofInter θ y‖) :
    C.inter →ₗ[ℂ] D.ComplexMethodSpace θ →L[ℂ] E.ComplexMethodSpace θ where
  toFun := bilinRight θ T
  map_add' x x' := ext_ofInter fun y ↦ by
    simp only [add_apply, bilinRight_ofInter hT.choose_spec, map_add]
  map_smul' c x := ext_ofInter fun y ↦ by
    simp only [smul_apply, bilinRight_ofInter hT.choose_spec, map_smul, RingHom.id_apply]

omit [CompleteSpace X₀] [CompleteSpace X₁] in
open scoped Classical in
/-- *The bilinear map of complex interpolation spaces induced by a bilinear map of the
intersections.* For a bilinear map $`T : (X_0 \cap X_1) \times (Y_0 \cap Y_1) \to Z_0 \cap Z_1`,
this is the bounded bilinear map
$`[X_0, X_1]_{\theta} \times [Y_0, Y_1]_{\theta} \to [Z_0, Z_1]_{\theta}` extending {lean}`T` from
the dense intersections, one variable at a time. When {lean}`T` has the endpoint bounds
$`\|T x y\|_{Z_0} \le M_0 \|x\|_{X_0} \|y\|_{Y_0}` and
$`\|T x y\|_{Z_1} \le M_1 \|x\|_{X_1} \|y\|_{Y_1}` and $`0 \le \theta \le 1`, it agrees with
{lean}`T` on the intersections ({forward}`ComplexMethodSpace.bilin_ofInter_ofInter`) and has norm at
most $`M_0^{1 - \theta} \cdot M_1^{\theta}` ({forward}`ComplexMethodSpace.opNorm_bilin_le`). If
{lean}`T` is not bounded for the {lean}`θ` norms of the intersections, it is $`0`. -/
def bilin (θ : ℝ) (T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter) :
    C.ComplexMethodSpace θ →L[ℂ] D.ComplexMethodSpace θ →L[ℂ] E.ComplexMethodSpace θ :=
  if hT : ∃ K, ∀ x y, ‖ofInter θ (T x y)‖ ≤ K * ‖ofInter θ x‖ * ‖ofInter θ y‖ then
    (bilinLeft T hT).extendOfNorm (ofInter θ).toLinearMap
  else 0

/-- Under a bound $`\|T x y\|_{\theta} \le K \|x\|_{\theta} \|y\|_{\theta}` on the intersections
with $`K \ge 0`, {lean}`bilin θ T` extends {lean}`T` and has norm at most {lean}`K`. -/
private theorem bilin_ofInter_ofInter_and_opNorm_le {θ : ℝ}
    {T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter} {K : ℝ} (hK₀ : 0 ≤ K)
    (hK : ∀ x y, ‖ofInter θ (T x y)‖ ≤ K * ‖ofInter θ x‖ * ‖ofInter θ y‖) :
    (∀ x y, bilin θ T (ofInter θ x) (ofInter θ y) = ofInter θ (T x y)) ∧ ‖bilin θ T‖ ≤ K := by
  have hn (x : C.inter) : ‖bilinLeft T ⟨K, hK⟩ x‖ ≤ K * ‖ofInter θ x‖ :=
    LinearMap.opNorm_extendOfNorm_le (denseRange_ofInter (C := D) θ)
      (mul_nonneg hK₀ (norm_nonneg _)) (hK x)
  have hb : bilin θ T = (bilinLeft T ⟨K, hK⟩).extendOfNorm (ofInter θ).toLinearMap :=
    dite_eq_left_of_eq_true (eq_true ⟨K, hK⟩)
  rw [hb]
  refine ⟨fun x y ↦ ?_, ?_⟩
  · have hx : (bilinLeft T ⟨K, hK⟩).extendOfNorm (ofInter θ).toLinearMap (ofInter θ x) =
        bilinRight θ T x :=
      LinearMap.extendOfNorm_eq (denseRange_ofInter (C := C) θ) ⟨K, hn⟩ x
    rw [hx, bilinRight_ofInter hK]
  · exact LinearMap.opNorm_extendOfNorm_le (denseRange_ofInter (C := C) θ) hK₀ hn

/-- The estimate
$`\|T(x, y)\|_{\theta} \le M_0^{1 - \theta} \cdot M_1^{\theta} \cdot \|x\|_{\theta} \cdot \|y\|_{\theta}`
on the intersections, in the form used by {name}`ComplexMethodSpace.bilin`. -/
private theorem bilin_bound {θ : ℝ} (hθ : θ ∈ Icc 0 1) {T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter}
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ x y, ‖E.interFst (T x y)‖ ≤ M₀ * (‖C.interFst x‖ * ‖D.interFst y‖))
    (h₁ : ∀ x y, ‖E.interSnd (T x y)‖ ≤ M₁ * (‖C.interSnd x‖ * ‖D.interSnd y‖)) :
    (∀ x y, bilin θ T (ofInter θ x) (ofInter θ y) = ofInter θ (T x y)) ∧
      ‖bilin θ T‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ :=
  bilin_ofInter_ofInter_and_opNorm_le (by positivity) fun x y ↦ by
    rw [mul_assoc]; exact norm_ofInter_apply_le hθ T hM₀ hM₁ h₀ h₁ x y

/-- For $`0 \le \theta \le 1` and a bilinear map {lean}`T` of the intersections with the endpoint
bounds $`\|T x y\|_{Z_0} \le M_0 \|x\|_{X_0} \|y\|_{Y_0}` and
$`\|T x y\|_{Z_1} \le M_1 \|x\|_{X_1} \|y\|_{Y_1}`, the induced bilinear map {lean}`bilin θ T`
extends {lean}`T`. -/
theorem bilin_ofInter_ofInter {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    {T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter} {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ x y, ‖E.interFst (T x y)‖ ≤ M₀ * (‖C.interFst x‖ * ‖D.interFst y‖))
    (h₁ : ∀ x y, ‖E.interSnd (T x y)‖ ≤ M₁ * (‖C.interSnd x‖ * ‖D.interSnd y‖))
    (x : C.inter) (y : D.inter) :
    bilin θ T (ofInter θ x) (ofInter θ y) = ofInter θ (T x y) :=
  (bilin_bound hθ hM₀ hM₁ h₀ h₁).1 x y

/-- *Calderón's bilinear interpolation theorem* (Bergh–Löfström, Theorem 4.4.1). Let
$`(X_0, X_1)`, $`(Y_0, Y_1)` and $`(Z_0, Z_1)` be Banach couples and $`0 \le \theta \le 1`. Let
$`T : (X_0 \cap X_1) \times (Y_0 \cap Y_1) \to Z_0 \cap Z_1` be a bounded bilinear map with

$`\|T x y\|_{Z_0} \le M_0 \|x\|_{X_0} \|y\|_{Y_0}` and
$`\|T x y\|_{Z_1} \le M_1 \|x\|_{X_1} \|y\|_{Y_1}`.

Then its extension
$`\operatorname{bilin}(\theta, T) : [X_0, X_1]_{\theta} \times [Y_0, Y_1]_{\theta} \to [Z_0, Z_1]_{\theta}`
({name}`ComplexMethodSpace.bilin_ofInter_ofInter`) has norm at most
$`M_0^{1 - \theta} \cdot M_1^{\theta}`. -/
theorem opNorm_bilin_le {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    {T : C.inter →L[ℂ] D.inter →L[ℂ] E.inter} {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ x y, ‖E.interFst (T x y)‖ ≤ M₀ * (‖C.interFst x‖ * ‖D.interFst y‖))
    (h₁ : ∀ x y, ‖E.interSnd (T x y)‖ ≤ M₁ * (‖C.interSnd x‖ * ‖D.interSnd y‖)) :
    ‖bilin θ T‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ :=
  (bilin_bound hθ hM₀ hM₁ h₀ h₁).2

end ComplexMethodSpace

end TauCeti.CompatibleCouple
