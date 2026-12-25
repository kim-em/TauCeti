/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import scripts.DocRoles

set_option doc.verso true

/-!
# $`L^p` of a space tiled by a fundamental domain

Let a countable group $`\Gamma` act measurably on $`\alpha`, preserving a measure $`\mu`, and let
$`D` be a fundamental domain for this action. The translates $`\gamma^{-1} \cdot D` tile $`\alpha`
up to null sets, so for $`1 \le p < \infty` a function $`f \in L^p(\alpha, \mu)` is the same as the
family of its translates $`x \mapsto f (\gamma \cdot x)` restricted to $`D`, and
$`\|f\|^p = \sum_{\gamma} \|f(\gamma \cdot \cdot)|_D\|^p`. This file proves that this is an
isometric isomorphism

$`L^p(\alpha, \mu; E) \simeq \ell^p(\Gamma, L^p(D, \mu; E))`,
$`f \mapsto (\gamma \mapsto f (\gamma \cdot \cdot)|_D)`,

together with its additive version for
{name (full := MeasureTheory.IsAddFundamentalDomain)}`IsAddFundamentalDomain`.

For a countable subgroup $`\Gamma` of a group $`G` carrying a right-invariant measure (for instance
a right Haar measure), acting by right translation (the action of $`\Gamma^{mop}`,
$`x \mapsto x \cdot \gamma`), and a fundamental domain $`D` for it, this gives
$`L^2(G) \simeq \mathcal{l}^2(\Gamma, L^2(D))`.

## Main definitions

* {forward}`MeasureTheory.Lp.restrictSMul` 𝕜 p D γ: the continuous linear map
  from $`L^p(\alpha, \mu; E)` to $`L^p(D, \mu; E)`, $`f \mapsto f (\gamma \cdot \cdot)|_D`.
* {forward}`MeasureTheory.IsFundamentalDomain.lpEquiv` 𝕜 h hp: for a fundamental domain $`D` and
  $`p \ne \infty`, the linear isometry equivalence
  between $`L^p(\alpha, \mu; E)` and $`\ell^p(\Gamma, L^p(D, \mu; E))` whose $`\gamma`-component is
  {forward}`MeasureTheory.Lp.restrictSMul` 𝕜 p D γ.

## Main results

* {forward}`MeasureTheory.IsFundamentalDomain.hasSum_norm_restrictSMul_rpow`:
  $`\sum_{\gamma} \|f(\gamma \cdot \cdot)|_D\|^p = \|f\|^p`.
* {forward}`MeasureTheory.IsFundamentalDomain.lpEquiv_apply`,
  {forward}`MeasureTheory.IsFundamentalDomain.coeFn_lpEquiv_apply`: the components of
  {forward_lean (ns := MeasureTheory.IsAddFundamentalDomain.toLpₗᵢ)}`lpEquiv`.
* {forward}`MeasureTheory.IsFundamentalDomain.lpEquiv_mk_smul_apply`:
  {forward_lean (ns := MeasureTheory.IsAddFundamentalDomain.toLpₗᵢ)}`lpEquiv` turns the translation
  {name}`DomMulAct.mk` γ • f by $`\gamma` into the shift of the index by $`\gamma`.
* {forward}`MeasureTheory.IsFundamentalDomain.lpEquiv_symm_single`,
  {forward}`MeasureTheory.IsFundamentalDomain.coeFn_lpEquiv_symm_single`: the inverse of
  {forward_lean (ns := MeasureTheory.IsAddFundamentalDomain.toLpₗᵢ)}`lpEquiv` sends $`g` placed at
  index $`\gamma` to the translate by $`\gamma^{-1}` of the extension of $`g` by zero.
-/

public section

open scoped ENNReal Pointwise
open Set TauCeti

namespace MeasureTheory

variable {Γ α E : Type*} (𝕜 : Type*) [Group Γ] [MulAction Γ α] [MeasurableSpace α]
  [MeasurableConstSMul Γ α] {μ : Measure α} [SMulInvariantMeasure Γ α μ]
  [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace Lp

variable (p) in
/-- The restriction to {lean}`D` of the translate $`x \mapsto f (\gamma \cdot x)` of
$`f \in L^p(\alpha, \mu)`, as a continuous linear map {lean}`Lp E p μ →L[𝕜] Lp E p (μ.restrict D)`.
-/
@[to_additive (dont_translate := 𝕜) /-- The restriction to {lean}`D` of the translate
$`x \mapsto f(\gamma +_{v} x)` of $`f \in L^p(\alpha, \mu)`, as a continuous linear map
{lean}`Lp E p μ →L[𝕜] Lp E p (μ.restrict D)`. -/]
noncomputable def restrictSMul (D : Set α) (γ : Γ) : Lp E p μ →L[𝕜] Lp E p (μ.restrict D) :=
  (LpToLpRestrictCLM α E 𝕜 μ p D).comp
    (compMeasurePreservingₗᵢ 𝕜 (γ • · : α → α) (measurePreserving_smul γ μ)).toContinuousLinearMap

/-- {lean}`restrictSMul 𝕜 p D γ f` is the restriction to {lean}`D` of the {name}`DomMulAct`
translate {lean}`DomMulAct.mk γ • f`. -/
@[to_additive (dont_translate := 𝕜) /-- {lean}`restrictVAdd 𝕜 p D γ f` is the restriction to
{lean}`D` of the {name}`DomAddAct` translate {lean}`DomAddAct.mk γ +ᵥ f`. -/]
theorem restrictSMul_apply (D : Set α) (γ : Γ) (f : Lp E p μ) :
    restrictSMul 𝕜 p D γ f = LpToLpRestrictCLM α E 𝕜 μ p D (DomMulAct.mk γ • f) :=
  (rfl)

/-- {lean}`restrictSMul 𝕜 p D γ f` is $`x \mapsto f (\gamma \cdot x)` almost everywhere on
{lean}`D`. -/
@[to_additive (dont_translate := 𝕜)
  /-- `restrictVAdd 𝕜 p D γ f` is `x ↦ f (γ +ᵥ x)` almost everywhere on `D`. -/]
theorem coeFn_restrictSMul (D : Set α) (γ : Γ) (f : Lp E p μ) :
    restrictSMul 𝕜 p D γ f =ᵐ[μ.restrict D] fun x ↦ f (γ • x) := by
  rw [restrictSMul_apply]
  exact (LpToLpRestrictCLM_coeFn 𝕜 D _).trans (ae_restrict_of_ae (DomMulAct.smul_Lp_ae_eq _ f))

/-- The {lean}`p`-th power of the norm of {lean}`restrictSMul 𝕜 p D γ f` is
{lean}`∫⁻ x in D, ‖f (γ • x)‖ₑ ^ p.toReal ∂μ`. -/
@[to_additive (dont_translate := 𝕜) /-- The {lean}`p`-th power of the norm of
{lean}`restrictVAdd 𝕜 p D γ f` is $`\int_{x \in D} \|f(\gamma +_{v} x)\|_{e}^{p}`. -/]
theorem norm_restrictSMul_rpow (hp : p ≠ ∞) (D : Set α) (γ : Γ) (f : Lp E p μ) :
    ‖restrictSMul 𝕜 p D γ f‖ ^ p.toReal =
      (∫⁻ x in D, ‖f (γ • x)‖ₑ ^ p.toReal ∂μ).toReal := by
  rw [Lp.norm_def, ENNReal.toReal_rpow, ← lintegral_rpow_enorm_eq_eLpNorm_rpow
      (zero_lt_one.trans_le Fact.out).ne' hp (Lp.aestronglyMeasurable _),
    lintegral_congr_ae ((coeFn_restrictSMul 𝕜 D γ f).mono fun x hx ↦ by rw [hx])]

/-- Restricting the translates of {lean}`DomMulAct.mk γ • f` shifts the index by {lean}`γ`. -/
@[to_additive (dont_translate := 𝕜)
  /-- Restricting the translates of `DomAddAct.mk γ +ᵥ f` shifts the index by `γ`. -/]
theorem restrictSMul_mk_smul (D : Set α) (γ δ : Γ) (f : Lp E p μ) :
    restrictSMul 𝕜 p D δ (DomMulAct.mk γ • f) = restrictSMul 𝕜 p D (γ * δ) f := by
  rw [restrictSMul_apply, restrictSMul_apply, smul_smul, ← DomMulAct.mk_mul]

end Lp

namespace IsFundamentalDomain

variable [Countable Γ] {D : Set α}

open Lp

/-- *Parseval for a fundamental domain.* The {lean}`p`-th powers of the norms of the restrictions to
{lean}`D` of the translates of {lean}`f` sum to the {lean}`p`-th power of the norm of {lean}`f`. -/
@[to_additive (dont_translate := 𝕜) /-- *Parseval for an additive fundamental domain.* The
{lean}`p`-th powers of the norms of the restrictions to {lean}`D` of the translates of {lean}`f` sum
to the {lean}`p`-th power of the norm of {lean}`f`. -/]
theorem hasSum_norm_restrictSMul_rpow (h : IsFundamentalDomain Γ D μ) (hp : p ≠ ∞)
    (f : Lp E p μ) :
    HasSum (fun γ : Γ ↦ ‖restrictSMul 𝕜 p D γ f‖ ^ p.toReal) (‖f‖ ^ p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hsum := h.lintegral_eq_tsum'' fun x ↦ ‖f x‖ₑ ^ p.toReal
  have hne : ∑' γ : Γ, ∫⁻ x in D, ‖f (γ • x)‖ₑ ^ p.toReal ∂μ ≠ ∞ :=
    hsum ▸ (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp (Lp.eLpNorm_lt_top f)).ne
  simp only [norm_restrictSMul_rpow 𝕜 hp]
  rw [Lp.norm_def, ENNReal.toReal_rpow,
    ← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp (Lp.aestronglyMeasurable f), hsum,
    ENNReal.tsum_toReal_eq fun γ ↦ ne_top_of_tsum_ne_top hne γ]
  exact (ENNReal.summable_toReal hne).hasSum

variable {𝕜}

/-- The isometry $`f \mapsto (\gamma \mapsto f (\gamma \cdot \cdot)|_D)` from $`L^p(\alpha, \mu)` to
$`\mathcal{l}^p(\Gamma, L^p(D, \mu))`. -/
@[to_additive (dont_translate := 𝕜)
  /-- The isometry `f ↦ (γ ↦ f (γ +ᵥ ·)|_D)` from `Lᵖ(α, μ)` to `ℓᵖ(Γ, Lᵖ(D, μ))`. -/]
private noncomputable def toLpₗᵢ (h : IsFundamentalDomain Γ D μ) (hp : p ≠ ∞) :
    Lp E p μ →ₗᵢ[𝕜] lp (fun _ : Γ ↦ Lp E p (μ.restrict D)) p where
  toFun f := ⟨fun γ : Γ ↦ restrictSMul 𝕜 p D γ f,
    (memℓp_gen_iff (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp)).2
      (h.hasSum_norm_restrictSMul_rpow 𝕜 hp f).summable⟩
  map_add' f g := lp.ext <| funext fun γ ↦ map_add (restrictSMul 𝕜 p D γ) f g
  map_smul' c f := lp.ext <| funext fun γ ↦ map_smul (restrictSMul 𝕜 p D γ) c f
  norm_map' f := by
    have hp' := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp'.ne', lp.norm_rpow_eq_tsum hp']
    exact (h.hasSum_norm_restrictSMul_rpow 𝕜 hp f).tsum_eq

@[to_additive (dont_translate := 𝕜)]
private theorem toLpₗᵢ_apply (h : IsFundamentalDomain Γ D μ) (hp : p ≠ ∞) (f : Lp E p μ)
    (γ : Γ) : h.toLpₗᵢ (𝕜 := 𝕜) hp f γ = restrictSMul 𝕜 p D γ f :=
  rfl

omit [Countable Γ] in
/-- On a fundamental domain {lean}`D`, the extension by zero of $`g \in L^p(D, \mu)` has translates
restricting to {lean}`g` at $`\gamma = 1` and to $`0` at every other {lean}`γ`. -/
@[to_additive (dont_translate := 𝕜) /-- On an additive fundamental domain {lean}`D`, the extension
by zero of $`g \in L^p(D, \mu)` has translates restricting to {lean}`g` at $`\gamma = 0` and to $`0`
at every other {lean}`γ`. -/]
private theorem restrictSMul_castLpₗᵢ_extendByZeroLpₗᵢ [DecidableEq Γ]
    (h : IsFundamentalDomain Γ D μ) (γ : Γ) (g : Lp E p (μ.restrict D)) :
    restrictSMul 𝕜 p D γ (castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ
      (extendByZeroLpₗᵢ 𝕜 μ h.nullMeasurableSet (subset_univ D) g)) = if γ = 1 then g else 0 := by
  refine Lp.ext ((coeFn_restrictSMul 𝕜 D γ _).trans ?_)
  refine Filter.EventuallyEq.trans (ae_restrict_of_ae ((measurePreserving_smul γ μ)
    |>.quasiMeasurePreserving.ae_eq_comp (coeFn_castLpₗᵢ_extendByZeroLpₗᵢ 𝕜 h.nullMeasurableSet g)))
    ?_
  split_ifs with hγ
  · subst hγ
    simpa only [Function.comp_def, one_smul] using indicator_ae_eq_restrict h.nullMeasurableSet
  · -- Almost no point of `D` is moved into `D` by `γ ≠ 1`.
    have hdisj : ∀ᵐ x ∂μ.restrict D, x ∉ γ⁻¹ • D := by
      have := h.aedisjoint (inv_ne_one.2 hγ).symm
      rw [ae_iff, Measure.restrict_apply₀' h.nullMeasurableSet]
      simpa [AEDisjoint, inter_comm] using this
    filter_upwards [hdisj, (Lp.coeFn_zero E p (μ.restrict D))] with x hx hx0
    rw [hx0, Pi.zero_apply, Function.comp_apply, indicator_of_notMem fun hγx ↦ hx ?_]
    exact mem_inv_smul_set_iff.2 hγx

/-- The translate by $`\gamma^{-1}` of the extension by zero of {lean}`g` is sent by {name}`toLpₗᵢ`
to {lean}`g` placed at index {lean}`γ`. -/
@[to_additive (dont_translate := 𝕜) /-- The translate by $`-\gamma` of the extension by zero of
{lean}`g` is sent by {name}`toLpₗᵢ` to {lean}`g` placed at index {lean}`γ`. -/]
private theorem toLpₗᵢ_mk_smul_extendByZeroLpₗᵢ [DecidableEq Γ]
    (h : IsFundamentalDomain Γ D μ) (hp : p ≠ ∞) (γ : Γ)
    (g : Lp E p (μ.restrict D)) :
    h.toLpₗᵢ (𝕜 := 𝕜) hp (DomMulAct.mk γ⁻¹ • castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ
      (extendByZeroLpₗᵢ 𝕜 μ h.nullMeasurableSet (subset_univ D) g)) = lp.single p γ g := by
  refine lp.ext <| funext fun δ ↦ ?_
  rw [toLpₗᵢ_apply, restrictSMul_mk_smul, h.restrictSMul_castLpₗᵢ_extendByZeroLpₗᵢ,
    lp.single_apply, Pi.single_apply]
  simp only [inv_mul_eq_one, eq_comm (a := γ)]

variable [CompleteSpace E]

@[to_additive (dont_translate := 𝕜)]
private theorem surjective_toLpₗᵢ (h : IsFundamentalDomain Γ D μ) (hp : p ≠ ∞) :
    Function.Surjective (h.toLpₗᵢ (𝕜 := 𝕜) (E := E) hp) := by
  classical
  -- The range is closed, being the image of a complete space under an isometry.
  have hclosed : IsClosed (range (h.toLpₗᵢ (𝕜 := 𝕜) (E := E) hp)) :=
    (h.toLpₗᵢ hp).isometry.isUniformInducing.isComplete_range.isClosed
  -- It contains the elements `lp.single p γ g`, the translates of extensions by zero.
  intro x
  refine hclosed.mem_of_tendsto (lp.hasSum_single hp x) (Filter.Eventually.of_forall fun s ↦
    ⟨∑ γ ∈ s, DomMulAct.mk γ⁻¹ • castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ
      (extendByZeroLpₗᵢ 𝕜 μ h.nullMeasurableSet (subset_univ D) (x γ)), ?_⟩)
  simp only [map_sum, toLpₗᵢ_mk_smul_extendByZeroLpₗᵢ]

variable (𝕜)

/-- *$`L^p` of a space tiled by a fundamental domain.* For a fundamental domain {lean}`D` of a
countable group {lean}`Γ` acting measurably on {lean}`α` and preserving {lean}`μ`, and
$`1 \le p < \infty`, the linear isometry equivalence
$`L^p(\alpha, \mu; E) \simeq \ell^p(\Gamma, L^p(D, \mu; E))` sending $`f` to the family of
restrictions to {lean}`D` of its translates $`x \mapsto f (\gamma \cdot x)`. -/
@[to_additive (dont_translate := 𝕜) /-- *$`L^p` of a space tiled by an additive fundamental domain.*
For a fundamental domain {lean}`D` of a countable additive group {lean}`Γ` acting measurably on
{lean}`α` and preserving {lean}`μ`, and $`1 \le p < \infty`, the linear isometry equivalence
$`L^p(\alpha, \mu; E) \simeq \ell^p(\Gamma, L^p(D, \mu; E))` sending $`f` to the family of
restrictions to {lean}`D` of its translates $`x \mapsto f(\gamma +_{v} x)`. -/]
noncomputable def lpEquiv (h : IsFundamentalDomain Γ D μ) (hp : p ≠ ∞) :
    Lp E p μ ≃ₗᵢ[𝕜] lp (fun _ : Γ ↦ Lp E p (μ.restrict D)) p :=
  LinearIsometryEquiv.ofSurjective (h.toLpₗᵢ hp) (h.surjective_toLpₗᵢ hp)

/-- The {lean}`γ`-component of {lean}`lpEquiv 𝕜 h hp f` is the restriction to {lean}`D` of
$`x \mapsto f (\gamma \cdot x)`. -/
@[to_additive (attr := simp) (dont_translate := 𝕜) /-- The {lean}`γ`-component of
{lean}`h.lpEquiv 𝕜 hp f` is the restriction to {lean}`D` of $`x \mapsto f(\gamma +_{v} x)`. -/]
theorem lpEquiv_apply (h : IsFundamentalDomain Γ D μ) (hp : p ≠ ∞) (f : Lp E p μ) (γ : Γ) :
    h.lpEquiv 𝕜 hp f γ = restrictSMul 𝕜 p D γ f := by
  rw [lpEquiv, LinearIsometryEquiv.coe_ofSurjective, toLpₗᵢ_apply]

/-- The {lean}`γ`-component of {lean}`lpEquiv 𝕜 h hp f` is $`x \mapsto f (\gamma \cdot x)` almost
everywhere on {lean}`D`. -/
@[to_additive (dont_translate := 𝕜) /-- The {lean}`γ`-component of {lean}`h.lpEquiv 𝕜 hp f` is
$`x \mapsto f(\gamma +_{v} x)` almost everywhere on {lean}`D`. -/]
theorem coeFn_lpEquiv_apply (h : IsFundamentalDomain Γ D μ) (hp : p ≠ ∞) (f : Lp E p μ)
    (γ : Γ) : h.lpEquiv 𝕜 hp f γ =ᵐ[μ.restrict D] fun x ↦ f (γ • x) := by
  rw [lpEquiv_apply]
  exact coeFn_restrictSMul 𝕜 D γ f

/-- {name}`lpEquiv` turns the translation {lean}`DomMulAct.mk γ • f` into the shift of the index by
{lean}`γ`. -/
@[to_additive (dont_translate := 𝕜) /-- {name}`lpEquiv` turns the translation
{lean}`DomAddAct.mk γ +ᵥ f` into the shift of the index by {lean}`γ`. -/]
theorem lpEquiv_mk_smul_apply (h : IsFundamentalDomain Γ D μ) (hp : p ≠ ∞)
    (γ δ : Γ) (f : Lp E p μ) :
    h.lpEquiv 𝕜 hp (DomMulAct.mk γ • f) δ = h.lpEquiv 𝕜 hp f (γ * δ) := by
  rw [lpEquiv_apply, lpEquiv_apply, restrictSMul_mk_smul]

/-- The inverse of {name}`lpEquiv` sends $`g \in L^p(D, \mu)` placed at index {lean}`γ` to the
translate by $`\gamma^{-1}` of the extension of {lean}`g` by zero. -/
@[to_additive (dont_translate := 𝕜) /-- The inverse of {name}`lpEquiv` sends $`g \in L^p(D, \mu)`
placed at index {lean}`γ` to the translate by $`-\gamma` of the extension of {lean}`g` by zero. -/]
theorem lpEquiv_symm_single [DecidableEq Γ] (h : IsFundamentalDomain Γ D μ) (hp : p ≠ ∞)
    (γ : Γ) (g : Lp E p (μ.restrict D)) :
    (h.lpEquiv 𝕜 hp).symm (lp.single p γ g) =
      DomMulAct.mk γ⁻¹ • castLpₗᵢ (𝕜 := 𝕜) Measure.restrict_univ
        (extendByZeroLpₗᵢ 𝕜 μ h.nullMeasurableSet (subset_univ D) g) :=
  (LinearIsometryEquiv.symm_apply_eq _).2 (h.toLpₗᵢ_mk_smul_extendByZeroLpₗᵢ hp γ g).symm

/-- The inverse of {name}`lpEquiv` sends $`g \in L^p(D, \mu)` placed at index {lean}`γ` to
$`x \mapsto g (\gamma^{-1} \cdot x)` on $`\gamma \cdot D`, extended by zero. -/
@[to_additive (dont_translate := 𝕜) /-- The inverse of {name}`lpEquiv` sends $`g \in L^p(D, \mu)`
placed at index {lean}`γ` to $`x \mapsto g(-\gamma +_{v} x)` on {lean}`γ +ᵥ D`, extended by zero.
-/]
theorem coeFn_lpEquiv_symm_single [DecidableEq Γ] (h : IsFundamentalDomain Γ D μ) (hp : p ≠ ∞)
    (γ : Γ) (g : Lp E p (μ.restrict D)) :
    (h.lpEquiv 𝕜 hp).symm (lp.single p γ g) =ᵐ[μ] fun x ↦ D.indicator g (γ⁻¹ • x) := by
  rw [lpEquiv_symm_single]
  exact (DomMulAct.smul_Lp_ae_eq _ _).trans
    ((measurePreserving_smul γ⁻¹ μ).quasiMeasurePreserving.ae_eq_comp
      (coeFn_castLpₗᵢ_extendByZeroLpₗᵢ 𝕜 h.nullMeasurableSet g))

end IsFundamentalDomain

end MeasureTheory
