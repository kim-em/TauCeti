/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.Analysis.Normed.Lp.Finsupp
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.ContinuousMap.Bounded.Normed
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounded continuous functions in $`\ell^\infty` and their pairing with $`\mathcal{l}^1`

On any topological space $`\alpha`, every bounded continuous function $`f : \alpha \to E` has
bounded pointwise norms ({name}`BoundedContinuousFunction.bddAbove_range_norm_comp`) and supremum
norm $`\|f\| = \sup_x \|f(x)\|` ({name}`BoundedContinuousFunction.norm_eq_iSup_norm`). Unlike
Mathlib's {name}`lpBCFₗᵢ`, which assumes the instance {name}`DiscreteTopology` on $`\alpha` to
obtain surjectivity, the forward inclusion into $`\ell^\infty(\alpha, E)` is a linear isometry on
every topological space ({forward}`BoundedContinuousFunction.toLpInfty`).

Pairing $`u \in \mathcal{l}^1(\alpha, \mathbb{k})` with $`f : \alpha \to E` into a complete normed
space $`E` over a nontrivially normed field $`\mathbb{k}` by the absolutely convergent series
$`\sum_x u(x) \cdot f(x)` defines the continuous bilinear map
{forward}`lp.bcfPairing` (applied to $`\mathbb{k}`, $`\alpha`, $`E`) of type
$`\ell^1(\alpha, \mathbb{k}) \to_{L[\mathbb{k}]} (C_b(\alpha, E) \to_{L[\mathbb{k}]} E)`, of
operator norm at most $`1`.
On a finitely supported probability {forward_lean}`s : Convexity.StdSimplex ℝ α`,
$`\operatorname{bcfPairing}(\mathbb{R}, \alpha, \mathbb{R})` applied to $`s` viewed in
$`\ell^1(\alpha, \mathbb{R})` is a positive normalized functional of norm at most $`1` evaluating
$`f` to the finite sum $`\sum_x r_x f(x)` over the weights $`r_x` of $`s`.

When $`\alpha` carries the discrete topology, {forward}`lp.bcfPairing` gives the isometric
identification the linear isometry equivalence {forward}`lp.bcfCLMEquiv` between bounded continuous
functions $`\alpha \to E` and continuous $`\mathbb{k}`-linear maps from
$`\ell^1(\alpha, \mathbb{k})` to $`E` for any complete normed $`\mathbb{k}`-space $`E`, and
specializing $`E = \mathbb{k}` gives the linear isometry equivalence {forward}`lp.bcfDualEquiv`
from the bounded continuous functions $`\alpha \to \mathbb{k}` onto the strong dual
({name}`StrongDual`) of $`\ell^1(\alpha, \mathbb{k})`; the inverse evaluates an
operator on the unit coordinate vectors {name}`lp.single` applied to $`1`, $`x`, $`1`. Over
$`\mathbb{R}` or $`\mathbb{C}`, this agrees with {name}`lp.dualEquiv` composed with
{forward (full := BoundedContinuousFunction.toLpInfty)}`toLpInfty`
({forward}`lp.dualEquiv_toLpInfty_eq_bcfDualEquiv`).

## Main definitions

* {forward}`BoundedContinuousFunction.toLpInfty`: isometric inclusion of bounded continuous
  functions $`\alpha \to E` into $`\ell^\infty(\alpha, E)` as a $`\mathbb{k}`-linear isometry on an
  arbitrary topological space.
* {forward}`lp.bcfPairing`: for a complete normed space $`E` over a nontrivially normed field
  $`\mathbb{k}`, the continuous bilinear pairing from $`\ell^1(\alpha, \mathbb{k})` to continuous
  $`\mathbb{k}`-linear maps from bounded continuous functions $`\alpha \to E` to $`E` given by
  $`\sum_x u(x) \cdot f(x)`.
* {forward}`lp.bcfCLMEquiv`: on a discrete space over a nontrivially normed field $`\mathbb{k}` and
  a complete normed $`\mathbb{k}`-space $`E`, the linear isometry equivalence between bounded
  continuous functions $`\alpha \to E` and continuous $`\mathbb{k}`-linear maps from
  $`\ell^1(\alpha, \mathbb{k})` to $`E`.
* {forward}`lp.bcfDualEquiv`: on a discrete space over a complete nontrivially normed field
  $`\mathbb{k}`, the linear isometry equivalence between bounded continuous functions
  $`\alpha \to \mathbb{k}` and the strong dual of $`\ell^1(\alpha, \mathbb{k})`.
-/

public section

noncomputable section

open scoped ENNReal BoundedContinuousFunction

namespace BoundedContinuousFunction

section Module

variable (𝕜 : Type*) {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E]
  [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- Isometric inclusion of bounded continuous functions {lean}`α →ᵇ E` into
{lean}`lp (fun _ : α ↦ E) ∞`, on any topological space {lean}`α`. -/
def toLpInfty : (α →ᵇ E) →ₗᵢ[𝕜] lp (fun _ : α ↦ E) ∞ where
  toFun f := ⟨⇑f, memℓp_infty f.bddAbove_range_norm_comp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    rw [lp.norm_eq_ciSup, norm_eq_iSup_norm]
    rfl

variable {𝕜}

@[simp]
theorem coeFn_toLpInfty (f : α →ᵇ E) : ⇑(toLpInfty 𝕜 f) = ⇑f := by
  rfl

theorem toLpInfty_apply (f : α →ᵇ E) (x : α) : toLpInfty 𝕜 f x = f x := by
  rfl

theorem toLpInfty_injective : Function.Injective (toLpInfty (α := α) (E := E) 𝕜) :=
  (toLpInfty 𝕜).injective

end Module

@[simp]
theorem toLpInfty_one {𝕜 α B : Type*} [TopologicalSpace α] [NormedRing 𝕜] [NormedRing B]
    [NormOneClass B] [Module 𝕜 B] [IsBoundedSMul 𝕜 B] :
    toLpInfty 𝕜 (1 : α →ᵇ B) = 1 := by
  ext x
  simp

/-- On a discrete space, {name}`toLpInfty` agrees with the inverse of {name}`lpBCFₗᵢ` for $`E` and
$`\mathbb{k}`. -/
theorem toLpInfty_eq_lpBCFₗᵢ_symm {𝕜 α E : Type*} [TopologicalSpace α] [DiscreteTopology α]
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    (toLpInfty 𝕜 : (α →ᵇ E) →ₗᵢ[𝕜] lp (fun _ : α ↦ E) ∞) =
      (lpBCFₗᵢ E 𝕜).symm.toLinearIsometry := by
  ext f x
  simp [coe_lpBCFₗᵢ_symm]

end BoundedContinuousFunction

namespace lp

section Summable

variable {𝕜 α E : Type*} [NormedAddCommGroup 𝕜] [TopologicalSpace α]
  [SeminormedAddCommGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- Pointwise scalar multiplication of {lean}`f : α →ᵇ E` by
$`u \in \mathcal{l}^1(\alpha, \mathbb{k})` is norm-summable. -/
theorem summable_norm_smul_bcf (u : lp (fun _ : α ↦ 𝕜) 1) (f : α →ᵇ E) :
    Summable fun x ↦ ‖u x • f x‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ f.norm_smul_apply_le (u x) x)
    ((lp.hasSum_norm_one u).summable.mul_right ‖f‖)

/-- When {lean}`E` is complete, pointwise scalar multiplication of {lean}`f : α →ᵇ E` by
$`u \in \mathcal{l}^1(\alpha, \mathbb{k})` is summable. -/
theorem summable_smul_bcf [CompleteSpace E] (u : lp (fun _ : α ↦ 𝕜) 1) (f : α →ᵇ E) :
    Summable fun x ↦ u x • f x :=
  (summable_norm_smul_bcf u f).of_norm

end Summable

section Pairing

variable (𝕜 α E : Type*) [NontriviallyNormedField 𝕜] [TopologicalSpace α]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- The continuous bilinear pairing between $`\mathcal{l}^1(\alpha, \mathbb{k})` and bounded
continuous functions {lean}`α →ᵇ E`, sending $`(u, f)` to $`\sum_x u(x) \cdot f(x)`. -/
def bcfPairing : lp (fun _ : α ↦ 𝕜) 1 →L[𝕜] (α →ᵇ E) →L[𝕜] E :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun u f ↦ ∑' x, u x • f x)
      (fun u₁ u₂ f ↦ by
        simp_rw [FunLike.coe_add, Pi.add_apply, add_smul]
        exact (summable_smul_bcf u₁ f).tsum_add (summable_smul_bcf u₂ f))
      (fun c u f ↦ by
        simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
        exact tsum_const_smul'' c)
      (fun u f₁ f₂ ↦ by
        simp_rw [FunLike.coe_add, Pi.add_apply, smul_add]
        exact (summable_smul_bcf u f₁).tsum_add (summable_smul_bcf u f₂))
      (fun c u f ↦ by
        simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_comm _ c]
        exact tsum_const_smul'' c))
    1 fun u f ↦ by
      simpa using tsum_of_norm_bounded ((lp.hasSum_norm_one u).mul_right ‖f‖)
        fun x ↦ f.norm_smul_apply_le (u x) x

variable {𝕜 α E}

theorem bcfPairing_apply (u : lp (fun _ : α ↦ 𝕜) 1) (f : α →ᵇ E) :
    bcfPairing 𝕜 α E u f = ∑' x, u x • f x := by
  rfl

theorem norm_bcfPairing_le : ‖bcfPairing 𝕜 α E‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

theorem norm_bcfPairing_apply_le (u : lp (fun _ : α ↦ 𝕜) 1) :
    ‖bcfPairing 𝕜 α E u‖ ≤ ‖u‖ :=
  ((bcfPairing 𝕜 α E).le_opNorm u).trans
    (by simpa using mul_le_mul_of_nonneg_right norm_bcfPairing_le (norm_nonneg u))

theorem norm_bcfPairing_apply_apply_le (u : lp (fun _ : α ↦ 𝕜) 1) (f : α →ᵇ E) :
    ‖bcfPairing 𝕜 α E u f‖ ≤ ‖u‖ * ‖f‖ :=
  ((bcfPairing 𝕜 α E u).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_bcfPairing_apply_le u) (norm_nonneg f))

@[simp]
theorem bcfPairing_single [DecidableEq α] (x : α) (c : 𝕜) (f : α →ᵇ E) :
    bcfPairing 𝕜 α E (lp.single 1 x c) f = c • f x := by
  simp [bcfPairing_apply, lp.single_apply, Pi.single_apply, ite_smul]

@[simp]
theorem bcfPairing_finsupp_toLp (w : α →₀ 𝕜) (f : α →ᵇ E) :
    bcfPairing 𝕜 α E (Finsupp.toLp 1 w) f = w.sum fun x c ↦ c • f x := by
  rw [bcfPairing_apply, Finsupp.sum]
  simp_rw [Finsupp.coeFn_toLp]
  exact tsum_eq_sum fun x hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]

@[simp]
theorem bcfPairing_const [CompleteSpace 𝕜] (u : lp (fun _ : α ↦ 𝕜) 1) (v : E) :
    bcfPairing 𝕜 α E u (BoundedContinuousFunction.const α v) = (∑' x, u x) • v := by
  rw [bcfPairing_apply]
  simp_rw [BoundedContinuousFunction.const_apply]
  exact (lp.memℓp u).summable_of_one.tsum_smul_const v

end Pairing

@[simp]
theorem bcfPairing_one {𝕜 α : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [TopologicalSpace α] (u : lp (fun _ : α ↦ 𝕜) 1) :
    bcfPairing 𝕜 α 𝕜 u 1 = ∑' x, u x := by
  have h1 : (1 : α →ᵇ 𝕜) = BoundedContinuousFunction.const α 1 := by ext; simp
  rw [h1, bcfPairing_const, smul_eq_mul, mul_one]

section StdSimplex

variable {α E : Type*} [TopologicalSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

/-- Pairing a finitely supported probability {lean}`(s : Convexity.StdSimplex ℝ α)` with
{lean}`f : α →ᵇ E` yields the weighted finite sum of {lean}`f` against {lean}`s.weights`. -/
theorem bcfPairing_stdSimplex_toLp (s : Convexity.StdSimplex ℝ α) (f : α →ᵇ E) :
    bcfPairing ℝ α E (s.toLp 1) f = s.weights.sum fun x r ↦ r • f x := by
  rw [s.toLp_def]
  exact bcfPairing_finsupp_toLp s.weights f

theorem norm_bcfPairing_stdSimplex_toLp_le (s : Convexity.StdSimplex ℝ α) :
    ‖bcfPairing ℝ α E (s.toLp 1)‖ ≤ 1 :=
  (norm_bcfPairing_apply_le (s.toLp 1)).trans_eq s.norm_toLp_one

end StdSimplex

section Real

variable {α : Type*} [TopologicalSpace α]

/-- Pairing a nonnegative sequence in $`\mathcal{l}^1(\alpha, \mathbb{R})` with a nonnegative
bounded continuous function gives a nonnegative real number. -/
theorem bcfPairing_nonneg {u : lp (fun _ : α ↦ ℝ) 1} (hu : 0 ≤ ⇑u) {f : α →ᵇ ℝ} (hf : 0 ≤ f) :
    0 ≤ bcfPairing ℝ α ℝ u f := by
  rw [bcfPairing_apply]
  exact tsum_nonneg fun x ↦ smul_nonneg (hu x) (hf x)

/-- Pairing with a nonnegative sequence in $`\mathcal{l}^1(\alpha, \mathbb{R})` is monotone on
{lean}`α →ᵇ ℝ`. -/
theorem bcfPairing_mono_right {u : lp (fun _ : α ↦ ℝ) 1} (hu : 0 ≤ ⇑u) {f g : α →ᵇ ℝ}
    (hfg : f ≤ g) : bcfPairing ℝ α ℝ u f ≤ bcfPairing ℝ α ℝ u g := by
  rw [← sub_nonneg, ← map_sub]
  exact bcfPairing_nonneg hu (sub_nonneg.2 hfg)

end Real

/-- Under {name}`lp.dualEquiv`, {lean}`f.toLpInfty 𝕜` corresponds to the continuous linear
functional {lean}`fun u ↦ bcfPairing 𝕜 α 𝕜 u f`. -/
theorem dualEquiv_toLpInfty {𝕜 α : Type*} [RCLike 𝕜] [TopologicalSpace α] (f : α →ᵇ 𝕜) :
    dualEquiv 𝕜 α ∞ 1 ENNReal.one_ne_top (BoundedContinuousFunction.toLpInfty 𝕜 f) =
      (bcfPairing 𝕜 α 𝕜).flip f := by
  ext u
  simp [dualEquiv_apply, bcfPairing_apply, mul_comm]

section DiscreteCLM

variable (𝕜 α E : Type*) [NontriviallyNormedField 𝕜]
  [TopologicalSpace α] [DiscreteTopology α]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- On a discrete space over a nontrivially normed field {lean}`𝕜`, bounded functions {lean}`α →ᵇ E`
into a complete normed {lean}`𝕜`-space {lean}`E` identify isometrically with continuous linear maps
{lean}`lp (fun _ : α ↦ 𝕜) 1 →L[𝕜] E` via {name}`bcfPairing`. -/
def bcfCLMEquiv : (α →ᵇ E) ≃ₗᵢ[𝕜] (lp (fun _ : α ↦ 𝕜) 1 →L[𝕜] E) where
  toFun f := (bcfPairing 𝕜 α E).flip f
  invFun T := by
    classical
    exact BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun x ↦ T (lp.single 1 x 1)) ‖T‖ T.norm_apply_lp_single_le
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  left_inv f := by
    classical
    ext x
    simp
  right_inv T := by
    classical
    ext u
    simpa [bcfPairing_apply] using (T.hasSum_smul_lp_single ENNReal.one_ne_top u).tsum_eq
  norm_map' f := by
    classical
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun u ↦ ?_
      simpa [mul_comm] using norm_bcfPairing_apply_apply_le u f
    · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ ?_
      simpa using ((bcfPairing 𝕜 α E).flip f).norm_apply_lp_single_le x

variable {𝕜 α E}

/-- Forward evaluation of {name}`bcfCLMEquiv` agrees with {name}`bcfPairing`. -/
@[simp]
theorem bcfCLMEquiv_apply (f : α →ᵇ E) (u : lp (fun _ : α ↦ 𝕜) 1) :
    bcfCLMEquiv 𝕜 α E f u = bcfPairing 𝕜 α E u f := by
  rfl

/-- The inverse of {name}`bcfCLMEquiv` evaluates a continuous linear map on the unit coordinate
vectors {name}`lp.single` applied to $`1`, $`x`, $`1`. -/
@[simp]
theorem bcfCLMEquiv_symm_apply [DecidableEq α]
    (T : lp (fun _ : α ↦ 𝕜) 1 →L[𝕜] E) (x : α) :
    (bcfCLMEquiv 𝕜 α E).symm T x = T (lp.single 1 x 1) := by
  have h := congrArg (fun g : lp (fun _ : α ↦ 𝕜) 1 →L[𝕜] E ↦
    g (lp.single 1 x 1)) ((bcfCLMEquiv 𝕜 α E).apply_symm_apply T)
  rwa [bcfCLMEquiv_apply, bcfPairing_single, one_smul] at h

/-- Pairing {lean}`u` with {lean}`(bcfCLMEquiv 𝕜 α E).symm T` evaluates {lean}`T` at {lean}`u`. -/
@[simp]
theorem bcfPairing_bcfCLMEquiv_symm (u : lp (fun _ : α ↦ 𝕜) 1)
    (T : lp (fun _ : α ↦ 𝕜) 1 →L[𝕜] E) :
    bcfPairing 𝕜 α E u ((bcfCLMEquiv 𝕜 α E).symm T) = T u := by
  rw [← bcfCLMEquiv_apply, LinearIsometryEquiv.apply_symm_apply]

end DiscreteCLM

section DiscreteDual

variable (𝕜 α : Type*) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [TopologicalSpace α] [DiscreteTopology α]

/-- On a discrete space over a complete nontrivially normed field {lean}`𝕜`, bounded functions
{lean}`α →ᵇ 𝕜` identify isometrically with the strong dual of $`\mathcal{l}^1(\alpha, \mathbb{k})`
via {name}`bcfPairing`. -/
def bcfDualEquiv : (α →ᵇ 𝕜) ≃ₗᵢ[𝕜] StrongDual 𝕜 (lp (fun _ : α ↦ 𝕜) 1) :=
  bcfCLMEquiv 𝕜 α 𝕜

variable {𝕜 α}

/-- Forward evaluation of {name}`bcfDualEquiv` agrees with {name}`bcfPairing`. -/
@[simp]
theorem bcfDualEquiv_apply (f : α →ᵇ 𝕜) (u : lp (fun _ : α ↦ 𝕜) 1) :
    bcfDualEquiv 𝕜 α f u = bcfPairing 𝕜 α 𝕜 u f :=
  bcfCLMEquiv_apply f u

/-- The inverse of {name}`bcfDualEquiv` evaluates a functional on the unit coordinate vectors
{name}`lp.single` applied to $`1`, $`x`, $`1`. -/
@[simp]
theorem bcfDualEquiv_symm_apply [DecidableEq α]
    (φ : StrongDual 𝕜 (lp (fun _ : α ↦ 𝕜) 1)) (x : α) :
    (bcfDualEquiv 𝕜 α).symm φ x = φ (lp.single 1 x 1) :=
  bcfCLMEquiv_symm_apply φ x

/-- Pairing {lean}`u` with {lean}`(bcfDualEquiv 𝕜 α).symm φ` evaluates {lean}`φ` at {lean}`u`. -/
@[simp]
theorem bcfPairing_bcfDualEquiv_symm (u : lp (fun _ : α ↦ 𝕜) 1)
    (φ : StrongDual 𝕜 (lp (fun _ : α ↦ 𝕜) 1)) :
    bcfPairing 𝕜 α 𝕜 u ((bcfDualEquiv 𝕜 α).symm φ) = φ u :=
  bcfPairing_bcfCLMEquiv_symm u φ

/-- On a discrete space, {name}`lp.dualEquiv` applied to {lean}`f.toLpInfty 𝕜` equals
{lean}`bcfDualEquiv 𝕜 α f`. -/
theorem dualEquiv_toLpInfty_eq_bcfDualEquiv {𝕜 α : Type*} [RCLike 𝕜] [TopologicalSpace α]
    [DiscreteTopology α] (f : α →ᵇ 𝕜) :
    dualEquiv 𝕜 α ∞ 1 ENNReal.one_ne_top (BoundedContinuousFunction.toLpInfty 𝕜 f) =
      bcfDualEquiv 𝕜 α f := by
  ext u
  simp [dualEquiv_toLpInfty]

end DiscreteDual

end lp
