/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.LocallyConvex.NullSequence
import scripts.DocRoles

set_option doc.verso true

/-!
# Summation operators out of scalar $`\mathcal{l}^1` and $`\mathcal{l}^q` spaces

Given a complete normed space $`E` and any family $`v : \iota \to E` whose norms are bounded above,
the continuous $`\mathbb{k}`-linear map {forward}`TauCeti.lpOneSummation` from
$`\mathcal{l}^1(\iota, \mathbb{k})` to $`E`, built from $`v` and the bound $`hv`, sums
$`\alpha \mapsto \sum'_{i} \alpha(i) \cdot v(i)` as the normed case of the $`\mathcal{l}^1` sum map
{name}`WithSeminorms.lpOneTsumCLM` of a bounded family in a complete space defined by seminorms. It
is the unique bounded linear map sending each unit coordinate vector {name}`lp.single` (exponent
$`1`, index $`i`, value $`1`) to $`v(i)` ({forward}`ContinuousLinearMap.eq_lpOneSummation_iff`), and
by the $`\mathcal{l}^1` operator-norm formulas in {module}`TauCeti.Analysis.Normed.Lp.Basic` its
operator norm is $`\sup_{i} \|v(i)\|` ({forward}`TauCeti.norm_lpOneSummation`).

Specializing $`v` to the inclusion of the closed unit ball {name}`Metric.closedBall` with center
$`0` in $`E` and radius $`1` of a complete normed space $`E` produces the canonical summation
surjection the continuous $`\mathbb{k}`-linear map {forward}`TauCeti.unitBallSummation` from
$`\mathcal{l}^1` on the closed unit ball of $`E` to $`E`, characterized by its values on unit
coordinate vectors ({forward}`ContinuousLinearMap.eq_unitBallSummation_iff`). Over a densely normed
field $`\mathbb{k}`, its underlying bounded additive homomorphism is a normed quotient map
({forward}`TauCeti.isQuotient_toNormedAddGroupHom_unitBallSummation`).

On scalar $`\mathcal{l}^q`, $`1 \le q < \infty`, summation is isometric for families that behave
like the unit vector basis of $`\mathcal{l}^q`: if every finite combination
$`\sum_{i \in s} a(i) \cdot v(i)` in a complete normed space has norm
$`\left(\sum_{i \in s} \|a(i)\|^q\right)^{1/q}`, then the map {forward}`TauCeti.lpSummation` built
from $`\mathbb{k}`, $`q`, $`v` and the norm hypothesis $`hv` is a linear isometry
($`\mathbb{k}`-linear) from $`\mathcal{l}^q(\iota, \mathbb{k})` to $`E` sending $`\alpha` to
$`\sum'_{i} \alpha(i) \cdot v(i)`, and over a complete scalar field its range is the closed linear
span of $`v` ({forward}`TauCeti.range_lpSummation`). After normalization, independent standard
Gaussians in an $`L^p` space form such a family for $`q = 2`, and, for $`1 \le p < q < 2`,
independent symmetric $`q`-stable variables form one in $`L^p`.

## Main definitions and results

* {forward}`TauCeti.lpOneSummation`: bounded summation operator
  $`\alpha \mapsto \sum'_{i} \alpha(i) \cdot v(i)` on $`\mathcal{l}^1(\iota, \mathbb{k})`.
* {forward}`ContinuousLinearMap.eq_lpOneSummation_iff` and {forward}`TauCeti.norm_lpOneSummation`:
  universal property and exact operator norm of {forward}`TauCeti.lpOneSummation`.
* {forward}`TauCeti.unitBallSummation` and {forward}`ContinuousLinearMap.eq_unitBallSummation_iff`:
  canonical summation map from $`\mathcal{l}^1` on the closed unit ball of $`E` and its universal
  property.
* {forward}`TauCeti.isQuotient_toNormedAddGroupHom_unitBallSummation`: the map
  {forward}`TauCeti.unitBallSummation` for $`\mathbb{k}` and $`E` is a normed quotient map
  ({name}`NormedAddGroupHom.IsQuotient`) over any densely normed field $`\mathbb{k}`.
* {forward}`TauCeti.lpSummation`, {forward}`LinearIsometry.eq_lpSummation_iff` and
  {forward}`TauCeti.range_lpSummation`: isometric summation on scalar $`\mathcal{l}^q`, its
  universal property and its range, with {forward}`TauCeti.lpSummation_inj` and
  {forward}`LinearIsometry.comp_lpSummation`;
  {forward}`TauCeti.exists_linearIsometry_lp_of_norm_sum_smul` normalizes a family whose finite
  combinations have norm $`c \cdot \left(\sum_{i \in s} \|a(i)\|^q\right)^{1/q}`.

## References

* A. Pietsch, _s-Numbers of operators in Banach spaces_, Studia Math. 51 (1974), §4.
* A. Pietsch, _Operator Ideals_, North-Holland (1980), §C.3.2.
* A. Pietsch, _Eigenvalues and s-Numbers_, Cambridge University Press (1987), §2.2 and §2.4.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

section LpOneSummation

/-- *Bounded summation on scalar $`\mathcal{l}^1`.* For any norm-bounded family $`v : \iota \to E`
in a complete normed space, {lean}`lpOneSummation 𝕜 v hv : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] E` sends
$`\alpha` to $`\sum'_{i} \alpha(i) \cdot v(i)`. It depends on the bound only through the proposition
{lean}`hv`. -/
noncomputable def lpOneSummation (𝕜 : Type*) {ι E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖)) :
    lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] E :=
  (norm_withSeminorms 𝕜 E).lpOneTsumCLM <| (NormedSpace.isVonNBounded_iff' 𝕜).2 <| by
    obtain ⟨r, hr⟩ := hv
    exact ⟨r, Set.forall_mem_range.2 fun i ↦ hr (Set.mem_range_self i)⟩

variable {𝕜 ι E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Evaluating {lean}`lpOneSummation 𝕜 v hv` at {lean}`α` computes the series
{lean}`∑' i, α i • v i`. -/
@[simp]
theorem lpOneSummation_apply (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖))
    (α : lp (fun _ : ι ↦ 𝕜) 1) :
    lpOneSummation 𝕜 v hv α = ∑' i : ι, α i • v i :=
  WithSeminorms.lpOneTsumCLM_apply _ _ α

/-- On a coordinate vector {lean}`(lp.single 1 i c : lp (fun _ : ι ↦ 𝕜) 1)`,
{lean}`lpOneSummation 𝕜 v hv` evaluates to {lean}`c • v i`. -/
@[simp high] -- Apply before `lpOneSummation_apply` expands the evaluation into a `tsum`.
theorem lpOneSummation_single [DecidableEq ι] (v : ι → E)
    (hv : BddAbove (Set.range fun i ↦ ‖v i‖)) (i : ι) (c : 𝕜) :
    lpOneSummation 𝕜 v hv (lp.single 1 i c) = c • v i :=
  WithSeminorms.lpOneTsumCLM_single _ _ i c

/-- For every {lean}`α : lp (fun _ : ι ↦ 𝕜) 1`, the family $`i \mapsto \alpha i \cdot v i` is
unconditionally summable to {lean}`lpOneSummation 𝕜 v hv α`. -/
theorem hasSum_lpOneSummation (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖))
    (α : lp (fun _ : ι ↦ 𝕜) 1) :
    HasSum (fun i ↦ α i • v i) (lpOneSummation 𝕜 v hv α) :=
  WithSeminorms.hasSum_lpOneTsumCLM _ _ α

/-- *Universal property of {name}`TauCeti.lpOneSummation`.* A bounded linear map out of scalar
$`\mathcal{l}^1` equals {lean}`TauCeti.lpOneSummation 𝕜 v hv` if and only if it maps each unit
coordinate vector {name}`lp.single` (exponent $`1`, index $`i`, value $`1`) to $`v(i)`. -/
theorem _root_.ContinuousLinearMap.eq_lpOneSummation_iff [DecidableEq ι]
    (U : lp (fun _ : ι ↦ 𝕜) 1 →L[𝕜] E) (v : ι → E)
    (hv : BddAbove (Set.range fun i ↦ ‖v i‖)) :
    U = lpOneSummation 𝕜 v hv ↔ ∀ i : ι, U (lp.single 1 i 1) = v i :=
  U.eq_lpOneTsumCLM_iff _ _

/-- Two summation operators on scalar $`\mathcal{l}^1` agree if and only if their underlying
families agree. -/
theorem lpOneSummation_inj {v w : ι → E} (hv : BddAbove (Set.range fun i ↦ ‖v i‖))
    (hw : BddAbove (Set.range fun i ↦ ‖w i‖)) :
    lpOneSummation 𝕜 v hv = lpOneSummation 𝕜 w hw ↔ v = w := by
  classical
  rw [(lpOneSummation 𝕜 v hv).eq_lpOneSummation_iff, funext_iff]
  simp

/-- Postcomposing {lean}`TauCeti.lpOneSummation 𝕜 v hv` with a bounded linear operator {lean}`T`
into a complete normed space gives {lean}`TauCeti.lpOneSummation 𝕜 (fun i ↦ T (v i)) _`. -/
theorem _root_.ContinuousLinearMap.comp_lpOneSummation
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (T : E →L[𝕜] F) (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖))
    (hTv : BddAbove (Set.range fun i ↦ ‖T (v i)‖)) :
    T ∘L lpOneSummation 𝕜 v hv = lpOneSummation 𝕜 (fun i ↦ T (v i)) hTv := by
  classical
  rw [(T ∘L lpOneSummation 𝕜 v hv).eq_lpOneSummation_iff]
  intro i
  simp

variable (𝕜) in
/-- The operator norm of {lean}`lpOneSummation 𝕜 v hv` is the supremum {lean}`⨆ i, ‖v i‖`. -/
theorem norm_lpOneSummation (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖)) :
    ‖lpOneSummation 𝕜 v hv‖ = ⨆ i : ι, ‖v i‖ := by
  classical
  simpa using (lpOneSummation 𝕜 v hv).norm_eq_ciSup_norm_lp_single

variable (𝕜) in
/-- The nonnegative operator norm of {lean}`lpOneSummation 𝕜 v hv` is {lean}`⨆ i, ‖v i‖₊`. -/
theorem nnnorm_lpOneSummation (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖)) :
    ‖lpOneSummation 𝕜 v hv‖₊ = ⨆ i : ι, ‖v i‖₊ := by
  classical
  simpa using (lpOneSummation 𝕜 v hv).nnnorm_eq_ciSup_nnnorm_lp_single

variable (𝕜) in
/-- A uniform bound $`0 \le C` on $`\|v i\|` bounds {lean}`‖lpOneSummation 𝕜 v hv‖` by {lean}`C`. -/
theorem norm_lpOneSummation_le (v : ι → E) (hv : BddAbove (Set.range fun i ↦ ‖v i‖)) {C : ℝ}
    (hC : 0 ≤ C) (hvC : ∀ i : ι, ‖v i‖ ≤ C) :
    ‖lpOneSummation 𝕜 v hv‖ ≤ C := by
  rw [norm_lpOneSummation]
  exact Real.iSup_le hvC hC

end LpOneSummation

section LpSummation

variable {𝕜 ι E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {q : ℝ≥0∞}

omit [CompleteSpace E] in
/-- The hypothesis of {forward}`TauCeti.lpSummation` forces a finite exponent: for $`q = \infty` it
would give the empty combination norm $`0^0 = 1`. -/
private theorem toReal_pos_of_norm_sum_smul_eq [Fact (1 ≤ q)] (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    0 < q.toReal := by
  refine ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' fun hq ↦ ?_
  simpa [hq] using hv ∅ 0

/-- If every finite combination $`\sum_{i \in s} a(i) \cdot v(i)` has norm
$`\left(\sum_{i \in s} \|a(i)\|^q\right)^{1/q}`, then $`i \mapsto \alpha i \cdot v i` is summable
for every $`\alpha : \mathcal{l}^q(\iota, \mathbb{k})`.
-/
theorem summable_smul_of_norm_sum_smul_eq [Fact (1 ≤ q)] (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal))
    (α : lp (fun _ : ι ↦ 𝕜) q) : Summable fun i ↦ α i • v i := by
  have hq := toReal_pos_of_norm_sum_smul_eq v hv
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 ((lp.memℓp α).summable hq) (ε ^ q.toReal)
    (by positivity)
  refine ⟨s, fun t ht ↦ ?_⟩
  have h := hs t ht
  have h0 : 0 ≤ ∑ i ∈ t, ‖α i‖ ^ q.toReal := Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Real.norm_of_nonneg h0] at h
  rw [hv t α, ← Real.rpow_rpow_inv hε.le hq.ne', one_div]
  exact Real.rpow_lt_rpow h0 h (inv_pos.2 hq)

/-- *Isometric summation on scalar $`\mathcal{l}^q`.* If every finite combination
$`\sum_{i \in s} a(i) \cdot v(i)` of a family {lean}`v` in a complete normed space has norm
$`\left(\sum_{i \in s} \|a(i)\|^q\right)^{1/q}`, then
$`\alpha \mapsto \sum'_{i} \alpha(i) \cdot v(i)` is a linear isometry from
$`\mathcal{l}^q(\iota, \mathbb{k})` into {lean}`E`. The hypothesis forces $`q < \infty`. The family
{lean}`v` need not be the unit vector basis of a sequence space: for $`q = 2` it can consist of
normalized independent standard Gaussians in an $`L^p` space, and, for $`1 \le p < q < 2`, of
normalized independent symmetric {lean}`q`-stable variables in $`L^p`. -/
noncomputable def lpSummation (𝕜 : Type*) {ι E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    lp (fun _ : ι ↦ 𝕜) q →ₗᵢ[𝕜] E where
  toFun α := ∑' i, α i • v i
  map_add' α β := by
    simp only [FunLike.coe_add, Pi.add_apply, add_smul]
    exact (summable_smul_of_norm_sum_smul_eq v hv α).tsum_add
      (summable_smul_of_norm_sum_smul_eq v hv β)
  map_smul' c α := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (summable_smul_of_norm_sum_smul_eq v hv α).tsum_const_smul c
  norm_map' α := by
    have hq := toReal_pos_of_norm_sum_smul_eq v hv
    -- The norms of the partial sums converge both to `‖∑' i, α i • v i‖` and to `‖α‖`.
    have h₁ := ((summable_smul_of_norm_sum_smul_eq v hv α).hasSum).norm
    have h₂ := (lp.hasSum_norm hq α).rpow_const (Or.inr (one_div_nonneg.2 hq.le))
    rw [one_div, Real.rpow_rpow_inv (norm_nonneg α) hq.ne', ← one_div] at h₂
    simp only [hv] at h₁
    exact tendsto_nhds_unique h₁ h₂

variable [Fact (1 ≤ q)]

/-- For every $`\alpha : \mathcal{l}^q(\iota, \mathbb{k})`, the family
$`i \mapsto \alpha i \cdot v i` sums unconditionally to {lean}`lpSummation 𝕜 q v hv α`. -/
theorem hasSum_lpSummation (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal))
    (α : lp (fun _ : ι ↦ 𝕜) q) :
    HasSum (fun i ↦ α i • v i) (lpSummation 𝕜 q v hv α) :=
  (summable_smul_of_norm_sum_smul_eq v hv α).hasSum

/-- Evaluating {lean}`lpSummation 𝕜 q v hv` at {lean}`α` computes the series
{lean}`∑' i, α i • v i`. -/
@[simp]
theorem lpSummation_apply (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal))
    (α : lp (fun _ : ι ↦ 𝕜) q) :
    lpSummation 𝕜 q v hv α = ∑' i, α i • v i :=
  (rfl)

/-- On a coordinate vector {lean}`(lp.single q i c : lp (fun _ : ι ↦ 𝕜) q)`,
{lean}`lpSummation 𝕜 q v hv` evaluates to {lean}`c • v i`. -/
@[simp high] -- Apply before `lpSummation_apply` expands the evaluation into a `tsum`.
theorem lpSummation_single [DecidableEq ι] (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal))
    (i : ι) (c : 𝕜) :
    lpSummation 𝕜 q v hv (lp.single q i c) = c • v i := by
  rw [lpSummation_apply, tsum_eq_single i]
  · simp
  · intro j hj
    simp [hj]

/-- *Universal property of {name}`TauCeti.lpSummation`.* A linear isometry out of scalar
$`\mathcal{l}^q` equals {lean}`TauCeti.lpSummation 𝕜 q v hv` if and only if it maps each unit
coordinate vector {name}`lp.single` (exponent $`q`, index $`i`, value $`1`) to $`v(i)`. -/
theorem _root_.LinearIsometry.eq_lpSummation_iff [DecidableEq ι]
    (U : lp (fun _ : ι ↦ 𝕜) q →ₗᵢ[𝕜] E) (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    U = lpSummation 𝕜 q v hv ↔ ∀ i : ι, U (lp.single q i 1) = v i := by
  refine ⟨fun h i ↦ by simp [h], fun h ↦ LinearIsometry.toContinuousLinearMap_injective ?_⟩
  have hq := (ENNReal.toReal_pos_iff.1 (toReal_pos_of_norm_sum_smul_eq v hv)).2.ne
  exact ContinuousLinearMap.ext_lp_of_ne_top hq fun i ↦ by simp [h i]

/-- {name}`TauCeti.lpSummation` determines its family: two summation maps agree if and only if
their families agree. -/
theorem lpSummation_inj {v w : ι → E}
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal))
    (hw : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • w i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    lpSummation 𝕜 q v hv = lpSummation 𝕜 q w hw ↔ v = w := by
  classical
  rw [(lpSummation 𝕜 q v hv).eq_lpSummation_iff, funext_iff]
  simp

/-- Postcomposing {lean}`TauCeti.lpSummation 𝕜 q v hv` with a linear isometry {lean}`T` into a
complete normed space gives {lean}`TauCeti.lpSummation 𝕜 q (fun i ↦ T (v i)) _`; the hypothesis on
finite combinations transports along {lean}`T` because {lean}`T` preserves norms. -/
theorem _root_.LinearIsometry.comp_lpSummation {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [CompleteSpace F] (T : E →ₗᵢ[𝕜] F) (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    T.comp (lpSummation 𝕜 q v hv) = lpSummation 𝕜 q (fun i ↦ T (v i)) fun s a ↦ by
      rw [← hv s a, ← T.norm_map (∑ i ∈ s, a i • v i), map_sum]
      simp only [map_smul] := by
  classical
  rw [(T.comp (lpSummation 𝕜 q v hv)).eq_lpSummation_iff]
  intro i
  simp

/-- Over a complete scalar field, the range of {lean}`lpSummation 𝕜 q v hv` is the closed linear
span of {lean}`v`. -/
theorem range_lpSummation [CompleteSpace 𝕜] (v : ι → E)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    Set.range (lpSummation 𝕜 q v hv) = closure (Submodule.span 𝕜 (Set.range v)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨α, rfl⟩
    refine mem_closure_of_tendsto (hasSum_lpSummation v hv α) (Filter.Eventually.of_forall
      fun s ↦ Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span (Set.mem_range_self i)
  · refine closure_minimal ?_ (lpSummation 𝕜 q v hv).isometry.isClosedEmbedding.isClosed_range
    intro x hx
    have hrange : x ∈ LinearMap.range (lpSummation 𝕜 q v hv).toLinearMap := by
      refine Submodule.span_le.2 ?_ hx
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_range.2 ⟨lp.single q i 1, by simp⟩
    obtain ⟨α, rfl⟩ := LinearMap.mem_range.1 hrange
    exact ⟨α, rfl⟩

end LpSummation

section RCLike

variable {𝕜 ι E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- *Scaled $`\mathcal{l}^q` families span $`\mathcal{l}^q`.* Over $`\mathbb{R}` or $`\mathbb{C}`,
if every finite combination $`\sum_{i \in s} a(i) \cdot v(i)` has norm
$`c \cdot \left(\sum_{i \in s} \|a(i)\|^q\right)^{1/q}` with $`0 < c`, then sending the unit vector
{name}`lp.single` (exponent $`q`, index $`i`, value $`1`) to $`c^{-1} \cdot v i` extends to a linear
isometry from $`\mathcal{l}^q(\iota, \mathbb{k})` onto the closed linear span of {lean}`v`. The
isometry is {name}`lpSummation` applied to $`c^{-1} \cdot v`. -/
theorem exists_linearIsometry_lp_of_norm_sum_smul [DecidableEq ι] (v : ι → E) {c : ℝ}
    (hc : 0 < c)
    (hv : ∀ (s : Finset ι) (a : ι → 𝕜),
      ‖∑ i ∈ s, a i • v i‖ = c * (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal)) :
    ∃ J : lp (fun _ : ι ↦ 𝕜) q →ₗᵢ[𝕜] E,
      (∀ i, J (lp.single q i 1) = (c⁻¹ : 𝕜) • v i) ∧
        Set.range J = closure (Submodule.span 𝕜 (Set.range v)) := by
  have hc' : (c⁻¹ : 𝕜) ≠ 0 := by simpa using hc.ne'
  have hw (s : Finset ι) (a : ι → 𝕜) : ‖∑ i ∈ s, a i • (c⁻¹ : 𝕜) • v i‖ =
      (∑ i ∈ s, ‖a i‖ ^ q.toReal) ^ (1 / q.toReal) := by
    simp_rw [smul_comm _ (c⁻¹ : 𝕜), ← Finset.smul_sum, norm_smul, hv, norm_inv, RCLike.norm_ofReal,
      abs_of_pos hc, inv_mul_cancel_left₀ hc.ne']
  refine ⟨lpSummation 𝕜 q _ hw, fun i ↦ by simp, ?_⟩
  rw [range_lpSummation, ← Set.smul_set_range, Submodule.span_smul_eq_of_isUnit _ _
    hc'.isUnit]

end RCLike

section UnitBallSummation

/-- *Canonical unit-ball summation.* For a complete normed space {lean}`E` over {lean}`𝕜`,
{lean}`unitBallSummation 𝕜 E` sums $`\mathcal{l}^1` families indexed by the closed unit ball
{lean}`Metric.closedBall 0 1` in {lean}`E` via
{lean}`fun α : lp (fun _ : Metric.closedBall (0 : E) 1 ↦ 𝕜) 1 ↦ ∑' x, α x • (x : E)`. -/
noncomputable def unitBallSummation (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] :
    lp (fun _ : Metric.closedBall (0 : E) 1 ↦ 𝕜) 1 →L[𝕜] E :=
  lpOneSummation 𝕜 (Subtype.val : Metric.closedBall (0 : E) 1 → E)
    ⟨1, mem_upperBounds.mpr (Set.forall_mem_range.mpr fun x ↦ mem_closedBall_zero_iff.mp
        x.property)⟩

section NontriviallyNormedField

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Evaluating {lean}`unitBallSummation 𝕜 E` at {lean}`α` computes {lean}`∑' x, α x • (x : E)`. -/
@[simp]
theorem unitBallSummation_apply (α : lp (fun _ : Metric.closedBall (0 : E) 1 ↦ 𝕜) 1) :
    unitBallSummation 𝕜 E α = ∑' x : Metric.closedBall (0 : E) 1, α x • (x : E) :=
  lpOneSummation_apply _ _ α

/-- Evaluating {lean}`unitBallSummation 𝕜 E` on a coordinate vector
{lean}`(lp.single 1 x c : lp (fun _ : Metric.closedBall (0 : E) 1 ↦ 𝕜) 1)` gives $`c \cdot x`. -/
@[simp high] -- Apply before `unitBallSummation_apply` expands the evaluation into a `tsum`.
theorem unitBallSummation_single [DecidableEq (Metric.closedBall (0 : E) 1)]
    (x : Metric.closedBall (0 : E) 1) (c : 𝕜) :
    unitBallSummation 𝕜 E (lp.single 1 x c) = c • (x : E) :=
  lpOneSummation_single _ _ x c

/-- *Universal property of {name}`TauCeti.unitBallSummation`.* A bounded linear map from
$`\mathcal{l}^1` on the closed unit ball of {lean}`E` into {lean}`E` equals
{lean}`TauCeti.unitBallSummation 𝕜 E` if and only if it maps each unit coordinate vector
{name}`lp.single` (exponent $`1`, index $`x`, value $`1`) to $`(x : E)`. -/
theorem _root_.ContinuousLinearMap.eq_unitBallSummation_iff
    [DecidableEq (Metric.closedBall (0 : E) 1)]
    (U : lp (fun _ : Metric.closedBall (0 : E) 1 ↦ 𝕜) 1 →L[𝕜] E) :
    U = unitBallSummation 𝕜 E ↔
      ∀ x : Metric.closedBall (0 : E) 1, U (lp.single 1 x 1) = (x : E) :=
  U.eq_lpOneSummation_iff _ _

variable (𝕜 E) in
/-- {lean}`unitBallSummation 𝕜 E` has operator norm at most $`1` over every nontrivially normed
field. -/
theorem norm_unitBallSummation_le : ‖unitBallSummation 𝕜 E‖ ≤ 1 :=
  norm_lpOneSummation_le 𝕜 (Subtype.val : Metric.closedBall (0 : E) 1 → E) _ zero_le_one
    fun x ↦ mem_closedBall_zero_iff.mp x.property

variable (𝕜 E) in
/-- {lean}`unitBallSummation 𝕜 E` is surjective over every nontrivially normed field. -/
theorem surjective_unitBallSummation : Function.Surjective (unitBallSummation 𝕜 E) := fun y ↦ by
  classical
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 ‖y‖
  have hc0 : c ≠ 0 := norm_pos_iff.mp ((norm_nonneg y).trans_lt hc)
  have hz : c⁻¹ • y ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv]
    exact inv_mul_le_one_of_le₀ hc.le (norm_nonneg c)
  exact ⟨lp.single 1 ⟨c⁻¹ • y, hz⟩ c, by simp [smul_inv_smul₀ hc0]⟩

end NontriviallyNormedField

section DenselyNormedField

variable (𝕜 E : Type*) [DenselyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- Over a densely normed field, the bounded additive homomorphism underlying
{lean}`unitBallSummation 𝕜 E` is a normed quotient map. -/
theorem isQuotient_toNormedAddGroupHom_unitBallSummation :
    (unitBallSummation 𝕜 E).toNormedAddGroupHom.IsQuotient := by
  refine .of_norm_lift (by simpa using norm_unitBallSummation_le 𝕜 E) fun {ε} hε y ↦ ?_
  classical
  obtain ⟨c, hcy, hclt⟩ := DenselyNormedField.lt_norm_lt (α := 𝕜) ‖y‖ (‖y‖ + ε)
    (norm_nonneg y) (lt_add_of_pos_right ‖y‖ hε)
  have hc0 : c ≠ 0 := norm_pos_iff.mp ((norm_nonneg y).trans_lt hcy)
  have hz : c⁻¹ • y ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv]
    exact inv_mul_le_one_of_le₀ hcy.le (norm_nonneg c)
  refine ⟨lp.single 1 ⟨c⁻¹ • y, hz⟩ c, by simp [smul_inv_smul₀ hc0], ?_⟩
  simpa [lp.norm_single zero_lt_one] using hclt

/-- Over a densely normed field and on a nontrivial space, {lean}`unitBallSummation 𝕜 E` has norm
$`1`. -/
@[simp]
theorem norm_unitBallSummation [Nontrivial E] : ‖unitBallSummation 𝕜 E‖ = 1 := by
  simpa using (isQuotient_toNormedAddGroupHom_unitBallSummation 𝕜 E).norm_eq_one

/-- Over a densely normed field and on a nontrivial space, {lean}`unitBallSummation 𝕜 E` has
nonnegative operator norm $`1`. -/
@[simp]
theorem nnnorm_unitBallSummation [Nontrivial E] : ‖unitBallSummation 𝕜 E‖₊ = 1 := by
  simpa using (isQuotient_toNormedAddGroupHom_unitBallSummation 𝕜 E).nnnorm_eq_one

end DenselyNormedField

end UnitBallSummation

end TauCeti

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [DenselyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Precomposing with {lean}`TauCeti.unitBallSummation 𝕜 E` preserves the operator norm. -/
@[simp]
theorem opNorm_comp_unitBallSummation (T : E →L[𝕜] F) :
    ‖T ∘L TauCeti.unitBallSummation 𝕜 E‖ = ‖T‖ :=
  T.opNorm_comp_of_isQuotient (TauCeti.isQuotient_toNormedAddGroupHom_unitBallSummation 𝕜 E)

/-- Precomposing with {lean}`TauCeti.unitBallSummation 𝕜 E` preserves the nonnegative operator norm.
-/
@[simp]
theorem opNNNorm_comp_unitBallSummation (T : E →L[𝕜] F) :
    ‖T ∘L TauCeti.unitBallSummation 𝕜 E‖₊ = ‖T‖₊ :=
  T.opNNNorm_comp_of_isQuotient (TauCeti.isQuotient_toNormedAddGroupHom_unitBallSummation 𝕜 E)

end ContinuousLinearMap
