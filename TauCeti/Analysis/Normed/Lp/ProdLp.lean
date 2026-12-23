/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Analysis.Normed.Lp.WithLp
public import TauCeti.RingTheory.Idempotents.SquareRootOne
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Normed.Operator.Compact.Pi
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\mathcal{l}^p` product: coordinate bounds, components of indicators, and block sums

Mathlib bounds each factor of {forward_lean}`WithLp p (α × β)` by the whole
({name}`WithLp.norm_fst_le` and {name}`WithLp.norm_snd_le`) and computes the norm exactly for
$`p = 1` and $`p = 2`. This file records the opposite bound, valid for every exponent
$`1 \le p \le \infty`: the $`\mathcal{l}^p` norm of a pair is at most the sum of the norms of its
two components. For $`p = 1` the bound is an identity for every pair. It also records that the
$`\mathcal{l}^p` norm is monotone and positively homogeneous in the component norms. An open set
containing $`K \times \{0\}`, for a compact set $`K`, contains a whole tube
$`\{(x', y) \mid \operatorname{dist}(x', x) < \delta, \|y\| < \delta\}` around it, and a
neighbourhood of a point $`(a, b)` contains a box
$`\{(x, y) \mid \operatorname{dist}(x, a) < \varepsilon, \operatorname{dist}(y, b) < \varepsilon\}`.

It also records that taking a component of {forward_lean}`WithLp p (α × β)` commutes with
{name}`Set.indicator`, as Mathlib's
{name (scope := "Mathlib.Analysis.Normed.Group.Indicator")}`norm_indicator_eq_indicator_norm` does
for the norm, that an indexed family of pairs in {forward_lean}`WithLp p (α × β)` has bounded range
if and only if each coordinate family does, and that a graph map $`x \mapsto (f x, u x)` into
{forward_lean}`WithLp p (E × V)` is the sum of $`f` and $`u` followed by the inclusions of the two
factors. The dimension of {forward_lean}`WithLp p (M × M')` is the sum of the dimensions of the
factors.

Finally, it bundles the componentwise action of two continuous linear maps $`f` and $`g` on
{forward_lean}`WithLp p (α × β)` as a continuous linear map
{forward}`ContinuousLinearMap.withLpProdMap` of $`f`, $`p` and $`g`, the continuous counterpart of
Mathlib's {name}`LinearIsometry.withLpProdMap`. For $`p = 2` and inner product spaces this is the
orthogonal block sum $`f \oplus g`. It is compatible with the algebraic operations on the pair
$`(f, g)` and continuous in it, its rank is the sum of the ranks of $`f` and $`g`, it is invertible
exactly when $`f` and $`g` are, with the block sum of the inverses as its inverse, so the spectrum
of a block sum of endomorphisms is the union of their spectra, it is compact when $`f` and $`g` are,
and its operator norm is the larger of the two operator norms. The projections onto the factors and
the inclusions of the factors are contractions, and fixing one coordinate embeds the other factor
isometrically into {forward_lean}`WithLp p (α × β)`, and as a closed subset when the fixed
coordinate's factor is $`T_1`. The diagonal $`\{(x, x)\}` of {forward_lean}`WithLp p (M × M)` is a
submodule, isomorphic to $`M` through $`x \mapsto (x, x)`. A kernel on
{forward_lean}`WithLp p (X × Y)` consisting of the pairs whose components lie in the ranges of two
injective linear maps is identified with the product of their sources.

## Main statements

* {forward}`WithLp.prod_norm_le_norm_fst_add_norm_snd` — the bound
  $`\|x\| \le \|\operatorname{fst}(x)\| + \|\operatorname{snd}(x)\|`.
* {forward}`WithLp.prod_norm_eq_norm_fst_of_snd_eq_zero`,
  {forward}`WithLp.prod_norm_eq_norm_snd_of_fst_eq_zero` — a pair with one vanishing component has
  the norm of the other.
* {forward}`IsCompact.exists_pos_forall_toLp_mem` — an open set containing $`K \times \{0\}`, for a
  compact set $`K`, contains a tube
  $`\{(x', y) \mid \operatorname{dist}(x', x) < \delta, \|y\| < \delta\}` around it.
* {forward}`WithLp.exists_pos_forall_toLp_mem_of_mem_nhds` — a neighbourhood of $`(a, b)` contains a
  box
  $`\{(x, y) \mid \operatorname{dist}(x, a) < \varepsilon, \operatorname{dist}(y, b) < \varepsilon\}`.
* {forward}`WithLp.prod_norm_nonneg` — the norm of a pair is nonnegative, in possibly noncommutative
  seminormed groups.
* {forward}`WithLp.prod_mul_norm_le_mul_norm` — componentwise bounds
  $`c \cdot \|x_i\| \le d \cdot \|y_i\|` give $`c \cdot \|x\| \le d \cdot \|y\|`.
* {forward}`TauCeti.snd_lt_one` — a unit vector in $`E \times \mathbb{R}` other than $`(0, 1)` has
  last coordinate strictly less than $`1`.
* {forward}`WithLp.fst_indicator`, {forward}`WithLp.snd_indicator` — a component of an indicator is
  the indicator of the component.
* {forward}`TauCeti.isBounded_range_toLp` —
  $`\operatorname{range}(i \mapsto \operatorname{toLp}_p(f(i), g(i)))` is bounded if and only if
  {forward_lean}`Set.range f` and {forward_lean}`Set.range g` are bounded.
* {forward}`TauCeti.toLp_prodMk_eq_add` — $`x \mapsto (f x, u x)` is
  $`x \mapsto \iota_1(f(x)) + \iota_2(u(x))`.
* {forward}`ContinuousLinearMap.withLpProdMap` — the block sum $`f \oplus g` on
  {forward_lean}`WithLp p (α × β)`.
* {forward}`LinearMap.rank_withLpMap` — lifting a linear map to {name}`WithLp` preserves its rank.
* {forward}`WithLp.finrank_prod` — {forward_lean}`WithLp p (M × M')` has dimension
  $`\operatorname{finrank}(M) + \operatorname{finrank}(M')`.
* {forward}`ContinuousLinearMap.rank_withLpProdMap` —
  $`\operatorname{rank} (f \oplus g) = \operatorname{rank} f + \operatorname{rank} g`.
* {forward}`ContinuousLinearMap.halfOneAdd_withLpProdMap` — $`(1 + f \oplus g) / 2` is the block sum
  of the $`(1 + f) / 2` and $`(1 + g) / 2`.
* {forward}`ContinuousLinearMap.finrank_range_withLpProdMap`,
  {forward}`ContinuousLinearMap.finiteDimensional_range_withLpProdMap_iff` — the same for finite
  ranks.
* {forward}`ContinuousLinearMap.isInvertible_withLpProdMap_iff` — $`f \oplus g` is invertible
  exactly when $`f` and $`g` are.
* {forward}`ContinuousLinearMap.inverse_withLpProdMap` — $`(f \oplus g)^{-1} = f^{-1} \oplus g^{-1}`
  for invertible $`f`, $`g`.
* {forward}`IsCompactOperator.withLpProdMap` — a block sum of compact operators is compact.
* {forward}`ContinuousLinearMap.spectrum_withLpProdMap` — the spectrum of $`f \oplus g` is the union
  of the spectra of $`f` and $`g`.
* {forward}`ContinuousLinearMap.norm_withLpProdMap` — $`\|f \oplus g\| = \max \|f\| \|g\|`.
* {forward}`ContinuousLinearMap.kerEquivProdOfInjective` — a kernel on
  {forward_lean}`WithLp p (X × Y)` that is the product of the ranges of two injective linear maps is
  equivalent to the product of their sources.
* {forward}`WithLp.norm_fstL_le_one`, {forward}`WithLp.norm_sndL_le_one`,
  {forward}`WithLp.norm_prodContinuousLinearEquiv_symm_comp_inl_le_one`,
  {forward}`WithLp.norm_prodContinuousLinearEquiv_symm_comp_inr_le_one` — the projections onto and
  the inclusions of the factors are contractions.
* {forward}`WithLp.inlL2`, {forward}`WithLp.inrL2` — the embeddings $`x \mapsto (x, 0)` and
  $`y \mapsto (0, y)` of the factors into {forward_lean}`WithLp 2 (E × F)`, right inverses of the
  projections {name}`WithLp.fstL` and {name}`WithLp.sndL`, which are therefore surjective
  ({forward}`WithLp.fstL_surjective`, {forward}`WithLp.sndL_surjective`); continuous linear maps on
  {forward_lean}`WithLp 2 (E × F)` agreeing along both embeddings are equal
  ({forward}`ContinuousLinearMap.ext_inlL2_inrL2`).
* {forward}`WithLp.isometry_toLp_prodMk_left`, {forward}`WithLp.isometry_toLp_prodMk_right` — fixing
  one coordinate embeds the other factor isometrically into {forward_lean}`WithLp p (α × β)`.
* {forward}`WithLp.isClosedEmbedding_toLp_prodMk_left`,
  {forward}`WithLp.isClosedEmbedding_toLp_prodMk_right` — the slice inclusions $`y \mapsto (a, y)`
  and $`t \mapsto (t, y)` into {forward_lean}`WithLp p (X × Y)` are closed embeddings.
* {forward}`WithLp.diagonal`, {forward}`WithLp.diagonalEquiv` — the diagonal of
  {forward_lean}`WithLp p (M × M)` and its isomorphism $`x \mapsto (x, x)` with $`M`.
* {forward}`LinearIsometryEquiv.toLinearEquiv_withLpProdAssoc` — the underlying linear equivalence
  of {name}`LinearIsometryEquiv.withLpProdAssoc` is {name}`LinearEquiv.withLpProdAssoc`.
-/

public section

open scoped ENNReal NNReal

universe u v

namespace TauCeti

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β : Type*}

/-- A pair whose second component vanishes has the norm of its first component. -/
theorem _root_.WithLp.prod_norm_eq_norm_fst_of_snd_eq_zero [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] {x : WithLp p (α × β)} (hx : x.snd = 0) : ‖x‖ = ‖x.fst‖ := by
  obtain ⟨a, b⟩ := x
  simp only [WithLp.toLp_snd] at hx
  subst hx
  simp only [WithLp.toLp_fst, WithLp.norm_toLp_fst]

/-- A pair whose first component vanishes has the norm of its second component. -/
theorem _root_.WithLp.prod_norm_eq_norm_snd_of_fst_eq_zero [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] {x : WithLp p (α × β)} (hx : x.fst = 0) : ‖x‖ = ‖x.snd‖ := by
  obtain ⟨a, b⟩ := x
  simp only [WithLp.toLp_fst] at hx
  subst hx
  simp only [WithLp.toLp_snd, WithLp.norm_toLp_snd]

/-- The $`\mathcal{l}^p` norm of a pair is at most the sum of the norms of its two components. -/
theorem _root_.WithLp.prod_norm_le_norm_fst_add_norm_snd [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] (x : WithLp p (α × β)) :
    ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ :=
  calc ‖x‖ = ‖WithLp.idemFst x + WithLp.idemSnd x‖ :=
        congrArg norm ((DFunLike.congr_fun WithLp.idemFst_add_idemSnd x).trans
          (AddMonoid.End.one_apply x)).symm
    _ ≤ ‖WithLp.idemFst x‖ + ‖WithLp.idemSnd x‖ := norm_add_le _ _
    _ = ‖x.fst‖ + ‖x.snd‖ := by
        rw [WithLp.idemFst_apply, WithLp.idemSnd_apply, WithLp.norm_toLp_fst,
          WithLp.norm_toLp_snd]

/-- An open set of {lean}`WithLp p (α × β)` containing $`K \times \{0\}` for a compact set {lean}`K`
contains a tube $`\{(x', y) \mid \operatorname{dist}(x', x) < \delta, \|y\| < \delta\}` around it.
-/
theorem _root_.IsCompact.exists_pos_forall_toLp_mem [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] {K : Set α} (hK : IsCompact K) {G : Set (WithLp p (α × β))}
    (hG : IsOpen G) (hKG : ∀ x ∈ K, WithLp.toLp p (x, (0 : β)) ∈ G) :
    ∃ δ > 0, ∀ x ∈ K, ∀ (x' : α) (y : β), dist x' x < δ → ‖y‖ < δ →
      WithLp.toLp p (x', y) ∈ G := by
  have hc : Continuous fun x : α ↦ WithLp.toLp p (x, (0 : β)) :=
    (WithLp.prod_continuous_toLp p α β).comp (continuous_id.prodMk continuous_const)
  obtain ⟨ε, hε, hεG⟩ := (hK.image hc).exists_cthickening_subset_open hG
    (Set.image_subset_iff.2 hKG)
  refine ⟨ε / 2, half_pos hε, fun x hx x' y hx' hy ↦ hεG ?_⟩
  refine Metric.mem_cthickening_of_dist_le _ _ _ _ (Set.mem_image_of_mem _ hx) ?_
  rw [dist_eq_norm, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]
  refine (WithLp.prod_norm_le_norm_fst_add_norm_snd _).trans ?_
  rw [WithLp.toLp_fst, WithLp.toLp_snd, ← dist_eq_norm]
  linarith

/-- The $`\mathcal{l}^p` norm of a pair is nonnegative, in any seminormed additive groups, which
need not be commutative. -/
theorem _root_.WithLp.prod_norm_nonneg [SeminormedAddGroup α] [SeminormedAddGroup β]
    (x : WithLp p (α × β)) : 0 ≤ ‖x‖ := by
  rcases p.dichotomy with rfl | hp
  · rw [WithLp.prod_norm_eq_sup]
    exact le_sup_of_le_left (norm_nonneg _)
  · rw [WithLp.prod_norm_eq_add (zero_lt_one.trans_le hp)]
    positivity

/-- The case $`0 \le c, d` of {forward}`WithLp.prod_mul_norm_le_mul_norm`. -/
private theorem prod_mul_norm_le_mul_norm_of_nonneg {γ δ : Type*} [SeminormedAddGroup α]
    [SeminormedAddGroup β] [SeminormedAddGroup γ] [SeminormedAddGroup δ] {c d : ℝ} (hc : 0 ≤ c)
    (hd : 0 ≤ d) {x : WithLp p (α × β)} {y : WithLp p (γ × δ)} (h₁ : c * ‖x.fst‖ ≤ d * ‖y.fst‖)
    (h₂ : c * ‖x.snd‖ ≤ d * ‖y.snd‖) :
    c * ‖x‖ ≤ d * ‖y‖ := by
  rcases p.dichotomy with rfl | hp
  · rw [WithLp.prod_norm_eq_sup, WithLp.prod_norm_eq_sup, mul_max_of_nonneg _ _ hc,
      mul_max_of_nonneg _ _ hd]
    exact max_le_max h₁ h₂
  -- For finite `p`, move the constant inside the `p`-th root and compare termwise.
  have hp₀ : 0 < p.toReal := zero_lt_one.trans_le hp
  have key {e a b : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      e * (a ^ p.toReal + b ^ p.toReal) ^ (1 / p.toReal) =
        ((e * a) ^ p.toReal + (e * b) ^ p.toReal) ^ (1 / p.toReal) := by
    rw [Real.mul_rpow he ha, Real.mul_rpow he hb, ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg he _) (by positivity), ← Real.rpow_mul he,
      mul_one_div_cancel hp₀.ne', Real.rpow_one]
  rw [WithLp.prod_norm_eq_add hp₀, WithLp.prod_norm_eq_add hp₀, key hc (norm_nonneg _)
    (norm_nonneg _), key hd (norm_nonneg _) (norm_nonneg _)]
  gcongr

/-- The $`\mathcal{l}^p` norm of a pair is monotone and positively homogeneous in the norms of its
components: a componentwise bound $`c \cdot \|x_i\| \le d \cdot \|y_i\|` gives
$`c \cdot \|x\| \le d \cdot \|y\|`.
-/
theorem _root_.WithLp.prod_mul_norm_le_mul_norm {γ δ : Type*} [SeminormedAddGroup α]
    [SeminormedAddGroup β] [SeminormedAddGroup γ] [SeminormedAddGroup δ] {c d : ℝ}
    {x : WithLp p (α × β)} {y : WithLp p (γ × δ)} (h₁ : c * ‖x.fst‖ ≤ d * ‖y.fst‖)
    (h₂ : c * ‖x.snd‖ ≤ d * ‖y.snd‖) :
    c * ‖x‖ ≤ d * ‖y‖ := by
  rcases le_or_gt 0 d with hd | hd
  · rcases le_or_gt 0 c with hc | hc
    · exact prod_mul_norm_le_mul_norm_of_nonneg hc hd h₁ h₂
    · exact (mul_nonpos_of_nonpos_of_nonneg hc.le (WithLp.prod_norm_nonneg x)).trans
        (mul_nonneg hd (WithLp.prod_norm_nonneg y))
  · -- the bounds force `y = 0`, so both sides vanish when `0 ≤ c`
    rcases le_or_gt 0 c with hc | hc
    · have hy₁ : 1 * ‖y.fst‖ ≤ 0 * ‖x.fst‖ := by
        nlinarith [mul_nonneg hc (norm_nonneg x.fst), norm_nonneg y.fst]
      have hy₂ : 1 * ‖y.snd‖ ≤ 0 * ‖x.snd‖ := by
        nlinarith [mul_nonneg hc (norm_nonneg x.snd), norm_nonneg y.snd]
      have hx₁ : c * ‖x.fst‖ ≤ 0 * ‖y.fst‖ := by
        nlinarith [mul_nonneg (neg_nonneg.mpr hd.le) (norm_nonneg y.fst)]
      have hx₂ : c * ‖x.snd‖ ≤ 0 * ‖y.snd‖ := by
        nlinarith [mul_nonneg (neg_nonneg.mpr hd.le) (norm_nonneg y.snd)]
      have hy := prod_mul_norm_le_mul_norm_of_nonneg zero_le_one le_rfl hy₁ hy₂
      have hx := prod_mul_norm_le_mul_norm_of_nonneg hc le_rfl hx₁ hx₂
      nlinarith
    · have := prod_mul_norm_le_mul_norm_of_nonneg (neg_nonneg.mpr hd.le) (neg_nonneg.mpr hc.le)
        (x := y) (y := x) (by linarith) (by linarith)
      linarith

section Real

variable {E : Type*} [NormedAddCommGroup E]

/-- A unit vector of $`E \times \mathbb{R}` other than the vertical one $`(0, 1)` has height less
than $`1`. -/
theorem snd_lt_one {u : WithLp 2 (E × ℝ)} (hnorm : ‖u‖ = 1)
    (hu : u ≠ WithLp.toLp 2 (0, 1)) : u.snd < 1 := by
  have hle : u.snd ≤ 1 := (le_abs_self _).trans ((WithLp.norm_snd_le (x := u)).trans hnorm.le)
  refine hle.lt_of_ne fun h ↦ hu ((WithLp.ext_iff 2).2 (Prod.ext ?_ (by simpa using h)))
  have hsq := WithLp.prod_norm_sq_eq_of_L2 u
  rw [hnorm, h] at hsq
  simpa using hsq

end Real

section Indicator

variable {p : ℝ≥0∞} {ι α β : Type*} [AddCommGroup α] [AddCommGroup β] {s : Set ι}

/-- The first component of an indicator function is the indicator of the first components. -/
theorem _root_.WithLp.fst_indicator (f : ι → WithLp p (α × β)) (x : ι) :
    (s.indicator f x).fst = s.indicator (fun y => (f y).fst) x :=
  (congr_fun (Set.indicator_comp_of_zero (g := WithLp.fst) WithLp.zero_fst) x).symm

/-- The second component of an indicator function is the indicator of the second components. -/
theorem _root_.WithLp.snd_indicator (f : ι → WithLp p (α × β)) (x : ι) :
    (s.indicator f x).snd = s.indicator (fun y => (f y).snd) x :=
  (congr_fun (Set.indicator_comp_of_zero (g := WithLp.snd) WithLp.zero_snd) x).symm

end Indicator

section Bornology

variable {p : ℝ≥0∞} {ι : Sort*} {α β : Type*} [Bornology α] [Bornology β]

/-- A family of pairs in {lean}`WithLp p (α × β)` has bounded range if and only if each coordinate
family has bounded range. -/
@[simp]
theorem isBounded_range_toLp {f : ι → α} {g : ι → β} :
    Bornology.IsBounded (Set.range fun i ↦ WithLp.toLp p (f i, g i)) ↔
      Bornology.IsBounded (Set.range f) ∧ Bornology.IsBounded (Set.range g) := by
  have hfst : Prod.fst '' (WithLp.ofLp '' Set.range fun i ↦ WithLp.toLp p (f i, g i)) =
      Set.range f := by
    rw [Set.image_image, ← Set.range_comp]; rfl
  have hsnd : Prod.snd '' (WithLp.ofLp '' Set.range fun i ↦ WithLp.toLp p (f i, g i)) =
      Set.range g := by
    rw [Set.image_image, ← Set.range_comp]; rfl
  rw [Bornology.isBounded_induced, ← Bornology.isBounded_image_fst_and_snd, hfst, hsnd]

end Bornology

section Nhds

variable {p : ℝ≥0∞} {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

open scoped Topology in
/-- A neighbourhood of a point $`(a, b)` of {lean}`WithLp p (α × β)` contains the pairs whose
components are $`\varepsilon`-close to {lean}`a` and to {lean}`b`, for some $`\varepsilon > 0`. -/
theorem _root_.WithLp.exists_pos_forall_toLp_mem_of_mem_nhds {a : α} {b : β}
    {V : Set (WithLp p (α × β))} (hV : V ∈ 𝓝 (WithLp.toLp p (a, b))) :
    ∃ ε > 0, ∀ (x : α) (y : β), dist x a < ε → dist y b < ε → WithLp.toLp p (x, y) ∈ V := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((WithLp.prod_continuous_toLp p α β).continuousAt.preimage_mem_nhds hV)
  exact ⟨ε, hε, fun x y hx hy ↦ hball (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hx hy)⟩

end Nhds

section Graph

variable {p : ℝ≥0∞} {𝕜 : Type*} [NormedField 𝕜]

/-- The map $`x \mapsto (f x, u x)` into the $`L^p` product is
$`x \mapsto \iota_1(f(x)) + \iota_2(u(x))`, read through the identification
{lean}`WithLp p (E × V) ≃L[𝕜] E × V`; for $`f = \operatorname{id}` this is the graph of {lean}`u`.
-/
theorem toLp_prodMk_eq_add {α E V : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup V] [NormedSpace 𝕜 V] (f : α → E) (u : α → V) :
    (fun x ↦ WithLp.toLp p (f x, u x)) = fun x ↦
      (WithLp.prodContinuousLinearEquiv p 𝕜 E V).symm.toContinuousLinearMap
          (ContinuousLinearMap.inl 𝕜 E V (f x)) +
        (WithLp.prodContinuousLinearEquiv p 𝕜 E V).symm.toContinuousLinearMap
          (ContinuousLinearMap.inr 𝕜 E V (u x)) := by
  funext x
  simp [WithLp.ext_iff]

end Graph

end TauCeti

namespace LinearMap

/-- Lifting a linear map to {name}`WithLp` does not change its rank. -/
theorem rank_withLpMap {p : ℝ≥0∞} {K V V' : Type*} [Semiring K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (f : V →ₗ[K] V') : (f.withLpMap p).rank = f.rank := by
  -- Conjugating by the linear equivalences `WithLp.linearEquiv` does not change the range's rank.
  rw [LinearMap.rank, LinearMap.withLpMap, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
  exact LinearEquiv.rank_map_eq _ _

end LinearMap

/-- The $`L^p` product of two finite free modules has the sum of their dimensions. -/
@[simp]
theorem WithLp.finrank_prod {p : ℝ≥0∞} {R M M' : Type*} [Ring R] [StrongRankCondition R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M'] :
    Module.finrank R (WithLp p (M × M')) = Module.finrank R M + Module.finrank R M' := by
  rw [(WithLp.linearEquiv p R (M × M')).finrank_eq, Module.finrank_prod]

namespace ContinuousLinearMap

section Topological

variable (p : ℝ≥0∞) {𝕜 α β α' β' : Type*} [Semiring 𝕜]
  [TopologicalSpace α] [AddCommGroup α] [Module 𝕜 α]
  [TopologicalSpace β] [AddCommGroup β] [Module 𝕜 β]
  [TopologicalSpace α'] [AddCommGroup α'] [Module 𝕜 α']
  [TopologicalSpace β'] [AddCommGroup β'] [Module 𝕜 β']

/-- The $`L^p` product of two continuous linear maps: the block sum $`f \oplus g`, acting
componentwise on {lean}`WithLp p (α × β)`. -/
def withLpProdMap (f : α →L[𝕜] α') (g : β →L[𝕜] β') :
    WithLp p (α × β) →L[𝕜] WithLp p (α' × β') :=
  (WithLp.prodContinuousLinearEquiv p 𝕜 α' β').symm.toContinuousLinearMap ∘L f.prodMap g ∘L
    (WithLp.prodContinuousLinearEquiv p 𝕜 α β).toContinuousLinearMap

/-- The block sum $`f \oplus g` is {lean}`f.prodMap g`, conjugated by the identification of
{lean}`WithLp p (α × β)` with $`\alpha \times \beta`. -/
theorem withLpProdMap_def (f : α →L[𝕜] α') (g : β →L[𝕜] β') :
    f.withLpProdMap p g =
      (WithLp.prodContinuousLinearEquiv p 𝕜 α' β').symm.toContinuousLinearMap ∘L f.prodMap g ∘L
        (WithLp.prodContinuousLinearEquiv p 𝕜 α β).toContinuousLinearMap :=
  (rfl)

variable {p}

@[simp]
theorem withLpProdMap_apply (f : α →L[𝕜] α') (g : β →L[𝕜] β') (x : WithLp p (α × β)) :
    f.withLpProdMap p g x = WithLp.toLp p (f x.fst, g x.snd) :=
  (rfl)

@[simp]
theorem coe_withLpProdMap (f : α →L[𝕜] α') (g : β →L[𝕜] β') :
    (f.withLpProdMap p g : WithLp p (α × β) →ₗ[𝕜] WithLp p (α' × β')) =
      ((f : α →ₗ[𝕜] α').prodMap (g : β →ₗ[𝕜] β')).withLpMap p :=
  (rfl)

/-- The block sum of zero maps is zero. -/
@[simp]
theorem withLpProdMap_zero :
    (0 : α →L[𝕜] α').withLpProdMap p (0 : β →L[𝕜] β') = 0 := by
  ext x
  simp

/-- The block sum of the identities is the identity. -/
@[simp]
theorem withLpProdMap_id :
    (ContinuousLinearMap.id 𝕜 α).withLpProdMap p (ContinuousLinearMap.id 𝕜 β) =
      ContinuousLinearMap.id 𝕜 (WithLp p (α × β)) :=
  (rfl)

/-- The block sum of the units is the unit. -/
@[simp]
theorem withLpProdMap_one : (1 : α →L[𝕜] α).withLpProdMap p (1 : β →L[𝕜] β) = 1 :=
  (rfl)

/-- The block sum of composites is the composite of the block sums. -/
theorem withLpProdMap_comp {α'' β'' : Type*} [TopologicalSpace α''] [AddCommGroup α'']
    [Module 𝕜 α''] [TopologicalSpace β''] [AddCommGroup β''] [Module 𝕜 β''] (f' : α' →L[𝕜] α'')
    (f : α →L[𝕜] α') (g' : β' →L[𝕜] β'') (g : β →L[𝕜] β') :
    (f'.comp f).withLpProdMap p (g'.comp g) = (f'.withLpProdMap p g').comp (f.withLpProdMap p g) :=
  (rfl)

/-- The block sum of products is the product of the block sums. -/
theorem withLpProdMap_mul (f f' : α →L[𝕜] α) (g g' : β →L[𝕜] β) :
    (f * f').withLpProdMap p (g * g') = f.withLpProdMap p g * f'.withLpProdMap p g' :=
  (rfl)

/-- A block sum is invertible exactly when both blocks are. -/
@[simp]
theorem isInvertible_withLpProdMap_iff {f : α →L[𝕜] α'} {g : β →L[𝕜] β'} :
    (f.withLpProdMap p g).IsInvertible ↔ f.IsInvertible ∧ g.IsInvertible := by
  simp only [withLpProdMap_def, isInvertible_equiv_comp, isInvertible_comp_equiv,
    isInvertible_prodMap_iff]

/-- A block sum of endomorphisms is a unit exactly when both blocks are. -/
@[simp]
theorem isUnit_withLpProdMap_iff {f : α →L[𝕜] α} {g : β →L[𝕜] β} :
    IsUnit (f.withLpProdMap p g) ↔ IsUnit f ∧ IsUnit g := by
  simp only [← isInvertible_iff_isUnit, isInvertible_withLpProdMap_iff]

/-- The inverse of a block sum of invertible maps is the block sum of their inverses. -/
theorem inverse_withLpProdMap {f : α →L[𝕜] α'} {g : β →L[𝕜] β'} (hf : f.IsInvertible)
    (hg : g.IsInvertible) : (f.withLpProdMap p g).inverse = f.inverse.withLpProdMap p g.inverse :=
  inverse_eq
    (by rw [← withLpProdMap_comp, hf.self_comp_inverse, hg.self_comp_inverse, withLpProdMap_id])
    (by rw [← withLpProdMap_comp, hf.inverse_comp_self, hg.inverse_comp_self, withLpProdMap_id])

/-- A block sum of compact operators is compact. -/
theorem _root_.IsCompactOperator.withLpProdMap {f : α →L[𝕜] α'} {g : β →L[𝕜] β'}
    (hf : IsCompactOperator f) (hg : IsCompactOperator g) :
    IsCompactOperator (f.withLpProdMap p g) := by
  rw [withLpProdMap_def]
  exact ((hf.prodMap hg).clm_comp
    (WithLp.prodContinuousLinearEquiv p 𝕜 α' β').symm.toContinuousLinearMap).comp_clm
      (WithLp.prodContinuousLinearEquiv p 𝕜 α β).toContinuousLinearMap

end Topological

section Seminormed

-- `Fact (1 ≤ p)` and the seminorms on `α'` and `β'` provide the topological additive group
-- structure on `WithLp p (α' × β')`, which the operations on continuous linear maps into it need.
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 α β α' β' : Type*} [Semiring 𝕜]
  [TopologicalSpace α] [AddCommGroup α] [Module 𝕜 α]
  [TopologicalSpace β] [AddCommGroup β] [Module 𝕜 β]
  [SeminormedAddCommGroup α'] [Module 𝕜 α'] [SeminormedAddCommGroup β'] [Module 𝕜 β']

/-- The block sum of sums is the sum of the block sums. -/
theorem withLpProdMap_add (f f' : α →L[𝕜] α') (g g' : β →L[𝕜] β') :
    (f + f').withLpProdMap p (g + g') = f.withLpProdMap p g + f'.withLpProdMap p g' := by
  ext x
  simp [← WithLp.toLp_add]

end Seminormed

section SeminormedRing

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 α β α' β' : Type*} [Ring 𝕜]
  [TopologicalSpace α] [AddCommGroup α] [Module 𝕜 α]
  [TopologicalSpace β] [AddCommGroup β] [Module 𝕜 β]
  [SeminormedAddCommGroup α'] [Module 𝕜 α'] [SeminormedAddCommGroup β'] [Module 𝕜 β']

/-- The block sum of negations is the negation of the block sum. -/
theorem withLpProdMap_neg (f : α →L[𝕜] α') (g : β →L[𝕜] β') :
    (-f).withLpProdMap p (-g) = -f.withLpProdMap p g := by
  ext x
  simp [← WithLp.toLp_neg]

/-- The block sum of differences is the difference of the block sums. -/
theorem withLpProdMap_sub (f f' : α →L[𝕜] α') (g g' : β →L[𝕜] β') :
    (f - f').withLpProdMap p (g - g') = f.withLpProdMap p g - f'.withLpProdMap p g' := by
  ext x
  simp [← WithLp.toLp_sub]

end SeminormedRing

/-- The rank of a block sum with free ranges is the sum of the ranks of the blocks. -/
theorem rank_withLpProdMap {p : ℝ≥0∞} {𝕜 α β : Type*} {α' : Type u} {β' : Type v}
    [Semiring 𝕜] [StrongRankCondition 𝕜] [TopologicalSpace α] [AddCommGroup α] [Module 𝕜 α]
    [TopologicalSpace β] [AddCommGroup β] [Module 𝕜 β]
    [TopologicalSpace α'] [AddCommGroup α'] [Module 𝕜 α']
    [TopologicalSpace β'] [AddCommGroup β'] [Module 𝕜 β'] (f : α →L[𝕜] α') (g : β →L[𝕜] β')
    [Module.Free 𝕜 f.range] [Module.Free 𝕜 g.range] :
    (f.withLpProdMap p g).rank = Cardinal.lift.{v} f.rank + Cardinal.lift.{u} g.rank := by
  rw [coe_withLpProdMap, LinearMap.rank_withLpMap, LinearMap.rank_prodMap]

section DivisionRing

variable {p : ℝ≥0∞} {𝕜 α β α' β' : Type*} [DivisionRing 𝕜]
  [TopologicalSpace α] [AddCommGroup α] [Module 𝕜 α]
  [TopologicalSpace β] [AddCommGroup β] [Module 𝕜 β]
  [TopologicalSpace α'] [AddCommGroup α'] [Module 𝕜 α']
  [TopologicalSpace β'] [AddCommGroup β'] [Module 𝕜 β']

/-- The rank of a block sum is the sum of the ranks of its blocks, when these are finite. -/
theorem finrank_range_withLpProdMap (f : α →L[𝕜] α') (g : β →L[𝕜] β')
    [FiniteDimensional 𝕜 f.range] [FiniteDimensional 𝕜 g.range] :
    Module.finrank 𝕜 (f.withLpProdMap p g).range =
      Module.finrank 𝕜 f.range + Module.finrank 𝕜 g.range := by
  have h := rank_withLpProdMap (p := p) f g
  rw [LinearMap.rank, LinearMap.rank, LinearMap.rank] at h
  rw [Module.finrank, Module.finrank, Module.finrank, h]
  exact Cardinal.toNat_lift_add_lift (Module.rank_lt_aleph0 _ _) (Module.rank_lt_aleph0 _ _)

/-- A block sum has finite rank exactly when both blocks do. -/
@[simp]
theorem finiteDimensional_range_withLpProdMap_iff {f : α →L[𝕜] α'} {g : β →L[𝕜] β'} :
    FiniteDimensional 𝕜 (f.withLpProdMap p g).range ↔
      FiniteDimensional 𝕜 f.range ∧ FiniteDimensional 𝕜 g.range := by
  have h := rank_withLpProdMap (p := p) f g
  rw [LinearMap.rank, LinearMap.rank, LinearMap.rank] at h
  simp only [← Module.rank_lt_aleph0_iff, h, Cardinal.add_lt_aleph0_iff, Cardinal.lift_lt_aleph0]

end DivisionRing

section Normed

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {𝕜 α β α' β' : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup α] [NormedSpace 𝕜 α] [SeminormedAddCommGroup β] [NormedSpace 𝕜 β]
  [SeminormedAddCommGroup α'] [NormedSpace 𝕜 α'] [SeminormedAddCommGroup β'] [NormedSpace 𝕜 β']

/-- The operator norm of an $`L^p` block sum is the larger of the operator norms of the blocks. -/
@[simp]
theorem norm_withLpProdMap (f : α →L[𝕜] α') (g : β →L[𝕜] β') :
    ‖f.withLpProdMap p g‖ = max ‖f‖ ‖g‖ := by
  refine le_antisymm (opNorm_le_bound _ (by positivity) fun x ↦ ?_) (max_le ?_ ?_)
  · rw [← one_mul ‖_‖]
    refine WithLp.prod_mul_norm_le_mul_norm ?_ ?_ <;>
      rw [withLpProdMap_apply, one_mul]
    · exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (g.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    simpa using (f.withLpProdMap p g).le_opNorm (WithLp.toLp p (x, 0))
  · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    simpa using (f.withLpProdMap p g).le_opNorm (WithLp.toLp p (0, x))

/-- The operator norm of an $`L^p` block sum is the larger of the operator norms of the blocks,
stated for $`\|\cdot\|_+`. -/
@[simp]
theorem nnnorm_withLpProdMap (f : α →L[𝕜] α') (g : β →L[𝕜] β') :
    ‖f.withLpProdMap p g‖₊ = max ‖f‖₊ ‖g‖₊ :=
  NNReal.eq <| by simp

/-- The block sum of scalar multiples is the scalar multiple of the block sum. -/
theorem withLpProdMap_smul (c : 𝕜) (f : α →L[𝕜] α') (g : β →L[𝕜] β') :
    (c • f).withLpProdMap p (c • g) = c • f.withLpProdMap p g :=
  (rfl)

/-- The operator $`(1 + f \oplus g) / 2` is the block sum of $`(1 + f) / 2` and $`(1 + g) / 2`; for
involutions these are the projections onto the $`+1`-eigenspaces. -/
theorem halfOneAdd_withLpProdMap [Invertible (2 : 𝕜)] (f : α →L[𝕜] α) (g : β →L[𝕜] β) :
    TauCeti.halfOneAdd 𝕜 (f.withLpProdMap p g) =
      (TauCeti.halfOneAdd 𝕜 f).withLpProdMap p (TauCeti.halfOneAdd 𝕜 g) := by
  rw [TauCeti.halfOneAdd_def, TauCeti.halfOneAdd_def, TauCeti.halfOneAdd_def,
    withLpProdMap_smul, withLpProdMap_add, withLpProdMap_one]

/-- The block sum depends continuously on its blocks. -/
@[fun_prop]
theorem _root_.Continuous.withLpProdMap {X : Type*} [TopologicalSpace X] {f : X → α →L[𝕜] α'}
    {g : X → β →L[𝕜] β'} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ (f x).withLpProdMap p (g x) :=
  continuous_const.clm_comp
    (((prodMapL 𝕜 α α' β β').continuous.comp (hf.prodMk hg)).clm_comp continuous_const)

/-- The block sum depends continuously on its blocks. -/
@[fun_prop]
theorem _root_.ContinuousOn.withLpProdMap {X : Type*} [TopologicalSpace X] {f : X → α →L[𝕜] α'}
    {g : X → β →L[𝕜] β'} {s : Set X} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ (f x).withLpProdMap p (g x)) s :=
  continuousOn_const.clm_comp
    (((prodMapL 𝕜 α α' β β').continuous.comp_continuousOn (hf.prodMk hg)).clm_comp
      continuousOn_const)

/-- The spectrum of a block sum of endomorphisms is the union of the spectra of its blocks. -/
@[simp]
theorem spectrum_withLpProdMap {R : Type*} [CommSemiring R] [Algebra R 𝕜] [Algebra R (α →L[𝕜] α)]
    [Algebra R (β →L[𝕜] β)] [Algebra R (WithLp p (α × β) →L[𝕜] WithLp p (α × β))]
    [IsScalarTower R 𝕜 (α →L[𝕜] α)] [IsScalarTower R 𝕜 (β →L[𝕜] β)]
    [IsScalarTower R 𝕜 (WithLp p (α × β) →L[𝕜] WithLp p (α × β))] (f : α →L[𝕜] α)
    (g : β →L[𝕜] β) :
    spectrum R (f.withLpProdMap p g) = spectrum R f ∪ spectrum R g := by
  ext r
  have h : algebraMap R (WithLp p (α × β) →L[𝕜] WithLp p (α × β)) r =
      (algebraMap R (α →L[𝕜] α) r).withLpProdMap p (algebraMap R (β →L[𝕜] β) r) := by
    rw [IsScalarTower.algebraMap_apply R 𝕜, IsScalarTower.algebraMap_apply R 𝕜 (α →L[𝕜] α),
      IsScalarTower.algebraMap_apply R 𝕜 (β →L[𝕜] β)]
    generalize algebraMap R 𝕜 r = k
    simp only [Algebra.algebraMap_eq_smul_one, withLpProdMap_smul, withLpProdMap_one]
  simp only [spectrum.mem_iff, Set.mem_union, h, ← withLpProdMap_sub, isUnit_withLpProdMap_iff,
    not_and_or]

end Normed

section KerEquivProd

variable {p : ℝ≥0∞} {R X Y Z M₁ M₂ : Type*} [Semiring R] [AddCommGroup X] [Module R X]
  [TopologicalSpace X] [AddCommGroup Y] [Module R Y] [TopologicalSpace Y] [AddCommGroup Z]
  [Module R Z] [TopologicalSpace Z] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂]
  [Module R M₂] (T : WithLp p (X × Y) →L[R] Z) {ι₁ : M₁ →ₗ[R] X} {ι₂ : M₂ →ₗ[R] Y}
  (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
  (hT : ∀ w, T w = 0 ↔ w.fst ∈ LinearMap.range ι₁ ∧ w.snd ∈ LinearMap.range ι₂)

/-- The kernel of an operator on {lean}`WithLp p (X × Y)`, when it consists of the pairs whose
components lie in the ranges of two injective linear maps, is linearly equivalent to the product of
their sources. -/
noncomputable def kerEquivProdOfInjective : T.ker ≃ₗ[R] M₁ × M₂ :=
  (LinearEquiv.ofInjective ((WithLp.linearEquiv p R _).symm.toLinearMap ∘ₗ ι₁.prodMap ι₂)
      ((WithLp.linearEquiv p R _).symm.injective.comp <| Prod.map_injective.mpr ⟨h₁, h₂⟩) ≪≫ₗ
    LinearEquiv.ofEq _ _ (by
      ext w
      rw [LinearMap.mem_ker, coe_coe, hT]
      constructor
      · rintro ⟨⟨x, y⟩, rfl⟩
        exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
      · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        exact ⟨(x, y),
          WithLp.ofLp_injective p <| Prod.ext (by simpa using hx) (by simpa using hy)⟩)).symm

/-- {name}`kerEquivProdOfInjective` sends a pair to the pair of its images under the two injections.
-/
@[simp]
theorem coe_kerEquivProdOfInjective_symm_apply (q : M₁ × M₂) :
    ((kerEquivProdOfInjective T h₁ h₂ hT).symm q : WithLp p (X × Y)) =
      WithLp.toLp p (ι₁ q.1, ι₂ q.2) := by
  simp [kerEquivProdOfInjective]

/-- The first component of {lean}`kerEquivProdOfInjective T h₁ h₂ hT w` is the preimage of the first
component of {lean}`w` under the first injection. -/
@[simp]
theorem apply_kerEquivProdOfInjective_apply_fst (w : T.ker) :
    ι₁ (kerEquivProdOfInjective T h₁ h₂ hT w).1 = (w : WithLp p (X × Y)).fst := by
  obtain ⟨q, rfl⟩ := (kerEquivProdOfInjective T h₁ h₂ hT).symm.surjective w
  simp

/-- The second component of {lean}`kerEquivProdOfInjective T h₁ h₂ hT w` is the preimage of the
second component of {lean}`w` under the second injection. -/
@[simp]
theorem apply_kerEquivProdOfInjective_apply_snd (w : T.ker) :
    ι₂ (kerEquivProdOfInjective T h₁ h₂ hT w).2 = (w : WithLp p (X × Y)).snd := by
  obtain ⟨q, rfl⟩ := (kerEquivProdOfInjective T h₁ h₂ hT).symm.surjective w
  simp

end KerEquivProd

end ContinuousLinearMap

namespace WithLp

section Contraction

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 α β : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup α] [NormedSpace 𝕜 α] [SeminormedAddCommGroup β] [NormedSpace 𝕜 β]

/-- The projection of {lean}`WithLp p (α × β)` onto its first factor is a contraction. -/
theorem norm_fstL_le_one : ‖fstL p 𝕜 α β‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simpa using norm_fst_le (x := x)

/-- The projection of {lean}`WithLp p (α × β)` onto its second factor is a contraction. -/
theorem norm_sndL_le_one : ‖sndL p 𝕜 α β‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simpa using norm_snd_le (x := x)

/-- The inclusion of the first factor into {lean}`WithLp p (α × β)` is a contraction. -/
theorem norm_prodContinuousLinearEquiv_symm_comp_inl_le_one :
    ‖(prodContinuousLinearEquiv p 𝕜 α β).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl 𝕜 α β‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

/-- The inclusion of the second factor into {lean}`WithLp p (α × β)` is a contraction. -/
theorem norm_prodContinuousLinearEquiv_symm_comp_inr_le_one :
    ‖(prodContinuousLinearEquiv p 𝕜 α β).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr 𝕜 α β‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

end Contraction

section Inclusion

variable (𝕜 E F : Type*) [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The isometric embedding $`x \mapsto (x, 0)` of {lean}`E` into the $`L^2` direct sum
{lean}`WithLp 2 (E × F)`. -/
def inlL2 : E →L[𝕜] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl 𝕜 E F)

@[simp] theorem inlL2_apply (x : E) : inlL2 𝕜 E F x = WithLp.toLp 2 (x, 0) := by rfl

/-- The isometric embedding $`y \mapsto (0, y)` of {lean}`F` into the $`L^2` direct sum
{lean}`WithLp 2 (E × F)`. -/
def inrL2 : F →L[𝕜] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr 𝕜 E F)

@[simp] theorem inrL2_apply (y : F) : inrL2 𝕜 E F y = WithLp.toLp 2 (0, y) := by rfl

@[simp] theorem fstL_comp_inlL2 : (WithLp.fstL 2 𝕜 E F).comp (inlL2 𝕜 E F) = 1 := by ext; simp

@[simp] theorem sndL_comp_inrL2 : (WithLp.sndL 2 𝕜 E F).comp (inrL2 𝕜 E F) = 1 := by ext; simp

/-- The projection {lean}`WithLp.fstL 2 𝕜 E F` is surjective, with right inverse
{lean}`WithLp.inlL2 𝕜 E F`. -/
theorem fstL_surjective : Function.Surjective (WithLp.fstL 2 𝕜 E F) :=
  fun x ↦ ⟨inlL2 𝕜 E F x, by simp⟩

/-- The projection {lean}`WithLp.sndL 2 𝕜 E F` is surjective, with right inverse
{lean}`WithLp.inrL2 𝕜 E F`. -/
theorem sndL_surjective : Function.Surjective (WithLp.sndL 2 𝕜 E F) :=
  fun y ↦ ⟨inrL2 𝕜 E F y, by simp⟩

@[simp] theorem fstL_comp_inrL2 : (WithLp.fstL 2 𝕜 E F).comp (inrL2 𝕜 E F) = 0 := by ext; simp

@[simp] theorem sndL_comp_inlL2 : (WithLp.sndL 2 𝕜 E F).comp (inlL2 𝕜 E F) = 0 := by ext; simp

/-- A vector of {lean}`WithLp 2 (E × F)` is the sum of the embeddings of its two components. -/
theorem inlL2_comp_fstL_add_inrL2_comp_sndL :
    inlL2 𝕜 E F ∘L WithLp.fstL 2 𝕜 E F + inrL2 𝕜 E F ∘L WithLp.sndL 2 𝕜 E F = 1 :=
  ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

variable {𝕜 E F} in
/-- Two continuous linear maps on {lean}`WithLp 2 (E × F)` that agree on both factors, along
{lean}`WithLp.inlL2 𝕜 E F` and {lean}`WithLp.inrL2 𝕜 E F`, are equal. -/
theorem _root_.ContinuousLinearMap.ext_inlL2_inrL2 {γ : Type*} [TopologicalSpace γ]
    [AddCommMonoid γ] [Module 𝕜 γ] {f g : WithLp 2 (E × F) →L[𝕜] γ}
    (hl : f ∘L inlL2 𝕜 E F = g ∘L inlL2 𝕜 E F) (hr : f ∘L inrL2 𝕜 E F = g ∘L inrL2 𝕜 E F) :
    f = g := by
  ext z
  have hz := congr($(inlL2_comp_fstL_add_inrL2_comp_sndL 𝕜 E F) z)
  simp only [add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self] at hz
  rw [← hz, map_add, map_add]
  exact congr($hl _ + $hr _)

end Inclusion

/-- Fixing the first coordinate, {lean}`fun y : β ↦ WithLp.toLp p (x, y)` is an isometry into
{lean}`WithLp p (α × β)`. -/
theorem isometry_toLp_prodMk_left (p : ℝ≥0∞) [Fact (1 ≤ p)] {α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β] (x : α) :
    Isometry fun y : β ↦ toLp p (x, y) := by
  intro y₁ y₂
  rcases p.dichotomy with rfl | hp
  · simp [prod_edist_eq_sup]
  · have hp₀ : 0 < p.toReal := zero_lt_one.trans_le hp
    simp [prod_edist_eq_add hp₀, ENNReal.zero_rpow_of_pos hp₀, ENNReal.rpow_rpow_inv hp₀.ne']

/-- Fixing the second coordinate, {lean}`fun x : α ↦ WithLp.toLp p (x, y)` is an isometry into
{lean}`WithLp p (α × β)`. -/
theorem isometry_toLp_prodMk_right (p : ℝ≥0∞) [Fact (1 ≤ p)] {α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β] (y : β) :
    Isometry fun x : α ↦ toLp p (x, y) := by
  simpa [Function.comp_def] using
    (IsometryEquiv.withLpProdComm p β α).isometry.comp (isometry_toLp_prodMk_left p y)

section Embedding

open Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The inclusion $`y \mapsto (a, y)` of the slice $`\{a\} \times Y` into {lean}`WithLp p (X × Y)`
is a closed embedding. -/
theorem isClosedEmbedding_toLp_prodMk_left [T1Space X] (p : ℝ≥0∞) (a : X) :
    IsClosedEmbedding fun y : Y ↦ toLp p (a, y) :=
  (homeomorphProd p X Y).symm.isClosedEmbedding.comp
    (.of_isEmbedding_isClosedMap (isEmbedding_prodMkRight a) (isClosedMap_prodMk_left a))

/-- The inclusion $`t \mapsto (t, y)` of the slice $`X \times \{y\}` into {lean}`WithLp p (X × Y)`
is a closed embedding. -/
theorem isClosedEmbedding_toLp_prodMk_right [T1Space Y] (p : ℝ≥0∞) (y : Y) :
    IsClosedEmbedding fun t : X ↦ toLp p (t, y) :=
  (homeomorphProd p X Y).symm.isClosedEmbedding.comp
    (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft y) (isClosedMap_prodMk_right y))

end Embedding

/-! ### The diagonal -/

section Diagonal

variable (p : ℝ≥0∞) (R M : Type*) [Semiring R] [AddCommGroup M] [Module R M]

/-- The diagonal $`\{(x, x)\}` of {lean}`WithLp p (M × M)`, as a submodule. -/
def diagonal : Submodule R (WithLp p (M × M)) where
  carrier := {x | x.fst = x.snd}
  add_mem' hx hy := by simp_all
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all

variable {p R M} in
@[simp]
theorem mem_diagonal_iff {x : WithLp p (M × M)} : x ∈ diagonal p R M ↔ x.fst = x.snd :=
  Iff.rfl

variable [TopologicalSpace M]

/-- The diagonal map $`x \mapsto (x, x)`, as an isomorphism of {lean}`M` onto the diagonal of
{lean}`WithLp p (M × M)`. -/
def diagonalEquiv : M ≃L[R] diagonal p R M where
  toFun x := ⟨toLp p (x, x), rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := (x : WithLp p (M × M)).fst
  left_inv _ := rfl
  right_inv x := Subtype.ext (WithLp.ofLp_injective p (Prod.ext rfl x.property))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {p R M}

@[simp]
theorem coe_diagonalEquiv_apply (x : M) :
    (diagonalEquiv p R M x : WithLp p (M × M)) = toLp p (x, x) :=
  (rfl)

@[simp]
theorem diagonalEquiv_symm_apply (x : diagonal p R M) :
    (diagonalEquiv p R M).symm x = (x : WithLp p (M × M)).fst :=
  (rfl)

end Diagonal

end WithLp

namespace LinearIsometryEquiv

/-- The underlying linear equivalence of {name}`LinearIsometryEquiv.withLpProdAssoc` is the
algebraic associator {name}`LinearEquiv.withLpProdAssoc`. -/
@[simp]
theorem toLinearEquiv_withLpProdAssoc (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 α β γ : Type*) [Semiring 𝕜]
    [SeminormedAddCommGroup α] [Module 𝕜 α] [SeminormedAddCommGroup β] [Module 𝕜 β]
    [SeminormedAddCommGroup γ] [Module 𝕜 γ] :
    (withLpProdAssoc p 𝕜 α β γ).toLinearEquiv = LinearEquiv.withLpProdAssoc p 𝕜 α β γ := by
  ext x
  simp

end LinearIsometryEquiv
