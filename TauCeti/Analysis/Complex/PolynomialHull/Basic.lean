/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Concept
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.Algebra.MvPolynomial.AevalConstX
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial hulls and polynomially convex sets in $`\mathbb{C}^n`

The _polynomial hull_ of a set $`K \subseteq \mathbb{C}^n` is the set of points $`z` at which every
polynomial is bounded in modulus by any bound it satisfies on $`K`; for compact $`K` this is the set
of $`z` with $`|p(z)| \le \max_K |p|` for every polynomial $`p`. A set is _polynomially convex_ if
it contains its polynomial hull. Polynomially convex compact sets are the natural domains of
polynomial approximation in several complex variables (the Oka–Weil theorem), and the interiors of
their polynomial polyhedron neighbourhoods form cofinal systems of Stein neighbourhoods, along which
germs of holomorphic functions on compact sets are studied.

Points are modelled as functions $`\iota \to \mathbb{C}` for a finite index type $`\iota`,
polynomials as {forward_lean}`MvPolynomial ι ℂ` and evaluation as {name}`MvPolynomial.eval`; the
norm on $`\iota \to \mathbb{C}` is the sup norm, so its closed balls are closed polydiscs.

The two main results are the following.

* Every compact subset of the real locus $`\mathbb{R}^n \subseteq \mathbb{C}^n` is polynomially
  convex. For $`z` outside such a set $`K`, the polynomial
  $`p(w) = 1 - \varepsilon \sum_i (w_i - \operatorname{Re} z_i)^2` is real on $`K` with values in
  $`(0, 1]` for small $`\varepsilon > 0`, while
  $`p(z) = 1 + \varepsilon \sum_i (\operatorname{Im} z_i)^2`; one of the two inequalities
  $`|p| \le 1 \le |p(z)|` is strict at every point of $`K` because $`z \notin K`, and compactness
  makes the separation uniform.
* A compact polynomially convex set $`K` has arbitrarily small polynomially convex compact
  neighbourhoods of the form $`P = \operatorname{closedBall}(0, R) \cap \bigcap_i \{|p_i| \le 1\}`
  for finitely many polynomials $`p_i`, with $`K` contained in the open set
  $`\operatorname{ball}(0, R) \cap \bigcap_i \{|p_i| < 1\} \subseteq P`. The points of the compact
  set $`\operatorname{closedBall}(0, R) \setminus U` are separated from $`K` by polynomials, and
  finitely many of these separators suffice. When $`K` is nonempty the $`p_i` can be taken
  nonconstant, and then this open set is exactly the interior of $`P`: by the maximum modulus
  principle the modulus of a nonconstant polynomial has no local maximum, so the interior of
  $`\{|p| \le 1\}` is $`\{|p| < 1\}`.

## Main declarations

* {forward}`TauCeti.polynomialHull`: the polynomial hull, a closure operator on sets of points
  ({name}`extentClosure` of the relation $`|p(z)| \le c`); the hull of $`K` is closed
  ({forward}`TauCeti.isClosed_polynomialHull`).
* {forward_lean}`TauCeti.IsPolynomiallyConvex K`: $`K` contains its polynomial hull. Polynomial
  convexity is preserved by arbitrary intersections ({forward}`TauCeti.isPolynomiallyConvex_iInter`)
  and holds for the sublevel sets $`\{|p| \le c\}`
  ({forward}`TauCeti.isPolynomiallyConvex_setOfPred_norm_eval_le`) and for closed balls
  ({forward}`TauCeti.isPolynomiallyConvex_closedBall`).
* {forward}`TauCeti.polynomialPolyhedron` $`R` $`s`: the polynomial polyhedron
  $`\operatorname{closedBall}(0, R) \cap \bigcap_{p \in s} \{|p| \le 1\}`; it is compact
  ({forward}`TauCeti.isCompact_polynomialPolyhedron`) and polynomially convex
  ({forward}`TauCeti.isPolynomiallyConvex_polynomialPolyhedron`), and its interior contains
  $`\operatorname{ball}(0, R) \cap \bigcap_{p \in s} \{|p| < 1\}`
  ({forward}`TauCeti.ball_inter_biInter_subset_interior_polynomialPolyhedron`), with equality when
  the radius is nonzero and the polynomials are nonconstant
  ({forward}`TauCeti.interior_polynomialPolyhedron`).

## Main results

* {forward}`TauCeti.exists_norm_eval_lt_one_lt_of_notMem_polynomialHull`: a point outside the hull
  of $`K` is separated from $`K` by a polynomial of modulus $`< 1` on $`K` and $`> 1` at the point.
* {forward}`TauCeti.isPolynomiallyConvex_iff_forall_notMem_exists_norm_eval_lt_one_lt`: $`K` is
  polynomially convex if and only if every point outside $`K` is separated from $`K` in this way.
* {forward}`IsCompact.notMem_polynomialHull_of_forall_norm_eval_lt`: if $`|p| < |p(z)|` at every
  point of a compact $`K`, then $`z` is not in the hull of $`K`.
* {forward}`IsCompact.isPolynomiallyConvex_of_forall_im_eq_zero`: compact subsets of $`\mathbb{R}^n`
  are polynomially convex.
* {forward}`TauCeti.IsPolynomiallyConvex.exists_polynomialPolyhedron_subset`: the polynomial
  polyhedron neighbourhoods of a compact polynomially convex set, and
  {forward}`TauCeti.IsPolynomiallyConvex.exists_subset_interior_polynomialPolyhedron`: such a set
  lies in the interior of a polynomial polyhedron inside any given open neighbourhood.
* {forward}`TauCeti.IsPolynomiallyConvex.exists_polynomialPolyhedron_subset_of_nonempty`: for
  nonempty $`K`, the polynomial polyhedron neighbourhoods can be cut out by nonconstant polynomials.
* {forward}`TauCeti.interior_setOfPred_norm_eval_le`: the interior of $`\{|p| \le c\}` is
  $`\{|p| < c\}` for a nonconstant polynomial $`p`.
* {forward}`TauCeti.isPolynomiallyConvex_range_const` and
  {forward}`TauCeti.polynomialHull_image_const_of_not_isBounded`: the diagonal
  $`\{(z)_{i \in \iota} : z \in \mathbb{C}\}` (the range of {name}`Function.const`) is
  polynomially convex and equals the polynomial hull of its part
  $`\{(z)_{i \in \iota} : z \in K\}` for every unbounded $`K \subseteq \mathbb{C}` (in
  particular, all of $`\iota \to \mathbb{C}` for {forward_lean}`[Subsingleton ι]` and the real axis,
  {forward}`TauCeti.polynomialHull_image_const_range_ofReal`).

## References

* L. Hörmander, _An introduction to complex analysis in several variables_, 3rd ed.,
  North-Holland, 1990, §2.7.
* E. L. Stout, _Polynomial convexity_, Progress in Mathematics 261, Birkhäuser, 2007, Chapter 1.
-/

public section

open Filter MvPolynomial Metric Set Topology

namespace TauCeti

variable {ι : Type*}

/-- The polynomial hull of a set $`K \subseteq \mathbb{C}^n`: the points $`z` such that
$`|p(z)| \le c` for every polynomial $`p` and every bound $`c` with $`|p| \le c` on $`K`
({forward}`TauCeti.mem_polynomialHull_iff`). For compact $`K` these are the points with
$`|p(z)| \le \max_K |p|` for every polynomial $`p`. It is the closure operator {name}`extentClosure`
of the relation $`|p(z)| \le c` between points $`z` and pairs $`(p, c)`. -/
def polynomialHull : ClosureOperator (Set (ι → ℂ)) :=
  extentClosure fun z (pc : MvPolynomial ι ℂ × ℝ) ↦ ‖eval z pc.1‖ ≤ pc.2

/-- A set $`K \subseteq \mathbb{C}^n` is polynomially convex if it contains its polynomial hull. For
compact {lean}`K` this is the standard notion; for unbounded {lean}`K` it is stricter than the
convention that the hull of every compact subset of {lean}`K` stays in {lean}`K` (for instance,
$`\mathbb{R}^n` with $`n \ge 1` is not polynomially convex in this sense, since only constant
polynomials are bounded on it). -/
def IsPolynomiallyConvex (K : Set (ι → ℂ)) : Prop :=
  polynomialHull K ⊆ K

variable {K L : Set (ι → ℂ)} {z : ι → ℂ}

theorem isPolynomiallyConvex_iff : IsPolynomiallyConvex K ↔ polynomialHull K ⊆ K :=
  Iff.rfl

theorem mem_polynomialHull_iff :
    z ∈ polynomialHull K ↔
      ∀ (p : MvPolynomial ι ℂ) (c : ℝ), (∀ w ∈ K, ‖eval w p‖ ≤ c) → ‖eval z p‖ ≤ c := by
  simp [polynomialHull, mem_lowerPolar_iff, mem_upperPolar_iff, Prod.forall]

@[simp]
theorem polynomialHull_empty : polynomialHull (∅ : Set (ι → ℂ)) = ∅ :=
  eq_empty_of_forall_notMem fun z hz ↦
    (mem_polynomialHull_iff.1 hz 1 0 (by simp)).not_gt (by simp)

/-- The polynomial hull of any set is closed. -/
theorem isClosed_polynomialHull (K : Set (ι → ℂ)) : IsClosed (polynomialHull K) := by
  have : polynomialHull K = ⋂ (p : MvPolynomial ι ℂ) (c : ℝ) (_ : ∀ w ∈ K, ‖eval w p‖ ≤ c),
      {z | ‖eval z p‖ ≤ c} := by
    ext z
    simp [mem_polynomialHull_iff]
  rw [this]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun c ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_eval p).norm continuous_const

/-- A point outside the polynomial hull of {lean}`K` is separated from {lean}`K` by a polynomial:
there is $`p` with $`|p| < 1` on {lean}`K` and $`|p(z)| > 1`. -/
theorem exists_norm_eval_lt_one_lt_of_notMem_polynomialHull (hz : z ∉ polynomialHull K) :
    ∃ p : MvPolynomial ι ℂ, (∀ w ∈ K, ‖eval w p‖ < 1) ∧ 1 < ‖eval z p‖ := by
  simp only [mem_polynomialHull_iff, not_forall, not_le, exists_prop] at hz
  obtain ⟨p, c, hpK, hcz⟩ := hz
  set s := ‖eval z p‖
  rcases (norm_nonneg (eval z p)).eq_or_lt with hs | hs
  · -- `|p(z)| = 0 > c`, so `K` is empty and a constant polynomial separates.
    have hK : ∀ w ∈ K, False := fun w hw ↦
      ((norm_nonneg _).trans (hpK w hw)).not_gt (hs ▸ hcz)
    exact ⟨C 2, fun w hw ↦ (hK w hw).elim, by norm_num⟩
  -- Rescale `p` by `2 / (a + s)`, where `a = max c (s / 2)` satisfies `0 < a < s`.
  set a := max c (s / 2)
  have has : a < s := max_lt hcz (half_lt_self hs)
  have hr : 0 < 2 / (a + s) := by positivity
  have hnorm (w : ι → ℂ) :
      ‖eval w (C ((2 / (a + s) : ℝ) : ℂ) * p)‖ = 2 * ‖eval w p‖ / (a + s) := by
    rw [map_mul, eval_C, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      div_mul_eq_mul_div]
  refine ⟨C ((2 / (a + s) : ℝ) : ℂ) * p, fun w hw ↦ ?_, ?_⟩
  · rw [hnorm, div_lt_one (by positivity)]
    linarith [(hpK w hw).trans (le_max_left c (s / 2))]
  · rw [hnorm, one_lt_div (by positivity)]
    linarith

/-- If a polynomial is strictly smaller in modulus at every point of a compact set {lean}`K` than at
{lean}`z`, then {lean}`z` is not in the polynomial hull of {lean}`K`. -/
theorem _root_.IsCompact.notMem_polynomialHull_of_forall_norm_eval_lt (hK : IsCompact K)
    {p : MvPolynomial ι ℂ} (hp : ∀ w ∈ K, ‖eval w p‖ < ‖eval z p‖) :
    z ∉ polynomialHull K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨w₀, hw₀, hmax⟩ := hK.exists_isMaxOn hne (continuous_eval p).norm.continuousOn
  exact fun hz ↦ (mem_polynomialHull_iff.1 hz p _ fun w hw ↦ hmax hw).not_gt (hp w₀ hw₀)

theorem isPolynomiallyConvex_iff_polynomialHull_eq :
    IsPolynomiallyConvex K ↔ polynomialHull K = K :=
  ⟨fun h ↦ h.antisymm (polynomialHull.le_closure K), fun h ↦ h.subset⟩

theorem isPolynomiallyConvex_polynomialHull (K : Set (ι → ℂ)) :
    IsPolynomiallyConvex (polynomialHull K) :=
  (polynomialHull.idempotent K).subset

/-- A point outside a polynomially convex set {lean}`K` is separated from {lean}`K` by a polynomial
of modulus $`< 1` on {lean}`K` and $`> 1` at the point. -/
theorem IsPolynomiallyConvex.exists_norm_eval_lt_one_lt (hK : IsPolynomiallyConvex K)
    (hz : z ∉ K) : ∃ p : MvPolynomial ι ℂ, (∀ w ∈ K, ‖eval w p‖ < 1) ∧ 1 < ‖eval z p‖ :=
  exists_norm_eval_lt_one_lt_of_notMem_polynomialHull fun h ↦
    hz (isPolynomiallyConvex_iff.1 hK h)

/-- A set {lean}`K` is polynomially convex if and only if every point outside {lean}`K` is separated
from {lean}`K` by a polynomial of modulus $`< 1` on {lean}`K` and $`> 1` at the point. -/
theorem isPolynomiallyConvex_iff_forall_notMem_exists_norm_eval_lt_one_lt :
    IsPolynomiallyConvex K ↔
      ∀ z ∉ K, ∃ p : MvPolynomial ι ℂ, (∀ w ∈ K, ‖eval w p‖ < 1) ∧ 1 < ‖eval z p‖ := by
  refine ⟨fun hK _ hz ↦ hK.exists_norm_eval_lt_one_lt hz, fun h ↦ ?_⟩
  refine isPolynomiallyConvex_iff.2 fun z hz ↦ by_contra fun hzK ↦ ?_
  obtain ⟨p, hpK, hpz⟩ := h z hzK
  exact (mem_polynomialHull_iff.1 hz p 1 fun w hw ↦ (hpK w hw).le).not_gt hpz

theorem isPolynomiallyConvex_empty : IsPolynomiallyConvex (∅ : Set (ι → ℂ)) := by
  simp [isPolynomiallyConvex_iff]

/-- An intersection of polynomially convex sets is polynomially convex. -/
theorem isPolynomiallyConvex_iInter {κ : Sort*} {K : κ → Set (ι → ℂ)}
    (hK : ∀ k, IsPolynomiallyConvex (K k)) : IsPolynomiallyConvex (⋂ k, K k) :=
  isPolynomiallyConvex_iff.2 fun _ hz ↦ mem_iInter.2 fun k ↦
    isPolynomiallyConvex_iff.1 (hK k) (polynomialHull.monotone (iInter_subset K k) hz)

/-- The intersection of two polynomially convex sets is polynomially convex. -/
theorem IsPolynomiallyConvex.inter (hK : IsPolynomiallyConvex K) (hL : IsPolynomiallyConvex L) :
    IsPolynomiallyConvex (K ∩ L) :=
  isPolynomiallyConvex_iff.2 fun _ hz ↦
    ⟨isPolynomiallyConvex_iff.1 hK (polynomialHull.monotone inter_subset_left hz),
      isPolynomiallyConvex_iff.1 hL (polynomialHull.monotone inter_subset_right hz)⟩

/-- A sublevel set $`\{w \mid |p(w)| \le c\}` of the modulus of a polynomial is polynomially convex.
-/
theorem isPolynomiallyConvex_setOfPred_norm_eval_le (p : MvPolynomial ι ℂ) (c : ℝ) :
    IsPolynomiallyConvex {w | ‖eval w p‖ ≤ c} :=
  isPolynomiallyConvex_iff.2 fun _ hz ↦ mem_polynomialHull_iff.1 hz p c fun _ hw ↦ hw

/-- The interior of a sublevel set $`\{w \mid |p(w)| \le c\}` of the modulus of a nonconstant
polynomial {lean}`p` is the strict sublevel set $`\{w \mid |p(w)| < c\}`. -/
theorem interior_setOfPred_norm_eval_le [Finite ι] {p : MvPolynomial ι ℂ} (hp : p.totalDegree ≠ 0)
    (c : ℝ) : interior {w | ‖eval w p‖ ≤ c} = {w | ‖eval w p‖ < c} := by
  cases nonempty_fintype ι
  refine subset_antisymm (fun z hz ↦ ?_) <|
    interior_maximal (ofPred_subset_ofPred.2 fun _ hw ↦ hw.le) <|
      isOpen_lt (continuous_eval p).norm continuous_const
  have hzle : ‖eval z p‖ ≤ c := interior_subset hz
  refine hzle.lt_of_ne fun hzc ↦ hp ?_
  -- At a point of the interior where `|p| = c`, the modulus `|p|` has a local maximum, so by the
  -- maximum modulus principle `p` is constant near that point, hence a constant polynomial.
  have hmax : IsLocalMax (norm ∘ fun w ↦ eval w p) z :=
    eventually_of_mem (mem_interior_iff_mem_nhds.1 hz) fun w hw ↦
      (hw : ‖eval w p‖ ≤ c).trans hzc.ge
  have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun w ↦ eval w p) w :=
    Eventually.of_forall fun w ↦ (AnalyticOnNhd.eval_mvPolynomial p w trivial).differentiableAt
  rw [eq_C_of_eventually_eval_eq (Complex.eventually_eq_of_isLocalMax_norm hd hmax),
    totalDegree_C]

/-- Closed balls of $`\mathbb{C}^n` for the sup norm, that is, closed polydiscs, are polynomially
convex. -/
theorem isPolynomiallyConvex_closedBall [Fintype ι] (x : ι → ℂ) (r : ℝ) :
    IsPolynomiallyConvex (closedBall x r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [closedBall_eq_empty.2 hr]
    exact isPolynomiallyConvex_empty
  have : closedBall x r = ⋂ i, {w | ‖eval w (X i - C (x i))‖ ≤ r} := by
    ext w
    simp [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hr]
  rw [this]
  exact isPolynomiallyConvex_iInter fun i ↦ isPolynomiallyConvex_setOfPred_norm_eval_le _ r

/-- The value of $`\sum_i (X_i - \operatorname{Re} z_i)^2` at a real point {lean}`w` is the real
number $`\sum_i (\operatorname{Re} w_i - \operatorname{Re} z_i)^2`. -/
private theorem eval_sum_sq_sub_re_of_forall_im_eq_zero [Fintype ι] (z : ι → ℂ) {w : ι → ℂ}
    (hw : ∀ i, (w i).im = 0) :
    eval w (∑ i, (X i - C ((z i).re : ℂ)) ^ 2) = ((∑ i, ((w i).re - (z i).re) ^ 2 : ℝ) : ℂ) := by
  simp only [map_sum, map_pow, map_sub, eval_X, eval_C, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_sub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.re_add_im (w i), hw i]
  simp

/-- The value of $`\sum_i (X_i - \operatorname{Re} z_i)^2` at {lean}`z` itself is the real number
$`-\sum_i (\operatorname{Im} z_i)^2`. -/
private theorem eval_sum_sq_sub_re_self [Fintype ι] (z : ι → ℂ) :
    eval z (∑ i, (X i - C ((z i).re : ℂ)) ^ 2) = ((-∑ i, (z i).im ^ 2 : ℝ) : ℂ) := by
  simp only [map_sum, map_pow, map_sub, eval_X, eval_C, Complex.ofReal_neg, Complex.ofReal_sum,
    Complex.ofReal_pow, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply Complex.ext <;> simp [sq]

/-- Every compact subset of the real locus $`\mathbb{R}^n \subseteq \mathbb{C}^n` is polynomially
convex. -/
theorem _root_.IsCompact.isPolynomiallyConvex_of_forall_im_eq_zero [Finite ι]
    (hK : IsCompact K) (hreal : ∀ w ∈ K, ∀ i, (w i).im = 0) : IsPolynomiallyConvex K := by
  have := Fintype.ofFinite ι
  refine isPolynomiallyConvex_iff.2 fun z hz ↦ ?_
  by_contra hzK
  -- `f w = ∑ᵢ (Re wᵢ - Re zᵢ)²` is bounded on `K`; choose `ε > 0` with `ε f < 1` on `K`.
  set f : (ι → ℂ) → ℝ := fun w ↦ ∑ i, ((w i).re - (z i).re) ^ 2
  have hf : Continuous f := by fun_prop
  obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
  set ε : ℝ := (|M| + 1)⁻¹
  have hε : 0 < ε := by positivity
  have hεf : ∀ w ∈ K, ε * f w < 1 := fun w hw ↦ by
    have : f w ≤ |M| := (hM (mem_image_of_mem f hw)).trans (le_abs_self M)
    calc ε * f w ≤ ε * |M| := mul_le_mul_of_nonneg_left this hε.le
      _ < ε * (|M| + 1) := by gcongr; linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  set g : ℝ := ∑ i, (z i).im ^ 2
  have hg : 0 ≤ g := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set p : MvPolynomial ι ℂ := 1 - C (ε : ℂ) * ∑ i, (X i - C ((z i).re : ℂ)) ^ 2
  refine hK.notMem_polynomialHull_of_forall_norm_eval_lt (p := p) (fun w hw ↦ ?_) hz
  have hfw : 0 ≤ f w := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpz : eval z p = ((1 + ε * g : ℝ) : ℂ) := by
    simp only [p, map_sub, map_one, map_mul, eval_C, eval_sum_sq_sub_re_self]
    push_cast [g]
    ring
  have hpw : eval w p = ((1 - ε * f w : ℝ) : ℂ) := by
    simp only [p, map_sub, map_one, map_mul, eval_C,
      eval_sum_sq_sub_re_of_forall_im_eq_zero z (hreal w hw)]
    push_cast [f]
    ring
  rw [hpz, hpw, Complex.norm_of_nonneg (by linarith [hεf w hw]),
    Complex.norm_of_nonneg (by positivity)]
  -- `1 - ε f w ≤ 1 ≤ 1 + ε g`, and equality throughout would force `w = z`.
  by_contra hle
  have hfw0 : f w = 0 := by nlinarith
  have hg0 : g = 0 := by nlinarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hfw0 hg0
  refine hzK ((funext fun i ↦ Complex.ext ?_ ?_ : w = z) ▸ hw)
  · simpa [sub_eq_zero] using hfw0 i (Finset.mem_univ i)
  · simpa [hreal w hw i, eq_comm] using hg0 i (Finset.mem_univ i)

section polynomialPolyhedron

variable [Fintype ι]

/-- The polynomial polyhedron
$`\operatorname{closedBall}(0, R) \cap \bigcap_{p \in s} \{|p| \le 1\}` cut out of the closed
polydisc of radius {lean}`R` by a finite set {lean}`s` of polynomials. -/
noncomputable def polynomialPolyhedron (R : ℝ) (s : Finset (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
  closedBall 0 R ∩ ⋂ p ∈ s, {w | ‖eval w p‖ ≤ 1}

variable {R : ℝ} {s : Finset (MvPolynomial ι ℂ)} {w : ι → ℂ}

@[simp]
theorem mem_polynomialPolyhedron_iff :
    w ∈ polynomialPolyhedron R s ↔ ‖w‖ ≤ R ∧ ∀ p ∈ s, ‖eval w p‖ ≤ 1 := by
  simp [polynomialPolyhedron]

theorem isClosed_polynomialPolyhedron (R : ℝ) (s : Finset (MvPolynomial ι ℂ)) :
    IsClosed (polynomialPolyhedron R s) :=
  isClosed_closedBall.inter <| isClosed_biInter fun p _ ↦
    isClosed_le (continuous_eval p).norm continuous_const

theorem isCompact_polynomialPolyhedron (R : ℝ) (s : Finset (MvPolynomial ι ℂ)) :
    IsCompact (polynomialPolyhedron R s) :=
  (isCompact_closedBall 0 R).inter_right <| isClosed_biInter fun p _ ↦
    isClosed_le (continuous_eval p).norm continuous_const

/-- The open set $`\operatorname{ball}(0, R) \cap \bigcap_{p \in s} \{|p| < 1\}` lies in the
interior of the polynomial polyhedron {lean}`polynomialPolyhedron R s`. -/
theorem ball_inter_biInter_subset_interior_polynomialPolyhedron (R : ℝ)
    (s : Finset (MvPolynomial ι ℂ)) :
    ball 0 R ∩ ⋂ p ∈ s, {w | ‖eval w p‖ < 1} ⊆ interior (polynomialPolyhedron R s) :=
  interior_maximal
    (inter_subset_inter ball_subset_closedBall <| biInter_mono subset_rfl fun _ _ ↦
      ofPred_subset_ofPred.2 fun _ hw ↦ hw.le)
    (isOpen_ball.inter <| isOpen_biInter_finset fun p _ ↦
      isOpen_lt (continuous_eval p).norm continuous_const)

/-- Polynomial polyhedra are polynomially convex. -/
theorem isPolynomiallyConvex_polynomialPolyhedron (R : ℝ) (s : Finset (MvPolynomial ι ℂ)) :
    IsPolynomiallyConvex (polynomialPolyhedron R s) :=
  (isPolynomiallyConvex_closedBall 0 R).inter <| isPolynomiallyConvex_iInter fun p ↦
    isPolynomiallyConvex_iInter fun _ ↦ isPolynomiallyConvex_setOfPred_norm_eval_le p 1

/-- The interior of a polynomial polyhedron
$`\operatorname{closedBall}(0, R) \cap \bigcap_{p \in s} \{|p| \le 1\}` of nonzero radius whose
defining polynomials are nonconstant is
$`\operatorname{ball}(0, R) \cap \bigcap_{p \in s} \{|p| < 1\}`. -/
theorem interior_polynomialPolyhedron (hR : R ≠ 0) (hs : ∀ p ∈ s, p.totalDegree ≠ 0) :
    interior (polynomialPolyhedron R s) = ball 0 R ∩ ⋂ p ∈ s, {w | ‖eval w p‖ < 1} := by
  rw [polynomialPolyhedron, interior_inter, interior_closedBall _ hR, Finset.interior_iInter]
  exact congrArg _ <| iInter₂_congr fun p hp ↦ interior_setOfPred_norm_eval_le (hs p hp) 1

end polynomialPolyhedron

/-- *Polynomial polyhedron neighbourhoods.* A compact polynomially convex set
$`K \subseteq \mathbb{C}^n` with an open neighbourhood {lean}`U` has a polynomial polyhedron
neighbourhood $`P = \operatorname{closedBall}(0, R) \cap \bigcap_{p \in s} \{|p| \le 1\}` inside
{lean}`U`, for a radius $`R > 0` and a finite set $`s` of polynomials, such that {lean}`K` lies in
the open subset $`\operatorname{ball}(0, R) \cap \bigcap_{p \in s} \{|p| < 1\}` of $`P`. The set
$`P` is compact ({name}`TauCeti.isCompact_polynomialPolyhedron`) and polynomially convex
({name}`TauCeti.isPolynomiallyConvex_polynomialPolyhedron`). -/
theorem IsPolynomiallyConvex.exists_polynomialPolyhedron_subset [Fintype ι]
    (hKc : IsPolynomiallyConvex K) (hK : IsCompact K) {U : Set (ι → ℂ)} (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ (R : ℝ) (s : Finset (MvPolynomial ι ℂ)), 0 < R ∧
      K ⊆ ball 0 R ∩ ⋂ p ∈ s, {w | ‖eval w p‖ < 1} ∧ polynomialPolyhedron R s ⊆ U := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball 0
  set R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  -- The points of the compact set `closedBall 0 R \ U` are separated from `K` by polynomials
  -- of modulus `< 1` on `K`; finitely many of these separators cover it.
  set S := {p : MvPolynomial ι ℂ // ∀ w ∈ K, ‖eval w p‖ < 1}
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ι → ℂ) R).diff hU |>.elim_finite_subcover
    (fun p : S ↦ {w | 1 < ‖eval w p.val‖})
    (fun p ↦ isOpen_lt continuous_const (continuous_eval p.val).norm)
    (fun ζ hζ ↦ by
      obtain ⟨p, hpK, hpζ⟩ := hKc.exists_norm_eval_lt_one_lt fun h ↦ hζ.2 (hKU h)
      exact mem_iUnion.2 ⟨⟨p, hpK⟩, hpζ⟩)
  refine ⟨R, t.map (Function.Embedding.subtype _), hR, fun w hw ↦ ⟨?_, ?_⟩, ?_⟩
  · exact ball_subset_ball (le_max_left _ _) (hR₀ hw)
  · simp only [Finset.mem_map, Function.Embedding.coe_subtype, mem_iInter]
    rintro _ ⟨p, -, rfl⟩
    exact p.property w hw
  · rintro w ⟨hwR, hws⟩
    by_contra hwU
    obtain ⟨p, hpt, hpw⟩ := mem_iUnion₂.1 (ht ⟨hwR, hwU⟩)
    have hpw' := mem_iInter₂.1 hws p.val (Finset.mem_map_of_mem _ hpt)
    simp only [mem_ofPred_eq] at hpw hpw'
    linarith

/-- A compact polynomially convex set $`K \subseteq \mathbb{C}^n` lies in the interior of a
polynomial polyhedron contained in any given open neighbourhood {lean}`U` of {lean}`K`. -/
theorem IsPolynomiallyConvex.exists_subset_interior_polynomialPolyhedron [Fintype ι]
    (hKc : IsPolynomiallyConvex K) (hK : IsCompact K) {U : Set (ι → ℂ)} (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ (R : ℝ) (s : Finset (MvPolynomial ι ℂ)), 0 < R ∧
      K ⊆ interior (polynomialPolyhedron R s) ∧ polynomialPolyhedron R s ⊆ U := by
  obtain ⟨R, s, hR, hKs, hsU⟩ := hKc.exists_polynomialPolyhedron_subset hK hU hKU
  exact ⟨R, s, hR, hKs.trans (ball_inter_biInter_subset_interior_polynomialPolyhedron R s), hsU⟩

/-- *Polynomial polyhedron neighbourhoods with nonconstant polynomials.* A nonempty compact
polynomially convex set $`K \subseteq \mathbb{C}^n` with an open neighbourhood {lean}`U` has a
polynomial polyhedron neighbourhood
$`P = \operatorname{closedBall}(0, R) \cap \bigcap_{p \in s} \{|p| \le 1\}` inside {lean}`U`, for a
radius $`R > 0` and a finite set $`s` of nonconstant polynomials, such that {lean}`K` lies in the
open subset $`\operatorname{ball}(0, R) \cap \bigcap_{p \in s} \{|p| < 1\}` of $`P`; this open
subset is the interior of $`P` ({name}`TauCeti.interior_polynomialPolyhedron`). -/
theorem IsPolynomiallyConvex.exists_polynomialPolyhedron_subset_of_nonempty [Fintype ι]
    (hKc : IsPolynomiallyConvex K) (hK : IsCompact K) (hKne : K.Nonempty) {U : Set (ι → ℂ)}
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (R : ℝ) (s : Finset (MvPolynomial ι ℂ)), 0 < R ∧ (∀ p ∈ s, p.totalDegree ≠ 0) ∧
      K ⊆ ball 0 R ∩ ⋂ p ∈ s, {w | ‖eval w p‖ < 1} ∧ polynomialPolyhedron R s ⊆ U := by
  obtain ⟨R, s, hR, hKs, hsU⟩ := hKc.exists_polynomialPolyhedron_subset hK hU hKU
  obtain ⟨k, hk⟩ := hKne
  -- A constant polynomial of `s` has modulus `< 1` at `k ∈ K`, hence everywhere, so removing the
  -- constant polynomials from `s` changes neither the polyhedron nor its strict part.
  refine ⟨R, s.filter (·.totalDegree ≠ 0), hR, fun p hp ↦ (Finset.mem_filter.1 hp).2,
    fun w hw ↦ ⟨(hKs hw).1, mem_iInter₂.2 fun p hp ↦
      mem_iInter₂.1 (hKs hw).2 p (Finset.mem_filter.1 hp).1⟩, fun w hw ↦ hsU ?_⟩
  rw [mem_polynomialPolyhedron_iff] at hw ⊢
  refine ⟨hw.1, fun p hp ↦ ?_⟩
  by_cases hpd : p.totalDegree = 0
  · have hpk : ‖eval k p‖ < 1 := mem_iInter₂.1 (hKs hk).2 p hp
    rw [totalDegree_eq_zero_iff_eq_C.1 hpd, eval_C] at hpk ⊢
    exact hpk.le
  · exact hw.2 p (Finset.mem_filter.2 ⟨hp, hpd⟩)

/-- For any index type {lean}`ι`, the diagonal {lean}`Set.range (Function.const ι : ℂ → ι → ℂ)` is
polynomially convex. -/
theorem isPolynomiallyConvex_range_const :
    IsPolynomiallyConvex (range (Function.const ι : ℂ → ι → ℂ)) := by
  intro u hu
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  · refine ⟨u i₀, funext fun i ↦ ?_⟩
    have h0 : ‖eval u (X i - X i₀)‖ ≤ 0 :=
      mem_polynomialHull_iff.mp hu _ 0 (by rintro _ ⟨_, rfl⟩; simp)
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h0))).symm

/-- For any index type {lean}`ι` and any $`K \subseteq \mathbb{C}`, the polynomial hull of the
diagonal image {lean}`Function.const ι '' K` lies in the diagonal
{lean}`Set.range (Function.const ι : ℂ → ι → ℂ)`. -/
theorem polynomialHull_image_const_subset_range (K : Set ℂ) :
    polynomialHull (Function.const ι '' K) ⊆ range (Function.const ι) :=
  (polynomialHull.monotone (image_subset_range _ K)).trans isPolynomiallyConvex_range_const

/-- For any index type {lean}`ι` and any unbounded $`K \subseteq \mathbb{C}`, the polynomial hull of
the diagonal image {lean}`Function.const ι '' K` is the entire diagonal
{lean}`Set.range (Function.const ι : ℂ → ι → ℂ)`.
-/
theorem polynomialHull_image_const_of_not_isBounded {K : Set ℂ} (hK : ¬ Bornology.IsBounded K) :
    polynomialHull (Function.const ι '' K) = range (Function.const ι) := by
  refine (polynomialHull_image_const_subset_range K).antisymm ?_
  rintro _ ⟨w₀, rfl⟩
  rw [mem_polynomialHull_iff]
  intro p c hc
  rw [← MvPolynomial.eval_aeval_const_X]
  set q : Polynomial ℂ := aeval (Function.const ι Polynomial.X) p
  have hq_le : ∀ w ∈ K, ‖q.eval w‖ ≤ c := fun w hw ↦ by
    simpa only [q, MvPolynomial.eval_aeval_const_X] using hc _ (mem_image_of_mem _ hw)
  have hdeg : q.degree ≤ 0 := by
    by_contra hlt
    rw [not_le] at hlt
    have htend : Tendsto (fun w : ℂ ↦ ‖q.eval w‖) (Bornology.cobounded ℂ) atTop :=
      q.tendsto_norm_atTop hlt tendsto_norm_cobounded_atTop
    have hbd : Bornology.IsBounded {w : ℂ | ‖q.eval w‖ ≤ c} := by
      rw [← compl_compl {w : ℂ | ‖q.eval w‖ ≤ c}, Bornology.isBounded_compl_iff]
      filter_upwards [htend.eventually_gt_atTop c] with w hw
      exact not_le.mpr hw
    exact hK (hbd.subset hq_le)
  obtain ⟨w₁, hw₁⟩ := Bornology.nonempty_of_not_isBounded hK
  rw [Polynomial.eq_C_of_degree_le_zero hdeg] at hq_le ⊢
  simpa using hq_le w₁ hw₁

/-- For a subsingleton index type {lean}`ι` (such as {lean}`Fin 1`) and any unbounded
$`K \subseteq \mathbb{C}`, the polynomial hull of {lean}`Function.const ι '' K` is all of
$`\iota \to \mathbb{C}`. -/
theorem polynomialHull_image_const_eq_univ_of_not_isBounded [Subsingleton ι] {K : Set ℂ}
    (hK : ¬ Bornology.IsBounded K) :
    polynomialHull (Function.const ι '' K) = univ := by
  rw [polynomialHull_image_const_of_not_isBounded hK, eq_univ_iff_forall]
  intro u
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  · exact ⟨u i₀, funext fun i ↦ congrArg u (Subsingleton.elim i₀ i)⟩

/-- For a subsingleton index type {lean}`ι` (such as {lean}`Fin 1`), the polynomial hull of the real
axis {lean}`Function.const ι '' range Complex.ofReal` is all of $`\iota \to \mathbb{C}`. -/
@[simp]
theorem polynomialHull_image_const_range_ofReal [Subsingleton ι] :
    polynomialHull (Function.const ι '' range Complex.ofReal) = univ := by
  refine polynomialHull_image_const_eq_univ_of_not_isBounded fun hbd ↦ ?_
  obtain ⟨r, hr⟩ := hbd.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hle : (n : ℝ) ≤ r := by
    simpa [mem_closedBall_zero_iff] using hr ⟨(n : ℝ), rfl⟩
  exact hn.not_ge hle

end TauCeti
