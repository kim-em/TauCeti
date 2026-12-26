/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.LittlewoodOfford.Concentration
public import TauCeti.Probability.RandomMatrix.LeastSingularValue.Net
public import TauCeti.Probability.RandomMatrix.LeastSingularValue.PoorVectors
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Independence.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Poor and rich vectors for a deterministic matrix plus a matrix with i.i.d. rows

Let $`M` be a deterministic complex $`N \times N` matrix and $`X` a random matrix with independent
rows, each of which has independent entries of law $`\nu`. Along a weight vector $`u`, the scalar
product of a row of $`M + X` with $`u` is a deterministic shift of the random walk $`\sum_j u_j x_j`
with steps of law $`\nu`. So its probability of lying in a closed disc of radius $`r` is at most the
small ball probability $`p_{r,\nu}(u) = \sup_z P(|\sum_j u_j x_j - z| \le r)` of Tao and Vu.

Tao and Vu bound the least singular value of $`M + X` from below by splitting the unit sphere
into _poor_ vectors $`v`, whose small ball probability is below a threshold $`q`, and _rich_
vectors. This file states both halves of that split in terms of $`p_{r,\nu}`:

* poor vectors: $`\|(M + X) v\| < t` for some unit vector $`v` with
  $`p_{2 \sqrt{N} t, \nu}(v) \le q` has probability at most $`N q`;
* rich vectors: if every vector of a set $`S` has $`p_{r,\nu}(v) \le q` and $`S` has a finite
  $`\beta`-net $`V` in the sup norm, and the entries are bounded by $`T`, then
  $`\|(M + X) v\| \le t` for some $`v \in S` has probability at most
  $`P(\|M + X\| > L) + \#V \, C(N, N - k) \, q^{N - k}`, provided $`0 \le s`, $`s + T N \beta \le r`
  and $`(t + L \sqrt{N} \beta)^2 \le (k + 1) s^2`.

The inverse Littlewood–Offord theorem of Tao and Vu supplies the sup-norm net of the vectors
whose small ball probabilities lie in a fixed range, which is how the second bound is used.

Tao and Vu's proof of the least singular value bound then sorts the rich vectors, those with
$`q_0 < p_{r 0,\nu}(v)`, along increasing radii $`r 0 \le r 1 \le \cdots \le r J`. If
$`1 \le c^J q_0`, the small ball probability of a rich vector grows by at most the factor $`c` from
some radius $`r(j)` to the next, since it cannot exceed $`1`, and $`p_{r j,\nu}(v)` lies in one of
the level intervals $`[p(k + 1), p(k)]` of a grid with $`p 0 \ge 1` and $`p K \le q_0`. On each such
class the second bound applies with $`q = \min(c \, p(k), d)`, where $`d` bounds $`p_{r J,\nu}` on
the unit sphere. This gives, for any finite sets $`V(j, k)` containing a point within sup distance
$`r(j)` of each unit vector $`v` with $`p (k + 1) \le p_{r j,\nu}(v)`:

* rich vectors: $`\|(M + X) v\| \le t` for some rich unit vector $`v` has probability at most the
  sum over $`j < J` and $`k < K` of
  $`P(\|M + X\| > L) + \#V(j, k) \, C(N, N - m) \min(c \, p(k), d)^{N - m}`, provided $`0 \le s j`,
  $`s j + T N r j \le r (j + 1)` and $`(t + L \sqrt{N} r j)^2 \le (m + 1) s j^2`;
* least singular value: if $`2 \sqrt{N} t \le r 0`, the least singular value of $`M + X` is less
  than $`t` with probability at most $`N q_0` plus the same sum.

When the radii are positive, finite sets $`V(j, k)` with this covering property exist because the
unit sphere is compact. For entries with controlled second moment, Tao and Vu's inverse
Littlewood–Offord theorem gives such sets of size at most
$`N^{(\varepsilon - 1/2) N} p (k + 1)^{-N}` plus a subexponential term, and their crude
second-moment bound gives some $`d < 1` once $`r(J)` is small.

## Main results

* {forward}`ProbabilityTheory.iIndepFun.measure_exists_norm_toEuclideanLin_add_lt_le`: the
  probability that $`\|(M + X) v\| < t` for some unit vector $`v` with
  $`p_{2 \sqrt{N} t, \nu}(v) \le q` is at most $`N q`.
* {forward}`ProbabilityTheory.iIndepFun.measure_exists_mem_norm_toEuclideanLin_add_le_le`: if every
  $`v \in S` has $`p_{r,\nu}(v) \le q`, every point of $`S` is within sup distance $`\beta` of the
  finite set $`V`, the entries are bounded by $`T`, $`0 \le s`, $`s + T N \beta \le r` and
  $`(t + L \sqrt{N} \beta)^2 \le (k + 1) s^2`, then the probability that $`\|(M + X) v\| \le t` for
  some $`v \in S` is at most $`P(\|M + X\| > L) + \#V \, C(N, N - k) \, q^{N - k}`, where
  $`\|M + X\|` is the Euclidean operator norm.
* {forward}`ProbabilityTheory.iIndepFun.measure_exists_lt_smallBallProb_norm_toEuclideanLin_add_le_le`:
  the probability that $`\|(M + X) v\| \le t` for some unit vector $`v` with $`q_0 < p_{r 0,\nu}(v)`
  is at most
  $`\sum_{j < J} \sum_{k < K} \left(P(\|M + X\| > L) + \#V(j, k) \, C(N, N - m) \min(c \, p(k), d)^{N - m}\right)`.
* {forward}`ProbabilityTheory.iIndepFun.measure_minimalStretch_toEuclideanLin_add_lt_le`: if
  $`2 \sqrt{N} t \le r 0`, the least singular value of $`M + X` is less than $`t` with probability
  at most
  $`N q_0 + \sum_{j < J} \sum_{k < K} \left(P(\|M + X\| > L) + \#V(j, k) \, C(N, N - m) \min(c \, p(k), d)^{N - m}\right)`.

## Implementation notes

Both bounds specialise the matrix statements
{name}`ProbabilityTheory.iIndepFun.measure_exists_mem_norm_toEuclideanLin_lt_le` (poor vectors) and
{name}`ProbabilityTheory.iIndepFun.measure_exists_mem_norm_toEuclideanLin_le_le` (Euclidean nets) to
the rows of $`M + X`, which are independent by {name}`ProbabilityTheory.iIndepFun.row_add`; a single
row is handled by {name}`ProbabilityTheory.HasLaw.measure_norm_add_dotProduct_le_le_smallBallProb`.
For the net bound, only the points of $`V` within sup distance $`\beta` of $`S` are used: such a
point $`u` is close to some $`v \in S`, the walks along $`u` and $`v` differ by at most
$`T \sum_j |u_j - v_j| \le T N \beta`, and so $`p_{s,\nu}(u) \le p_{r,\nu}(v) \le q`.

For the rich vectors, if $`p_{r (j + 1),\nu}(v) > c p_{r j,\nu}(v)` for every $`j < J`, then
$`1 \le c^J q_0 < c^J p_{r 0,\nu}(v) \le p_{r J,\nu}(v) \le 1`, which is absurd. The level $`k` is
the first index with $`p (k + 1) \le p_{r j,\nu}(v)`. A least singular value below $`t` is attained
at a unit vector, which is either poor at radius $`2 \sqrt{N} t` or rich.

## References

* T. Tao and V. Vu, _Random matrices: the circular law_, Commun. Contemp. Math. 10 (2008),
  261–307, Lemmas 11.3 and 11.4 and the proof of Theorem 11.1, https://arxiv.org/abs/0708.2895.
-/

public section

open MeasureTheory Matrix Metric Set TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {Ω n : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure ℂ}
  {X : Ω → Matrix n n ℂ} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The scalar product of row {lean}`i` of $`M + X` with {lean}`u` is that of row {lean}`i` of
{lean}`M`, a constant, plus that of row {lean}`i` of {lean}`X`, so it lies in the closed disc of
radius {lean}`s` about $`0` with probability at most $`p_{s,\nu}(u)`. -/
private theorem measure_norm_add_row_dotProduct_le_le {i : n}
    (hX : HasLaw (fun ω ↦ (X ω).row i) (Measure.pi fun _ : n ↦ ν) P) (M : Matrix n n ℂ)
    (u : n → ℂ) (s : ℝ) :
    P {ω | ‖(M + X ω) i ⬝ᵥ u‖ ≤ s} ≤ smallBallProb ν u s := by
  have h (ω : Ω) : (M + X ω) i ⬝ᵥ u = M.row i ⬝ᵥ u + (X ω).row i ⬝ᵥ u := by
    rw [← row_apply' (M + X ω) i, row_add, Pi.add_apply, add_dotProduct]
  simpa only [h] using hX.measure_norm_add_dotProduct_le_le_smallBallProb (M.row i ⬝ᵥ u) u s

/-- *Poor vectors are negligible* (Tao–Vu). Let {lean}`M` be a deterministic $`N \times N` matrix
and {lean}`X` a random matrix with independent rows, each with independent entries of law {lean}`ν`.
Then the probability that $`\|(M + X) v\| < t` for some unit vector $`v` whose small ball
probability $`p_{2 \sqrt{N} t, \nu}(v)` is at most {lean}`q` is at most $`N q`. -/
theorem iIndepFun.measure_exists_norm_toEuclideanLin_add_lt_le
    (hind : iIndepFun (fun i ω ↦ (X ω).row i) P)
    (hX : ∀ i, HasLaw (fun ω ↦ (X ω).row i) (Measure.pi fun _ : n ↦ ν) P) (M : Matrix n n ℂ)
    (t : ℝ) (q : ℝ≥0∞) :
    P {ω | ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧
        smallBallProb ν v (2 * √(Fintype.card n) * t) ≤ q ∧
        ‖toEuclideanLin (M + X ω) v‖ < t} ≤ Fintype.card n * q := by
  have hA : AEMeasurable (fun ω ↦ M + X ω) P :=
    (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable).const_add M
  set S := {v : EuclideanSpace ℂ n | ‖v‖ = 1 ∧ smallBallProb ν v (2 * √(Fintype.card n) * t) ≤ q}
  calc P {ω | ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧
          smallBallProb ν v (2 * √(Fintype.card n) * t) ≤ q ∧ ‖toEuclideanLin (M + X ω) v‖ < t}
      ≤ P {ω | ∃ v ∈ S, ‖toEuclideanLin (M + X ω) v‖ < t} :=
        measure_mono fun ω ⟨v, hv, hpv, hMv⟩ ↦ ⟨v, ⟨hv, hpv⟩, hMv⟩
    _ ≤ Fintype.card n * q :=
        (hind.row_add M).measure_exists_mem_norm_toEuclideanLin_lt_le hA (S := S)
          (fun v hv ↦ mem_sphere_zero_iff_norm.2 hv.1) fun i u hu ↦ ?_
  refine le_trans (measure_mono fun ω (hω : ‖(M + X ω) i ⬝ᵥ u‖ < _) ↦ ?_)
    ((measure_norm_add_row_dotProduct_le_le (hX i) M u _).trans hu.2)
  exact (hω.le : ‖(M + X ω) i ⬝ᵥ u‖ ≤ _)

/-- *Net bound for vectors with small concentration* (Tao–Vu). Let {lean}`M` be a deterministic
$`N \times N` matrix and {lean}`X` a random matrix with independent rows, each with independent
entries of law {lean}`ν` bounded by {lean}`T`. Let {lean}`S` be a set of vectors whose small ball
probabilities $`p_{r,\nu}(v)` are at most {lean}`q`, and {lean}`V` a finite set containing, for
every $`v \in S`, a point within sup distance {lean}`β` of $`v`. If $`0 \le s`,
$`s + T N \beta \le r` and $`(t + L \sqrt{N} \beta)^2 \le (k + 1) s^2`, then the probability that
$`\|(M + X) v\| \le t` for some $`v \in S` is at most the probability that the Euclidean operator
norm of $`M + X` exceeds {lean}`L`, plus $`\#V \, C(N, N - k) \, q^{N - k}`. -/
theorem iIndepFun.measure_exists_mem_norm_toEuclideanLin_add_le_le [SigmaFinite ν]
    (hind : iIndepFun (fun i ω ↦ (X ω).row i) P)
    (hX : ∀ i, HasLaw (fun ω ↦ (X ω).row i) (Measure.pi fun _ : n ↦ ν) P) {T : ℝ}
    (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ T) (M : Matrix n n ℂ) {S : Set (EuclideanSpace ℂ n)}
    {V : Finset (EuclideanSpace ℂ n)} {β : ℝ≥0} (hV : ∀ v ∈ S, ∃ u ∈ V, ∀ j, ‖v j - u j‖ ≤ β)
    {r s t L : ℝ} {k : ℕ} (hs : 0 ≤ s) (hr : s + T * (Fintype.card n * β) ≤ r)
    (hts : (t + L * (√(Fintype.card n) * β)) ^ 2 ≤ (k + 1) * s ^ 2) {q : ℝ≥0∞}
    (hq : ∀ v ∈ S, smallBallProb ν v r ≤ q) :
    P {ω | ∃ v ∈ S, ‖toEuclideanLin (M + X ω) v‖ ≤ t} ≤ P {ω | L < ‖M + X ω‖} +
      V.card * ((Fintype.card n).choose (Fintype.card n - k) * q ^ (Fintype.card n - k)) := by
  classical
  -- Only the points of `V` within sup distance `β` of `S` are needed.
  set V' := V.filter fun u ↦ ∃ v ∈ S, ∀ j, ‖v j - u j‖ ≤ β
  have hV' : IsCover (NNReal.sqrt (Fintype.card n) * β) S (V' : Set (EuclideanSpace ℂ n)) := by
    refine isCover_iff_subset_iUnion_closedBall.2 fun v hv ↦ ?_
    obtain ⟨u, hu, huv⟩ := hV v hv
    refine mem_iUnion₂.2 ⟨u, Finset.mem_filter.2 ⟨hu, v, hv, huv⟩, ?_⟩
    rw [NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_natCast]
    exact PiLp.preimage_ofLp_closedBall_subset_closedBall u β
      ((dist_pi_le_iff β.coe_nonneg).2 fun j ↦ by simpa [dist_eq_norm] using huv j)
  refine ((hind.row_add M).measure_exists_mem_norm_toEuclideanLin_le_le hV' hs
    (by simpa using hts) (q := q) fun i u hu ↦ ?_).trans ?_
  · obtain ⟨-, v, hv, huv⟩ := Finset.mem_filter.1 hu
    refine (measure_norm_add_row_dotProduct_le_le (hX i) M u s).trans ?_
    -- The zero entry law has a zero product law, since the index type contains `i`.
    rcases eq_or_ne ν 0 with rfl | hν₀
    · refine smallBallProb_le_iff.2 fun z ↦ ?_
      rw [weightedSumLaw_apply _ _ measurableSet_closedBall]
      exact (measure_mono_null (subset_univ _)
        (Measure.pi_eval_preimage_null _ (i := i) (s := univ) (by simp))).trans_le zero_le
    have : (ae ν).NeBot := ae_neBot.2 hν₀
    have hT : 0 ≤ T := (norm_nonneg _).trans hν.exists.choose_spec
    have hδ : T * ∑ j, ‖u j - v j‖ ≤ T * (Fintype.card n * β) := by
      refine mul_le_mul_of_nonneg_left ?_ hT
      calc ∑ j, ‖u j - v j‖ ≤ ∑ _j : n, (β : ℝ) := Finset.sum_le_sum fun j _ ↦
            norm_sub_rev (u j) (v j) ▸ huv j
        _ = Fintype.card n * β := by simp
    calc smallBallProb ν u s ≤ smallBallProb ν v (s + T * (Fintype.card n * β)) :=
          smallBallProb_le_smallBallProb_add ν hν hδ s
      _ ≤ q := (smallBallProb_mono ν v hr).trans (hq v hv)
  · gcongr
    exact Finset.filter_subset _ V

omit [DecidableEq n] in
/-- Pigeonhole over scales and levels. Let the radii $`r(j)` increase, let $`1 \le c^J q_0`, and let
the levels satisfy {lean}`1 ≤ p 0` and {lean}`p K ≤ q₀`. If $`q_0 < p_{r 0,\nu}(v)` for a
probability law {lean}`ν`, then for some $`j < J` the small ball probability grows by at most the
factor {lean}`c` from radius $`r(j)` to radius $`r(j + 1)`, and $`p_{r j,\nu}(v)` lies between
$`p(k + 1)` and $`p(k)` for some $`k < K`. -/
private theorem exists_smallBallProb_mem_level [IsProbabilityMeasure ν]
    {v : EuclideanSpace ℂ n} {J K : ℕ} {r : ℕ → ℝ≥0} (hr : Monotone r) {c : ℝ≥0} {q₀ : ℝ≥0∞}
    (hc : 1 ≤ (c : ℝ≥0∞) ^ J * q₀) {p : ℕ → ℝ≥0∞} (hp₀ : 1 ≤ p 0) (hpK : p K ≤ q₀)
    (hq₀ : q₀ < smallBallProb ν v (r 0)) :
    ∃ j < J, ∃ k < K, p (k + 1) ≤ smallBallProb ν v (r j) ∧ smallBallProb ν v (r j) ≤ p k ∧
      smallBallProb ν v (r (j + 1)) ≤ c * smallBallProb ν v (r j) := by
  set f : ℕ → ℝ≥0∞ := fun j ↦ smallBallProb ν v (r j)
  -- The small ball probability grows from above `q₀` to at most `1`, so it cannot grow by more
  -- than the factor `c` at every one of the `J` steps.
  obtain ⟨j, hj, hjc⟩ : ∃ j < J, f (j + 1) ≤ c * f j := by
    by_contra! hgrow
    have hpow : ∀ j ≤ J, (c : ℝ≥0∞) ^ j * f 0 ≤ f j := by
      intro j hjJ
      induction j with
      | zero => simp
      | succ j ih =>
        calc (c : ℝ≥0∞) ^ (j + 1) * f 0 = c * (c ^ j * f 0) := by ring
          _ ≤ c * f j := by gcongr; exact ih (by omega)
          _ ≤ f (j + 1) := (hgrow j (by omega)).le
    have hcJ : (c : ℝ≥0∞) ^ J ≠ 0 := fun h ↦ by simp [h] at hc
    have hlt : (c : ℝ≥0∞) ^ J * q₀ < c ^ J * f 0 :=
      (ENNReal.mul_lt_mul_iff_right hcJ (by simp)).2 hq₀
    exact absurd ((hc.trans_lt hlt).trans_le ((hpow J le_rfl).trans
      (smallBallProb_le_one ν v _))) (lt_irrefl 1)
  have hfj : q₀ < f j := hq₀.trans_le (smallBallProb_mono ν v (by exact_mod_cast hr j.zero_le))
  -- Without levels, `1 ≤ p 0 ≤ q₀ < f j ≤ 1` is absurd.
  obtain _ | K := K
  · exact absurd ((hp₀.trans hpK).trans_lt hfj) (smallBallProb_le_one ν v _).not_gt
  -- The level of `f j` is the first `k` with `p (k + 1) ≤ f j`.
  have hK : ∃ k, p (k + 1) ≤ f j := ⟨K, hpK.trans hfj.le⟩
  classical
  refine ⟨j, hj, Nat.find hK, Nat.lt_succ_of_le (Nat.find_le (hpK.trans hfj.le)),
    Nat.find_spec hK, ?_, hjc⟩
  rcases Nat.eq_zero_or_pos (Nat.find hK) with hk | hk
  · rw [hk]
    exact (smallBallProb_le_one ν v _).trans hp₀
  · have hmin := not_le.1 (Nat.find_min hK (show Nat.find hK - 1 < Nat.find hK by omega))
    rw [Nat.sub_add_cancel hk] at hmin
    exact hmin.le

/-- *Rich vectors are negligible, given nets of their level sets* (Tao–Vu, Lemma 11.4). Let
{lean}`M` be a deterministic $`N \times N` matrix and {lean}`X` a random matrix with independent
rows, each with independent entries of a σ-finite law {lean}`ν` bounded by {lean}`T`. Fix increasing
radii $`r 0 \le r 1 \le \cdots \le r J`, a ratio {lean}`c` with $`1 \le c^J q_0` and levels
{lean}`p 0 ≥ 1` and {lean}`p K ≤ q₀`. Suppose that for all $`j < J` and $`k < K` the finite set
$`V(j, k)` contains, for every unit vector $`v` with $`p (k + 1) \le p_{r j,\nu}(v)`, a point within
sup distance $`r(j)` of $`v`, and that every unit vector has $`p_{r J,\nu}(v) \le d`. If
$`0 \le s j`, $`s j + T N r j \le r (j + 1)` and $`(t + L \sqrt{N} r j)^2 \le (m + 1) s j^2` for all
$`j < J`, then the probability that $`\|(M + X) v\| \le t` for some unit vector $`v` with
$`q_0 < p_{r 0,\nu}(v)` is at most the sum over $`j < J` and $`k < K` of
$`P(\|M + X\| > L) + \#V(j, k) \, C(N, N - m) \min(c \, p(k), d)^{N - m}`. -/
theorem iIndepFun.measure_exists_lt_smallBallProb_norm_toEuclideanLin_add_le_le
    [SigmaFinite ν] (hind : iIndepFun (fun i ω ↦ (X ω).row i) P)
    (hX : ∀ i, HasLaw (fun ω ↦ (X ω).row i) (Measure.pi fun _ : n ↦ ν) P) {T : ℝ}
    (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ T) (M : Matrix n n ℂ) {J K m : ℕ} {r : ℕ → ℝ≥0} (hr : Monotone r)
    {s : ℕ → ℝ} {t L : ℝ} (hs : ∀ j < J, 0 ≤ s j)
    (hsr : ∀ j < J, s j + T * (Fintype.card n * r j) ≤ r (j + 1))
    (hts : ∀ j < J, (t + L * (√(Fintype.card n) * r j)) ^ 2 ≤ (m + 1) * s j ^ 2)
    {c : ℝ≥0} {q₀ d : ℝ≥0∞} (hc : 1 ≤ (c : ℝ≥0∞) ^ J * q₀)
    (hd : ∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 → smallBallProb ν v (r J) ≤ d)
    {p : ℕ → ℝ≥0∞} (hp₀ : 1 ≤ p 0) (hpK : p K ≤ q₀) (V : ℕ → ℕ → Finset (EuclideanSpace ℂ n))
    (hV : ∀ j < J, ∀ k < K, ∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 →
      p (k + 1) ≤ smallBallProb ν v (r j) → ∃ u ∈ V j k, ∀ i, ‖v i - u i‖ ≤ r j) :
    P {ω | ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧ q₀ < smallBallProb ν v (r 0) ∧
        ‖toEuclideanLin (M + X ω) v‖ ≤ t} ≤
      ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range K, (P {ω | L < ‖M + X ω‖} +
        (V j k).card * ((Fintype.card n).choose (Fintype.card n - m) *
          min (c * p k) d ^ (Fintype.card n - m))) := by
  -- Without coordinates there are no unit vectors. Otherwise the product law of a row is a
  -- probability measure, and hence so is `ν`.
  rcases isEmpty_or_nonempty n with hn | hn
  · have hempty : {ω | ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧ q₀ < smallBallProb ν v (r 0) ∧
        ‖toEuclideanLin (M + X ω) v‖ ≤ t} = ∅ :=
      eq_empty_of_forall_notMem fun ω ⟨v, hv, _⟩ ↦ by simp [EuclideanSpace.norm_eq] at hv
    rw [hempty, measure_empty]
    exact zero_le
  have := hind.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (hX (Classical.arbitrary n)).isProbabilityMeasure_of_pi
  -- `S j k`: the unit vectors at level `k` on scale `j` whose small ball probability grows by
  -- at most the factor `c` from scale `j` to scale `j + 1`.
  set S : ℕ → ℕ → Set (EuclideanSpace ℂ n) := fun j k ↦ {v | ‖v‖ = 1 ∧
    p (k + 1) ≤ smallBallProb ν v (r j) ∧ smallBallProb ν v (r j) ≤ p k ∧
    smallBallProb ν v (r (j + 1)) ≤ c * smallBallProb ν v (r j)}
  have hcover : {ω | ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧ q₀ < smallBallProb ν v (r 0) ∧
      ‖toEuclideanLin (M + X ω) v‖ ≤ t} ⊆ ⋃ j ∈ Finset.range J, ⋃ k ∈ Finset.range K,
        {ω | ∃ v ∈ S j k, ‖toEuclideanLin (M + X ω) v‖ ≤ t} := by
    rintro ω ⟨v, hv, hq₀, hMv⟩
    obtain ⟨j, hj, k, hk, hkv, hvk, hjc⟩ := exists_smallBallProb_mem_level hr hc hp₀ hpK hq₀
    exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk,
      v, ⟨hv, hkv, hvk, hjc⟩, hMv⟩⟩
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun j hj ↦ (measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun k hk ↦ ?_)))
  have hj : j < J := Finset.mem_range.1 hj
  have hk : k < K := Finset.mem_range.1 hk
  refine hind.measure_exists_mem_norm_toEuclideanLin_add_le_le hX hν M (S := S j k)
    (fun v hv ↦ hV j hj k hk v hv.1 hv.2.1) (hs j hj) (hsr j hj) (hts j hj) fun v hv ↦ ?_
  exact le_min (hv.2.2.2.trans (by gcongr; exact hv.2.2.1))
    ((smallBallProb_mono ν v (by exact_mod_cast hr hj)).trans (hd v hv.1))

/-- *The least singular value, given nets of the rich level sets* (Tao–Vu, proof of Theorem 11.1).
Let {lean}`M` be a deterministic $`N \times N` matrix with $`N \ge 1` and {lean}`X` a random matrix
with independent rows, each with independent entries of a σ-finite law {lean}`ν` bounded by
{lean}`T`. Under the hypotheses of
{name}`ProbabilityTheory.iIndepFun.measure_exists_lt_smallBallProb_norm_toEuclideanLin_add_le_le`,
with first radius $`r 0 \ge 2 \sqrt{N} t`, the least singular value of $`M + X` is less than
{lean}`t` with probability at most $`N q_0` plus the sum over $`j < J` and $`k < K` of
$`P(\|M + X\| > L) + \#V(j, k) \, C(N, N - m) \min(c \, p(k), d)^{N - m}`. -/
theorem iIndepFun.measure_minimalStretch_toEuclideanLin_add_lt_le [Nonempty n]
    [SigmaFinite ν] (hind : iIndepFun (fun i ω ↦ (X ω).row i) P)
    (hX : ∀ i, HasLaw (fun ω ↦ (X ω).row i) (Measure.pi fun _ : n ↦ ν) P) {T : ℝ}
    (hν : ∀ᵐ x ∂ν, ‖x‖ ≤ T) (M : Matrix n n ℂ) {J K m : ℕ} {r : ℕ → ℝ≥0} (hr : Monotone r)
    {s : ℕ → ℝ} {t L : ℝ} (hr₀ : 2 * √(Fintype.card n) * t ≤ r 0)
    (hs : ∀ j < J, 0 ≤ s j) (hsr : ∀ j < J, s j + T * (Fintype.card n * r j) ≤ r (j + 1))
    (hts : ∀ j < J, (t + L * (√(Fintype.card n) * r j)) ^ 2 ≤ (m + 1) * s j ^ 2)
    {c : ℝ≥0} {q₀ d : ℝ≥0∞} (hc : 1 ≤ (c : ℝ≥0∞) ^ J * q₀)
    (hd : ∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 → smallBallProb ν v (r J) ≤ d)
    {p : ℕ → ℝ≥0∞} (hp₀ : 1 ≤ p 0) (hpK : p K ≤ q₀) (V : ℕ → ℕ → Finset (EuclideanSpace ℂ n))
    (hV : ∀ j < J, ∀ k < K, ∀ v : EuclideanSpace ℂ n, ‖v‖ = 1 →
      p (k + 1) ≤ smallBallProb ν v (r j) → ∃ u ∈ V j k, ∀ i, ‖v i - u i‖ ≤ r j) :
    P {ω | (toEuclideanLin (M + X ω)).minimalStretch < t} ≤ Fintype.card n * q₀ +
      ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range K, (P {ω | L < ‖M + X ω‖} +
        (V j k).card * ((Fintype.card n).choose (Fintype.card n - m) *
          min (c * p k) d ^ (Fintype.card n - m))) := by
  -- A unit vector realizing the least singular value is either poor or rich.
  have hsplit : {ω | (toEuclideanLin (M + X ω)).minimalStretch < t} ⊆
      {ω | ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧
        smallBallProb ν v (2 * √(Fintype.card n) * t) ≤ q₀ ∧
        ‖toEuclideanLin (M + X ω) v‖ < t} ∪
      {ω | ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧ q₀ < smallBallProb ν v (r 0) ∧
        ‖toEuclideanLin (M + X ω) v‖ ≤ t} := by
    intro ω hω
    obtain ⟨v, hv, hMv⟩ := (toEuclideanLin (M + X ω)).exists_mem_sphere_norm_apply_eq_minimalStretch
    rw [mem_sphere_zero_iff_norm] at hv
    rw [mem_ofPred_eq, ← hMv] at hω
    rcases le_or_gt (smallBallProb ν v (r 0)) q₀ with hpoor | hrich
    · exact Or.inl ⟨v, hv, (smallBallProb_mono ν v hr₀).trans hpoor, hω⟩
    · exact Or.inr ⟨v, hv, hrich, hω.le⟩
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans (add_le_add
    (hind.measure_exists_norm_toEuclideanLin_add_lt_le hX M t q₀)
    (hind.measure_exists_lt_smallBallProb_norm_toEuclideanLin_add_le_le hX hν M hr hs hsr hts hc
      hd hp₀ hpK V hV)))

end ProbabilityTheory
