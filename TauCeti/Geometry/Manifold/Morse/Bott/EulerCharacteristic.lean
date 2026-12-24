/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.TwistedInequalities
import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Geometry.Manifold.Morse.BettiNumber
import TauCeti.Geometry.Manifold.Morse.Bott.Family.NormalSubbundle
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler characteristic from a Morse–Bott function

Let $`f` be a Morse–Bott function on a compact boundaryless manifold $`M`, exhibited by a family
$`i j : S j \to M` of critical submanifolds ({name}`TauCeti.IsMorseBottFamily`), the piece $`S j`
having index $`\lambda_j` ({name}`TauCeti.IsMorseBottFamily.index`). This file proves

$`\chi(M) = \sum_j (-1)^{\lambda_j} \chi(S j)`

({forward}`TauCeti.IsMorseBottFamily.eulerChar_eq_sum_neg_one_pow_index_mul_eulerChar`), with no
orientability assumption on the negative normal bundles. For a Morse function every piece is a
point, of Euler characteristic $`1`, and this is the signed count of critical points
({name (scope := "TauCeti.Geometry.Manifold.Morse.EulerCharacteristic")}`TauCeti.IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar`).
For the height function $`[x : y : z] \mapsto (x^2 + y^2) / (x^2 + y^2 + z^2)` on the real
projective plane, with a minimum at a point and a critical circle of index $`1`, it reads
$`1 = \chi(pt) - \chi(S^1)`.

Euler's equality for the twisted Morse–Bott counts
({name}`TauCeti.IsMorseBottFamily.sum_range_neg_one_pow_mul_bettiNumber_eq_sum_twistedBettiNumber`)
computes $`\chi(M)` as $`\sum_j (-1)^{\lambda_j} \chi(S j; o(\nu^- j))`, where
$`\chi(S j; o(\nu^- j))` is the alternating sum of the dimensions of the homology of $`S j` with
coefficients in the orientation local system of its negative normal bundle $`\nu^- j`. Every fibre
of an orientation local system has rank one, so this twisted Euler characteristic is the ordinary
one ({forward}`TauCeti.IsMorseBottFamily.finsum_neg_one_pow_mul_twistedBettiNumber`, from
{name}`TauCeti.VectorBundleOrientationCover.finsum_finrank_twistedHomology_signLocalSystem`). The
twist therefore matters for the Morse–Bott inequalities but not for the Euler characteristic: on the
real projective plane over $`\mathbb{Q}` the circle contributes nothing to the twisted counts, and
nothing to the alternating sum either, since $`\chi(S^1) = 0`.

The pieces and $`M` are of finite CW type, being compact boundaryless manifolds
({name}`TauCeti.FiniteCWType.of_isManifold`); the statements take these instances as arguments, and
since {name}`TauCeti.FiniteCWType` is a proposition they apply to
{forward_lean (ns := TauCeti.IsMorseBottFamily)}`eulerChar` formed with any instance. As in
{module}`TauCeti.Geometry.Manifold.Morse.Bott.TwistedBettiNumber`, the manifolds, the pieces, the
model space of $`M` and the coefficient ring lie in one universe $`u`. We compute the Euler
characteristic over $`\mathbb{Q}`, lifted to that universe.

## Main results

In the namespace {name}`TauCeti.IsMorseBottFamily`:

* {forward (full := TauCeti.IsMorseBottFamily.eventually_twistedBettiNumber_eq_zero)}`eventually_twistedBettiNumber_eq_zero`:
  the twisted Betti numbers of a piece vanish in all large degrees.
* {forward (full := TauCeti.IsMorseBottFamily.finsum_neg_one_pow_mul_twistedBettiNumber)}`finsum_neg_one_pow_mul_twistedBettiNumber`:
  the twisted Euler characteristic of a piece is its Euler characteristic.
* {forward (full := TauCeti.IsMorseBottFamily.eulerChar_eq_sum_neg_one_pow_index_mul_eulerChar)}`eulerChar_eq_sum_neg_one_pow_index_mul_eulerChar`:
  $`\chi(M) = \sum_j (-1)^{\lambda_j} \chi(S j)`.
* {forward (full := TauCeti.IsMorseBottFamily.eulerChar_eq_sum_eulerChar_of_even)}`eulerChar_eq_sum_eulerChar_of_even`:
  $`\chi(M) = \sum_j \chi(S j)` when every index $`\lambda_j` is even.

## References

* R. Bott, _Nondegenerate critical manifolds_, Annals of Mathematics 60 (1954), 248–261.
* R. Bott, _Lectures on Morse theory, old and new_, Bulletin of the American Mathematical
  Society 7 (1982), 331–358, Section 1.
-/

public section

noncomputable section

open Bundle Filter Module Set
open TauCeti.VectorBundleOrientationCover TauCeti.LocalCoefficientSystem
open scoped ContDiff Manifold

universe u

namespace TauCeti.IsMorseBottFamily

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {ι : Type*} [Fintype ι] {E' H' : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, (J j).Boundaryless] [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)]
  [∀ j, IsManifold (J j) ∞ (S j)] {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M}
  (h : IsMorseBottFamily i f)

/-! ### The twisted Euler characteristic of a piece -/

section Twisted

variable [∀ j, FiniteDimensional ℝ (E' j)]
  {P : ι → Type*} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)]
  [∀ j, FiniteDimensional ℝ (P j)] (hn : (∞ : ℕ∞ω) ≠ 0)
  (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
  {r : ι → ℕ}
  (hV : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, HasLocalSubbundleFrames (P j) (Fin (r j))
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric))
  (K : Type u)

omit [T2Space M] [CompactSpace M] [Fintype ι] [∀ j, (J j).Boundaryless]

variable [Ring K] [Nontrivial K] in
/-- *The twisted Betti numbers of a piece vanish in large degrees.* If the piece {lean}`S j` has
finite CW type, as a compact manifold does, then
$`\operatorname{rank} H_k(S j; o(\nu^- j) \otimes K) = 0` for all large $`k` over any nontrivial
ring {lean}`K`. -/
theorem eventually_twistedBettiNumber_eq_zero (j : ι) [FiniteCWType (S j)] :
    ∀ᶠ k in atTop, h.twistedBettiNumber hn hdim g hV K j k = 0 := by
  simp only [twistedBettiNumber_def]
  exact (eventually_isZero_twistedHomology_of_finiteCWType (S j) _).mono fun _ ↦
    ModuleCat.finrank_eq_zero_of_isZero

variable [DivisionRing K] in
/-- *The twisted Euler characteristic of a piece is its Euler characteristic.* If the piece
{lean}`S j` has finite CW type, as a compact manifold does, then over a division ring {lean}`K`,
$`\sum_k (-1)^k \dim H_k(S j; o(\nu^- j) \otimes K) = \chi(S j)`, whether or not the negative normal
bundle $`\nu^- j` is orientable. -/
theorem finsum_neg_one_pow_mul_twistedBettiNumber (j : ι) [FiniteCWType (S j)] :
    ∑ᶠ k : ℕ, (-1 : ℤ) ^ k * h.twistedBettiNumber hn hdim g hV K j k = eulerChar (S j) := by
  simp only [twistedBettiNumber_def, negativeNormalOrientationSystem,
    finsum_finrank_twistedHomology_signLocalSystem]
end Twisted

/-! ### The Euler characteristic of $`M` -/

/-- *The Euler characteristic of a manifold from a Morse–Bott function.* Let the family
$`i j : S j \to M` exhibit {lean}`f` as a Morse–Bott function on a compact boundaryless manifold
{lean}`M`, the piece $`S j` having index $`\lambda_j`. Then
$`\chi(M) = \sum_j (-1)^{\lambda_j} \chi(S j)`. No orientation of the negative normal bundles is
assumed. -/
theorem eulerChar_eq_sum_neg_one_pow_index_mul_eulerChar [FiniteCWType M]
    [∀ j, FiniteCWType (S j)] :
    eulerChar M = ∑ j, (-1 : ℤ) ^ h.index j * eulerChar (S j) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have := h.finiteDimensional_pieceModel
  have hdim (j : ι) := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := finrank ℝ E - finrank ℝ (E' j))
  have (j : ι) : CompactSpace (S j) := h.compactSpace_of_range_subset isCompact_univ (subset_univ _)
  obtain ⟨g, hV⟩ := h.exists_normalMetric_hasLocalSubbundleFrames hn hdim
  -- Count dimensions over `ℚ`, lifted to the universe of the manifolds.
  let K := ULift.{u} ℚ
  -- From some degree `N` on, all twisted Betti numbers of all pieces vanish.
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun j ↦
    h.eventually_twistedBettiNumber_eq_zero hn hdim g hV K j)
  set n := finrank ℝ E + N + ∑ j, h.index j
  have hrN (j : ι) : h.index j + N ≤ n + 1 := by
    have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (h.index j)) (Finset.mem_univ j)
    omega
  rw [eulerChar_eq_finsum_finrank_singularHomology M K,
    finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)) fun k hk ↦ ?_]
  · simp only [← bettiNumber_def]
    rw [h.sum_range_neg_one_pow_mul_bettiNumber_eq_sum_twistedBettiNumber hn hdim g hV K
      (by omega)]
    simp only [Nat.cast_sum, Finset.sum_filter, Nat.cast_ite, Nat.cast_zero, Finset.mul_sum,
      mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_range_ite_neg_one_pow_mul_eq_neg_one_pow_mul_finsum
      (t := fun m ↦ (h.twistedBettiNumber hn hdim g hV K j m : ℤ)) (fun m hm ↦ by simp [hN m hm j])
      (hrN j),
      h.finsum_neg_one_pow_mul_twistedBettiNumber hn hdim g hV K j]
  · simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hk ⊢
    by_contra hkn
    refine hk ?_
    rw [← bettiNumber_def, bettiNumber_eq_zero_of_finrank_lt (I := I) (M := M) K (by omega),
      Nat.cast_zero, mul_zero]

/-- *The Euler characteristic of a manifold from a Morse–Bott function with pieces of even index.*
Let the family $`i j : S j \to M` exhibit {lean}`f` as a Morse–Bott function on a compact
boundaryless manifold {lean}`M`. If every piece $`S j` has even index, then
$`\chi(M) = \sum_j \chi(S j)`. -/
theorem eulerChar_eq_sum_eulerChar_of_even [FiniteCWType M] [∀ j, FiniteCWType (S j)]
    (heven : ∀ j, Even (h.index j)) : eulerChar M = ∑ j, eulerChar (S j) := by
  rw [h.eulerChar_eq_sum_neg_one_pow_index_mul_eulerChar]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(heven j).neg_one_pow, one_mul]

end TauCeti.IsMorseBottFamily
