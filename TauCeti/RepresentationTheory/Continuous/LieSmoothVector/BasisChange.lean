/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Seminorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the family of the word seminorms

Let $`\pi` be a continuous representation of a real Lie group $`G` on a normed space $`V`, and let
$`P^X_k(v) = \sum_{|w| \le k} \|d\pi(X_w)(v)\|` be the word seminorm of order $`k` along a finite
family $`X` of left-invariant derivations ({name}`ContRepresentation.wordSeminorm`).

The comparison is proved once for the word seminorms $`P^D_k` of a seminorm $`p` along families $`D`
of operators on any module ({name}`Seminorm.endWordSeminorm_le_of_eq_sum`, in
{module}`TauCeti.Analysis.Normed.Module.Seminorm.Word`), with coefficients in the scalar ring. With
the recursion $`P^D_{k+1}(x) = p(x) + \sum_i P^D_k(D_i(x))` ({name}`Seminorm.endWordSeminorm_succ`)
and the derivative estimate $`P^D_k(A(x)) \le \left(\sum_i \|c_i\|\right) P^D_{k+1}(x)` for
$`A = \sum_i c_i \cdot D_i`, induction on $`k` compares the word seminorms along two families: if
$`D'_j = \sum_i c_{j i} \cdot D_i` for every $`j`, then
$`P^{D'}_k \le \left(1 + \sum_j \sum_i \|c_{j i}\|\right)^k P^D_k`. For the norm on the smooth
vectors, $`D_i = d\pi(X_i)` and real coefficients this says: if $`Y_j = \sum_i c_{j i} \cdot X_i`
for every $`j`, then $`P^Y_k \le \left(1 + \sum_j \sum_i |c_{j i}|\right)^k P^X_k`. Every finite
family is a real combination of a real basis $`b` of the Lie algebra, so its word seminorms are
bounded by those along $`b` ({name}`Seminorm.IsBounded`). For two bases this applies in both
directions: the two families of word seminorms bound each other, so any topology induced by the word
seminorms (for instance through {name}`WithSeminorms.congr`) does not depend on the basis.

## Main results

* {forward}`ContRepresentation.wordSeminorm_le_of_eq_sum`: if $`Y_j = \sum_i c_{j i} \cdot X_i`,
  then $`P^Y_k \le \left(1 + \sum_j \sum_i |c_{j i}|\right)^k P^X_k`.
* {forward}`ContRepresentation.wordSeminorm_le_basis`: the comparison of any finite family with a
  real basis.
* {forward}`ContRepresentation.isBounded_wordSeminorm_basis`: the word seminorms along any finite
  family are bounded by those along a real basis, as families of seminorms
  ({name}`Seminorm.IsBounded`).

## References

* J. Bernstein, B. Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_,
  Israel J. Math. 199 (2014), §§2.1–2.5.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace ContRepresentation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {ι κ : Type*} [Fintype ι] [Fintype κ]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 V]

/-- *Comparison of the word seminorms along two families.* If $`Y_j = \sum_i c_{j i} \cdot X_i` for
every $`j`, then $`P^Y_k \le \left(1 + \sum_j \sum_i |c_{j i}|\right)^k P^X_k`. -/
theorem wordSeminorm_le_of_eq_sum (X : ι → LeftInvariantDerivation I G)
    {Y : κ → LeftInvariantDerivation I G} (c : κ → ι → ℝ) (hY : ∀ j, Y j = ∑ i, c j i • X i)
    (k : ℕ) (v : lieSmoothVectors I π) :
    wordSeminorm I π Y k v ≤
      (1 + ∑ j, ∑ i, |c j i|) ^ k * wordSeminorm I π X k v := by
  have h := Seminorm.endWordSeminorm_le_of_eq_sum
    ((normSeminorm 𝕜 V).comp (lieSmoothVectors I π).subtype)
    (fun i ↦ lieSmoothVectorsDerivative I π (X i))
    (D' := fun j ↦ lieSmoothVectorsDerivative I π (Y j)) (fun j i ↦ algebraMap ℝ 𝕜 (c j i))
    (fun j ↦ by rw [hY j, lieSmoothVectorsDerivative_sum_smul]) k v
  simpa only [wordSeminorm_eq_endWordSeminorm, norm_algebraMap', Real.norm_eq_abs] using h

/-- *Comparison of the word seminorms with those along a basis.* For a real basis {lean}`b` of the
left-invariant derivations and any finite family {lean}`Y`,
$`P^Y_k \le \left(1 + \sum_j \sum_i |c(j, i)|\right)^k P^b_k` with $`c` =
{lean}`fun j i => b.repr (Y j) i`. -/
theorem wordSeminorm_le_basis (b : Module.Basis ι ℝ (LeftInvariantDerivation I G))
    (Y : κ → LeftInvariantDerivation I G) (k : ℕ) (v : lieSmoothVectors I π) :
    wordSeminorm I π Y k v ≤
      (1 + ∑ j, ∑ i, |b.repr (Y j) i|) ^ k * wordSeminorm I π b k v :=
  wordSeminorm_le_of_eq_sum b (fun j i ↦ b.repr (Y j) i) (fun j ↦ (b.sum_repr (Y j)).symm) k v

/-- *The word seminorms along a finite family are bounded by those along a basis.* For a real basis
{lean}`b` of the left-invariant derivations and any finite family {lean}`Y`, the family
$`k \mapsto P^Y_k` is bounded by the family $`k \mapsto P^b_k`. For two bases, applying this in both
directions shows that the two families bound each other, so (with {name}`WithSeminorms.congr`) they
induce the same topology. -/
theorem isBounded_wordSeminorm_basis (b : Module.Basis ι ℝ (LeftInvariantDerivation I G))
    (Y : κ → LeftInvariantDerivation I G) :
    Seminorm.IsBounded (wordSeminorm I π b) (wordSeminorm I π Y) LinearMap.id :=
  Seminorm.IsBounded.of_real fun k ↦ ⟨{k}, _, fun v ↦ by
    rw [Finset.sup_singleton]; exact wordSeminorm_le_basis b Y k v⟩

end ContRepresentation
