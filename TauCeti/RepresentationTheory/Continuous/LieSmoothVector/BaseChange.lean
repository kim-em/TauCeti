/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.BasisChange
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Enveloping
import scripts.DocRoles

set_option doc.verso true

/-!
# Word seminorms along a basis of the complexified Lie algebra

Let $`\pi` be a continuous representation of a real Lie group $`G` on a normed space $`V` over a
normed field $`\mathbb{k}` containing $`\mathbb{R}` (for instance $`\mathbb{k} = \mathbb{C}`), and
let $`\mathfrak{g} = \mathbb{k} \otimes_{\mathbb{R}} \operatorname{Lie}(G)` be the base change of
the real Lie algebra of left-invariant derivations. The derived action extends
$`\mathbb{k}`-linearly to $`\mathfrak{g}`
({name}`ContRepresentation.lieSmoothVectorsBaseChangeDerivedAction`), with
$`d\pi(a \otimes X) = a \, d\pi(X)`.

For a finite family $`Z` in $`\mathfrak{g}` this file defines the word seminorms
$`P^Z_k(v) = \sum_{|w| \le k} \|d\pi(Z_w) v\|`
({forward}`ContRepresentation.baseChangeWordSeminorm`), as the word seminorms
{name}`Seminorm.endWordSeminorm` of the norm along the operators $`d\pi(Z_j)`. For
$`Z = 1 \otimes X` they are the real word seminorms of $`X`
({forward}`ContRepresentation.baseChangeWordSeminorm_one_tmul`). The comparison
{name}`Seminorm.endWordSeminorm_le_of_eq_sum` for families of operators, which also gives the real
comparison {name}`ContRepresentation.wordSeminorm_le_of_eq_sum`, shows: if
$`Y_j = \sum_i c_{j i} Z_i` with $`c j i \in \mathbb{k}`, then
$`P^Y_k \le (1 + \sum_j \sum_i \|c_{j i}\|)^k P^Z_k`
({forward}`ContRepresentation.baseChangeWordSeminorm_le_of_eq_sum`). Every finite family in
$`\mathfrak{g}` is a $`\mathbb{k}`-combination of a $`\mathbb{k}`-basis, and of the base change
$`1 \otimes b` of a real basis $`b` of $`\operatorname{Lie}(G)`; conversely each $`1 \otimes X` is a
combination of a $`\mathbb{k}`-basis. So the word seminorms along a $`\mathbb{k}`-basis of
$`\mathfrak{g}` and along a real basis of $`\operatorname{Lie}(G)` bound each other: they define the
same topology on the smooth vectors.

## Main definitions

* {forward}`ContRepresentation.baseChangeWordSeminorm`: the word seminorm $`P^Z_k`.

## Main results

* {forward}`ContRepresentation.baseChangeWordSeminorm_one_tmul`: the word seminorms of
  $`1 \otimes X` are the real word seminorms of $`X`.
* {forward}`ContRepresentation.baseChangeWordSeminorm_le_of_eq_sum`: the comparison along a
  $`\mathbb{k}`-combination.
* {forward}`ContRepresentation.isBounded_baseChangeWordSeminorm_wordSeminorm_basis` and
  {forward}`ContRepresentation.isBounded_wordSeminorm_baseChangeWordSeminorm_basis`: the word
  seminorms along a real basis of $`\operatorname{Lie}(G)` and along a $`\mathbb{k}`-basis of
  $`\mathbb{k} \otimes_{\mathbb{R}} \operatorname{Lie}(G)` bound each other.

## References

* J. Bernstein, B. Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_,
  Israel J. Math. 199 (2014), §§2.4.2–2.4.3.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {ι κ μ : Type*}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The word seminorms -/

variable [Fintype κ]

variable (I π) in
/-- The word seminorm $`P^Z_k(v) = \sum_{|w| \le k} \|d\pi(Z_w) v\|` on smooth vectors, along a
family {lean}`Z` of $`\mathbb{k} \otimes_{\mathbb{R}} \operatorname{Lie}(G)`: the word seminorm of
the norm of {lean}`V` along the operators $`d\pi(Z_j)`. -/
def baseChangeWordSeminorm (Z : κ → 𝕜 ⊗[ℝ] LeftInvariantDerivation I G) (k : ℕ) :
    Seminorm 𝕜 (lieSmoothVectors I π) :=
  ((normSeminorm 𝕜 V).comp (lieSmoothVectors I π).subtype).endWordSeminorm
    (fun j ↦ lieSmoothVectorsBaseChangeDerivedAction I π (Z j)) k

/-- The word seminorm along {lean}`Z` is the word seminorm of the norm of {lean}`V` along the
operators $`d\pi(Z_j)`. -/
theorem baseChangeWordSeminorm_eq_endWordSeminorm
    (Z : κ → 𝕜 ⊗[ℝ] LeftInvariantDerivation I G) (k : ℕ) :
    baseChangeWordSeminorm I π Z k =
      ((normSeminorm 𝕜 V).comp (lieSmoothVectors I π).subtype).endWordSeminorm
        (fun j ↦ lieSmoothVectorsBaseChangeDerivedAction I π (Z j)) k :=
  (rfl)

/-- *The word seminorms of $`1 \otimes X` are the real word seminorms of {lean}`X`.* -/
@[simp]
theorem baseChangeWordSeminorm_one_tmul (X : κ → LeftInvariantDerivation I G) (k : ℕ) :
    baseChangeWordSeminorm I π (fun i ↦ (1 : 𝕜) ⊗ₜ X i) k = wordSeminorm I π X k := by
  simp [baseChangeWordSeminorm_eq_endWordSeminorm, wordSeminorm_eq_endWordSeminorm]

variable [Fintype μ]

/-- *Comparison of the word seminorms along two families.* If $`Y_j = \sum_i c_{j i} Z_i` with
$`c j i \in \mathbb{k}`, then $`P^Y_k \le (1 + \sum_j \sum_i \|c_{j i}\|)^k P^Z_k`. -/
theorem baseChangeWordSeminorm_le_of_eq_sum (Z : κ → 𝕜 ⊗[ℝ] LeftInvariantDerivation I G)
    {Y : μ → 𝕜 ⊗[ℝ] LeftInvariantDerivation I G} (c : μ → κ → 𝕜)
    (hY : ∀ j, Y j = ∑ i, c j i • Z i) (k : ℕ) (v : lieSmoothVectors I π) :
    baseChangeWordSeminorm I π Y k v ≤
      (1 + ∑ j, ∑ i, ‖c j i‖) ^ k * baseChangeWordSeminorm I π Z k v := by
  simp only [baseChangeWordSeminorm_eq_endWordSeminorm]
  exact Seminorm.endWordSeminorm_le_of_eq_sum _ _ c (fun j ↦ by simp [hY j]) k v

/-! ### Real and $`\mathbb{k}`-bases -/

/-- *The word seminorms along a finite family of
$`\mathbb{k} \otimes_{\mathbb{R}} \operatorname{Lie}(G)` are bounded by those along a real basis of
$`\operatorname{Lie}(G)`*: every element of $`\mathbb{k} \otimes_{\mathbb{R}} \operatorname{Lie}(G)`
is a {lean}`𝕜`-combination of the base change $`1 \otimes b` of a real basis {lean}`b`. -/
theorem isBounded_wordSeminorm_baseChangeWordSeminorm_basis [Fintype ι]
    (b : Module.Basis ι ℝ (LeftInvariantDerivation I G))
    (Z : μ → 𝕜 ⊗[ℝ] LeftInvariantDerivation I G) :
    Seminorm.IsBounded (wordSeminorm I π b) (baseChangeWordSeminorm I π Z) LinearMap.id := by
  let b' := Algebra.TensorProduct.basis 𝕜 b
  refine Seminorm.IsBounded.of_real fun k ↦
    ⟨{k}, (1 + ∑ j, ∑ i, ‖b'.repr (Z j) i‖) ^ k, fun v ↦ ?_⟩
  rw [Finset.sup_singleton, LinearMap.id_apply, ← baseChangeWordSeminorm_one_tmul (𝕜 := 𝕜)]
  refine baseChangeWordSeminorm_le_of_eq_sum _ (fun j i ↦ b'.repr (Z j) i) (fun j ↦ ?_) k v
  conv_lhs => rw [← b'.sum_repr (Z j)]
  simp [b', Algebra.TensorProduct.basis_apply]

/-- *The word seminorms along a finite real family are bounded by those along a {lean}`𝕜`-basis of
$`\mathbb{k} \otimes_{\mathbb{R}} \operatorname{Lie}(G)`*: each $`1 \otimes X i` is a
{lean}`𝕜`-combination of the basis. With
{name}`ContRepresentation.isBounded_wordSeminorm_baseChangeWordSeminorm_basis`, the word seminorms
along a real basis of $`\operatorname{Lie}(G)` and along a {lean}`𝕜`-basis of
$`\mathbb{k} \otimes_{\mathbb{R}} \operatorname{Lie}(G)` bound each other. -/
theorem isBounded_baseChangeWordSeminorm_wordSeminorm_basis
    (b : Module.Basis μ 𝕜 (𝕜 ⊗[ℝ] LeftInvariantDerivation I G)) [Fintype ι]
    (X : ι → LeftInvariantDerivation I G) :
    Seminorm.IsBounded (baseChangeWordSeminorm I π b) (wordSeminorm I π X) LinearMap.id := by
  refine Seminorm.IsBounded.of_real fun k ↦
    ⟨{k}, (1 + ∑ j, ∑ i, ‖b.repr (1 ⊗ₜ X j) i‖) ^ k, fun v ↦ ?_⟩
  rw [Finset.sup_singleton, LinearMap.id_apply, ← baseChangeWordSeminorm_one_tmul (𝕜 := 𝕜)]
  exact baseChangeWordSeminorm_le_of_eq_sum b (fun j i ↦ b.repr (1 ⊗ₜ X j) i)
    (fun j ↦ (b.sum_repr _).symm) k v

end ContRepresentation
