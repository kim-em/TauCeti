/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.MonomialWord
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Enveloping
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Seminorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Word seminorms are bounded by Sobolev seminorms

Let $`\pi` be a continuous representation of a real Lie group $`G` and $`X_1, \ldots, X_m` a
spanning family of its Lie algebra of left-invariant derivations. The word seminorm
$`P_k(v) = \sum_{|w| \le k} \|d\pi(X_w) v\|` sums over all words of length at most $`k`, the Sobolev
seminorm $`Q_k(v) = \left(\sum_{|\alpha| \le k} \|d\pi(X^{\alpha}) v\|^2\right)^{1/2}` only over the
ordered monomials $`X^{\alpha} = X_1^{\alpha_1} \cdots X_m^{\alpha_m}`, and $`Q_k \le P_k` is
{name}`ContRepresentation.sobolevSeminorm_le_wordSeminorm`. This file proves the converse bound
$`P_k \le C_k Q_k` ({forward}`ContRepresentation.exists_wordSeminorm_le_mul_sobolevSeminorm`).

The operator $`d\pi(X_w)` of a word is the action of the monomial $`X_w` of the universal enveloping
algebra ({forward}`ContRepresentation.wordAction_eq_lieSmoothVectorsEnvelopingAction`). By the
spanning half of the Poincaré–Birkhoff–Witt theorem
({name}`TauCeti.UniversalEnvelopingAlgebra.span_orderedPBWMonomials_eq_pbwFiltration`), $`X_w` is a
real linear combination of ordered monomials of degree at most $`k`, and these are exactly the
monomials $`X^{\alpha}` with $`\alpha` in $`\operatorname{SobolevIndex}(m, k)`
({name}`TauCeti.UniversalEnvelopingAlgebra.range_pbwMonomial_monomialWord_eq_orderedPBWMonomials`).
So in any algebra receiving $`U(L)`, the image of a word of length at most $`k` is a combination of
the images of the ordered monomials of degree at most $`k`
({name}`TauCeti.UniversalEnvelopingAlgebra.prod_map_mem_span_monomialWord`). For the operators
$`d\pi(X_i)` the comparison of the word and Sobolev seminorms along a family of operators
({name}`LinearMap.exists_endWordSeminorm_le_mul_endSobolevSeminorm`) then gives the bound.

## Main results

* {forward}`ContRepresentation.wordAction_eq_lieSmoothVectorsEnvelopingAction`: $`d\pi(X_w)` is the
  action of the PBW monomial $`X_w`.
* {forward}`ContRepresentation.exists_wordSeminorm_le_mul_sobolevSeminorm`: $`P_k \le C_k Q_k`.

## References

* J. Bernstein, B. Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_,
  Israel J. Math. 199 (2014), §2.4.2–§2.4.3.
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

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- *The operator of a word is the action of its PBW monomial*: $`d\pi(X_w)` is the action of
$`X_w = \iota(X_{i_1}) \cdots \iota(X_{i_n})` on the smooth vectors. -/
theorem wordAction_eq_lieSmoothVectorsEnvelopingAction {R : Type*} [Ring R] [Module R V]
    [Algebra ℝ R] [IsScalarTower ℝ R V] [ContinuousConstSMul R V]
    {π : ContRepresentation R G V} {ι : Type*} (X : ι → LeftInvariantDerivation I G)
    (w : List ι) :
    wordAction I π X w =
      lieSmoothVectorsEnvelopingAction I π
        (UniversalEnvelopingAlgebra.pbwMonomial ℝ (LeftInvariantDerivation I G) X w) := by
  induction w with
  | nil => rw [wordAction_nil, UniversalEnvelopingAlgebra.pbwMonomial_nil, map_one]
  | cons i w ih =>
    rw [wordAction_cons, ih, UniversalEnvelopingAlgebra.pbwMonomial_cons, map_mul,
      lieSmoothVectorsEnvelopingAction_ι]

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 V] {π : ContRepresentation 𝕜 G V} {m : ℕ}

/-- *The word seminorm is bounded by a multiple of the Sobolev seminorm.* For a spanning family
$`X_1, \ldots, X_m` of the Lie algebra and every order {lean}`k` there is $`C_k` with
$`P_k \le C_k Q_k`. -/
theorem exists_wordSeminorm_le_mul_sobolevSeminorm (X : Fin m → LeftInvariantDerivation I G)
    (hX : Submodule.span ℝ (Set.range X) = ⊤) (k : ℕ) :
    ∃ C : ℝ, ∀ v : lieSmoothVectors I π,
      wordSeminorm I π X k v ≤ C * sobolevSeminorm I π X k v := by
  simp only [wordSeminorm_eq_endWordSeminorm, sobolevSeminorm_eq_endSobolevSeminorm]
  refine LinearMap.exists_endWordSeminorm_le_mul_endSobolevSeminorm _ _ fun _ hw ↦
    Submodule.span_le_restrictScalars ℝ 𝕜 _ ?_
  simpa only [lieSmoothVectorsEnvelopingAction_ι] using
    UniversalEnvelopingAlgebra.prod_map_mem_span_monomialWord ℝ
      (lieSmoothVectorsEnvelopingAction I π) X hX hw

end ContRepresentation
