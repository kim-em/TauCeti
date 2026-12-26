/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.Map
import TauCeti.Algebra.CharP.Two
import scripts.DocRoles

set_option doc.verso true

/-!
# Stiefel–Whitney classes from the projective relation

Let $`E \to B` be a real vector bundle of rank $`n` with fibre inner products over a compact base
$`B`, $`P(E)` its projectivization, with projection $`\pi : P(E) \to B`, and
$`a \in H^1(P(E); \mathbb{F}_2)` the line class of $`P(E)`, the mod $`2` Euler class of its
tautological line bundle ({name}`TauCeti.ProjectiveBundle.modTwoLineClass`). By the Leray–Hirsch
theorem the classes $`1, a, \ldots, a^{n-1}` are a basis of $`H^*(P(E); \mathbb{F}_2)` over
$`H^*(B; \mathbb{F}_2)`
({name}`TauCeti.ProjectiveBundle.lerayHirsch_singularCohomologyPow_modTwoLineClass_bijective`). So
for $`n \ge 1` the class $`a^n` has unique coordinates in this basis: there are unique classes
$`w_i(E) \in H^i(B; \mathbb{F}_2)`, $`1 \le i \le n`, with

$`a^n = \sum_{i = 1}^{n} \pi^* w_i(E) \smile a^{n-i}`,

which over $`\mathbb{F}_2` is the relation $`a^n + w_1(E) a^{n-1} + \cdots + w_n(E) = 0` (Hatcher,
*Vector Bundles and K-Theory*, §3.1). These are the *Stiefel–Whitney classes* of $`E`
({forward}`TauCeti.stiefelWhitneyClass`). The class $`w_0(E)` is $`1`, and $`w_i(E) = 0` for $`i`
above the rank ({forward}`TauCeti.stiefelWhitneyClass_eq_zero_of_finrank_lt`); in rank $`0` the
projectivization is empty, no coefficient is read from it, and every positive class vanishes.

The classes are characterized by the relation: they satisfy it
({forward}`TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum`), and any classes satisfying it are
the Stiefel–Whitney classes ({forward}`TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum_iff`).
In particular all the positive classes vanish exactly when $`a^n = 0`
({forward}`TauCeti.singularCohomologyPow_modTwoLineClass_eq_zero_iff`). In the mod $`2` cohomology
ring $`\bigoplus_n H^n(P(E); \mathbb{F}_2)` the relation says that
$`\sum_{i \le n} \pi^* w_i(E) a^{n-i}` vanishes
({forward}`TauCeti.stiefelWhitneyRelation_projHom_modTwoLineClass`), and any classes $`d_k` with
$`d_0 = 1` for which $`\sum_{k \le n} \pi^* d_k a^{n-k}` vanishes agree with the Stiefel–Whitney
classes in degrees $`1 \le k \le n` ({forward}`TauCeti.eq_stiefelWhitneyClass_of_sum_eq_zero`). For
a line bundle the projection $`P(E) \to B` is a homeomorphism and the relation reads
$`a = \pi^* w_1(E)`: the first Stiefel–Whitney class of a line bundle $`E` pulls back to the mod
$`2` Euler class of the tautological line bundle, whose fibres are the fibres of $`E`
({forward}`TauCeti.singularCohomologyMap_projHom_stiefelWhitneyClass_one`). So a line bundle with a
nowhere-vanishing section, such as the trivial line bundle, has $`w_1 = 0`
({forward}`TauCeti.stiefelWhitneyClass_one_eq_zero_of_forall_ne_zero`).

The classes are natural. A bundle isometry $`\Phi(b) : E'(b) \simeq_{\ell i} E(g(b))` over a
continuous map $`g : B' \to B` of compact spaces induces a map of projectivizations over $`g`
pulling the line class back to the line class
({name}`TauCeti.ProjectiveBundle.singularCohomologyMap_map_modTwoLineClass`), so it carries the
projective relation of $`E` to that of $`E'`, and $`g^* w_i(E) = w_i(E')`
({forward}`TauCeti.singularCohomologyMap_stiefelWhitneyClass`). In particular isometric bundles have
the same classes ({forward}`TauCeti.stiefelWhitneyClass_eq_of_linearIsometryEquiv`), the classes of
a pullback are the pull-backs of the classes ({forward}`TauCeti.stiefelWhitneyClass_pullback`), and
a trivial bundle, pulled back from a point, has no positive classes
({forward}`TauCeti.stiefelWhitneyClass_trivial_eq_zero`), nor does a bundle with a continuous
orthonormal frame ({forward}`TauCeti.stiefelWhitneyClass_eq_zero_of_linearIsometryEquiv`).

The projectivization is built from an auxiliary inner product space $`V` of the dimension of the
model fibre, and the classes are defined through it. They do not depend on $`V`
({name (scope := "TauCeti.Topology.VectorBundle.Projectivization.ModelChange")}`TauCeti.stiefelWhitneyClass_modelSpace_eq`
in {module -checked}`TauCeti.Topology.VectorBundle.Projectivization.ModelChange`); the Whitney sum
formula is not proved here. For a line bundle presented by a
{name (scope := "TauCeti.Topology.VectorBundle.FiniteRank.Basic")}`TauCeti.FiniteRankBundleCore`,
{name (scope := "TauCeti.Topology.VectorBundle.FiniteRank.FirstStiefelWhitneyClass")}`TauCeti.FiniteRankBundleCore.firstStiefelWhitneyClass`
defines $`w_1` as the pull-back of the generator of $`H^1(\mathbb{RP}^\infty; \mathbb{F}_2)` along a
classifying map; the two definitions are not compared here.

## Main definitions

* {forward}`TauCeti.stiefelWhitneyClass` applied to $`F`, $`E`, $`V`, $`i`: the $`i`-th
  Stiefel–Whitney class $`w_i(E) \in H^i(B; \mathbb{F}_2)`.
* {forward}`TauCeti.stiefelWhitneyRelation` applied to $`F`, $`E`, $`V`, $`g`, $`\alpha`: the class
  $`\sum_{i \le n} g^* w_i(E) \alpha^{n-i}` of the mod $`2` cohomology ring of $`Y`, for
  $`g : Y \to B` and $`\alpha \in H^1(Y; \mathbb{F}_2)`.

## Main results

* {forward}`TauCeti.stiefelWhitneyClass_zero`: $`w_0(E) = 1`.
* {forward}`TauCeti.stiefelWhitneyClass_eq_zero_of_finrank_lt`: $`w_i(E) = 0` above the rank.
* {forward}`TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum`: the projective relation
  $`a^n = \sum \pi^* w_i(E) \smile a^{n-i}`.
* {forward}`TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum_iff`: the Stiefel–Whitney classes
  are the only classes satisfying it.
* {forward}`TauCeti.singularCohomologyPow_modTwoLineClass_eq_zero_iff`: the positive classes all
  vanish exactly when $`a^n = 0`.
* {forward}`TauCeti.of_modTwoLineClass_pow_eq_sum_iff`: the characterization by the projective
  relation, in the cohomology ring of $`P(E)`.
* {forward}`TauCeti.singularCohomologyAlgHom_stiefelWhitneyRelation`: naturality of
  {forward}`TauCeti.stiefelWhitneyRelation`.
* {forward}`TauCeti.stiefelWhitneyRelation_projHom_modTwoLineClass`:
  $`\sum_{i \le n} \pi^* w_i(E) a^{n-i} = 0`.
* {forward}`TauCeti.eq_stiefelWhitneyClass_of_sum_eq_zero`: classes $`d_k` with $`d_0 = 1` and
  $`\sum_{k \le n} \pi^* d_k a^{n-k} = 0` agree with the Stiefel–Whitney classes in degrees
  $`1 \le k \le n`.
* {forward}`TauCeti.singularCohomologyMap_projHom_stiefelWhitneyClass_one`: for a line bundle,
  $`\pi^* w_1(E) = a`.
* {forward}`TauCeti.stiefelWhitneyClass_one_eq_zero_of_forall_ne_zero`: a line bundle with a
  nowhere-vanishing section has $`w_1 = 0`.
* {forward}`TauCeti.singularCohomologyMap_stiefelWhitneyClass`: naturality, $`g^* w_i(E) = w_i(E')`
  for a bundle isometry $`E' \to E` over $`g`.
* {forward}`TauCeti.stiefelWhitneyClass_eq_of_linearIsometryEquiv`: isometric bundles have the same
  classes.
* {forward}`TauCeti.stiefelWhitneyClass_pullback`: $`w_i(g^* E) = g^* w_i(E)`.
* {forward}`TauCeti.stiefelWhitneyClass_trivial_eq_zero`: a trivial bundle has $`w_i = 0` for
  $`i > 0`.
* {forward}`TauCeti.stiefelWhitneyClass_eq_zero_of_linearIsometryEquiv`: a bundle with a continuous
  orthonormal frame has $`w_i = 0` for $`i > 0`.

## References

* A. Hatcher, [_Vector Bundles and K-Theory_](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1 (the definition of the Stiefel–Whitney classes by the projective relation).
* A. Grothendieck, _La théorie des classes de Chern_, Bull. Soc. Math. France 86 (1958), 137–154
  (the projective definition of characteristic classes).
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §4, Axiom 2 (naturality).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Bundle Module
open scoped LinearAlgebra.Projectivization DirectSum

namespace TauCeti

open ProjectiveBundle

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ F)]

/-! ### The Leray–Hirsch coordinates of the top power of the line class -/

/-- The summand of the Leray–Hirsch decomposition of $`H^{N + 1}(P(E); \mathbb{F}_2)` for a bundle
of rank $`N + 1` holding the coefficient of $`a^{N - i}`, a class of degree $`i + 1` of the base. -/
private abbrev lerayHirschIndex (N i : ℕ) (hi : i ≤ N) :
    Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = N + 1}, {_u : Unit // pq.val.1 ≤ N} :=
  ⟨⟨(N - i, i + 1), by dsimp only; omega⟩, ⟨(), Nat.sub_le N i⟩⟩

private theorem lerayHirschIndex_injective {N i i' : ℕ} {hi : i ≤ N} {hi' : i' ≤ N}
    (h : lerayHirschIndex N i hi = lerayHirschIndex N i' hi') : i = i' := by
  have := congrArg (fun j ↦ j.1.val.2) h
  simpa [lerayHirschIndex] using this

/-- Every summand of the Leray–Hirsch decomposition in degree $`N + 1` is one of the
{name}`lerayHirschIndex` applied to {lean}`N` and $`i`: the power of $`a` in it is at most
{lean}`N`, so the base degree is positive. -/
private theorem exists_eq_lerayHirschIndex {N : ℕ}
    (j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = N + 1}, {_u : Unit // pq.val.1 ≤ N}) :
    ∃ (i : ℕ) (hi : i ≤ N), j = lerayHirschIndex N i hi := by
  obtain ⟨⟨⟨d, q⟩, h⟩, ⟨⟨⟩, hd⟩⟩ := j
  obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by simp at h hd; omega⟩
  obtain rfl : d = N - i := by simp at h; omega
  exact ⟨i, by simp at h hd; omega, rfl⟩

/-- The Leray–Hirsch vector whose coordinate in degree $`i + 1` is $`c(i)`. -/
private def lerayHirschVector {N : ℕ}
    (c : ∀ i : Fin (N + 1), (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) (i + 1)) :
    ⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = N + 1}, {_u : Unit // pq.val.1 ≤ N},
      (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) j.1.val.2 :=
  ∑ i : Fin (N + 1), DirectSum.lof (ZMod 2) _
    (fun j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = N + 1}, {_u : Unit // pq.val.1 ≤ N} ↦
      (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) j.1.val.2)
    (lerayHirschIndex N i (by omega)) (c i)

private theorem lerayHirschVector_apply {N : ℕ}
    (c : ∀ i : Fin (N + 1), (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) (i + 1)) (i : Fin (N + 1)) :
    lerayHirschVector c (lerayHirschIndex N i (by omega)) = c i := by
  rw [lerayHirschVector, DirectSum.sum_apply, Finset.sum_eq_single i]
  · exact DirectSum.lof_apply _ _ _
  · intro i' _ hi'
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne]
    exact fun h ↦ hi' (Fin.ext (lerayHirschIndex_injective h).symm)
  · simp

/-- The Leray–Hirsch map sends the vector with coordinates $`c(i)` to
$`\sum \pi^* c(i) \smile a^{N - i}`. -/
private theorem lerayHirsch_lerayHirschVector {N : ℕ}
    (c : ∀ i : Fin (N + 1), (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) (i + 1)) :
    TopCat.lerayHirsch (projHom ℝ F E V) (N + 1)
        (fun d (_ : {_u : Unit // d ≤ N}) ↦
          TopCat.singularCohomologyPow (modTwoLineClass F E V) d (mul_one d))
        (lerayHirschVector c) =
      ∑ i : Fin (N + 1), (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))).singularCup
        (ZMod 2) (λ_ _).inv (λ_ _).hom (i + 1) (N - i) (N + 1) (by omega)
        (TopCat.singularCohomologyMap (projHom ℝ F E V) (i + 1) (c i))
        (TopCat.singularCohomologyPow (modTwoLineClass F E V) (N - i) (mul_one _)) := by
  rw [lerayHirschVector, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ TopCat.lerayHirsch_lof _ _ _ _ _ _ _ _

variable [CompactSpace B]

variable (F E V) in
/-- The coordinates of $`a^{N + 1}` in the Leray–Hirsch basis $`1, a, \ldots, a^N` of the cohomology
of the projectivization of a bundle of rank $`N + 1` over a compact base. -/
private def lerayHirschCoordinates {N : ℕ} (hN : finrank ℝ F = N + 1) :
    ⨁ j : Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = N + 1}, {_u : Unit // pq.val.1 ≤ N},
      (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) j.1.val.2 :=
  (LinearEquiv.ofBijective _
    (lerayHirsch_singularCohomologyPow_modTwoLineClass_bijective (E := E) (V := V) hN
      (N + 1))).symm (TopCat.singularCohomologyPow (modTwoLineClass F E V) (N + 1) (mul_one _))

private theorem lerayHirsch_lerayHirschCoordinates {N : ℕ} (hN : finrank ℝ F = N + 1) :
    TopCat.lerayHirsch (projHom ℝ F E V) (N + 1)
        (fun d (_ : {_u : Unit // d ≤ N}) ↦
          TopCat.singularCohomologyPow (modTwoLineClass F E V) d (mul_one d))
        (lerayHirschCoordinates F E V hN) =
      TopCat.singularCohomologyPow (modTwoLineClass F E V) (N + 1) (mul_one _) :=
  LinearEquiv.apply_ofBijective_symm_apply _ _

/-! ### The Stiefel–Whitney classes -/

variable (F E V) in
/-- The {lean}`i`-th *Stiefel–Whitney class* $`w_i(E) \in H^i(B; \mathbb{F}_2)` of a real vector
bundle {lean}`E` of rank $`n` with fibre inner products over a compact base {lean}`B`. For
$`1 \le i \le n` it is the coefficient of $`a^{n-i}` in the expansion
$`a^n = \sum_{i = 1}^{n} \pi^* w_i(E) \smile a^{n-i}` of the $`n`-th power of the line class $`a` of
the projectivization $`P(E)` in the Leray–Hirsch basis $`1, a, \ldots, a^{n-1}`
({forward}`TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum`); $`w_0(E) = 1`, and $`w_i(E) = 0`
for $`i > n`. The projectivization is formed with the auxiliary model space {lean}`V`. -/
def stiefelWhitneyClass : (i : ℕ) →
    (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) i
  | 0 => (TopCat.of B).singularCohomologyZeroOne
  | i + 1 =>
    if h : i + 1 ≤ finrank ℝ F then
      lerayHirschCoordinates F E V (N := finrank ℝ F - 1) (by omega)
        (lerayHirschIndex (finrank ℝ F - 1) i (by omega))
    else 0

/-- The Stiefel–Whitney class $`w_0(E)` is the unit $`1 \in H^0(B; \mathbb{F}_2)`. -/
@[simp]
theorem stiefelWhitneyClass_zero :
    stiefelWhitneyClass F E V 0 = (TopCat.of B).singularCohomologyZeroOne := (rfl)

/-- The Stiefel–Whitney classes vanish above the rank. -/
theorem stiefelWhitneyClass_eq_zero_of_finrank_lt {i : ℕ} (h : finrank ℝ F < i) :
    stiefelWhitneyClass F E V i = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  rw [stiefelWhitneyClass]
  split_ifs with h'
  · omega
  · rfl

/-- The Leray–Hirsch coordinate of $`a^{N + 1}` in degree $`i + 1` is $`w_{i + 1}(E)`. -/
private theorem lerayHirschCoordinates_lerayHirschIndex {N : ℕ} (hN : finrank ℝ F = N + 1)
    (i : ℕ) (hi : i ≤ N) :
    lerayHirschCoordinates F E V hN (lerayHirschIndex N i hi) =
      stiefelWhitneyClass F E V (i + 1) := by
  obtain rfl : N = finrank ℝ F - 1 := by omega
  rw [stiefelWhitneyClass]
  split_ifs with h'
  · rfl
  · omega

private theorem lerayHirschCoordinates_eq_lerayHirschVector {N : ℕ}
    (hN : finrank ℝ F = N + 1) :
    lerayHirschCoordinates F E V hN =
      lerayHirschVector fun i : Fin (N + 1) ↦ stiefelWhitneyClass F E V (i + 1) := by
  ext j
  obtain ⟨i, hi, rfl⟩ := exists_eq_lerayHirschIndex j
  rw [lerayHirschCoordinates_lerayHirschIndex hN,
    lerayHirschVector_apply (fun i : Fin (N + 1) ↦ stiefelWhitneyClass F E V (i + 1)) ⟨i, by omega⟩]

/-- *The projective relation.* For a real vector bundle {lean}`E` of rank $`N + 1` over a compact
base, with line class $`a` of its projectivization $`P(E)` and projection $`\pi : P(E) \to B`,

$`a^{N + 1} = \sum_{i = 0}^{N} \pi^* w_{i + 1}(E) \smile a^{N - i}`.

Over $`\mathbb{F}_2` this is $`a^{N + 1} + w_1(E) a^N + \cdots + w_{N + 1}(E) = 0`. -/
theorem singularCohomologyPow_modTwoLineClass_eq_sum {N : ℕ} (hN : finrank ℝ F = N + 1) :
    TopCat.singularCohomologyPow (modTwoLineClass F E V) (N + 1) (mul_one _) =
      ∑ i : Fin (N + 1), (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))).singularCup
        (ZMod 2) (λ_ _).inv (λ_ _).hom (i + 1) (N - i) (N + 1) (by omega)
        (TopCat.singularCohomologyMap (projHom ℝ F E V) (i + 1)
          (stiefelWhitneyClass F E V (i + 1)))
        (TopCat.singularCohomologyPow (modTwoLineClass F E V) (N - i) (mul_one _)) := by
  rw [← lerayHirsch_lerayHirschCoordinates hN, lerayHirschCoordinates_eq_lerayHirschVector hN,
    lerayHirsch_lerayHirschVector]

/-- *The Stiefel–Whitney classes are characterized by the projective relation.* For a real vector
bundle {lean}`E` of rank $`N + 1` over a compact base, classes
$`c_{i+1} \in H^{i+1}(B; \mathbb{F}_2)` satisfy
$`a^{N + 1} = \sum_{i = 0}^{N} \pi^* c_{i+1} \smile a^{N - i}` exactly when they are the
Stiefel–Whitney classes $`w_{i + 1}(E)`. -/
theorem singularCohomologyPow_modTwoLineClass_eq_sum_iff {N : ℕ} (hN : finrank ℝ F = N + 1)
    (c : ∀ i : Fin (N + 1), (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) (i + 1)) :
    TopCat.singularCohomologyPow (modTwoLineClass F E V) (N + 1) (mul_one _) =
        ∑ i : Fin (N + 1), (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))).singularCup
          (ZMod 2) (λ_ _).inv (λ_ _).hom (i + 1) (N - i) (N + 1) (by omega)
          (TopCat.singularCohomologyMap (projHom ℝ F E V) (i + 1) (c i))
          (TopCat.singularCohomologyPow (modTwoLineClass F E V) (N - i) (mul_one _)) ↔
      ∀ i : Fin (N + 1), c i = stiefelWhitneyClass F E V (i + 1) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · -- Both families are the coordinates of `a^{N + 1}`, which the Leray–Hirsch map determines.
    have hv : lerayHirschVector c = lerayHirschCoordinates F E V hN :=
      (lerayHirsch_singularCohomologyPow_modTwoLineClass_bijective (E := E) (V := V) hN
        (N + 1)).1
        (by rw [lerayHirsch_lerayHirschVector, ← h, lerayHirsch_lerayHirschCoordinates])
    rw [← lerayHirschVector_apply c i, hv, lerayHirschCoordinates_lerayHirschIndex]
  · rw [singularCohomologyPow_modTwoLineClass_eq_sum hN]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]

/-- *The positive Stiefel–Whitney classes all vanish exactly when $`a^{N + 1} = 0`*, for a real
vector bundle of rank $`N + 1` over a compact base and the line class $`a` of its projectivization.
-/
theorem singularCohomologyPow_modTwoLineClass_eq_zero_iff {N : ℕ} (hN : finrank ℝ F = N + 1) :
    TopCat.singularCohomologyPow (modTwoLineClass F E V) (N + 1) (mul_one _) = 0 ↔
      ∀ i : Fin (N + 1), stiefelWhitneyClass F E V (i + 1) = 0 := by
  have h := singularCohomologyPow_modTwoLineClass_eq_sum_iff (E := E) (V := V) hN fun _ ↦ 0
  simp only [map_zero, LinearMap.zero_apply, Finset.sum_const_zero] at h
  exact h.trans (forall_congr' fun _ ↦ eq_comm)

/-! ### The projective relation in the cohomology ring -/

section RingRelation

variable (F E V) in
/-- *The projective relation of {lean}`E` in a cohomology ring.* For {lean}`E` of rank $`n`, a map
$`g : Y \to B` and a class $`\alpha \in H^1(Y; \mathbb{F}_2)`, the class
$`\sum_{i \le n} g^* w_i(E) \alpha^{n-i}` of the mod $`2` cohomology ring of {lean}`Y`. For the
projection $`\pi : P(E) \to B` and the line class $`a` it vanishes
({forward}`TauCeti.stiefelWhitneyRelation_projHom_modTwoLineClass`), which over $`\mathbb{F}_2` is
the projective relation $`a^n = \sum_{i = 1}^{n} \pi^* w_i(E) a^{n-i}`. -/
def stiefelWhitneyRelation {Y : TopCat.{0}} (g : Y ⟶ TopCat.of B)
    (α : Y.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1) :
    ⨁ n, (Y.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type) :=
  ∑ i ∈ Finset.range (finrank ℝ F + 1),
    TopCat.singularCohomologyAlgHom g (DirectSum.of _ i (stiefelWhitneyClass F E V i)) *
      DirectSum.of _ 1 α ^ (finrank ℝ F - i)

/-- The projective relation of {lean}`E` transported along {lean}`g` and evaluated at {lean}`α` is
$`\sum_{i \le n} g^* w_i(E) \alpha^{n-i}`. -/
theorem stiefelWhitneyRelation_def {Y : TopCat.{0}} (g : Y ⟶ TopCat.of B)
    (α : Y.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1) :
    stiefelWhitneyRelation F E V g α =
      ∑ i ∈ Finset.range (finrank ℝ F + 1),
        TopCat.singularCohomologyAlgHom g (DirectSum.of _ i (stiefelWhitneyClass F E V i)) *
          DirectSum.of _ 1 α ^ (finrank ℝ F - i) :=
  (rfl)

/-- *Naturality of the projective relation.* Pulled back along $`f : Z \to Y`, the relation
transported along $`g : Y \to B` and evaluated at {lean}`α` is the relation transported along
$`f \gg g` and evaluated at $`f^* \alpha`. -/
theorem singularCohomologyAlgHom_stiefelWhitneyRelation {Y Z : TopCat.{0}} (f : Z ⟶ Y)
    (g : Y ⟶ TopCat.of B)
    (α : Y.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1) :
    TopCat.singularCohomologyAlgHom f (stiefelWhitneyRelation F E V g α) =
      stiefelWhitneyRelation F E V (f ≫ g) (TopCat.singularCohomologyMap f 1 α) := by
  simp only [stiefelWhitneyRelation_def, map_sum, map_mul, map_pow,
    TopCat.singularCohomologyAlgHom_of, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply]

/-- *The projective relation in the cohomology ring.* For {lean}`E` of rank $`N + 1`, classes
$`c_{i+1} \in H^{i+1}(B; \mathbb{F}_2)` satisfy
$`a^{N + 1} = \sum_{i \le N} \pi^* c_{i+1} a^{N - i}` in the mod $`2` cohomology ring of $`P(E)`
exactly when they are the Stiefel–Whitney classes $`w_{i + 1}(E)`: the form of
{name}`TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum_iff` in the cohomology ring. -/
theorem of_modTwoLineClass_pow_eq_sum_iff {N : ℕ} (hN : finrank ℝ F = N + 1)
    (c : ∀ i : Fin (N + 1), (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) (i + 1)) :
    DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N + 1) =
        ∑ i : Fin (N + 1), TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
          (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
            (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) (i + 1) (c i)) *
            DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N - i) ↔
      ∀ i : Fin (N + 1), c i = stiefelWhitneyClass F E V (i + 1) := by
  rw [← singularCohomologyPow_modTwoLineClass_eq_sum_iff hN c,
    ← (DirectSum.of_injective (β := fun n ↦ ((TopCat.of (TotalSpace (ℙ ℝ V)
      (ProjectiveBundle ℝ F E V))).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) (N + 1)).eq_iff, map_sum,
    TopCat.of_singularCohomologyPow]
  simp only [TopCat.of_singularCup, TopCat.of_singularCohomologyPow,
    TopCat.singularCohomologyAlgHom_of]

omit [CompactSpace B] in
/-- For {lean}`E` of rank $`N + 1`, the sum $`\sum_{k \le N + 1} \pi^* d_k a^{N + 1 - k}` splits off
its term $`\pi^* d_0 a^{N + 1}`, leaving the sum $`\sum_{i \le N} \pi^* d_{i + 1} a^{N - i}` of the
projective relation. -/
private theorem sum_range_eq_add_sum_fin {N : ℕ}
    (d : ∀ k, (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) k) :
    ∑ k ∈ Finset.range (N + 1 + 1), TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
        (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
          (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) k (d k)) *
          DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N + 1 - k) =
      ∑ i : Fin (N + 1), TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
          (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
            (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) (i + 1) (d (i + 1))) *
            DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N - i) +
        TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
            (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
              (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) 0 (d 0)) *
          DirectSum.of _ 1 (modTwoLineClass F E V) ^ (N + 1) := by
  rw [Finset.sum_range_succ', Nat.sub_zero, Finset.sum_range]
  simp only [Nat.add_sub_add_right]

/-- *The projective relation of {lean}`E` vanishes.* In the mod $`2` cohomology ring of $`P(E)`,
$`\sum_{i \le n} \pi^* w_i(E) a^{n-i} = 0`: over $`\mathbb{F}_2` this is the projective relation
$`a^n = \sum_{i = 1}^{n} \pi^* w_i(E) a^{n-i}`. -/
theorem stiefelWhitneyRelation_projHom_modTwoLineClass :
    stiefelWhitneyRelation F E V (projHom ℝ F E V) (modTwoLineClass F E V) = 0 := by
  rcases Nat.eq_zero_or_pos (finrank ℝ F) with hF | hF
  · have : IsEmpty (TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V))) :=
      isEmpty_totalSpace_of_finrank_eq_zero hF
    exact Subsingleton.elim _ _
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero hF.ne'
  rw [stiefelWhitneyRelation_def, hN, sum_range_eq_add_sum_fin, stiefelWhitneyClass_zero,
    ← TopCat.one_singularCohomology, map_one, one_mul,
    (of_modTwoLineClass_pow_eq_sum_iff (E := E) (V := V) hN _).2 fun _ ↦ rfl,
    TauCeti.add_self_eq_zero_of_charTwo (ZMod 2)]

/-- *The projective relation of {lean}`E` is the only one.* If classes
$`d_k \in H^k(B; \mathbb{F}_2)` with $`d_0 = 1` satisfy $`\sum_{k \le n} \pi^* d_k a^{n-k} = 0` in
the mod $`2` cohomology ring of $`P(E)`, for {lean}`E` of rank $`n`, then $`d_k = w_k(E)` for
$`1 \le k \le n`. -/
theorem eq_stiefelWhitneyClass_of_sum_eq_zero
    (d : ∀ k, (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) k)
    (h0 : DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) 0 (d 0) = 1)
    (h : ∑ k ∈ Finset.range (finrank ℝ F + 1), TopCat.singularCohomologyAlgHom (projHom ℝ F E V)
      (DirectSum.of (fun n ↦ ((TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
        (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n : Type)) k (d k)) *
        DirectSum.of _ 1 (modTwoLineClass F E V) ^ (finrank ℝ F - k) = 0)
    {k : ℕ} (hk₀ : k ≠ 0) (hk : k ≤ finrank ℝ F) :
    d k = stiefelWhitneyClass F E V k := by
  obtain ⟨N, hN⟩ : ∃ N, finrank ℝ F = N + 1 := ⟨finrank ℝ F - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine (of_modTwoLineClass_pow_eq_sum_iff (E := E) (V := V) hN fun i ↦ d (i + 1)).1 ?_
    ⟨j, by omega⟩
  rw [hN, sum_range_eq_add_sum_fin, h0, map_one, one_mul] at h
  rw [eq_neg_of_add_eq_zero_right h, TauCeti.neg_eq_self_of_charTwo (ZMod 2)]

end RingRelation

/-- *The first Stiefel–Whitney class of a line bundle.* For a real line bundle {lean}`E` over a
compact base, the projection $`\pi : P(E) \to B` pulls $`w_1(E)` back to the line class $`a` of
$`P(E)`, the mod $`2` Euler class of its tautological line bundle, whose fibres are the fibres of
{lean}`E`. -/
theorem singularCohomologyMap_projHom_stiefelWhitneyClass_one (h : finrank ℝ F = 1) :
    TopCat.singularCohomologyMap (projHom ℝ F E V) 1 (stiefelWhitneyClass F E V 1) =
      modTwoLineClass F E V := by
  have := singularCohomologyPow_modTwoLineClass_eq_sum (E := E) (V := V) (N := 0) h
  rw [Fin.sum_univ_one, TopCat.singularCohomologyPow_one] at this
  rw [this]
  exact ((TopCat.of _).singularCup_singularCohomologyZeroOne_right _ _).symm.trans
    (congrArg _ (TopCat.singularCohomologyPow_zero _).symm)

/-- *A line bundle with a nowhere-vanishing section has $`w_1 = 0`.* For a real line bundle
{lean}`E` over a compact base with a continuous section {lean}`s` without zeros, such as the trivial
line bundle, the line class of $`P(E)` vanishes
({name}`TauCeti.ProjectiveBundle.modTwoLineClass_eq_zero_of_forall_ne_zero`), and the projection
$`P(E) \to B` is injective on cohomology. -/
theorem stiefelWhitneyClass_one_eq_zero_of_forall_ne_zero (h : finrank ℝ F = 1) {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) (hs₀ : ∀ b, s b ≠ 0) :
    stiefelWhitneyClass F E V 1 = 0 := by
  refine injective_singularCohomologyMap_projHom (V := V) (N := 0) h (modTwoLineClass F E V)
    span_singularCohomologyMap_fiberι_modTwoLineClass_eq_top 1 ?_
  rw [singularCohomologyMap_projHom_stiefelWhitneyClass_one h, map_zero,
    modTwoLineClass_eq_zero_of_forall_ne_zero h hs hs₀]

/-! ### Naturality -/

section Naturality

variable {B' : Type} [TopologicalSpace B'] [CompactSpace B'] {F' : Type}
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : B' → Type} [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  [VectorBundle ℝ F' E'] [ContinuousFiberNorm F' E'] [FiniteDimensional ℝ F']
  [Fact (finrank ℝ V = finrank ℝ F')]

/-- *Naturality of the Stiefel–Whitney classes.* Let $`g : B' \to B` be a continuous map of compact
spaces and $`\Phi(b) : E'(b) \simeq_{\ell i} E(g(b))` linear isometric equivalences of the fibres,
continuous as a map of total spaces. Then $`g^* w_i(E) = w_i(E')` for every {lean}`i`.

The map of projectivizations induced by {lean}`Φ` lies over {lean}`g` and pulls the line class of
$`P(E)` back to that of $`P(E')`
({name}`TauCeti.ProjectiveBundle.singularCohomologyMap_map_modTwoLineClass`), so it carries the
projective relation of {lean}`E` to a relation of the same form for {lean}`E'` with coefficients
$`g^* w_i(E)`; these coefficients are the Stiefel–Whitney classes of {lean}`E'`
({name}`TauCeti.singularCohomologyPow_modTwoLineClass_eq_sum_iff`). -/
theorem singularCohomologyMap_stiefelWhitneyClass {g : C(B', B)} {Φ : ∀ b, E' b ≃ₗᵢ[ℝ] E (g b)}
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F (g x.proj) (Φ x.proj x.snd))
    (i : ℕ) :
    TopCat.singularCohomologyMap (TopCat.ofHom g) i (stiefelWhitneyClass F E V i) =
      stiefelWhitneyClass F' E' V i := by
  have hFF : finrank ℝ F' = finrank ℝ F :=
    (Fact.out : finrank ℝ V = finrank ℝ F').symm.trans Fact.out
  rcases i with _ | i
  · rw [stiefelWhitneyClass_zero, stiefelWhitneyClass_zero,
      TauCeti.singularCohomologyMap_singularCohomologyZeroOne]
  by_cases hi : i + 1 ≤ finrank ℝ F
  swap
  · rw [stiefelWhitneyClass_eq_zero_of_finrank_lt (by omega),
      stiefelWhitneyClass_eq_zero_of_finrank_lt (by omega), map_zero]
  obtain ⟨N, hN⟩ : ∃ N, finrank ℝ F = N + 1 := ⟨finrank ℝ F - 1, by omega⟩
  let m : TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F' E' V)) ⟶
      TopCat.of (TotalSpace (ℙ ℝ V) (ProjectiveBundle ℝ F E V)) :=
    TopCat.ofHom ⟨ProjectiveBundle.map F F' V g Φ, ProjectiveBundle.continuous_map g Φ hΦ⟩
  -- The map of projectivizations lies over `g`.
  have hm : m ≫ projHom ℝ F E V = projHom ℝ F' E' V ≫ TopCat.ofHom g := rfl
  refine (singularCohomologyPow_modTwoLineClass_eq_sum_iff (E := E') (V := V) (hFF.trans hN)
    (fun j ↦ TopCat.singularCohomologyMap (TopCat.ofHom g) (j + 1)
      (stiefelWhitneyClass F E V (j + 1)))).1 ?_ ⟨i, by omega⟩
  -- Pull the projective relation of `E` back along the map of projectivizations.
  have h := congrArg (TopCat.singularCohomologyMap m (N + 1))
    (singularCohomologyPow_modTwoLineClass_eq_sum (E := E) (V := V) hN)
  rw [TopCat.singularCohomologyMap_singularCohomologyPow,
    ProjectiveBundle.singularCohomologyMap_map_modTwoLineClass hΦ, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TopCat.singularCup_naturality, TopCat.singularCohomologyMap_singularCohomologyPow,
    ProjectiveBundle.singularCohomologyMap_map_modTwoLineClass hΦ, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, hm, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply]

/-- *Isomorphic bundles have the same Stiefel–Whitney classes.* For linear isometric equivalences
$`\Phi(b) : E'(b) \simeq_{\ell i} E(b)` of the fibres of two bundles over the same compact base,
continuous as a map of total spaces, $`w_i(E') = w_i(E)` for every {lean}`i`. -/
theorem stiefelWhitneyClass_eq_of_linearIsometryEquiv {E' : B → Type}
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    [ContinuousFiberNorm F' E'] {Φ : ∀ b, E' b ≃ₗᵢ[ℝ] E b}
    (hΦ : Continuous fun x : TotalSpace F' E' ↦ TotalSpace.mk' F x.proj (Φ x.proj x.snd))
    (i : ℕ) : stiefelWhitneyClass F' E' V i = stiefelWhitneyClass F E V i := by
  rw [← singularCohomologyMap_stiefelWhitneyClass (g := ContinuousMap.id B) hΦ i]
  exact congrArg (· (stiefelWhitneyClass F E V i)) (TopCat.singularCohomologyMap_id _ i)

omit [Fact (finrank ℝ V = finrank ℝ F')] in
/-- *Stiefel–Whitney classes of a pullback.* For a continuous map $`g : B' \to B` of compact spaces,
$`w_i(g^* E) = g^* w_i(E)` for every {lean}`i`: the fibres of $`g^* E` are those of {lean}`E`, and
the canonical map $`g^* E \to E` is continuous on total spaces. -/
@[simp]
theorem stiefelWhitneyClass_pullback (g : C(B', B)) (i : ℕ) :
    stiefelWhitneyClass F ((g : B' → B) *ᵖ E) V i =
      TopCat.singularCohomologyMap (TopCat.ofHom g) i (stiefelWhitneyClass F E V i) :=
  (singularCohomologyMap_stiefelWhitneyClass (E' := (g : B' → B) *ᵖ E)
    (Φ := fun b ↦ LinearIsometryEquiv.refl ℝ (E (g b)))
    (Pullback.continuous_lift F E g) i).symm

end Naturality

/-- *The Stiefel–Whitney classes of a trivial bundle vanish in positive degrees.* The trivial bundle
$`B \times F` over a compact space is the pullback of the bundle {lean}`F` over a point along the
constant map, so its classes are pulled back from the cohomology of a point, which vanishes in
positive degrees. -/
theorem stiefelWhitneyClass_trivial_eq_zero (B : Type) [TopologicalSpace B] [CompactSpace B]
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fact (finrank ℝ V = finrank ℝ F)] {i : ℕ} (hi : i ≠ 0) :
    stiefelWhitneyClass F (Trivial B F) V i = 0 := by
  have hΦ : Continuous fun x : TotalSpace F (Trivial B F) ↦
      TotalSpace.mk' F (E := Trivial Unit F) (ContinuousMap.const B () x.proj)
        (LinearIsometryEquiv.refl ℝ F x.snd) :=
    (Trivial.isInducing_toProd Unit F).continuous_iff.2
      (continuous_const.prodMk (continuous_snd.comp (Trivial.isInducing_toProd B F).continuous))
  rw [← singularCohomologyMap_stiefelWhitneyClass (E := Trivial Unit F) (E' := Trivial B F)
    (g := ContinuousMap.const B ()) (Φ := fun _ ↦ LinearIsometryEquiv.refl ℝ F) hΦ i]
  have : Unique (TopCat.of Unit) := inferInstanceAs (Unique Unit)
  have := ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_point
    (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
    (TopCat.of Unit) hi)
  rw [Subsingleton.elim (stiefelWhitneyClass F (Trivial Unit F) V i) 0, map_zero]

/-- *A bundle with a continuous orthonormal frame has vanishing Stiefel–Whitney classes in positive
degrees.* If linear isometric equivalences $`\Phi(b) : E(b) \simeq_{\ell i} F'` onto a fixed inner
product space {lean}`F'` vary continuously on the total space, then $`w_i(E) = 0` for $`i \ne 0`:
the bundle is isometric to the trivial bundle $`B \times F'`, whose classes vanish in positive
degrees. -/
theorem stiefelWhitneyClass_eq_zero_of_linearIsometryEquiv {F' : Type} [NormedAddCommGroup F']
    [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] (Φ : ∀ b, E b ≃ₗᵢ[ℝ] F')
    (hΦ : Continuous fun v : TotalSpace F E ↦ Φ v.proj v.snd) {i : ℕ} (hi : i ≠ 0) :
    stiefelWhitneyClass F E V i = 0 := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨b⟩⟩
  · exact (ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty
      (R := 𝟙_ (ModuleCat.{0} (ZMod 2))) (k := ZMod 2) (M := 𝟙_ (ModuleCat.{0} (ZMod 2)))
      (TopCat.of B) i)).elim _ _
  -- The fibres of `E` have the dimension of both `F` and `F'`.
  have : Fact (finrank ℝ V = finrank ℝ F') :=
    ⟨(Fact.out : finrank ℝ V = finrank ℝ F).trans
      (((trivializationAt F E b).continuousLinearEquivAt ℝ b
        (mem_baseSet_trivializationAt F E b)).toLinearEquiv.finrank_eq.symm.trans
        (Φ b).toLinearEquiv.finrank_eq)⟩
  have hΦ' : Continuous fun v : TotalSpace F E ↦
      TotalSpace.mk' F' (E := Trivial B F') v.proj (Φ v.proj v.snd) :=
    (Trivial.isInducing_toProd B F').continuous_iff.2 ((FiberBundle.continuous_proj F E).prodMk hΦ)
  rw [stiefelWhitneyClass_eq_of_linearIsometryEquiv (E := Trivial B F') (Φ := Φ) hΦ' i,
    stiefelWhitneyClass_trivial_eq_zero B F' hi]

end TauCeti
