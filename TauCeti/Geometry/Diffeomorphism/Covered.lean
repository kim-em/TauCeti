/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.Geometry.Diffeomorphism.Evaluation
public import TauCeti.Geometry.Diffeomorphism.LieGroup
public import TauCeti.Topology.MappingSpace.Evaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# Manifolds covered by diffeomorphisms

Let $`M` be a compact boundaryless $`C^n` manifold of dimension $`d`, oriented by $`o`, and let
$`\operatorname{Diff}(M) = M \simeq_{\mathrm{m}}^{n} M`, the group of $`C^n` diffeomorphisms of $`M`
for the model $`\mathcal{I}(\mathbb{R}, E)`, carry the weak Whitney topology. Evaluation at a base
point $`x_0` is a continuous map $`\operatorname{ev} : \operatorname{Diff}(M) \to M`,
$`\varphi \mapsto \varphi x_0` ({name}`Diffeomorph.evalAt`). For an integer $`\mathcal{l}`, the
manifold $`M` is *$`\mathcal{l}`-covered by diffeomorphisms* at $`x_0` if some class
$`A \in H_d(\operatorname{Diff}(M); \mathbb{Z})` satisfies
$`\operatorname{ev}_* A = \mathcal{l} \cdot [M]`
({forward}`TauCeti.HomologicalOrientation.IsCoveredByDiffeomorphisms`). For $`\mathcal{l} = 1` this
says that $`M` is covered by diffeomorphisms; for $`\mathcal{l} > 0` it is the variant where
evaluation reaches a nonzero multiple of the fundamental class. Every manifold is $`0`-covered, so
only $`\mathcal{l} \ne 0` carries information.

These conditions are the input of the abundance criterion for 2-spheres of
Barraud–Damian–Humilière–Oancea (their Propositions 6.29 and 6.33): a closed connected oriented
manifold that is $`\mathcal{l}`-covered by diffeomorphisms for some $`\mathcal{l} > 0` and is not a
$`K(\pi, 1)`, and such that either $`\pi_2 \ne 0` or its first nontrivial homotopy group in degree
at least $`3` is not $`\mathcal{l}`-torsion, carries a class of maps of the 2-sphere living over its
fundamental class. This file provides the condition and the ways it is established:

* a family of diffeomorphisms $`\varphi : Z \to \operatorname{Diff}(M)` and a class
  $`a \in H_d(Z; \mathbb{Z})` whose image under $`ev \circ \varphi` is $`\mathcal{l} \cdot [M]`; in
  particular a family parametrized by a compact oriented $`d`-manifold $`P` with
  $`(\operatorname{ev} \circ \varphi)_*[P] = \mathcal{l} \cdot [M]`, such as a rotation family of
  spheres;
* a continuous section $`\sigma : M \to \operatorname{Diff}(M)` of evaluation, $`\sigma x x_0 = x`,
  which makes $`M` covered;
* a jointly smooth action of a group $`G` on $`M`, through the orbit map $`g \mapsto g \cdot x_0`:
  if it sends a class of $`H_d(G; \mathbb{Z})` to $`\mathcal{l} \cdot [M]`, then $`M` is
  $`\mathcal{l}`-covered;
* a compact Lie group is covered by diffeomorphisms, through left translations.

The condition is invariant under reversing the orientation and does not depend on the base point
within a path component, since evaluations at two points joined by a path are homotopic.

## Main definitions

* {forward}`TauCeti.HomologicalOrientation.IsCoveredByDiffeomorphisms` applied to o, hd, n, x₀ and
  ℓ: some class of $`H_d(\operatorname{Diff}(M); \mathbb{Z})` evaluates at $`x_0` to
  $`\mathcal{l} \cdot [M]`, characterized by
  {forward (full := TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_iff)}`isCoveredByDiffeomorphisms_iff`.

## Main results

* {forward (full := TauCeti.HomologicalOrientation.IsCoveredByDiffeomorphisms.of_homologyMap)}`IsCoveredByDiffeomorphisms.of_homologyMap`,
  {forward (full := TauCeti.HomologicalOrientation.IsCoveredByDiffeomorphisms.of_mapFundamentalClass)}`IsCoveredByDiffeomorphisms.of_mapFundamentalClass`:
  the condition from a family of diffeomorphisms.
* {forward (full := TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_of_section)}`isCoveredByDiffeomorphisms_of_section`:
  a section of evaluation makes $`M` covered.
* {forward (full := TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_of_smul)}`isCoveredByDiffeomorphisms_of_smul`:
  the condition from a smooth group action.
* {forward (full := TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_of_lieGroup)}`isCoveredByDiffeomorphisms_of_lieGroup`:
  compact Lie groups are covered by diffeomorphisms.
* {forward (full := TauCeti.HomologicalOrientation.IsCoveredByDiffeomorphisms.mul_left)}`IsCoveredByDiffeomorphisms.mul_left`:
  multiples of $`\mathcal{l}`.
* {forward (full := TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_neg)}`isCoveredByDiffeomorphisms_neg`:
  independence of the orientation.
* {forward (full := TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_iff_of_joined)}`isCoveredByDiffeomorphisms_iff_of_joined`,
  {forward (full := TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_iff_of_pathConnectedSpace)}`isCoveredByDiffeomorphisms_iff_of_pathConnectedSpace`,
  {forward (full := TauCeti.HomologicalOrientation.isCoveredByDiffeomorphisms_iff_of_preconnectedSpace)}`isCoveredByDiffeomorphisms_iff_of_preconnectedSpace`:
  independence of the base point and homological orientation.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4.3, Definitions 6.26 and 6.32,
  Example 6.28 and Example 6.30.
* C. Viterbo, _Inverse reduction inequalities for spectral numbers and applications_,
  arXiv:2203.13172, Definition 6.1.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Module
open scoped Manifold ContDiff TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

namespace HomologicalOrientation

section Covered

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [CompactSpace M]
  {d : ℕ} (o : HomologicalOrientation M E d) (hd : finrank ℝ E = d)
  (n : ℕ∞ω) [IsManifold 𝓘(ℝ, E) n M]

/-- A compact oriented {lean}`d`-manifold {lean}`M` is *{lean}`ℓ`-covered by diffeomorphisms* at the
base point {lean}`x₀` if some class $`A \in H_d(\operatorname{Diff}(M); \mathbb{Z})` is sent to
$`\mathcal{l} \cdot [M]` by evaluation at {lean}`x₀`, $`\operatorname{Diff}(M) \to M`,
$`\varphi \mapsto \varphi x_0`. Here $`\operatorname{Diff}(M)` is the group of $`C^n`
diffeomorphisms of {lean}`M` with the weak Whitney topology. For $`\mathcal{l} = 1` this is the
condition that {lean}`M` is covered by diffeomorphisms. The condition holds trivially for
$`\mathcal{l} = 0`. -/
def IsCoveredByDiffeomorphisms (x₀ : M) (ℓ : ℤ) : Prop :=
  ∃ A : ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (M ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)),
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom (Diffeomorph.evalAt x₀))).hom A =
      ℓ • o.mapFundamentalClass hd (ContinuousMap.id M)

/-- Unfolding {name}`IsCoveredByDiffeomorphisms`: some class of
$`H_d(\operatorname{Diff}(M); \mathbb{Z})` evaluates at {lean}`x₀` to $`\mathcal{l} \cdot [M]`. -/
theorem isCoveredByDiffeomorphisms_iff (x₀ : M) (ℓ : ℤ) :
    o.IsCoveredByDiffeomorphisms hd n x₀ ℓ ↔
      ∃ A : ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (M ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)),
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom (Diffeomorph.evalAt x₀))).hom A =
          ℓ • o.mapFundamentalClass hd (ContinuousMap.id M) :=
  Iff.rfl

variable {o hd n}

/-- *Covering by a family of diffeomorphisms.* If a continuous family
$`\varphi : Z \to \operatorname{Diff}(M)` and a class $`a \in H_d(Z; \mathbb{Z})` satisfy
$`(\operatorname{ev} \circ \varphi)_* a = \mathcal{l} \cdot [M]`, then {lean}`M` is
{lean}`ℓ`-covered by diffeomorphisms, with $`A = \varphi_* a`. -/
theorem IsCoveredByDiffeomorphisms.of_homologyMap {Z : Type} [TopologicalSpace Z]
    (φ : C(Z, M ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)) {x₀ : M} {ℓ : ℤ}
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of Z))
    (h : (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom ((Diffeomorph.evalAt x₀).comp φ))).hom a =
      ℓ • o.mapFundamentalClass hd (ContinuousMap.id M)) :
    o.IsCoveredByDiffeomorphisms hd n x₀ ℓ := by
  refine ⟨(((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom φ)).hom a, ?_⟩
  rw [← h, TopCat.ofHom_comp, Functor.map_comp, ModuleCat.comp_apply]

/-- *Covering by a family of diffeomorphisms parametrized by a manifold.* If a continuous family
$`\varphi : P \to \operatorname{Diff}(M)` parametrized by a compact oriented {lean}`d`-manifold
{lean}`P` satisfies $`(\operatorname{ev} \circ \varphi)_*[P] = \mathcal{l} \cdot [M]`, then
{lean}`M` is {lean}`ℓ`-covered by diffeomorphisms. When {lean}`P` is connected this says that
$`ev \circ \varphi : P \to M` has degree {lean}`ℓ`. -/
theorem IsCoveredByDiffeomorphisms.of_mapFundamentalClass {F P : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P] [T2Space P] [ChartedSpace F P]
    [CompactSpace P] (o' : HomologicalOrientation P F d) (hF : finrank ℝ F = d)
    (φ : C(P, M ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)) {x₀ : M} {ℓ : ℤ}
    (h : o'.mapFundamentalClass hF ((Diffeomorph.evalAt x₀).comp φ) =
      ℓ • o.mapFundamentalClass hd (ContinuousMap.id M)) :
    o.IsCoveredByDiffeomorphisms hd n x₀ ℓ :=
  .of_homologyMap φ (o'.fundamentalClass hF) (by rwa [mapFundamentalClass_def] at h)

variable (o hd n)

/-- Every manifold is $`0`-covered by diffeomorphisms. -/
theorem isCoveredByDiffeomorphisms_zero (x₀ : M) : o.IsCoveredByDiffeomorphisms hd n x₀ 0 :=
  ⟨0, by rw [map_zero, zero_smul]⟩

/-- *A section of evaluation covers the manifold* (Example 6.28 of Barraud–Damian–Humilière–Oancea).
If a continuous family of diffeomorphisms $`\sigma : M \to \operatorname{Diff}(M)` satisfies
$`\sigma x x_0 = x` for every $`x`, then {lean}`M` is covered by diffeomorphisms at {lean}`x₀`, with
$`A = \sigma_*[M]`. -/
theorem isCoveredByDiffeomorphisms_of_section {x₀ : M} (σ : C(M, M ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M))
    (hσ : ∀ x, σ x x₀ = x) : o.IsCoveredByDiffeomorphisms hd n x₀ 1 :=
  .of_mapFundamentalClass o hd σ (by
    rw [one_smul]
    congr 1
    ext x
    simp [hσ])

/-- *Covering through a smooth group action.* Let a group {lean}`G`, a $`C^n` manifold, act on
{lean}`M` by a jointly $`C^n` action. If the orbit map $`f : G \to M`, $`g \mapsto g \cdot x_0`,
sends a class $`a \in H_d(G; \mathbb{Z})` to $`\mathcal{l} \cdot [M]`, then {lean}`M` is
{lean}`ℓ`-covered by diffeomorphisms at {lean}`x₀`: the action is a continuous map
$`G \to \operatorname{Diff}(M)` ({name}`Diffeomorph.smulContinuousMonoidHom`) whose composite with
evaluation at {lean}`x₀` is the orbit map. -/
theorem isCoveredByDiffeomorphisms_of_smul {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {G : Type} [TopologicalSpace G]
    [ChartedSpace H G] [IsManifold I n G] [Group G] [MulAction G M]
    [ContMDiffSMul I 𝓘(ℝ, E) n G M] {x₀ : M} (f : C(G, M)) (hf : ∀ g, f g = g • x₀) {ℓ : ℤ}
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of G))
    (h : (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom f)).hom a = ℓ • o.mapFundamentalClass hd (ContinuousMap.id M)) :
    o.IsCoveredByDiffeomorphisms hd n x₀ ℓ := by
  refine .of_homologyMap (Diffeomorph.smulContinuousMonoidHom I 𝓘(ℝ, E) n G M).toContinuousMap a ?_
  convert h
  ext g
  simp [hf]

variable {o hd n}

/-- If {lean}`M` is {lean}`ℓ`-covered by diffeomorphisms, it is $`k \cdot \mathcal{l}`-covered for
every integer {lean}`k`. -/
theorem IsCoveredByDiffeomorphisms.mul_left {x₀ : M} {ℓ : ℤ}
    (h : o.IsCoveredByDiffeomorphisms hd n x₀ ℓ) (k : ℤ) :
    o.IsCoveredByDiffeomorphisms hd n x₀ (k * ℓ) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨k • A, by rw [map_zsmul, hA, mul_smul]⟩

/-- A manifold covered by diffeomorphisms is {lean}`ℓ`-covered for every {lean}`ℓ`. -/
theorem IsCoveredByDiffeomorphisms.of_one {x₀ : M} (h : o.IsCoveredByDiffeomorphisms hd n x₀ 1)
    (ℓ : ℤ) : o.IsCoveredByDiffeomorphisms hd n x₀ ℓ := by
  simpa using h.mul_left ℓ

/-- Covering by diffeomorphisms does not depend on the orientation. -/
@[simp]
theorem isCoveredByDiffeomorphisms_neg {x₀ : M} {ℓ : ℤ} :
    (-o).IsCoveredByDiffeomorphisms hd n x₀ ℓ ↔ o.IsCoveredByDiffeomorphisms hd n x₀ ℓ := by
  refine ⟨fun ⟨A, hA⟩ ↦ ⟨-A, ?_⟩, fun ⟨A, hA⟩ ↦ ⟨-A, ?_⟩⟩
  · rw [map_neg, hA, mapFundamentalClass_neg, zsmul_neg, neg_neg]
  · rw [map_neg, hA, mapFundamentalClass_neg, zsmul_neg]

/-- *Independence of the base point along a path.* At two points joined by a path, {lean}`M` is
{lean}`ℓ`-covered by diffeomorphisms at one exactly when it is at the other: the two evaluations are
homotopic, so they induce the same map on homology. -/
theorem isCoveredByDiffeomorphisms_iff_of_joined {x₀ x₁ : M} (hx : Joined x₀ x₁) {ℓ : ℤ} :
    o.IsCoveredByDiffeomorphisms hd n x₀ ℓ ↔ o.IsCoveredByDiffeomorphisms hd n x₁ ℓ := by
  have H : (Diffeomorph.evalAt (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (n := n) (N := M) x₀).Homotopy
      (Diffeomorph.evalAt x₁) :=
    hx.somePath.evalHomotopy (Diffeomorph.evalAt_apply x₀) (Diffeomorph.evalAt_apply x₁)
  have heq : ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom (Diffeomorph.evalAt (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (n := n) (N := M) x₀)) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (Diffeomorph.evalAt x₁)) :=
    TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor (C := ModuleCat.{0} ℤ) H _ d
  simp only [IsCoveredByDiffeomorphisms, heq]

/-- On a path-connected manifold, covering by diffeomorphisms does not depend on the base
point. -/
theorem isCoveredByDiffeomorphisms_iff_of_pathConnectedSpace [PathConnectedSpace M] (x₀ x₁ : M)
    {ℓ : ℤ} :
    o.IsCoveredByDiffeomorphisms hd n x₀ ℓ ↔ o.IsCoveredByDiffeomorphisms hd n x₁ ℓ :=
  isCoveredByDiffeomorphisms_iff_of_joined (PathConnectedSpace.joined x₀ x₁)

/-- On a preconnected manifold, covering by diffeomorphisms does not depend on the homological
orientation or the base point. -/
theorem isCoveredByDiffeomorphisms_iff_of_preconnectedSpace [PreconnectedSpace M]
    (o o' : HomologicalOrientation M E d) (x₀ x₁ : M) {ℓ : ℤ} :
    o.IsCoveredByDiffeomorphisms hd n x₀ ℓ ↔ o'.IsCoveredByDiffeomorphisms hd n x₁ ℓ := by
  have : ConnectedSpace M := { toNonempty := ⟨x₀⟩ }
  have := ChartedSpace.locallyPathConnectedSpace E M
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := M)
  rcases eq_or_eq_neg hd o o' with rfl | rfl
  · exact isCoveredByDiffeomorphisms_iff_of_pathConnectedSpace x₀ x₁
  · exact (isCoveredByDiffeomorphisms_iff_of_pathConnectedSpace x₀ x₁).trans
      isCoveredByDiffeomorphisms_neg.symm

end Covered

section LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [CompactSpace M]
  {d : ℕ} (o : HomologicalOrientation M E d) (hd : finrank ℝ E = d)
  (n : ℕ∞ω) [Group M] [LieGroup 𝓘(ℝ, E) n M]

/-- *Compact Lie groups are covered by diffeomorphisms* (Example 6.30 of
Barraud–Damian–Humilière–Oancea). For a compact $`C^n` Lie group {lean}`M`, the left translations by
$`g \cdot x_0^{-1}` form a continuous section of evaluation at {lean}`x₀`
({name}`TauCeti.Lie.leftTranslationSection`).
-/
theorem isCoveredByDiffeomorphisms_of_lieGroup (x₀ : M) :
    o.IsCoveredByDiffeomorphisms hd n x₀ 1 :=
  o.isCoveredByDiffeomorphisms_of_section hd n (Lie.leftTranslationSection 𝓘(ℝ, E) n x₀)
    (Lie.leftTranslationSection_apply_self x₀)

end LieGroup

end HomologicalOrientation

end TauCeti
