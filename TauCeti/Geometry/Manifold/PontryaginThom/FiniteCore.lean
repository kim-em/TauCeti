/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Shriek
public import TauCeti.Geometry.Manifold.PontryaginThom.Point
import Mathlib.Algebra.BigOperators.ModEq
import TauCeti.AlgebraicTopology.Cohomology.Point
import scripts.DocRoles

set_option doc.verso true

/-!
# The Pontryagin–Thom collapse of finitely many framed points

Let $`M` be a compact oriented $`k`-manifold, $`k \ge 1`, and $`\tau : S \times \mathbb{R}^k \to M`
a framed tube around a finite set of points: a core $`f : S \to M` with $`S` finite and discrete.
Each point $`f(s)` is itself the core of the framed tube $`v \mapsto \tau (s, v)`
({name}`TauCeti.IsFramedTube.comp_prodMap_const`), whose collapse $`M \to S^k` has degree $`\pm1`
({name}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`); this sign
records whether the framing at $`f(s)` agrees with the orientation of $`M`, when $`S^k` is oriented
by the chart $`\mathbb{R}^k \to S^k` of the complement of the basepoint
({name}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_iff`).

The collapse of the whole tube has as degree the sum of these signs
({forward}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_sum`): it is the signed count of
the framed points. Indeed the degree is the sum of the local indices of the collapse over its fibre
above the image of the origin, which is the core
({name}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_comp_eq_sum_localIndex`), and near
$`f(s)` the collapse of $`\tau` agrees with the collapse of the tube around the single point
$`f(s)`, since both read the normal coordinate on the open set $`\tau(\{s\} \times \mathbb{R}^k)`.
Reading each sign against one orientation of $`\mathbb{R}^k`, the degree is the sign of the chart
$`\mathbb{R}^k \to S^k` of the complement of the basepoint times the sum of the signs of the
framings ({forward}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_localIndex_mul_sum`). In
particular the degree has the parity of the number of points
({forward}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_modEq_card`): the mod-2 degree of the
collapse counts the framed points without orientations.

For instance, for two antipodal points $`e_0` and $`-e_0` of the circle with framings of the same
orientation the collapse has degree twice the sign of the framing at $`e_0` relative to the chart
$`\mathbb{R} \to S^1` of the complement of the basepoint
({name (scope := "TauCeti.Examples.Geometry.Manifold.PontryaginThom.Circle")}`TauCeti.Examples.PontryaginThomCircle.degree_twoPointTube`),
and with opposite orientations it has degree $`0`
({name (scope := "TauCeti.Examples.Geometry.Manifold.PontryaginThom.Circle")}`TauCeti.Examples.PontryaginThomCircle.degree_twoPointTube'`).

Capping with the fundamental class of $`M` reads the class $`c^*u` pulled back by the collapse $`c`
from a top-degree class $`u \in H^k(S^k; L)` as the signed core. When $`M` is path-connected,

$`[M] \frown c^*u = \varepsilon \cdot \sum_s \varepsilon_s \cdot [f(s)]\,\langle u, [S^k]\rangle`

in $`H_0(M; L)`
({forward}`TauCeti.IsFramedTube.singularCapAddHom_singularCohomologyMap_pontryaginThomSphereMap`),
where $`\varepsilon` is the sign of the chart $`\mathbb{R}^k \to S^k` of the complement of the
basepoint, $`\varepsilon_s` is the sign of the framing at $`s`, both read against one orientation of
$`\mathbb{R}^k`, and $`[f(s)]\, r \in H_0(M; L)` is the class of the point $`f(s)` with coefficient
$`r`. For a single framed point this is
$`[M] \frown c^*u = \deg c \cdot [x]\,\langle u, [S^k]\rangle`, with the point counted positively
exactly when its framing agrees with the orientation of $`M` relative to the chart of the sphere.
For the empty core the collapse is constant, and $`c^*u = 0` already in cohomology
({forward}`TauCeti.singularCohomologyMap_pontryaginThomSphereMap_eq_zero_of_isEmpty`), matching the
vanishing of the class of the empty core.

## Main results

* {forward}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_sum`: the collapse of a framed
  tube with finite core has degree the sum of the degrees of the collapses of its points.
* {forward}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_eq_localIndex_mul_sum`: this degree
  is the sign of the chart of the sphere times the sum of the signs of the framings.
* {forward}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_modEq_card`: this degree is
  congruent to the number of points modulo $`2`.
* {forward}`TauCeti.IsFramedTube.singularCapAddHom_singularCohomologyMap_pontryaginThomSphereMap`:
  $`[M] \frown c^*u` is the signed sum of the classes of the framed points, scaled by
  $`\langle u, [S^k]\rangle`.
* {forward}`TauCeti.singularCohomologyMap_pontryaginThomSphereMap_eq_zero_of_isEmpty`: the
  collapse of the empty core induces zero in positive-degree cohomology.

## References

* J. W. Milnor, _Topology from the Differentiable Viewpoint_, University Press of Virginia,
  1965, §7 (the Pontryagin construction) and §5 (the degree as a signed count of preimages).
-/

public section

open CategoryTheory MonoidalCategory Function Metric Module Set Topology

namespace TauCeti

namespace IsFramedTube

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {k : ℕ}
  (o : HomologicalOrientation M E k)
  (o' : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (EuclideanSpace ℝ (Fin k)) k)
  (hE : finrank ℝ E = k)

/-- *The degree of a collapse is the signed count of the framed points.* Let
$`\tau : S \times \mathbb{R}^k \to M` be a framed tube in a compact oriented {lean}`k`-manifold,
$`k \ge 1`, around a finite discrete core {lean}`S`. Then the degree of the Pontryagin–Thom collapse
$`M \to S^k` is the sum, over $`s \in S`, of the degrees of the collapses of the tubes
$`v \mapsto \tau (s, v)` around the single points $`f(s)`, each of which is $`\pm1`
({name}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`). -/
theorem degree_pontryaginThomSphereMap_eq_sum {S : Type} [TopologicalSpace S] [Fintype S]
    [DiscreteTopology S] {f : S → M} {τ : S × (Fin k → ℝ) → M} (h : IsFramedTube f τ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) =
      ∑ s, o.degree o' hE (pontryaginThomSphereMap
        (h.comp_prodMap_const (isOpen_discrete {s})).isOpenEmbedding s₀) := by
  have hfin : (ContinuousMap.id M ⁻¹' range f).Finite := by simpa using finite_range f
  have hset : hfin.toFinset = Finset.univ.map ⟨f, h.isEmbedding.injective⟩ := by ext; simp
  have hdeg := h.degree_pontryaginThomSphereMap_comp_eq_sum_localIndex o o' hE s₀ hk
    (ContinuousMap.id M) hfin
  rw [ContinuousMap.comp_id, hset, Finset.sum_map] at hdeg
  simp only [Function.Embedding.coeFn_mk] at hdeg
  rw [hdeg]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  -- Near `f s` the two collapses agree, so their local indices there agree.
  rw [degree_pontryaginThomSphereMap_point_eq_localIndex o o' hE
    (h.comp_prodMap_const (isOpen_discrete {s})) s₀ hk]
  refine o.localIndex_congr o' finrank_euclideanSpace_fin ?_
  have hc := h.pontryaginThomCollapse_eventuallyEq_comp_prodMap_const (isOpen_discrete {s})
  filter_upwards [hc] with m hm
  simp [coe_pontryaginThomSphereMap, hm]

/-- *The degree of a collapse is the signed count of the framings.* Let
$`\tau : S \times \mathbb{R}^k \to M` be a framed tube in a compact oriented {lean}`k`-manifold,
$`k \ge 1`, around a finite discrete core {lean}`S`, and {lean}`oV` an orientation of
$`\mathbb{R}^k`. Then the degree of the Pontryagin–Thom collapse $`M \to S^k` is the sign of the
chart $`\mathbb{R}^k \to S^k` of the complement of the basepoint times the sum, over $`s \in S`, of
the signs of the framings $`v \mapsto \tau (s, v)`, all read against {lean}`oV`. -/
theorem degree_pontryaginThomSphereMap_eq_localIndex_mul_sum
    (oV : HomologicalOrientation (Fin k → ℝ) (Fin k → ℝ) k) {S : Type} [TopologicalSpace S]
    [Fintype S] [DiscreteTopology S] {f : S → M} {τ : S × (Fin k → ℝ) → M}
    (h : IsFramedTube f τ) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) =
      oV.localIndex o' (onePointSphereChart k s₀) 0 * ∑ s, oV.localIndex o (h.framing s) 0 := by
  rw [h.degree_pontryaginThomSphereMap_eq_sum o o' hE s₀ hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : IsOpen ({s} : Set S) := isOpen_discrete {s}
  rw [(h.comp_prodMap_const hs).degree_pontryaginThomSphereMap_point_eq_localIndex_mul_localIndex
      o o' hE oV s₀ hk, h.framing_comp_prodMap_const hs]

/-- *The mod-2 degree of a collapse counts the framed points.* The Pontryagin–Thom collapse
$`M \to S^k` of a framed tube around a finite discrete core {lean}`S` in a compact oriented
{lean}`k`-manifold, $`k \ge 1`, has degree congruent modulo $`2` to the number of points of
{lean}`S`. -/
theorem degree_pontryaginThomSphereMap_modEq_card {S : Type} [TopologicalSpace S] [Fintype S]
    [DiscreteTopology S] {f : S → M} {τ : S × (Fin k → ℝ) → M} (h : IsFramedTube f τ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k) :
    o.degree o' hE (pontryaginThomSphereMap h.isOpenEmbedding s₀) ≡ Fintype.card S [ZMOD 2] := by
  rw [h.degree_pontryaginThomSphereMap_eq_sum o o' hE s₀ hk, Fintype.card_eq_sum_ones,
    Nat.cast_sum, Nat.cast_one]
  refine Int.ModEq.sum fun s _ ↦ ?_
  -- Each framed point contributes `±1`, which is `1` modulo `2`.
  rcases (h.comp_prodMap_const (isOpen_discrete {s}))
    |>.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one o o' hE s₀ hk with hs | hs <;>
    simp [hs, Int.ModEq]

section Cap

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- *Capping with the class of a collapse gives the signed core.* Let
$`\tau : S \times \mathbb{R}^k \to M` be a framed tube in a compact path-connected oriented
{lean}`k`-manifold, $`k \ge 1`, around a finite discrete core $`f : S \to M`, let $`c : M \to S^k`
be its collapse and $`u \in H^k(S^k; L)`. Then
$`[M] \frown c^*u = \varepsilon \cdot \sum_s \varepsilon_s \cdot [f(s)]\,\langle u, [S^k]\rangle` in
$`H_0(M; L)`, where $`\varepsilon` is the sign of the chart $`\mathbb{R}^k \to S^k` of the
complement of the basepoint and $`\varepsilon_s` the sign of the framing at $`s`, both read against
an orientation {lean}`oV` of $`\mathbb{R}^k`, and $`\langle u, [S^k]\rangle \in L` is the
augmentation of $`[S^k] \frown u`. -/
theorem singularCapAddHom_singularCohomologyMap_pontryaginThomSphereMap [PathConnectedSpace M]
    (oV : HomologicalOrientation (Fin k → ℝ) (Fin k → ℝ) k) {S : Type} [TopologicalSpace S]
    [Fintype S] [DiscreteTopology S] {f : S → M} {τ : S × (Fin k → ℝ) → M}
    (h : IsFramedTube f τ) (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (hk : 1 ≤ k)
    (L : ModuleCat.{0} ℤ)
    (u : (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L k) :
    (TopCat.of M).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom (Nat.add_zero k)
        (o.fundamentalClass hE) ((TopCat.singularCohomologyMap
          (TopCat.ofHom (pontryaginThomSphereMap h.isOpenEmbedding s₀)) k).hom u) =
      oV.localIndex o' (onePointSphereChart k s₀) 0 • ∑ s, oV.localIndex o (h.framing s) 0 •
        (singularHomology₀Section L (X := TopCat.of M) (f s)).hom
          (((TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).singularHomology₀ε L).hom
            ((TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)).singularCapAddHom ℤ
              (ρ_ _).inv (ρ_ L).hom (Nat.add_zero k)
              (o'.fundamentalClass finrank_euclideanSpace_fin) u)) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    connectedSpace_euclideanSphere (by rw [Fintype.card_fin]; omega)
  obtain ⟨x⟩ := ‹PathConnectedSpace M›.nonempty
  rw [o.singularCapAddHom_singularCohomologyMap_eq_degree_smul hE o' finrank_euclideanSpace_fin L
    _ u x, h.degree_pontryaginThomSphereMap_eq_localIndex_mul_sum o o' hE oV s₀ hk, mul_smul]
  -- Distribute the sum of the signs over the class. The `ℤ`-action here is `zsmul`, not the
  -- `Module ℤ` structure of the `ModuleCat ℤ` carrier, so `Finset.sum_smul` is given the module
  -- `AddCommGroup.toIntModule`; `rw`/`simp` with the synthesized instance find no match.
  refine congrArg _ ((@Finset.sum_smul _ _ _ _ _ (AddCommGroup.toIntModule _) _ _ _).trans
    (Finset.sum_congr rfl fun s _ ↦ ?_))
  -- On a path-connected space every point has the same class.
  rw [singularHomology₀Section_eq_of_pathConnectedSpace L (X := TopCat.of M) x (f s)]

end Cap

end IsFramedTube

/-- *The collapse of the empty core vanishes in cohomology.* For a tube with empty core, the
Pontryagin–Thom collapse $`M \to S^k` is the constant map to the basepoint, so it induces zero on
singular cohomology in every positive degree. -/
theorem singularCohomologyMap_pontryaginThomSphereMap_eq_zero_of_isEmpty {M : Type}
    [TopologicalSpace M] [T2Space M] {k : ℕ} {C : Type*} [Category C]
    [Limits.HasCoproducts.{0} C] [Abelian C] {R : C} {K : Type*} [Ring K] [Linear K C] {N : C}
    {S : Type} [TopologicalSpace S] [CompactSpace S] [IsEmpty S]
    {τ : S × (Fin k → ℝ) → M} (hτ : IsOpenEmbedding τ)
    (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) {n : ℕ} (hn : n ≠ 0) :
    TopCat.singularCohomologyMap (R := R) (k := K) (M := N)
      (TopCat.ofHom (pontryaginThomSphereMap hτ s₀)) n = 0 :=
  TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic
    ⟨s₀, by rw [TopCat.hom_ofHom, pontryaginThomSphereMap_eq_const_of_isEmpty]⟩ hn

end TauCeti
