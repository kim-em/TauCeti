/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra.GroupLieAlgebra
public import TauCeti.Geometry.Lie.Subgroup.Weyl.AdjointOrbit
public import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite
public import TauCeti.Geometry.Symplectic.Coadjoint.Height.RootPlane
public import TauCeti.RepresentationTheory.OrbitSpace
import TauCeti.Geometry.Lie.Subgroup.Torus.OrbitType
import TauCeti.Geometry.Lie.Subgroup.Weyl.OrbitSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl group indexes the critical points of a regular height

Let $`T` be a torus of a compact Lie group $`G`, with Lie algebra $`\mathfrak{t}` and Weyl group
$`W = N(T) / T` acting on $`\mathfrak{t}` by {name}`Subgroup.weylAdjointRepresentation`. Let $`B` be
an {name (full := TauCeti.Lie.Ad)}`Ad`-invariant bilinear form on
$`\mathfrak{g} = \operatorname{GroupLieAlgebra}(I, G)`, possibly degenerate, and let
$`e : \operatorname{LeftInvariantDerivation}(I, G) \simeq \mathfrak{g}` be evaluation at the
identity. For $`\mu \in \mathfrak{t}`, let $`O = G / G_{\nu}` be the coadjoint orbit of
$`\nu = B(e(\mu))`, with orbit map $`\Phi : [g] \mapsto \operatorname{Ad}^*_g \nu`.

Since $`T` fixes $`\nu`, a representative $`n \in N(T)` of $`w \in W` gives a well-defined point
$`[n_w]` of $`O` with $`\Phi([n_w]) = B(e(w \mu))`. If $`T` is maximal, the points $`[n_w]` are
exactly the points fixed by $`T`, or equivalently the _torus points_ of $`O`, those with
$`\Phi(x) = B(e(q))` for some $`q \in \mathfrak{t}`.

Every $`[n_w]` is a critical point of the height $`f_X(x) = \Phi(x)(e(X))` for every
$`X \in \mathfrak{t}`. If $`X` is _regular_, in the sense that every element commuting with $`X`
lies in $`\mathfrak{t}`, then $`T` is maximal and the critical set is precisely the finite set of
Weyl group points.

When $`B` has trivial left radical, $`[n_w] = [n_w']` exactly when $`w \mu = w' \mu`. Thus for
regular $`X` the critical points are indexed by $`W / W_{\mu}`, where $`W_{\mu}` is the stabilizer
of $`\mu` in $`W`. In particular there are $`[W : W_{\mu}]` critical points, or $`|W|` if this
stabilizer is trivial. For a degenerate form different Weyl orbit points may give the same covector.

In a root-plane decomposition of $`\mathfrak{g}` over $`\mathfrak{t}`, an element $`X` at which no
root of a nonzero plane vanishes is regular
({name}`TauCeti.IsRootPlaneDecomposition.mem_lieSubalgebraOfSubgroup_of_lie_eq_zero`). Thus the
range formula and, for separating forms, the bijection apply
({forward}`TauCeti.IsRootPlaneDecomposition.criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit`,
{forward}`TauCeti.IsRootPlaneDecomposition.weylQuotientEquivCriticalPoints`). For two-dimensional
planes, the Morse index of $`f_X` at the critical point $`[n_w]` is
$`2 \, \#\{i \mid \alpha_i(w \mu) \alpha_i(X) > 0\}`
({forward (full := TauCeti.IsRootPlaneDecomposition.manifoldMorseIndex_normalizerQuotientToCoadjointOrbit_eq_two_mul_card)}`manifoldMorseIndex_normalizerQuotientToCoadjointOrbit_eq_two_mul_card`,
in the same namespace).

## Main definitions

* {forward}`TauCeti.Lie.normalizerQuotientToCoadjointOrbit`: the point $`[n_w]` of the coadjoint
  orbit of $`B(e(\mu))` represented by a Weyl group element $`w`.
* {forward}`TauCeti.Lie.weylQuotientEquivCriticalPoints`: for a regular height, the bijection
  $`W / W_{\mu} \simeq \operatorname{Crit}(f_X)` for a separating invariant form.
* {forward}`TauCeti.IsRootPlaneDecomposition.weylQuotientEquivCriticalPoints`: the same bijection
  for a torus whose Lie algebra contains $`t` and an $`X \in t` at which no root of a nonzero plane
  vanishes.
* {forward}`TauCeti.Lie.weylOrbitPoint`: the point $`e(w \mu)` of the Weyl orbit of $`\mu`, read in
  the image $`t` of $`\mathfrak{t}`.

## Main results

* {forward}`TauCeti.Lie.mem_range_normalizerQuotientToCoadjointOrbit_iff` and
  {forward}`TauCeti.Lie.range_normalizerQuotientToCoadjointOrbit`: for a maximal torus the Weyl
  group points are the torus-fixed points and also the torus points of the orbit.
* {forward}`TauCeti.Lie.range_normalizerQuotientToCoadjointOrbit_subset_criticalPoints`: for any
  commutative subgroup, the normalizer points are critical for every height from its Lie
  algebra, without compactness or regularity.
* {forward}`TauCeti.Lie.mk_mem_criticalPoints_orbitMap_coadjointRepresentation_iff`: for separating
  $`B`, the point $`[g]` is critical for $`f_X` exactly when $`[X, \operatorname{Ad}_g \mu] = 0`.
* {forward}`TauCeti.Lie.criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit`: for a regular
  $`X`, the critical points of $`f_X` are the Weyl group points.
* {forward}`TauCeti.Lie.finite_criticalPoints_orbitMap_coadjointRepresentation`: for regular $`X`,
  the critical set is finite even for a degenerate form.
* {forward}`TauCeti.Lie.card_criticalPoints_orbitMap_coadjointRepresentation`: for separating $`B`
  and regular $`X`, the critical set has $`[W : W_{\mu}]` points.
* {forward}`TauCeti.IsRootPlaneDecomposition.criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit`,
  {forward}`TauCeti.IsRootPlaneDecomposition.card_criticalPoints_orbitMap_coadjointRepresentation`:
  the critical set and its count for such an $`X`.
* {forward (full := TauCeti.IsRootPlaneDecomposition.manifoldMorseIndex_normalizerQuotientToCoadjointOrbit_eq_two_mul_card)}`manifoldMorseIndex_normalizerQuotientToCoadjointOrbit_eq_two_mul_card`,
  in the namespace {name}`TauCeti.IsRootPlaneDecomposition`: the Morse index at the critical point
  $`[n_w]`.
* {forward}`TauCeti.Lie.orbitRel_coadjointRepresentation_iff_mem_range_weylOrbitPoint`: for a
  maximal torus of a compact group and separating $`B`, a point $`q \in t` has $`B(q)` in the
  coadjoint orbit of $`B(e(\mu))` exactly when $`q` is a Weyl orbit point of $`\mu`.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281.
* M. Audin, _Torus Actions on Symplectic Manifolds_, 2nd ed., Progress in Mathematics 93,
  Birkhäuser, 2004, Chapter II.
* J. J. Duistermaat, J. A. C. Kolk and V. S. Varadarajan, *Functions, flows and oscillatory
  integrals on flag manifolds and conjugacy classes in real semisimple Lie groups*, Compositio
  Math. 49 (1983), 309–398.
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff Finset

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

/-! ### Weyl group points of a coadjoint orbit -/

section Points

omit [T2Space G] in
/-- The map $`a \mapsto B(e(a))` is injective when {lean}`B` has trivial left radical. -/
theorem injective_bilinForm_comp_leftInvariantDerivationLieEquivGroupLieAlgebra
    (hsep : B.SeparatingLeft) :
    Injective fun D : LeftInvariantDerivation I G ↦
      B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint D) :=
  hsep.injective.comp (LieEquiv.injective _)

variable (B) in
/-- *The Weyl group points of a coadjoint orbit.* For an invariant form {lean}`B` and {lean}`μ` in
the Lie algebra of a commutative subgroup {lean}`T`, the class of $`n \in N(T)` in the Weyl group
$`N(T) / T` is sent to the point $`[n]` of the coadjoint orbit $`G / G_{\nu}` of $`\nu = B(e(\mu))`.
It is well defined because $`T \le G_{\nu}`. -/
def normalizerQuotientToCoadjointOrbit
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    T.normalizerQuotient → G ⧸ (coadjointRepresentation ℝ I G).stabilizer
      (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint μ)) :=
  Quotient.map' Subtype.val fun _ _ hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact le_stabilizer_coadjointRepresentation_of_mem_lieSubalgebraOfSubgroup hB μ.property
      (Subgroup.mem_subgroupOf.mp hab)

/-- The Weyl group point of the class of $`n \in N(T)` is the coset of {lean}`n`. -/
@[simp]
theorem normalizerQuotientToCoadjointOrbit_mk
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (n : Subgroup.normalizer (T : Set G)) :
    normalizerQuotientToCoadjointOrbit B hB μ (n : T.normalizerQuotient) = ((n : G) : G ⧸ _) :=
  (rfl)

/-- *The image of a Weyl group point.* The orbit map sends the point $`[n_w]` of the coadjoint
orbit of $`B(e(\mu))` to $`B(e(w \mu))`. -/
theorem orbitMap_normalizerQuotientToCoadjointOrbit
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (w : T.normalizerQuotient) :
    (coadjointRepresentation ℝ I G).orbitMap _ (normalizerQuotientToCoadjointOrbit B hB μ w) =
      B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (T.weylAdjointRepresentation (I := I) w μ)) := by
  induction w using QuotientGroup.induction_on with | H n =>
  rw [normalizerQuotientToCoadjointOrbit_mk, orbitMap_coadjointRepresentation_bilinForm_mk hB,
    Subgroup.coe_weylAdjointRepresentation_mk_apply]

/-- *Two Weyl group points agree exactly when the Weyl group elements agree on {lean}`μ`.* For an
invariant form {lean}`B` with trivial left radical, $`[n_w] = [n_w']` in the coadjoint orbit of
$`B(e(\mu))` exactly when $`w \mu = w' \mu`. -/
theorem normalizerQuotientToCoadjointOrbit_eq_iff
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {w w' : T.normalizerQuotient} :
    normalizerQuotientToCoadjointOrbit B hB μ w = normalizerQuotientToCoadjointOrbit B hB μ w' ↔
      T.weylAdjointRepresentation (I := I) w μ = T.weylAdjointRepresentation (I := I) w' μ := by
  rw [← ((coadjointRepresentation ℝ I G).orbitMap_injective _).eq_iff,
    orbitMap_normalizerQuotientToCoadjointOrbit, orbitMap_normalizerQuotientToCoadjointOrbit,
    (injective_bilinForm_comp_leftInvariantDerivationLieEquivGroupLieAlgebra hsep).eq_iff,
    Subtype.ext_iff]

/-- *Weyl group points are exactly the points fixed by the torus.* Let {lean}`T` be a maximal torus
of a compact Lie group, {lean}`B` an {name}`Ad`-invariant form and $`\mu \in \mathfrak{t}`. A point
of the coadjoint orbit of $`B(e(\mu))` has a representative in the normalizer of {lean}`T` exactly
when {lean}`T` stabilizes its covector. The form may be degenerate. -/
theorem mem_range_normalizerQuotientToCoadjointOrbit_iff [CompactSpace G]
    (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer
      (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint μ))} :
    x ∈ Set.range (normalizerQuotientToCoadjointOrbit B hB μ) ↔
      T ≤ (coadjointRepresentation ℝ I G).stabilizer
        ((coadjointRepresentation ℝ I G).orbitMap _ x) := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [orbitMap_normalizerQuotientToCoadjointOrbit]
    exact le_stabilizer_coadjointRepresentation_of_mem_lieSubalgebraOfSubgroup hB
      (T.weylAdjointRepresentation (I := I) w μ).property
  · induction x using QuotientGroup.induction_on with | H g =>
    rw [Representation.orbitMap_mk]
    intro hx
    -- Both T and g T g⁻¹ fix the covector, so conjugate them inside its stabilizer.
    obtain ⟨c, hc, hn⟩ := hT.exists_mem_connectedComponentIn_mul_mem_normalizer_of_le I
      (isClosed_stabilizer_coadjointRepresentation I _) hx (g := g) (by
        rw [Representation.stabilizer_conj]
        exact Subgroup.map_mono
          (le_stabilizer_coadjointRepresentation_of_mem_lieSubalgebraOfSubgroup hB μ.property))
    refine ⟨((⟨c * g, hn⟩ : Subgroup.normalizer (T : Set G)) : T.normalizerQuotient), ?_⟩
    rw [normalizerQuotientToCoadjointOrbit_mk]
    apply (coadjointRepresentation ℝ I G).orbitMap_injective
    rw [Representation.orbitMap_mk, Representation.orbitMap_mk, map_mul, mul_apply_eq_comp]
    exact Representation.mem_stabilizer.mp (connectedComponentIn_subset _ _ hc)

/-- *The Weyl group points are the torus points.* Let {lean}`T` be a maximal torus of a compact Lie
group, {lean}`B` an invariant form and {lean}`μ` in the Lie algebra $`\mathfrak{t}` of {lean}`T`. A
point of the coadjoint orbit of $`B(e(\mu))` is a Weyl group point $`[n_w]` exactly when its image
is $`B(e(q))` for some $`q \in \mathfrak{t}`. -/
theorem range_normalizerQuotientToCoadjointOrbit [CompactSpace G] (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    Set.range (normalizerQuotientToCoadjointOrbit B hB μ) =
      {x | ∃ q ∈ lieSubalgebraOfSubgroup (I := I) T,
        (coadjointRepresentation ℝ I G).orbitMap _ x =
          B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint q)} := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, (T.weylAdjointRepresentation (I := I) w μ).property,
      orbitMap_normalizerQuotientToCoadjointOrbit hB μ w⟩
  · rintro ⟨q, hq, hx⟩
    rw [mem_range_normalizerQuotientToCoadjointOrbit_iff hT hB μ, hx]
    exact le_stabilizer_coadjointRepresentation_of_mem_lieSubalgebraOfSubgroup hB hq

end Points

/-! ### Critical points of a regular height -/

section Critical

omit [T2Space G] [IsMulCommutative T] in
/-- *The critical points of a height in coset coordinates.* For an invariant form {lean}`B` with
trivial left radical, the point $`[g]` of the coadjoint orbit of $`B(e(\mu))` is a critical point of
the height $`f_X = \langle\cdot, e X\rangle` exactly when $`[X, \operatorname{Ad}_g \mu] = 0`. -/
theorem mk_mem_criticalPoints_orbitMap_coadjointRepresentation_iff
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ X : LeftInvariantDerivation I G) (g : G) :
    (g : G ⧸ (coadjointRepresentation ℝ I G).stabilizer
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ))) ∈
      criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X)) ↔
      ⁅X, Ad (I := I) g μ⁆ = 0 := by
  rw [Module.Dual.mem_criticalPoints_orbitMap_coadjointRepresentation_apply_iff_lie_eq_zero
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep
    (orbitMap_coadjointRepresentation_bilinForm_mk hB μ g), ← LieEquiv.map_lie,
    EmbeddingLike.map_eq_zero_iff]

/-- *Every normalizer point is critical for a height from the subgroup.* Let {lean}`T` be a
commutative subgroup of a Lie group, $`\mu, X \in \operatorname{Lie}(T)` and {lean}`B` an invariant
form, possibly degenerate. The points represented by the normalizer of {lean}`T` on the coadjoint
orbit of $`B(e(\mu))` are critical for $`f_X`, even when {lean}`X` is singular. -/
theorem range_normalizerQuotientToCoadjointOrbit_subset_criticalPoints
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : LeftInvariantDerivation I G} (hX : X ∈ lieSubalgebraOfSubgroup (I := I) T) :
    Set.range (normalizerQuotientToCoadjointOrbit B hB μ) ⊆
      criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap _ y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X)) := by
  rintro _ ⟨w, rfl⟩
  have hcomm := lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hX
    (T.weylAdjointRepresentation (I := I) w μ).property
  rw [Module.Dual.mem_criticalPoints_orbitMap_coadjointRepresentation_apply_iff,
    orbitMap_normalizerQuotientToCoadjointOrbit,
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB).lie_apply_eq, ← LieEquiv.map_lie]
  simp [hcomm]

/-- *The critical points of a regular height are the Weyl group points.* Let {lean}`T` be a torus of
a compact Lie group, {lean}`B` an invariant form, possibly degenerate, and {lean}`μ` in the Lie
algebra $`\mathfrak{t}` of {lean}`T`. If {lean}`X` is regular, in the sense that every derivation
commuting with {lean}`X` lies in $`\mathfrak{t}`, then the critical points of the height
$`f_X = \langle\cdot, e X\rangle` on the coadjoint orbit of $`B(e(\mu))` are exactly the Weyl group
points $`[n_w]`. -/
theorem criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit [CompactSpace G]
    (hT : IsTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : LeftInvariantDerivation I G}
    (hX : ∀ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 → Y ∈ lieSubalgebraOfSubgroup (I := I) T) :
    criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap _ y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X)) =
      Set.range (normalizerQuotientToCoadjointOrbit B hB μ) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (range_normalizerQuotientToCoadjointOrbit_subset_criticalPoints hB μ (hX X (lie_self X)))
  rw [mem_range_normalizerQuotientToCoadjointOrbit_iff
    (hT.isMaximalTorus_of_forall_lie_eq_zero hX) hB μ]
  -- The stabilizer of a critical covector has X in its Lie algebra.
  have hstab : X ∈ lieSubalgebraOfSubgroup (I := I)
      ((coadjointRepresentation ℝ I G).stabilizer
        ((coadjointRepresentation ℝ I G).orbitMap _ x)) := by
    rw [lieSubalgebraOfSubgroup_stabilizer_coadjointRepresentation
      BoundarylessManifold.isInteriorPoint, LieSubalgebra.mem_comap, LieEquiv.coe_toLieHom,
      mem_lieAnnihilator]
    exact (Module.Dual.mem_criticalPoints_orbitMap_coadjointRepresentation_apply_iff _ _ _).mp hx
  -- As an adjoint stabilizer it centralizes some Y, which therefore commutes with X.
  obtain ⟨Y, hY⟩ := exists_stabilizer_coadjointRepresentation_eq
    ((coadjointRepresentation ℝ I G).orbitMap _ x)
  rw [hY, stabilizer_adjointRepresentation_eq_stabilizer_continuousAdjointRepresentation]
    at hstab ⊢
  rw [lieSubalgebraOfSubgroup_stabilizer_continuousAdjointRepresentation, mem_lieAnnihilator]
    at hstab
  exact le_stabilizer_continuousAdjointRepresentation (hX _ hstab)

/-- *The critical set of a regular height is finite even for degenerate forms.* -/
theorem finite_criticalPoints_orbitMap_coadjointRepresentation [CompactSpace G]
    (hT : IsTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : LeftInvariantDerivation I G}
    (hX : ∀ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 → Y ∈ lieSubalgebraOfSubgroup (I := I) T) :
    (criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X))).Finite := by
  have := (hT.isMaximalTorus_of_forall_lie_eq_zero hX).finite_normalizerQuotient (I := I)
  rw [criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit hT hB μ hX]
  exact Set.finite_range _

variable (B) in
/-- *The Weyl indexing of the critical points of a regular height.* Let {lean}`T` be a torus of a
compact Lie group, {lean}`B` an invariant form with trivial left radical, {lean}`μ` in the Lie
algebra $`\mathfrak{t}` of {lean}`T`, and {lean}`X` regular, in the sense that every derivation
commuting with {lean}`X` lies in $`\mathfrak{t}`. Then $`w \mapsto [n_w]` induces a bijection from
$`W / W_{\mu}` onto the critical points of the height $`f_X = \langle\cdot, e X\rangle` on the
coadjoint orbit of $`B(e(\mu))`, where $`W_{\mu}` is the stabilizer of {lean}`μ` in the Weyl group
$`W`. -/
def weylQuotientEquivCriticalPoints [CompactSpace G] (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : LeftInvariantDerivation I G}
    (hX : ∀ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 → Y ∈ lieSubalgebraOfSubgroup (I := I) T) :
    T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ ≃
      criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X)) := by
  refine (Equiv.ofInjective (Quotient.lift (normalizerQuotientToCoadjointOrbit B hB μ)
    fun w w' h ↦ ?_) ?_).trans
      (Set.equivOfEq ((Set.range_quotient_lift (s := QuotientGroup.leftRel _) _).trans
        (criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit hT hB μ hX).symm))
  -- Both obligations are read off the orbit map `W / W_μ → 𝔱`, `[w] ↦ w μ`.
  · simpa only [normalizerQuotientToCoadjointOrbit_eq_iff hB hsep, Representation.orbitMap_mk]
      using congrArg ((T.weylAdjointRepresentation (I := I)).orbitMap μ)
        (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp h))
  · intro a b hab
    induction a using QuotientGroup.induction_on with | H w =>
    induction b using QuotientGroup.induction_on with | H w' =>
    refine (T.weylAdjointRepresentation (I := I)).orbitMap_injective μ ?_
    simpa only [Representation.orbitMap_mk] using
      (normalizerQuotientToCoadjointOrbit_eq_iff hB hsep μ).mp hab

/-- The Weyl indexing sends the class of {lean}`w` modulo $`W_{\mu}` to the Weyl group point
$`[n_w]`. -/
@[simp]
theorem coe_weylQuotientEquivCriticalPoints_mk [CompactSpace G] (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : LeftInvariantDerivation I G}
    (hX : ∀ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 → Y ∈ lieSubalgebraOfSubgroup (I := I) T)
    (w : T.normalizerQuotient) :
    (weylQuotientEquivCriticalPoints B hT hB hsep μ hX (w : T.normalizerQuotient ⧸ _) :
        G ⧸ (coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))) =
      normalizerQuotientToCoadjointOrbit B hB μ w :=
  (rfl)

/-- *The critical set of a regular height is finite, with $`[W : W_{\mu}]` points.* Let {lean}`T` be
a torus of a compact Lie group, {lean}`B` an invariant form with trivial left radical, {lean}`μ` in
the Lie algebra $`\mathfrak{t}` of {lean}`T` and {lean}`X` regular. The height $`f_X` on the
coadjoint orbit of $`B(e(\mu))` has exactly as many critical points as the index of the stabilizer
$`W_{\mu}` of {lean}`μ` in the Weyl group. -/
theorem card_criticalPoints_orbitMap_coadjointRepresentation [CompactSpace G]
    (hT : IsTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : LeftInvariantDerivation I G}
    (hX : ∀ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 → Y ∈ lieSubalgebraOfSubgroup (I := I) T) :
    Nat.card (criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X))) =
      ((T.weylAdjointRepresentation (I := I)).stabilizer μ).index :=
  (Nat.card_congr (weylQuotientEquivCriticalPoints B hT hB hsep μ hX)).symm

/-- *A point with trivial Weyl stabilizer gives $`|W|` critical points.* If no nontrivial element
of the Weyl group fixes {lean}`μ`, the height $`f_X` of a regular {lean}`X` on the
coadjoint orbit of $`B(e(\mu))` has exactly $`|W|` critical points. -/
theorem card_criticalPoints_orbitMap_coadjointRepresentation_of_stabilizer_eq_bot
    [CompactSpace G] (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    (hμ : (T.weylAdjointRepresentation (I := I)).stabilizer μ = ⊥)
    {X : LeftInvariantDerivation I G}
    (hX : ∀ Y : LeftInvariantDerivation I G, ⁅X, Y⁆ = 0 → Y ∈ lieSubalgebraOfSubgroup (I := I) T) :
    Nat.card (criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y
          (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X))) =
      Nat.card T.normalizerQuotient := by
  rw [card_criticalPoints_orbitMap_coadjointRepresentation hT hB hsep μ hX, hμ,
    Subgroup.index_bot]

end Critical

/-! ### Weyl orbit points in the image of the torus Lie algebra -/

section OrbitPoint

variable {t : Submodule ℝ (GroupLieAlgebra I G)}

/-- *The Weyl orbit point $`w \mu`, read in {lean}`t`.* When {lean}`t` is the image of the Lie
algebra $`\mathfrak{t}` of {lean}`T` under $`e`, the image $`e(w \mu)` of a Weyl group element
{lean}`w` applied to $`\mu \in \mathfrak{t}` lies in {lean}`t`. -/
def weylOrbitPoint
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (w : T.normalizerQuotient) : t :=
  ⟨leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint (T.weylAdjointRepresentation (I := I) w μ),
    ht ▸ Submodule.mem_map_of_mem (T.weylAdjointRepresentation (I := I) w μ).property⟩

/-- The Weyl orbit point $`w \mu`, read in {lean}`t`, is $`e(w \mu)`. -/
@[simp]
theorem coe_weylOrbitPoint
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (w : T.normalizerQuotient) :
    (weylOrbitPoint ht μ w : GroupLieAlgebra I G) =
      leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (T.weylAdjointRepresentation (I := I) w μ) :=
  (rfl)

/-- The Weyl orbit point of a product: $`(w_1 w_2) \mu` is the Weyl orbit point $`w_1 \mu'` of
$`\mu' = w_2 \mu`. -/
theorem weylOrbitPoint_mul
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (w₁ w₂ : T.normalizerQuotient) :
    weylOrbitPoint ht μ (w₁ * w₂) =
      weylOrbitPoint ht (T.weylAdjointRepresentation (I := I) w₂ μ) w₁ :=
  Subtype.ext <| by simp only [coe_weylOrbitPoint, map_mul, mul_apply_eq_comp]

/-- The Weyl orbit point of {lean}`μ` at the identity is {lean}`μ`, read in {lean}`t`. -/
@[simp]
theorem weylOrbitPoint_one
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    weylOrbitPoint ht μ 1 = (equivLieSubalgebraOfSubgroup ht).symm μ :=
  Subtype.ext <| by
    rw [coe_weylOrbitPoint, map_one, one_apply_eq_self, coe_equivLieSubalgebraOfSubgroup_symm]

/-- *The coadjoint orbit of {lean}`μ` meets {lean}`t` in the Weyl orbit of {lean}`μ`.* Let {lean}`T`
be a maximal torus of a compact Lie group, {lean}`B` an invariant form with trivial left radical,
and {lean}`t` the image of the Lie algebra $`\mathfrak{t}` of {lean}`T` under $`e`. For
$`\mu \in \mathfrak{t}`, the covector {lean}`B q` of a point $`q \in t` lies in the coadjoint orbit
of $`B(e(\mu))` exactly when {lean}`q` is a Weyl orbit point $`w \mu`. -/
theorem orbitRel_coadjointRepresentation_iff_mem_range_weylOrbitPoint [CompactSpace G]
    (hT : IsMaximalTorus T) (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (q : t) :
    (coadjointRepresentation ℝ I G).orbitRel
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint (μ : LeftInvariantDerivation I G))) (B q) ↔
      q ∈ Set.range (weylOrbitPoint ht μ) := by
  refine ⟨fun hq ↦ ?_, ?_⟩
  · -- `q = e Z` for some `Z ∈ 𝔱`, and `Z` is a Weyl translate of `μ`.
    rw [← (equivLieSubalgebraOfSubgroup ht).symm_apply_apply q,
      coe_equivLieSubalgebraOfSubgroup_symm, hT.orbitRel_coadjointRepresentation_iff hB hsep]
      at hq
    obtain ⟨v, hv⟩ := (Representation.orbitRel_apply _).mp hq
    refine ⟨v⁻¹, Subtype.ext ?_⟩
    rw [coe_weylOrbitPoint, ← hv, Representation.inv_self_apply,
      ← coe_equivLieSubalgebraOfSubgroup_symm ht, LinearEquiv.symm_apply_apply]
  · rintro ⟨w, rfl⟩
    rw [coe_weylOrbitPoint, hT.orbitRel_coadjointRepresentation_iff hB hsep]
    exact (Representation.orbitRel_apply _).mpr ⟨w⁻¹, by simp⟩

end OrbitPoint

end TauCeti.Lie

/-! ### Regular heights in a root-plane decomposition -/

namespace TauCeti.IsRootPlaneDecomposition

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {ι : Type*} {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → End ℝ (F i)}

/-- *The critical points of a regular height in a root-plane decomposition.* Let {lean}`T` be a
torus of a compact Lie group and {lean}`B` an {name}`Ad`-invariant form, possibly degenerate.
Suppose $`t \subseteq e(\mathfrak{t})` and no root of a nonzero plane vanishes at $`X \in t`. For
$`\mu \in \mathfrak{t}`, the critical points of $`f_X` on the coadjoint orbit of $`B(e(\mu))` are
exactly the Weyl group points $`[n_w]`. -/
theorem criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit [CompactSpace G]
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (ht : t ≤ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : t} (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0) :
    criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap _ y X) =
      Set.range (normalizerQuotientToCoadjointOrbit B hB μ) := by
  have hDX := LieEquiv.apply_symm_apply (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I)
    (G := G) BoundarylessManifold.isInteriorPoint) X
  rw [← TauCeti.Lie.criticalPoints_eq_range_normalizerQuotientToCoadjointOrbit hT hB μ
    (fun _ ↦ hD.mem_lieSubalgebraOfSubgroup_of_lie_eq_zero ht hX hDX), hDX]

/-- *Weyl indexing of the critical points of a regular height in a root-plane decomposition.* Let
{lean}`T` be a torus of a compact Lie group and {lean}`B` an {name}`Ad`-invariant form with trivial
left radical. Suppose $`t \subseteq e(\mathfrak{t})` and no root of a nonzero plane vanishes at
$`X \in t`. For $`\mu \in \mathfrak{t}`, the map $`w \mapsto [n_w]` induces a bijection from
$`W / W_{\mu}` onto the critical points of $`f_X` on the coadjoint orbit of $`B(e(\mu))`. -/
def weylQuotientEquivCriticalPoints [CompactSpace G]
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft)
    (ht : t ≤ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : t} (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0) :
    T.normalizerQuotient ⧸ (T.weylAdjointRepresentation (I := I)).stabilizer μ ≃
      criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y X) :=
  have hDX := LieEquiv.apply_symm_apply (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I)
    (G := G) BoundarylessManifold.isInteriorPoint) X
  (TauCeti.Lie.weylQuotientEquivCriticalPoints B hT hB hsep μ
    fun _ ↦ hD.mem_lieSubalgebraOfSubgroup_of_lie_eq_zero ht hX hDX).trans
      (Set.equivOfEq (by rw [hDX]))

/-- The Weyl indexing in a root-plane decomposition sends the class of {lean}`w` modulo $`W_{\mu}`
to the Weyl group point $`[n_w]`. -/
@[simp]
theorem coe_weylQuotientEquivCriticalPoints_mk [CompactSpace G]
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft)
    (ht : t ≤ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : t} (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0)
    (w : T.normalizerQuotient) :
    (hD.weylQuotientEquivCriticalPoints hT hB hsep ht μ hX (w : T.normalizerQuotient ⧸ _) :
        G ⧸ (coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))) =
      normalizerQuotientToCoadjointOrbit B hB μ w :=
  (rfl)

/-- *The number of critical points of a regular height in a root-plane decomposition.* Let {lean}`T`
be a torus of a compact Lie group and {lean}`B` an {name}`Ad`-invariant form with trivial left
radical. Suppose $`t \subseteq e(\mathfrak{t})` and no root of a nonzero plane vanishes at
$`X \in t`. For $`\mu \in \mathfrak{t}`, the number of critical points of $`f_X` on the coadjoint
orbit of $`B(e(\mu))` is the index $`[W : W_{\mu}]` of the stabilizer of {lean}`μ` in the Weyl
group.
-/
theorem card_criticalPoints_orbitMap_coadjointRepresentation [CompactSpace G]
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft)
    (ht : t ≤ (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)
    {X : t} (hX : ∀ i, F i ≠ ⊥ → α i X ≠ 0) :
    Nat.card (criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ)) y X)) =
      ((T.weylAdjointRepresentation (I := I)).stabilizer μ).index :=
  (Nat.card_congr (hD.weylQuotientEquivCriticalPoints hT hB hsep ht μ hX)).symm

/-- *The Morse index at a Weyl group point.* In a root-plane decomposition
$`\mathfrak{g} = t + \Sigma F_i` with planes of dimension two over the image {lean}`t` of the Lie
algebra of {lean}`T`, for an invariant form {lean}`B`, $`\mu \in \mathfrak{t}` and $`X \in t`, the
Morse index of the height $`f_X` on the coadjoint orbit of $`B(e(\mu))` at the Weyl group point
$`[n_w]` is $`2 \, \#\{i \mid \alpha_i(w \mu) \alpha_i(X) > 0\}`. -/
theorem manifoldMorseIndex_normalizerQuotientToCoadjointOrbit_eq_two_mul_card [Fintype ι]
    (hD : IsRootPlaneDecomposition B t α F J)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (μ : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (X : t) (w : T.normalizerQuotient) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer
          (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint μ))))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap _ y X)
        (normalizerQuotientToCoadjointOrbit B hB μ w) =
      2 * #{i | 0 < α i (weylOrbitPoint ht μ w) * α i X} :=
  hD.manifoldMorseIndex_orbitMap_coadjointRepresentation_apply_eq_two_mul_card
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hF
    (orbitMap_normalizerQuotientToCoadjointOrbit hB μ w)

end TauCeti.IsRootPlaneDecomposition
