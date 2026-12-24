/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Basic

import TauCeti.Geometry.Lie.Adjoint.Derivation
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Invariant
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.CriticalValue
import TauCeti.LinearAlgebra.Dual.PosDef
import scripts.DocRoles

set_option doc.verso true

/-!
# The critical values of the norm square of a nonabelian moment map

Let a compact Lie group $`G`, not necessarily commutative or connected, act smoothly on a compact
finite-dimensional manifold $`M` without boundary, preserving a nondegenerate two-form $`\sigma`,
with a coadjoint-equivariant moment map $`\mu : M \to \mathfrak{g}^*`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). Let $`K : \mathfrak{g}^* \to \mathfrak{g}`
be symmetric, positive definite and {name}`TauCeti.Lie.Ad`-equivariant,
$`K(\operatorname{Ad}^*_g \nu) = \operatorname{Ad}_g(K(\nu))`, such as the inverse of an
{name}`TauCeti.Lie.Ad`-invariant inner product on $`\mathfrak{g}`. This file proves Kirwan's
finiteness theorem for the norm square $`f = \|\mu\|^2 = \langle \mu, K \mu \rangle`
({name}`TauCeti.momentNormSq`) of a nonabelian moment map: on the critical set of $`f`, the moment
map meets only finitely many coadjoint orbits
({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.finite_image_mk_orbitRel_criticalPoints_momentNormSq)}`finite_image_mk_orbitRel_criticalPoints_momentNormSq`,
in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), so $`f` has finitely many
critical values
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.finite_image_momentNormSq_criticalPoints`).
For a compact connected $`G` with a root-plane decomposition, the chamber map $`\mu_+ : M \to t^*_+`
({name}`TauCeti.IsRootPlaneDecomposition.chamberMap`) therefore takes only finitely many values on
the critical set
({forward}`TauCeti.IsRootPlaneDecomposition.finite_image_chamberMap_criticalPoints_momentNormSq`):
these values are Kirwan's index set $`\mathcal{B} \subseteq t^*_+` of the critical sets
$`G \cdot (Z_{\beta} \cap \mu^{-1}(\beta))` and of the strata of the norm-square stratification.

This file also proves Kirwan's description of that index set. Let $`K` be the inverse of an
{name}`TauCeti.Lie.Ad`-invariant inner product $`B` on $`\mathfrak{g}`, and read $`t^*` in $`t`
through $`B`. For every critical point $`x` of $`f`, the chamber value $`\mu_+ x` is a closest point
to the origin of the convex hull of a set of points of $`t` whose covectors restrict on $`t` to
values of $`\mu` at fixed points of $`T`
({forward}`TauCeti.IsRootPlaneDecomposition.exists_subset_isMinOn_convexHull_chamberMap`). So every
element of Kirwan's index set is the closest point to the origin of the convex hull of a subset of
the image $`\mu_T(M^T)` of the fixed-point set of $`T` under the torus moment map, as in the abelian
case ({name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_subset_image_fixedPoints_isMinOn_convexHull`).

## The reduction to a maximal torus

The critical set of $`f` is $`G`-invariant, since $`f` is
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentNormSq_smul`,
{name}`TauCeti.smul_mem_criticalPoints_iff`). Fix a maximal torus $`T` of $`G`
({name}`TauCeti.Lie.exists_isMaximalTorus`), with its closed-subgroup Lie group structure, and write
$`\iota : T \to G` for the inclusion and $`\mathfrak{t}` for the Lie algebra of $`T`, on which
$`d\iota` is injective with image the Lie algebra of $`T` in $`\mathfrak{g}`. Restriction of
covectors gives the moment map $`\mu_T = d\iota^* \circ \mu` of the action of $`T`
({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_subtype`).

* *The norm on $`\mathfrak{t}^*`.* Restricting the form $`\langle K^{-1} \cdot, \cdot\rangle` of
  $`\mathfrak{g}` to $`\mathfrak{t}` and inverting gives a symmetric positive definite
  $`L : \mathfrak{t}^* \to \mathfrak{t}` with $`L(d\iota^* \nu) = \eta` whenever
  $`K(\nu) = d\iota(\eta)` ({name}`LinearMap.exists_symm_posDef_apply_comp_eq`).
* *Conjugation into $`\mathfrak{t}`.* Let $`x` be critical for $`f`. Every adjoint orbit meets the
  Lie algebra of $`T` ({name}`TauCeti.Lie.IsMaximalTorus.exists_Ad_mem_lieSubalgebraOfSubgroup`), so
  for some $`g` the element $`K(\mu(g \cdot x)) = \operatorname{Ad}_g(K(\mu(x)))` is $`d\iota(\eta)`
  for some $`\eta \in \mathfrak{t}`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_smul_apply_mem_range`), and
  $`y = g \cdot x` is again critical.
* *Criticality for the torus.* Since $`\sigma` is nondegenerate, $`y` is critical for $`f` exactly
  when $`(K (\mu y))_M y = 0`
  ({name}`TauCeti.SmoothTwoForm.IsMomentMap.mem_criticalPoints_momentNormSq_iff`). The fundamental
  vector field of $`\eta` for the action of $`T` is that of $`d\iota(\eta)` for the action of $`G`
  ({name}`MonoidHom.fundamentalVectorField_groupLieAlgebraMap`), and $`L(\mu_T(y)) = \eta`. So $`y`
  is critical for the norm square $`\|\mu_T\|^2 = \langle \mu_T, L \mu_T \rangle` of the torus
  moment map.
* *Finiteness.* By Kirwan's theorem for the torus
  ({name (full := TauCeti.SmoothTwoForm.IsMomentMap.finite_image_criticalPoints_momentNormSq_of_isNondegenerate)}`finite_image_criticalPoints_momentNormSq_of_isNondegenerate`,
  in the namespace {name}`TauCeti.SmoothTwoForm.IsMomentMap`), $`\mu_T y` lies in a finite set. A
  covector $`\nu` with $`K(\nu) \in d\iota(\mathfrak{t})` is determined by its restriction
  $`d\iota^* \nu` ({name}`LinearMap.injOn_comp_setOf_apply_mem_range`). So $`\mu y` lies in a finite
  set, and $`\mu x` in one of finitely many coadjoint orbits.
* *Closest points.* If $`\mu y = B p` with $`p \in t`, Kirwan's closest-point description for the
  torus places $`\mu_T y` at a closest point to the origin, for $`L`, of the convex hull of a set of
  values of $`\mu_T` on $`M^T`. The map $`d\iota \circ L : \mathfrak{t}^* \to t` inverts
  $`q \mapsto B(q) \circ d\iota`, sends $`\mu_T y` to $`p` and satisfies
  $`B(d\iota(L(l)), d\iota(L(l))) = l(L(l))`, so it transports this description to $`p`
  ({forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_subset_isMinOn_convexHull_of_apply_eq`). Only
  the action of $`T` is used here, so neither equivariance of $`\mu` nor invariance of $`\sigma`
  under all of $`G` is needed. For the chamber value, $`y = g \cdot x` with
  $`\mu (g \cdot x) = B (\mu_+ x)`.

## Main results

The first four are in the namespace {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`; the others
are written in full.

* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.finite_image_mk_orbitRel_criticalPoints_momentNormSq)}`finite_image_mk_orbitRel_criticalPoints_momentNormSq`:
  on the critical set of $`\|\mu\|^2`, the moment map meets only finitely many coadjoint orbits.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.finite_image_momentNormSq_criticalPoints)}`finite_image_momentNormSq_criticalPoints`:
  $`\|\mu\|^2` has finitely many critical values.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_smul_apply_mem_range)}`exists_smul_apply_mem_range`:
  every orbit of $`G` contains a point $`y` with $`K(\mu(y))` in the Lie algebra of a given maximal
  torus.
* {forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mvfderiv_momentNormSq_comp_subtype)}`mvfderiv_momentNormSq_comp_subtype`:
  at a point $`y` with $`K(\mu(y)) = d\iota(\eta)` and $`L(\mu(y) \circ d\iota) = \eta`,
  $`\|\mu\|^2` has the differential of the norm square $`\langle\mu_T, L \mu_T\rangle` of the
  restricted moment map.
* {forward}`TauCeti.IsRootPlaneDecomposition.finite_image_chamberMap_criticalPoints_momentNormSq`:
  the chamber map takes finitely many values on the critical set of $`\|\mu\|^2`.
* {forward}`TauCeti.SmoothTwoForm.IsMomentMap.exists_subset_isMinOn_convexHull_of_apply_eq`: if the
  moment map at a critical point of $`\|\mu\|^2` is the covector $`B(p)` of some $`p \in t`, then
  $`p` is the closest point to the origin of the convex hull of a set of fixed-point values of the
  moment map of a torus $`T`.
* {forward}`TauCeti.IsRootPlaneDecomposition.exists_subset_isMinOn_convexHull_chamberMap`: the
  chamber values of the critical points of $`\|\mu\|^2` are closest points of such convex hulls.

## References

* F. C. Kirwan, _Cohomology of Quotients in Symplectic and Algebraic Geometry_, Mathematical
  Notes 31, Princeton University Press, 1984, Sections 3 and 4 (the reduction to a maximal torus
  and the finite index set $`\mathcal{B}` of closest points to the origin).
* E. Lerman, _Gradient flow of the norm squared of a moment map_, L'Enseignement
  Mathématique 51 (2005), 117–127.
-/

public section

noncomputable section

open Set Module
open scoped Manifold ContDiff IsMulCommutative

namespace TauCeti

namespace SmoothTwoForm.IsMomentMap

open Lie

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- *Criticality for a subgroup.* Let {lean}`μ` be a moment map for a nondegenerate two-form
{lean}`σ`, and let $`K : \mathfrak{g}^* \to \mathfrak{g}` be symmetric. Let a subgroup {lean}`T` of
{lean}`G` carry a Lie group structure whose inclusion $`\iota` is differentiable at $`1`, and let
$`L : \mathfrak{t}^* \to \mathfrak{t}` be symmetric. If {lean}`y` is a critical point of
$`\|\mu\|^2 = \langle \mu, K \mu \rangle` with $`K(\mu(y)) = d\iota(\eta)` and
$`L(\mu(y) \circ d\iota) = \eta`, then {lean}`y` is a critical point of the norm square
$`\langle\mu_T, L \mu_T\rangle` of the restricted moment map $`\mu_T = \mu \circ d\iota`. -/
theorem mem_criticalPoints_momentNormSq_comp_subtype
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    {F HF : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace HF]
    {J : ModelWithCorners ℝ F HF} {T : Subgroup G} [ChartedSpace HF T] [LieGroup J ∞ T]
    [ContMDiffSMul J I' ∞ T M] (hι : MDifferentiableAt J I (Subtype.val : T → G) 1)
    {L : Dual ℝ (GroupLieAlgebra J T) →ₗ[ℝ] GroupLieAlgebra J T}
    (hL : ∀ l l' : Dual ℝ (GroupLieAlgebra J T), l (L l') = l' (L l)) {y : M}
    (hy : y ∈ criticalPoints I' (momentNormSq μ K)) {η : GroupLieAlgebra J T}
    (hη : T.subtype.groupLieAlgebraMap J I η = K (μ y))
    (hLη : L ((μ y) ∘ₗ (T.subtype.groupLieAlgebraMap J I).toLinearMap) = η) :
    y ∈ criticalPoints I'
      (momentNormSq (fun x ↦ (μ x) ∘ₗ (T.subtype.groupLieAlgebraMap J I).toLinearMap) L) := by
  have hμT := h.comp_monoidHom T.subtype hι fun _ _ ↦ Subgroup.smul_def _ _
  rw [hμT.mem_criticalPoints_momentNormSq_iff hL (hσ.nondegenerate_bilinFormAt _), hLη,
    InfinitesimalAction.fundamental_apply,
    ← MonoidHom.fundamentalVectorField_groupLieAlgebraMap T.subtype hι
      (fun _ _ ↦ Subgroup.smul_def _ _) η, ← InfinitesimalAction.fundamental_apply, hη]
  exact (h.mem_criticalPoints_momentNormSq_iff hK
    (hσ.nondegenerate_bilinFormAt _)).1 hy

variable [I'.Boundaryless] [I.Boundaryless] [T2Space G] [T2Space M] [CompactSpace M]

/-- *Kirwan's closest-point description for a nonabelian norm square.* Let a Lie group {lean}`G` act
smoothly on a compact finite-dimensional manifold without boundary, with moment map {lean}`μ` for a
nondegenerate two-form {lean}`σ`. Let {lean}`T` be a torus of {lean}`G` preserving {lean}`σ`, with
Lie algebra $`t \subseteq \mathfrak{g}`, let {lean}`B` be a symmetric positive definite form on
$`\mathfrak{g}` and $`K : \mathfrak{g}^* \to \mathfrak{g}` its inverse. If {lean}`y` is a critical
point of $`\|\mu\|^2 = \langle \mu, K \mu \rangle` at which {lean}`μ` is the covector {lean}`B p` of
a point $`p \in t`, then {lean}`p` is a closest point to $`0`, for {lean}`B`, of the convex hull of
a set of points of {lean}`t` whose covectors restrict on {lean}`t` to values of {lean}`μ` at fixed
points of {lean}`T`.
-/
theorem exists_subset_isMinOn_convexHull_of_apply_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    {T : Subgroup G} (hT : IsTorus T)
    (hσT : ∀ g ∈ T, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} (hBs : B.IsSymm)
    (hpos : ∀ a, a ≠ 0 → 0 < B a a) (hBK : ∀ ν, B (K ν) = ν)
    {t : Submodule ℝ (GroupLieAlgebra I G)}
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    {y : M} (hy : y ∈ criticalPoints I' (momentNormSq μ K)) {p : t} (hp : μ y = B p) :
    ∃ s : Set t,
      (∀ q ∈ s, ∃ z ∈ MulAction.fixedPoints T M, (μ z).domRestrict t = (B q).domRestrict t) ∧
      p ∈ convexHull ℝ s ∧ IsMinOn (fun q : t ↦ B q q) (convexHull ℝ s) p := by
  -- `K` is the inverse of `B`, and `K` is symmetric and positive definite.
  obtain ⟨hKB, hK, hKpos⟩ :=
    B.leftInverse_and_symm_and_posDef_of_rightInverse hBs hpos hBK
  -- Give `T` its closed-subgroup Lie group structure, with model its Lie algebra, and introduce
  -- the charts, the Lie group structure and the instances supplied by `IsTorus.elim`.
  refine hT.elim (I := I) fun d ↦ ?_
  intro _ _ _ _ _ _ _
  let Φ := T.subtype.groupLieAlgebraMap 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I
  obtain ⟨L, hLs, hLpos, hL⟩ := K.exists_symm_posDef_apply_comp_eq hK hKpos (Φ := Φ.toLinearMap)
    d.injective_groupLieAlgebraMap_subtype
  -- The differential `Φ` of the inclusion `T → G` has image `t`.
  have hΦ : LinearMap.range Φ.toLinearMap = t := ht ▸ d.range_groupLieAlgebraMap_subtype_eq_map
  -- `T` acts on `M` through its inclusion, with moment map `μ_T = μ ∘ Φ`.
  let _ : ContMDiffSMul 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I' ∞ T M :=
    MulAction.contMDiffSMul_compHom (f := T.subtype) d.contMDiff_subtypeVal
  have hι : MDifferentiableAt 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I
      (Subtype.val : T → G) 1 :=
    d.contMDiff_subtypeVal.mdifferentiableAt (by simp)
  have hμT : σ.IsMomentMap (InfinitesimalAction.fundamental _ T I' M)
      fun x ↦ μ x ∘ₗ Φ.toLinearMap :=
    h.comp_monoidHom T.subtype hι fun _ _ ↦ Subgroup.smul_def _ _
  -- `K (μ y) = p = Φ η`, so `y` is critical for the norm square of `μ_T` defined by `L`.
  obtain ⟨η, hη⟩ : (p : GroupLieAlgebra I G) ∈ LinearMap.range Φ.toLinearMap := hΦ ▸ p.property
  have hKy : Φ η = K (μ y) := by rw [hp, hKB]; exact hη
  obtain ⟨s', hs', hys', hmin⟩ := hμT.exists_subset_image_fixedPoints_isMinOn_convexHull hσ
    (fun g ↦ hσT g g.property)
    hLs (fun l ↦ by rcases eq_or_ne l 0 with rfl | hl; exacts [by simp, (hLpos l hl).le])
    (h.mem_criticalPoints_momentNormSq_comp_subtype hσ hK hι hLs hy hKy (hL _ η hKy.symm))
  -- Transport the closest point `μ_T y = B p ∘ Φ` from `𝔱*` to `t`.
  rw [hp] at hys' hmin
  obtain ⟨hps, hpmin⟩ := LinearMap.mem_convexHull_and_isMinOn_setOf_comp_mem hKB hΦ
    (L.injective_of_posDef hLpos) hL hys' hmin
  refine ⟨_, fun q hq ↦ ?_, hps, hpmin⟩
  obtain ⟨z, hz, hzq⟩ := hs' hq
  refine ⟨z, hz, LinearMap.ext fun ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨w, rfl⟩ : v ∈ LinearMap.range Φ.toLinearMap := hΦ ▸ hv
  simpa only [LinearMap.domRestrict_apply, LinearMap.comp_apply] using LinearMap.congr_fun hzq w

end SmoothTwoForm.IsMomentMap

namespace SmoothTwoForm.IsEquivariantMomentMap

open Lie

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- *The norm square of a moment map agrees to first order with that of a subgroup.* Let {lean}`μ`
be an equivariant moment map and $`K : \mathfrak{g}^* \to \mathfrak{g}` symmetric. Let a subgroup
{lean}`T` of {lean}`G` carry a Lie group structure whose inclusion $`\iota` is differentiable at
$`1`, and let $`L : \mathfrak{t}^* \to \mathfrak{t}` be symmetric. At a point {lean}`y` with
$`K(\mu(y)) = d\iota(\eta)` and $`L(\mu(y) \circ d\iota) = \eta`, the norm square
$`\langle\mu_T, L \mu_T\rangle` of the restricted moment map $`\mu_T = \mu \circ d\iota` has the
same differential as $`\|\mu\|^2 = \langle \mu, K \mu \rangle`: both are twice the differential of
the component of {lean}`μ` along $`K(\mu(y)) = d\iota(\eta)`. -/
theorem mvfderiv_momentNormSq_comp_subtype (h : σ.IsEquivariantMomentMap μ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    {F HF : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace HF]
    {J : ModelWithCorners ℝ F HF} {T : Subgroup G} [ChartedSpace HF T] [LieGroup J ∞ T]
    [ContMDiffSMul J I' ∞ T M] (hι : MDifferentiableAt J I (Subtype.val : T → G) 1)
    {L : Dual ℝ (GroupLieAlgebra J T) →ₗ[ℝ] GroupLieAlgebra J T}
    (hL : ∀ l l' : Dual ℝ (GroupLieAlgebra J T), l (L l') = l' (L l)) {y : M}
    {η : GroupLieAlgebra J T} (hη : T.subtype.groupLieAlgebraMap J I η = K (μ y))
    (hLη : L ((μ y) ∘ₗ (T.subtype.groupLieAlgebraMap J I).toLinearMap) = η) :
    mvfderiv I' (momentNormSq (fun x ↦ (μ x) ∘ₗ (T.subtype.groupLieAlgebraMap J I).toLinearMap) L)
      y = mvfderiv I' (momentNormSq μ K) y := by
  rw [(h.comp_subtype hι).toIsMomentMap.mvfderiv_momentNormSq hL,
    h.toIsMomentMap.mvfderiv_momentNormSq hK, hLη, ← hη]
  simp

/-- *The norm square of an equivariant moment map is invariant.* If {lean}`μ` is
coadjoint-equivariant and $`K : \mathfrak{g}^* \to \mathfrak{g}` is {name}`Ad`-equivariant, then
$`\|\mu\|^2 = \langle \mu, K \mu \rangle` is invariant under {lean}`G`. -/
theorem momentNormSq_smul (h : σ.IsEquivariantMomentMap μ)
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    (g : G) (x : M) : momentNormSq μ K (g • x) = momentNormSq μ K x :=
  TauCeti.momentNormSq_smul (ρ := adjointRepresentation ℝ I G)
    (by simpa only [coadjointRepresentation_def] using h.apply_smul)
    (by simpa only [coadjointRepresentation_def] using hKG) g x

/-- *The norm square only depends on the coadjoint orbit.* If {lean}`μ` is coadjoint-equivariant and
$`K : \mathfrak{g}^* \to \mathfrak{g}` is {name}`Ad`-equivariant, then two points whose moment
values lie in one coadjoint orbit have the same value of $`\|\mu\|^2 = \langle \mu, K \mu \rangle`.
-/
theorem momentNormSq_eq_of_orbitRel_mk_eq (h : σ.IsEquivariantMomentMap μ)
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    {x y : M} (hxy : Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ x) =
      Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) :
    momentNormSq μ K x = momentNormSq μ K y := by
  obtain ⟨g, hg⟩ := (coadjointRepresentation ℝ I G).orbitRel_mk_eq_mk_iff.1 hxy
  rw [← h.momentNormSq_smul hKG g y, momentNormSq_apply, momentNormSq_apply, h.apply_smul g y, hg]

attribute [local instance] ContMDiffMul.boundarylessManifold in
/-- *Conjugation into a maximal torus.* For an equivariant moment map {lean}`μ` and an
{name}`Ad`-equivariant $`K : \mathfrak{g}^* \to \mathfrak{g}`, every orbit of {lean}`G` contains a
point $`y` at which $`K(\mu(y))` lies in the Lie algebra $`d\iota(\mathfrak{t})` of a given maximal
torus {lean}`T`: every adjoint orbit meets $`\mathfrak{t}`, and
$`K(\mu(g \cdot x)) = \operatorname{Ad}_g(K(\mu(x)))`. -/
theorem exists_smul_apply_mem_range [CompactSpace G] [T2Space G]
    (h : σ.IsEquivariantMomentMap μ)
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    {T : Subgroup G} (hT : IsMaximalTorus T)
    (d : EmbeddedLieSubgroupData I T (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (x : M) :
    let _ := d.chartedSpace
    ∃ g : G, K (μ (g • x)) ∈ LinearMap.range (T.subtype.groupLieAlgebraMap
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I).toLinearMap := by
  intro _
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  obtain ⟨g, hg⟩ := hT.exists_Ad_mem_lieSubalgebraOfSubgroup (I := I) (e.symm (K (μ x)))
  have hKy : K (μ (g • x)) = e (Ad (I := I) g (e.symm (K (μ x)))) := by
    rw [h.apply_smul, hKG, leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
      LieEquiv.apply_symm_apply, adjointRepresentation_apply, tangentAd_apply]
  refine ⟨g, ?_⟩
  rw [hKy, d.range_groupLieAlgebraMap_subtype_eq_map]
  exact ⟨_, hg, by simp only [e, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv]⟩

variable [I'.Boundaryless] [I.Boundaryless] [CompactSpace G] [T2Space G] [T2Space M]
  [CompactSpace M]

/-- *Reduction to a maximal torus.* Under the hypotheses of
{forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.finite_image_mk_orbitRel_criticalPoints_momentNormSq`,
some finite set of covectors meets the coadjoint orbit of $`\mu x` for every critical point $`x` of
$`\|\mu\|^2`. -/
private theorem exists_finite_forall_exists_apply_smul_mem (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν)) :
    ∃ S : Set (Dual ℝ (GroupLieAlgebra I G)), S.Finite ∧
      ∀ x ∈ criticalPoints I' (momentNormSq μ K), ∃ g : G, μ (g • x) ∈ S := by
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (I := I) (G := G)
  -- Give `T` its closed-subgroup Lie group structure, with model its Lie algebra, and introduce
  -- the charts, the Lie group structure and the instances supplied by `IsTorus.elim`.
  refine hT.isTorus.elim (I := I) fun d ↦ ?_
  intro _ _ _ _ _ _ _
  let Φ := T.subtype.groupLieAlgebraMap 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I
  obtain ⟨L, hLs, hLpos, hL⟩ := K.exists_symm_posDef_apply_comp_eq hK hKpos (Φ := Φ.toLinearMap)
    d.injective_groupLieAlgebraMap_subtype
  -- `T` acts on `M` through its inclusion, with moment map `μ_T = μ ∘ dι`.
  let _ : ContMDiffSMul 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I' ∞ T M :=
    MulAction.contMDiffSMul_compHom (f := T.subtype) d.contMDiff_subtypeVal
  have hι : MDifferentiableAt 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I
      (Subtype.val : T → G) 1 :=
    d.contMDiff_subtypeVal.mdifferentiableAt (by simp)
  -- `g • x` for `g : T` is `(g : G) • x` by the definition of the action of a subgroup.
  have hGT : ∀ g : T, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul
        (I := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)) g) σ = σ :=
    fun g ↦ hG g
  have hfin := IsMomentMap.finite_image_criticalPoints_momentNormSq_of_isNondegenerate (G := T)
    (h.comp_subtype hι).toIsMomentMap hσ hGT hLs hLpos
  refine ⟨{ν | K ν ∈ LinearMap.range Φ.toLinearMap} ∩ (· ∘ₗ Φ.toLinearMap) ⁻¹'
      ((fun y ↦ (μ y) ∘ₗ Φ.toLinearMap) '' criticalPoints I'
        (momentNormSq (fun y ↦ (μ y) ∘ₗ Φ.toLinearMap) L)),
    Set.Finite.of_finite_image ((hfin.subset (image_preimage_subset _ _)).subset
      (image_mono inter_subset_right))
      ((K.injOn_comp_setOf_apply_mem_range hKpos).mono inter_subset_left),
    fun x hx ↦ ?_⟩
  -- Conjugate `K (μ x)` into the Lie algebra of `T`.
  obtain ⟨g, η, hη⟩ := h.exists_smul_apply_mem_range hKG hT d x
  -- `g • x` is again critical, as `‖μ‖²` is invariant.
  have hy : g • x ∈ criticalPoints I' (momentNormSq μ K) :=
    (smul_mem_criticalPoints_iff (J := I) (n := ∞) (by simp) (h.momentNormSq_smul hKG g)).2 hx
  exact ⟨g, ⟨⟨η, hη⟩, g • x, h.toIsMomentMap.mem_criticalPoints_momentNormSq_comp_subtype hσ hK
    hι hLs hy hη (hL _ η hη.symm), rfl⟩⟩

/-- *Kirwan's finiteness theorem for a nonabelian moment map.* Let a compact Lie group {lean}`G` act
smoothly on a compact finite-dimensional manifold {lean}`M` without boundary, preserving a
nondegenerate two-form {lean}`σ`, with coadjoint-equivariant moment map {lean}`μ`, and let
$`K : \mathfrak{g}^* \to \mathfrak{g}` be symmetric, positive definite and {name}`Ad`-equivariant,
such as the inverse of an {name}`Ad`-invariant inner product. Then on the critical set of
$`\|\mu\|^2 = \langle \mu, K \mu \rangle` the moment map meets only finitely many coadjoint orbits.
-/
theorem finite_image_mk_orbitRel_criticalPoints_momentNormSq (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν)) :
    ((fun x ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ x)) ''
      criticalPoints I' (momentNormSq μ K)).Finite := by
  obtain ⟨S, hS, hxS⟩ := h.exists_finite_forall_exists_apply_smul_mem hσ hG hK hKpos hKG
  refine (hS.image (Quotient.mk _)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, hg⟩ := hxS x hx
  exact ⟨μ (g • x), hg,
    Quotient.sound ((Representation.orbitRel_apply _).2 ⟨g, (h.apply_smul g x).symm⟩)⟩

/-- *The norm square of a nonabelian moment map has finitely many critical values.* Under the
hypotheses of
{name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.finite_image_mk_orbitRel_criticalPoints_momentNormSq`,
the function $`\|\mu\|^2 = \langle \mu, K \mu \rangle` takes only finitely many values on its
critical set. -/
theorem finite_image_momentNormSq_criticalPoints (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν)) :
    (momentNormSq μ K '' criticalPoints I' (momentNormSq μ K)).Finite := by
  obtain ⟨S, hS, hxS⟩ := h.exists_finite_forall_exists_apply_smul_mem hσ hG hK hKpos hKG
  refine (hS.image fun ν ↦ ν (K ν)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, hg⟩ := hxS x hx
  refine ⟨μ (g • x), hg, ?_⟩
  dsimp only
  rw [← momentNormSq_apply, h.momentNormSq_smul hKG]

end SmoothTwoForm.IsEquivariantMomentMap

/-! ### Kirwan's index set in the closed Weyl chamber -/

namespace IsRootPlaneDecomposition

open Lie

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → End ℝ (F i)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- *Kirwan's index set is finite.* Let a compact connected Lie group {lean}`G` act smoothly on a
compact finite-dimensional manifold without boundary, preserving a nondegenerate two-form, with
coadjoint-equivariant moment map {lean}`μ`, and let $`K : \mathfrak{g}^* \to \mathfrak{g}` be
symmetric, positive definite and {name}`Ad`-equivariant. Then the chamber map $`\mu_+ : M \to t^*_+`
takes only finitely many values on the critical set of $`\|\mu\|^2 = \langle \mu, K \mu \rangle`. -/
theorem finite_image_chamberMap_criticalPoints_momentNormSq
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, α i X ≠ 0) (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν)) :
    (hD.chamberMap hT hB hsep hF ht hX μ '' criticalPoints I' (momentNormSq μ K)).Finite := by
  -- `μ₊` factors through the coadjoint orbit of `μ`, which takes finitely many values.
  refine ((h.finite_image_mk_orbitRel_criticalPoints_momentNormSq hσ hG hK hKpos hKG).image
    (Quotient.lift (hD.chamberMap hT hB hsep hF ht hX id) fun _ _ hνν' ↦
      (hD.chamberMap_eq_chamberMap_iff hT hB hsep hF ht hX (μ := id)).2 hνν')).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨x, hx, rfl⟩, ((hD.chamberMap_eq_iff hT hB hsep hF ht hX (μ := μ)).2
    (hD.orbitRel_chamberMap hT hB hsep hF ht hX (μ := id) (μ x))).symm⟩

/-- *Kirwan's index set consists of closest points.* Let a compact connected Lie group {lean}`G` act
smoothly on a compact finite-dimensional manifold without boundary, preserving a nondegenerate
two-form, with coadjoint-equivariant moment map {lean}`μ`. Let {lean}`B` be an {name}`Ad`-invariant
inner product on $`\mathfrak{g}` and $`K : \mathfrak{g}^* \to \mathfrak{g}` its inverse. If
{lean}`x` is a critical point of $`\|\mu\|^2 = \langle \mu, K \mu \rangle`, then its chamber value
$`\mu_+ x` is a closest point to $`0`, for {lean}`B`, of the convex hull of a set of points of
{lean}`t` whose covectors restrict on {lean}`t` to values of {lean}`μ` at fixed points of the
maximal torus {lean}`T`. -/
theorem exists_subset_isMinOn_convexHull_chamberMap
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, α i X ≠ 0) (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate)
    (hσT : ∀ g ∈ T, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hBs : B.IsSymm) (hpos : ∀ a, a ≠ 0 → 0 < B a a) (hBK : ∀ ν, B (K ν) = ν) {x : M}
    (hx : x ∈ criticalPoints I' (momentNormSq μ K)) :
    ∃ s : Set t,
      (∀ q ∈ s, ∃ z ∈ MulAction.fixedPoints T M, (μ z).domRestrict t = (B q).domRestrict t) ∧
      (hD.chamberMap hT hB hsep hF ht hX μ x : t) ∈ convexHull ℝ s ∧
      IsMinOn (fun q : t ↦ B q q) (convexHull ℝ s) (hD.chamberMap hT hB hsep hF ht hX μ x) := by
  -- `K` is `Ad`-equivariant, as `B` is `Ad`-invariant, so `‖μ‖²` is invariant.
  have hKG (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)) :
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν) := by
    refine hsep.injective ?_
    rw [hBK, adjointRepresentation_apply, ← coadjointRepresentation_apply_bilinForm hB, hBK]
  -- Some translate `g • x`, again critical, has value the covector of `μ₊ x ∈ t`.
  obtain ⟨g, hg⟩ := hD.exists_apply_smul_eq_chamberMap hT hB hsep hF ht hX h.apply_smul x
  exact h.toIsMomentMap.exists_subset_isMinOn_convexHull_of_apply_eq hσ hT.isTorus hσT hBs hpos hBK
    ht
    ((smul_mem_criticalPoints_iff (J := I) (n := ∞) (by simp) (h.momentNormSq_smul hKG g)).2 hx)
    hg

end IsRootPlaneDecomposition

end TauCeti
