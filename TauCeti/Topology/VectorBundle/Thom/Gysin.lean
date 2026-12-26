/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Thom.Isomorphism
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gysin sequence of a real vector bundle

Let $`E \to B` be a real vector bundle with Thom pair $`(E, E_0)`, $`E_0` the complement of the zero
section, and let $`\pi_0 : E_0 \to B` be the restriction of the projection
({name}`TauCeti.zeroSectionComplProjHom`). The projection $`\pi : E \to B` is a homotopy equivalence
with homotopy inverse the zero section, so replacing $`H^m(E)` by $`H^m(B)` in the long exact
sequence of the pair $`(E, E_0)` gives the exact sequence

$`\cdots \longrightarrow H^m(E, E_0) \longrightarrow H^m(B) \longrightarrow H^m(E_0) \longrightarrow H^{m+1}(E, E_0) \longrightarrow H^{m+1}(B) \longrightarrow \cdots`

whose maps out of relative cohomology are the Euler class maps {name}`TauCeti.eulerClass`, for
arbitrary coefficients and in every degree
({name}`TauCeti.exact_eulerClass_singularCohomologyMap_zeroSectionComplProjHom`,
{name}`TauCeti.exact_singularCohomologyMap_zeroSectionComplProjHom_singularCohomologyδ`,
{name}`TauCeti.exact_singularCohomologyδ_eulerClass`, in
{module}`TauCeti.Topology.VectorBundle.EulerClass`). When the fibre norm is continuous on the total
space, the same holds with $`E_0` replaced by the sphere bundle $`S(E)`
({name}`TauCeti.exact_eulerClass_singularCohomologyMap_sphereBundleProj`,
{name}`TauCeti.exact_singularCohomologyMap_sphereBundleProj_sphereBundleδ`,
{name}`TauCeti.exact_sphereBundleδ_eulerClass`, in
{module}`TauCeti.Topology.VectorBundle.SphereBundle.Basic`).

For a relative class $`u \in H^n(E, E_0; K)` the Euler class map sends the image $`\pi^* a \smile u`
of $`a \in H^p(B; M)` under the Thom map {name}`TauCeti.thomMap` to $`a \smile e(u)`
({name}`TauCeti.eulerClass_thomMap`). When the Thom map of $`u` is bijective (this is the Thom
isomorphism, which holds for a Thom class by Milnor and Stasheff, Theorem 10.4, and is not proved in
this file), it identifies $`H^{p+n}(E, E_0; M)` with $`H^p(B; M)`, and the sequence above becomes
the *Gysin sequence*

$`\cdots \longrightarrow H^p(B) \longrightarrow H^{p+n}(B) \longrightarrow H^{p+n}(E_0) \longrightarrow H^{p+1}(B) \longrightarrow H^{p+n+1}(B) \longrightarrow \cdots`,

whose maps are the cup product $`a \mapsto a \smile e(u)` with the Euler class, the pullback along
$`\pi_0`, and the Gysin connecting map {forward}`TauCeti.gysinδ`, the connecting morphism of the
pair followed by the inverse of the Thom map
({forward}`TauCeti.exact_singularCup_eulerClass_singularCohomologyMap`,
{forward}`TauCeti.exact_singularCohomologyMap_gysinδ`,
{forward}`TauCeti.exact_gysinδ_singularCup_eulerClass`). Each statement asks for the bijectivity, or
only the surjectivity, of the Thom map in the single degree that it uses. Below the rank, where
these degrees do not exist, the sequences of the Thom pair above apply directly.

When the fibre norm is continuous on the total space, for instance for a continuous Riemannian
bundle, the inclusion $`S(E) \to E_0` of the sphere bundle ({name}`TauCeti.sphereBundleInclusion`)
is a homotopy equivalence ({name}`TauCeti.gaugeSphereBundleHomotopyEquiv` for the fibre norm), and
the sequence is the Gysin sequence of the sphere bundle $`S(E) \to B`, with the pullback along
$`S(E) \to B` and the connecting map {forward}`TauCeti.sphereGysinδ`
({forward}`TauCeti.exact_singularCup_eulerClass_singularCohomologyMap_sphereBundleProj`,
{forward}`TauCeti.exact_singularCohomologyMap_sphereBundleProj_sphereGysinδ`,
{forward}`TauCeti.exact_sphereGysinδ_singularCup_eulerClass`).

## Main definitions

* {forward}`TauCeti.gysinδ`: the Gysin connecting map $`H^l(E_0; M) \to H^q(B; M)`,
  $`l + 1 = q + n`.
* {forward}`TauCeti.sphereGysinδ`: the Gysin connecting map $`H^l(S(E); M) \to H^q(B; M)`.

## Main results

* {forward}`TauCeti.exact_singularCup_eulerClass_singularCohomologyMap`,
  {forward}`TauCeti.exact_singularCohomologyMap_gysinδ`,
  {forward}`TauCeti.exact_gysinδ_singularCup_eulerClass`: the Gysin sequence of a class whose Thom
  map is bijective.
* {forward}`TauCeti.exact_singularCup_eulerClass_singularCohomologyMap_sphereBundleProj`,
  {forward}`TauCeti.exact_singularCohomologyMap_sphereBundleProj_sphereGysinδ`,
  {forward}`TauCeti.exact_sphereGysinδ_singularCup_eulerClass`: the Gysin sequence of the sphere
  bundle.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §12, Theorem 12.2 (the Gysin sequence) and its proof.
* A. Hatcher, _Algebraic Topology_, Section 4.D, the Gysin sequence following Corollary 4D.11.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory
universe w

namespace TauCeti

section GysinMap

variable {B : Type w} [TopologicalSpace B] (F : Type*) [TopologicalSpace F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  {K : Type w} [CommRing K] (M : ModuleCat.{w} K)

/-- *The Gysin connecting map* $`H^l(E_0; M) \to H^q(B; M)` of a class $`u \in H^n(E, E_0; K)` whose
Thom map is bijective in degree {lean}`q`, for $`l + 1 = m` and $`q + n = m`: the connecting
morphism $`H^l(E_0; M) \to H^m(E, E_0; M)` of the pair $`(E, E_0)` followed by the inverse of the
Thom map. It is characterized by {forward}`TauCeti.thomMap_gysinδ`. -/
def gysinδ {n q l m : ℕ} (hl : l + 1 = m) (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u)) :
    (thomPair F E).snd.singularCohomology (ModuleCat.of K K) K M l →ₗ[K]
      (TopCat.of B).singularCohomology (ModuleCat.of K K) K M q :=
  (LinearEquiv.ofBijective _ hu).symm.toLinearMap ∘ₗ
    ((thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M l m hl).hom

/-- The Thom map sends the Gysin connecting map to the connecting morphism of the pair $`(E, E_0)`:
$`\pi^*(\operatorname{gysin\delta}(y)) \smile u = \delta(y)`. -/
theorem thomMap_gysinδ {n q l m : ℕ} (hl : l + 1 = m) (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u))
    (y : (thomPair F E).snd.singularCohomology (ModuleCat.of K K) K M l) :
    thomMap F E M n q m h u (gysinδ F E M hl h u hu y) =
      (thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M l m hl y :=
  (LinearEquiv.ofBijective _ hu).apply_symm_apply _

/-- The Gysin connecting map is the unique map whose image under the Thom map is the connecting
morphism of the pair $`(E, E_0)`. -/
theorem gysinδ_eq_iff {n q l m : ℕ} (hl : l + 1 = m) (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u))
    (y : (thomPair F E).snd.singularCohomology (ModuleCat.of K K) K M l)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M q) :
    gysinδ F E M hl h u hu y = a ↔
      thomMap F E M n q m h u a =
        (thomPair F E).singularCohomologyδ (ModuleCat.of K K) K M l m hl y :=
  ⟨fun ha ↦ ha ▸ thomMap_gysinδ F E M hl h u hu y,
    fun ha ↦ hu.1 ((thomMap_gysinδ F E M hl h u hu y).trans ha.symm)⟩

end GysinMap

section Gysin

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {K : Type w} [CommRing K] (M : ModuleCat.{w} K)

/-- *Exactness of the Gysin sequence at $`H^m(B)`*: if the Thom map of $`u \in H^n(E, E_0; K)` is
surjective in degree {lean}`p`, then $`H^p(B; M) \to H^m(B; M) \to H^m(E_0; M)`, the cup product
$`a \mapsto a \smile e(u)` with the Euler class followed by the pullback along $`\pi_0 : E_0 \to B`,
is exact, for $`p + n = m`. -/
theorem exact_singularCup_eulerClass_singularCohomologyMap {n p m : ℕ} (h : p + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Surjective (thomMap F E M n p m h u)) :
    Function.Exact
      (((TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p n m h).flip
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E n u))
      (TopCat.singularCohomologyMap (zeroSectionComplProjHom F E) m) := by
  intro y
  rw [exact_eulerClass_singularCohomologyMap_zeroSectionComplProjHom _ K M F E m y]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨thomMap F E M n p m h u a, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := hu x
    exact ⟨a, (eulerClass_thomMap F E h u a).symm.trans hx⟩
  · exact (eulerClass_thomMap F E h u a).trans ha

/-- *Exactness of the Gysin sequence at $`H^l(E_0)`*: if the Thom map of $`u \in H^n(E, E_0; K)` is
bijective in degree {lean}`q`, then $`H^l(B; M) \to H^l(E_0; M) \to H^q(B; M)`, the pullback along
$`\pi_0 : E_0 \to B` followed by the Gysin connecting map, is exact, for $`l + 1 = q + n`. -/
theorem exact_singularCohomologyMap_gysinδ {n q l m : ℕ} (hl : l + 1 = m) (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u)) :
    Function.Exact (TopCat.singularCohomologyMap (zeroSectionComplProjHom F E) l)
      (gysinδ F E M hl h u hu) := by
  intro y
  rw [← exact_singularCohomologyMap_zeroSectionComplProjHom_singularCohomologyδ _ K M F E l m hl y,
    gysinδ_eq_iff, map_zero, eq_comm]

/-- *Exactness of the Gysin sequence at $`H^q(B)`*: if the Thom map of $`u \in H^n(E, E_0; K)` is
bijective in degree {lean}`q`, then $`H^l(E_0; M) \to H^q(B; M) \to H^m(B; M)`, the Gysin connecting
map followed by the cup product $`a \mapsto a \smile e(u)` with the Euler class, is exact, for
$`l + 1 = m` and $`q + n = m`. -/
theorem exact_gysinδ_singularCup_eulerClass {n q l m : ℕ} (hl : l + 1 = m) (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u)) :
    Function.Exact (gysinδ F E M hl h u hu)
      (((TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom q n m h).flip
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E n u)) := by
  intro a
  rw [LinearMap.flip_apply, ← eulerClass_thomMap,
    exact_singularCohomologyδ_eulerClass _ K M F E l m hl]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, (gysinδ_eq_iff F E M hl h u hu y a).2 hy.symm⟩,
    fun ⟨y, hy⟩ ↦ ⟨y, ((gysinδ_eq_iff F E M hl h u hu y a).1 hy).symm⟩⟩

variable {F E M}

/-- The cup product with the Euler class followed by the pullback along $`\pi_0 : E_0 \to B` is
zero. -/
theorem singularCohomologyMap_zeroSectionComplProjHom_singularCup_eulerClass {n p m : ℕ}
    (h : p + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    TopCat.singularCohomologyMap (zeroSectionComplProjHom F E) m
      ((TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p n m h a
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E n u)) = 0 := by
  rw [← eulerClass_thomMap]
  exact (exact_eulerClass_singularCohomologyMap_zeroSectionComplProjHom _ K M F E
    m).apply_apply_eq_zero _

/-- The pullback along $`\pi_0 : E_0 \to B` followed by the Gysin connecting map is zero. -/
theorem gysinδ_singularCohomologyMap_zeroSectionComplProjHom {n q l m : ℕ} (hl : l + 1 = m)
    (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u))
    (x : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M l) :
    gysinδ F E M hl h u hu (TopCat.singularCohomologyMap (zeroSectionComplProjHom F E) l x) = 0 :=
  (exact_singularCohomologyMap_gysinδ F E M hl h u hu).apply_apply_eq_zero x

/-- The Gysin connecting map followed by the cup product with the Euler class is zero. -/
theorem singularCup_gysinδ_eulerClass {n q l m : ℕ} (hl : l + 1 = m) (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u))
    (y : (thomPair F E).snd.singularCohomology (ModuleCat.of K K) K M l) :
    (TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom q n m h
      (gysinδ F E M hl h u hu y) (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E n u) =
      0 :=
  (exact_gysinδ_singularCup_eulerClass F E M hl h u hu).apply_apply_eq_zero y

end Gysin

section Sphere

variable {B : Type w} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type w) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {K : Type w} [CommRing K] (M : ModuleCat.{w} K)
  (hnorm : Continuous fun v : TotalSpace F E ↦ ‖v.snd‖)

/-- *The Gysin connecting map of the sphere bundle* $`H^l(S(E); M) \to H^q(B; M)` of a class
$`u \in H^n(E, E_0; K)` whose Thom map is bijective in degree {lean}`q`, for $`l + 1 = m` and
$`q + n = m`: the connecting morphism $`H^l(S(E); M) \to H^m(E, E_0; M)` of the sphere bundle
({name}`TauCeti.sphereBundleδ`) followed by the inverse of the Thom map. It is characterized by
{forward}`TauCeti.thomMap_sphereGysinδ`, and agrees with {name}`TauCeti.gysinδ` under the
restriction $`H^l(E_0; M) \cong H^l(S(E); M)`
({forward}`TauCeti.sphereGysinδ_singularCohomologyMap`). -/
def sphereGysinδ {n q l m : ℕ} (hl : l + 1 = m) (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u)) :
    (TopCat.of (sphereBundle F E)).singularCohomology (ModuleCat.of K K) K M l →ₗ[K]
      (TopCat.of B).singularCohomology (ModuleCat.of K K) K M q :=
  (LinearEquiv.ofBijective _ hu).symm.toLinearMap ∘ₗ
    (sphereBundleδ F E hnorm (ModuleCat.of K K) K M l m hl).hom

/-- The Thom map sends the Gysin connecting map of the sphere bundle to the connecting morphism of
the sphere bundle: $`\pi^*(\operatorname{sphereGysin\delta}(z)) \smile u = \delta(z)`. -/
@[simp]
theorem thomMap_sphereGysinδ {n q l m : ℕ} (hl : l + 1 = m) (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u))
    (z : (TopCat.of (sphereBundle F E)).singularCohomology (ModuleCat.of K K) K M l) :
    thomMap F E M n q m h u (sphereGysinδ F E M hnorm hl h u hu z) =
      sphereBundleδ F E hnorm (ModuleCat.of K K) K M l m hl z :=
  (LinearEquiv.ofBijective _ hu).apply_symm_apply _

/-- The Gysin connecting map of the sphere bundle is the unique map whose image under the Thom map
is the connecting morphism of the sphere bundle. -/
theorem sphereGysinδ_eq_iff {n q l m : ℕ} (hl : l + 1 = m) (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u))
    (z : (TopCat.of (sphereBundle F E)).singularCohomology (ModuleCat.of K K) K M l)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M q) :
    sphereGysinδ F E M hnorm hl h u hu z = a ↔
      thomMap F E M n q m h u a = sphereBundleδ F E hnorm (ModuleCat.of K K) K M l m hl z :=
  ⟨fun ha ↦ ha ▸ thomMap_sphereGysinδ F E M hnorm hl h u hu z,
    fun ha ↦ hu.1 ((thomMap_sphereGysinδ F E M hnorm hl h u hu z).trans ha.symm)⟩

/-- The Gysin connecting map of the sphere bundle on the restriction of a class of $`E_0` is the
Gysin connecting map of $`E_0`. -/
theorem sphereGysinδ_singularCohomologyMap {n q l m : ℕ} (hl : l + 1 = m) (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u))
    (y : (thomPair F E).snd.singularCohomology (ModuleCat.of K K) K M l) :
    sphereGysinδ F E M hnorm hl h u hu
        (TopCat.singularCohomologyMap (sphereBundleInclusion F E) l y) =
      gysinδ F E M hl h u hu y := by
  rw [sphereGysinδ_eq_iff, thomMap_gysinδ,
    sphereBundleδ_singularCohomologyMap_sphereBundleInclusion]

include hnorm in
/-- *Exactness of the Gysin sequence of the sphere bundle at $`H^m(B)`*: if the Thom map of
$`u \in H^n(E, E_0; K)` is surjective in degree {lean}`p`, then
$`H^p(B; M) \to H^m(B; M) \to H^m(S(E); M)`, the cup product $`a \mapsto a \smile e(u)` with the
Euler class followed by the pullback along $`S(E) \to B`, is exact, for $`p + n = m`. -/
theorem exact_singularCup_eulerClass_singularCohomologyMap_sphereBundleProj {n p m : ℕ}
    (h : p + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Surjective (thomMap F E M n p m h u)) :
    Function.Exact
      (((TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p n m h).flip
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E n u))
      (TopCat.singularCohomologyMap (TopCat.ofHom (sphereBundleProj F E)) m) := by
  intro y
  rw [exact_eulerClass_singularCohomologyMap_sphereBundleProj F E hnorm _ K M m y]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨thomMap F E M n p m h u a, ?_⟩⟩
  · obtain ⟨a, rfl⟩ := hu x
    exact ⟨a, (eulerClass_thomMap F E h u a).symm.trans hx⟩
  · exact (eulerClass_thomMap F E h u a).trans ha

/-- *Exactness of the Gysin sequence of the sphere bundle at $`H^l(S(E))`*: if the Thom map of
$`u \in H^n(E, E_0; K)` is bijective in degree {lean}`q`, then
$`H^l(B; M) \to H^l(S(E); M) \to H^q(B; M)`, the pullback along $`S(E) \to B` followed by the Gysin
connecting map, is exact, for $`l + 1 = q + n`.
-/
theorem exact_singularCohomologyMap_sphereBundleProj_sphereGysinδ {n q l m : ℕ}
    (hl : l + 1 = m) (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u)) :
    Function.Exact (TopCat.singularCohomologyMap (TopCat.ofHom (sphereBundleProj F E)) l)
      (sphereGysinδ F E M hnorm hl h u hu) := by
  intro y
  rw [← exact_singularCohomologyMap_sphereBundleProj_sphereBundleδ F E hnorm _ K M l m hl y,
    sphereGysinδ_eq_iff, map_zero, eq_comm]

/-- *Exactness of the Gysin sequence of the sphere bundle at $`H^q(B)`*: if the Thom map of
$`u \in H^n(E, E_0; K)` is bijective in degree {lean}`q`, then
$`H^l(S(E); M) \to H^q(B; M) \to H^m(B; M)`, the Gysin connecting map followed by the cup product
$`a \mapsto a \smile e(u)` with the Euler class, is exact, for $`l + 1 = m` and $`q + n = m`. -/
theorem exact_sphereGysinδ_singularCup_eulerClass {n q l m : ℕ} (hl : l + 1 = m)
    (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u)) :
    Function.Exact (sphereGysinδ F E M hnorm hl h u hu)
      (((TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom q n m h).flip
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E n u)) := by
  intro a
  rw [LinearMap.flip_apply, ← eulerClass_thomMap,
    exact_sphereBundleδ_eulerClass F E hnorm _ K M l m hl]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, (sphereGysinδ_eq_iff F E M hnorm hl h u hu z a).2 hz.symm⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, ((sphereGysinδ_eq_iff F E M hnorm hl h u hu z a).1 hz).symm⟩⟩

variable {F E M}

/-- The cup product with the Euler class followed by the pullback along $`S(E) \to B` is zero. -/
@[simp]
theorem singularCohomologyMap_sphereBundleProj_singularCup_eulerClass {n p m : ℕ}
    (h : p + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    TopCat.singularCohomologyMap (TopCat.ofHom (sphereBundleProj F E)) m
      ((TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom p n m h a
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E n u)) = 0 := by
  rw [← sphereBundleInclusion_comp_zeroSectionComplProjHom, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply,
    singularCohomologyMap_zeroSectionComplProjHom_singularCup_eulerClass, map_zero]

/-- The pullback along $`S(E) \to B` followed by the Gysin connecting map of the sphere bundle is
zero. -/
@[simp]
theorem sphereGysinδ_singularCohomologyMap_sphereBundleProj {n q l m : ℕ} (hl : l + 1 = m)
    (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u))
    (x : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M l) :
    sphereGysinδ F E M hnorm hl h u hu
      (TopCat.singularCohomologyMap (TopCat.ofHom (sphereBundleProj F E)) l x) = 0 :=
  (exact_singularCohomologyMap_sphereBundleProj_sphereGysinδ F E M hnorm hl h u
    hu).apply_apply_eq_zero x

/-- The Gysin connecting map of the sphere bundle followed by the cup product with the Euler
class is zero. -/
@[simp]
theorem singularCup_sphereGysinδ_eulerClass {n q l m : ℕ} (hl : l + 1 = m) (h : q + n = m)
    (u : (thomPair F E).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n)
    (hu : Function.Bijective (thomMap F E M n q m h u))
    (z : (TopCat.of (sphereBundle F E)).singularCohomology (ModuleCat.of K K) K M l) :
    (TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom q n m h
      (sphereGysinδ F E M hnorm hl h u hu z)
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F E n u) = 0 :=
  (exact_sphereGysinδ_singularCup_eulerClass F E M hnorm hl h u hu).apply_apply_eq_zero z

end Sphere

end TauCeti
