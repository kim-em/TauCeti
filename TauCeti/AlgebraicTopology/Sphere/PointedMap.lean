/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Algebra.Group.ZMultiples
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointed maps out of a sphere are classified by homology

Let $`X` be an $`(n + 1)`-connected space. Pointed maps $`(S^{n+2}, N) \to (X, x)` out of the
sphere, pointed at its north pole $`N`, are the generalized loops of $`X`
({name}`GenLoop.sphereEquiv`), and their pointed homotopy classes form $`\pi_{n+2}(X, x)`
({name}`HomotopyGroup.sphereEquiv`). The Hurewicz class of such a map is the image of the
fundamental class of the sphere, and the Hurewicz map is injective on $`\pi_{n+2}(X, x)` by the
Hurewicz theorem. So two pointed maps inducing the same map on $`H_{n+2}(-; \mathbb{Z})` are
homotopic relative to the north pole
({forward}`ContinuousMap.homotopicRel_of_singularHomologyMap_eq`). Without any connectivity
hypothesis, a map $`S^n \to Y`, $`n \ge 1`, is null-homotopic as soon as the homotopy group
$`\pi_n(Y, y)` at the image of the north pole is trivial
({forward}`ContinuousMap.nullhomotopic_of_subsingleton_homotopyGroup`).

For $`X = S^{n+2}` this is the pointed form of Hopf's theorem for self-maps of a sphere of dimension
at least two: the homotopy class of a pointed self-map is determined by its degree. In particular a
pointed self-map $`\delta` of degree $`\pm1`, that is, one inducing a surjection on
$`H_{n+2}(S^{n+2}; \mathbb{Z}) \cong \mathbb{Z}`, satisfies $`\delta \circ \delta \simeq id`
relative to the north pole: the induced map on $`\mathbb{Z}` is multiplication by $`\pm1`, so its
square is the identity. Since the sphere is homogeneous
({name}`TauCeti.Sphere.exists_homeomorph_apply_eq`), conjugating by a homeomorphism extends this to
self-maps fixing any point $`y`, with $`\delta \circ \delta \simeq id` relative to $`y`
({forward}`ContinuousMap.homotopicRel_comp_self_id_of_surjective_singularHomologyMap`). Barraud,
Damian, Humilière and Oancea use this to retract the double loop space of a sphere off that of a
manifold in the proof of their Lemma 7.6.

## Main results

* {forward}`ContinuousMap.nullhomotopic_of_subsingleton_homotopyGroup`: a map out of $`S^n` is
  null-homotopic when $`\pi_n` vanishes at the image of the north pole.
* {forward}`ContinuousMap.homotopicRel_of_singularHomologyMap_eq`: pointed maps from $`S^{n+2}` to
  an $`(n + 1)`-connected space are homotopic relative to the north pole when they agree on
  $`H_{n+2}(-; \mathbb{Z})`.
* {forward}`ContinuousMap.homotopicRel_comp_self_id_of_surjective_singularHomologyMap`: a pointed
  self-map of $`S^{n+2}` of degree $`\pm1`, at any base point, squares to the identity up to pointed
  homotopy.

## References

* A. Hatcher, _Algebraic Topology_, Section 4.2, Theorem 4.32 and Corollary 4.25.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, proof of Lemma 7.6.
-/

public section

open CategoryTheory AlgebraicTopology Metric TauCeti
open scoped Topology.Homotopy

namespace ContinuousMap

/-- *A map out of a sphere is null-homotopic when the homotopy group it represents is trivial.* For
$`n \ge 1`, a map $`f : S^n \to Y` is null-homotopic as soon as $`\pi_n(Y, f N)` is trivial, where
$`N` is the north pole. -/
theorem nullhomotopic_of_subsingleton_homotopyGroup {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    [NeZero n] (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Y))
    (hf : Subsingleton (HomotopyGroup (Fin n) Y (f (sphereNorthPole n)))) : f.Nullhomotopic := by
  let p := (GenLoop.sphereEquiv n Y (f (sphereNorthPole n))).symm ⟨f, rfl⟩
  have hp : GenLoop.toSphere p = f := by
    rw [← GenLoop.coe_sphereEquiv_apply, Equiv.apply_symm_apply]
  exact hp ▸ (HomotopyGroup.mk_eq_one_iff_nullhomotopic_toSphere p).1 (hf.elim _ _)

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}

/-- *Pointed maps out of a sphere are classified by homology.* If $`\pi_k(X, x)` is trivial for
every $`k < n + 2`, two pointed maps $`(S^{n+2}, N) \to (X, x)` that induce the same map on
$`H_{n+2}(-; \mathbb{Z})` are homotopic relative to the north pole $`N`. -/
theorem homotopicRel_of_singularHomologyMap_eq
    {f g : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1, X)}
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (hf : f (sphereNorthPole (n + 2)) = x) (hg : g (sphereNorthPole (n + 2)) = x)
    (h : singularHomologyMap ℤ (n + 2) f = singularHomologyMap ℤ (n + 2) g) :
    f.HomotopicRel g {sphereNorthPole (n + 2)} := by
  -- Read `f` and `g` as generalized loops of `X`.
  let e := GenLoop.sphereEquiv (n + 2) X x
  have hp : GenLoop.toSphere (e.symm ⟨f, hf⟩) = f :=
    (GenLoop.coe_sphereEquiv_apply _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  have hq : GenLoop.toSphere (e.symm ⟨g, hg⟩) = g :=
    (GenLoop.coe_sphereEquiv_apply _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  -- Their Hurewicz classes are the images of that of the tautological loop of the sphere, so they
  -- agree, and the Hurewicz map is injective on `πₙ₊₂(X, x)`.
  have hpq : (⟦e.symm ⟨f, hf⟩⟧ : HomotopyGroup (Fin (n + 2)) X x) = ⟦e.symm ⟨g, hg⟩⟧ := by
    refine (HomotopyGroup.bijective_hurewicz hX).1 ?_
    simp only [HomotopyGroup.hurewicz_mk]
    rw [GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp _ (e.symm ⟨f, hf⟩),
      GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp _ (e.symm ⟨g, hg⟩), hp, hq,
      ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
    -- `singularHomologyMap ℤ (n + 2) f` is by definition the underlying linear map of the morphism
    -- that the singular homology functor assigns to `f`.
    exact LinearMap.congr_fun h _
  simpa only [hp, hq] using GenLoop.homotopic_iff_toSphere.1 (Quotient.exact hpq)

/-- The case of {forward}`homotopicRel_comp_self_id_of_surjective_singularHomologyMap` at the north
pole, where the homology classification of pointed maps applies directly. -/
private theorem homotopicRel_comp_self_id_of_surjective_singularHomologyMap_northPole
    {δ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)}
    (hδ : δ (sphereNorthPole (n + 2)) = sphereNorthPole (n + 2))
    (h : Function.Surjective (singularHomologyMap ℤ (n + 2) δ)) :
    (δ.comp δ).HomotopicRel (ContinuousMap.id _) {sphereNorthPole (n + 2)} := by
  refine homotopicRel_of_singularHomologyMap_eq
    (fun k hk ↦
      subsingleton_homotopyGroup_sphere_of_lt (n := n + 2) (by simp) (by simpa using hk) _)
    (by rw [comp_apply, hδ, hδ]) (id_apply _) ?_
  -- The Hurewicz class of the tautological loop generates `Hₙ₊₂(Sⁿ⁺²; ℤ)`, which is therefore
  -- infinite cyclic, so the surjection `δ_*` on it squares to the identity.
  let ι := GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (sphereGenLoop (n + 2))
  have hg : Function.Bijective fun k : ℤ ↦ k • ι.hom 1 := by
    convert (ConcreteCategory.bijective_of_isIso ι) using 1
    funext k
    rw [← map_zsmul, smul_eq_mul, mul_one]
  have hinv := (singularHomologyMap ℤ (n + 2) δ).toAddMonoidHom.involutive_of_surjective hg h
  ext y
  rw [singularHomologyMap_comp, singularHomologyMap_id]
  exact hinv y

/-- *A pointed self-map of a sphere of degree $`\pm1` is an involution up to pointed homotopy.* If a
self-map {lean}`δ` of $`S^{n+2}` fixing a point {lean}`y` induces a surjection on
$`H_{n+2}(S^{n+2}; \mathbb{Z}) \cong \mathbb{Z}`, then $`\delta \circ \delta` is homotopic to the
identity relative to {lean}`y`.
-/
theorem homotopicRel_comp_self_id_of_surjective_singularHomologyMap
    {y : sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1}
    {δ : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)}
    (hδ : δ y = y) (h : Function.Surjective (singularHomologyMap ℤ (n + 2) δ)) :
    (δ.comp δ).HomotopicRel (ContinuousMap.id _) {y} := by
  -- Conjugating by a homeomorphism `a` with `a N = y` gives a self-map `ε = a⁻¹ ∘ δ ∘ a` fixing
  -- the north pole `N`, still of degree `±1`, so `ε ∘ ε ≃ id` relative to `N`.
  obtain ⟨a, ha⟩ := Sphere.exists_homeomorph_apply_eq (sphereNorthPole (n + 2)) y
  let A : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) := a.toContinuousMap
  let A' : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) := a.symm.toContinuousMap
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = A'.comp (δ.comp A) := ⟨_, rfl⟩
  have hεε := homotopicRel_comp_self_id_of_surjective_singularHomologyMap_northPole
    (δ := ε) (by simp [hεdef, A, A', ha, hδ, a.symm_apply_eq]) (by
      have hcomp : ⇑(singularHomologyMap ℤ (n + 2) ε) = singularHomologyMap ℤ (n + 2) A' ∘
          singularHomologyMap ℤ (n + 2) δ ∘ singularHomologyMap ℤ (n + 2) A := by
        funext z
        simp only [hεdef, Function.comp_apply, singularHomologyMap_comp]
      rw [hcomp]
      exact (a.symm.toHomotopyEquiv.bijective_singularHomologyMap ℤ (n + 2)).2.comp
        (h.comp (a.toHomotopyEquiv.bijective_singularHomologyMap ℤ (n + 2)).2))
  -- Conjugating back by `a` gives `δ ∘ δ = a ∘ ε ∘ ε ∘ a⁻¹ ≃ id` relative to `y`.
  have hr : A.comp ((ε.comp ε).comp A') = δ.comp δ := by
    ext1 z
    simp [hεdef, A, A']
  have hpre : A' ⁻¹' {sphereNorthPole (n + 2)} = {y} := by
    ext z
    simp [A', ← ha, a.symm_apply_eq]
  have hid : A.comp ((ContinuousMap.id _).comp A') = ContinuousMap.id _ := by
    ext1 z
    simp [A, A']
  simpa only [hr, hpre, hid] using (hεε.precomp A').comp_continuousMap A

end ContinuousMap
