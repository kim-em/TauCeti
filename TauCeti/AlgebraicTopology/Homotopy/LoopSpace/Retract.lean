/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.PointedMap
public import TauCeti.Geometry.Sphere.LinearIsometry
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.Topology.PathSpace.Moore.Homotopy
import scripts.DocRoles

set_option doc.verso true

/-!
# Double loops of a homotopy retract

If a pointed map $`s : (X, x) \to (Q, q)` has a pointed left homotopy inverse $`r`, that is,
$`r \circ s \simeq id` relative to $`x`, then the map $`\Omega^2s` of Moore double loop spaces is
injective on singular homology in every degree and with any coefficients: by homotopy invariance of
the Moore loop functor ({name}`TauCeti.MooreLoopSpace.homotopicRel_comp_map_id`),
$`\Omega^2r \circ \Omega^2s` is homotopic to the identity
({forward}`TauCeti.MooreLoopSpace.injective_singularHomologyMap_map_map_of_homotopicRel`).

The case of interest is a sphere. Let $`s : S^{n+2} \to Q` and $`c : Q \to S^{n+2}` be maps such
that $`c \circ s` has degree $`\pm1`, that is, induces a surjection on
$`H_{n+2}(S^{n+2}; \mathbb{Z}) \cong \mathbb{Z}`; no base point condition is imposed on either map.
A homeomorphism $`a` of the sphere moving $`c(s(x))` to a base point $`x`
({name}`TauCeti.Sphere.exists_homeomorph_apply_eq`) makes $`\delta = a \circ c \circ s` a self-map
of degree $`\pm1` fixing $`x`. By Hopf's theorem for pointed self-maps of the sphere,
$`\delta \circ \delta \simeq id` relative to $`x`
({name}`ContinuousMap.homotopicRel_comp_self_id_of_surjective_singularHomologyMap`), so
$`\delta \circ a \circ c` is a pointed left homotopy inverse of $`s` at $`x`, and
$`(\Omega^2 s)_* : H_*(\Omega^2 S^{n+2}) \to H_*(\Omega^2 Q)` is injective at every base point
({forward}`TauCeti.MooreLoopSpace.injective_singularHomologyMap_map_map_of_surjective_singularHomologyMap`).

This is the homotopy-theoretic part of Lemma 7.6 of Barraud, Damian, Humilière and Oancea. There
$`s` embeds $`S^k` in a closed manifold $`Q`, meeting transversely and in a single point a closed
submanifold $`Y` with trivial normal bundle, and $`c` is the Pontryagin–Thom collapse of $`Q` onto
the fibre sphere of a tubular neighbourhood $`Y \times D^k`, so that $`c \circ s` has degree one
({name (scope := "TauCeti.Geometry.Manifold.PontryaginThom.DoubleLoop")}`TauCeti.IsFramedTube.injective_singularHomologyMap_map_map`).

## Main results

* {forward}`TauCeti.MooreLoopSpace.injective_singularHomologyMap_map_map_of_homotopicRel`: the
  double loops of a map with a pointed left homotopy inverse are injective on singular homology.
* {forward}`TauCeti.MooreLoopSpace.injective_singularHomologyMap_map_map_of_surjective_singularHomologyMap`:
  the double loops of a map $`s : S^{n+2} \to Q` are injective on singular homology at every base
  point when some $`c : Q \to S^{n+2}` makes $`c \circ s` of degree $`\pm1`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Lemma 7.6.
-/

public section

open Metric

namespace TauCeti.MooreLoopSpace

universe u

/-- *Double loops of a homotopy retract.* If a pointed map $`s : (X, x) \to (Q, q)` has a pointed
left inverse {lean}`r` up to homotopy relative to {lean}`x`, then
$`\Omega^2s : \Omega^2X \to \Omega^2Q`, on Moore double loop spaces, is injective on singular
homology in every degree and with any coefficients. -/
theorem injective_singularHomologyMap_map_map_of_homotopicRel {X Q : Type u} [TopologicalSpace X]
    [TopologicalSpace Q] {x : X} {q : Q} {s : C(X, Q)} {r : C(Q, X)} (hs : s x = q) (hr : r q = x)
    (h : (r.comp s).HomotopicRel (ContinuousMap.id X) {x}) (k : Type u) [Ring k] (m : ℕ) :
    Function.Injective (ContinuousMap.singularHomologyMap k m
      (map (map s hs).toContinuousMap (map_one (map s hs))).toContinuousMap) :=
  -- `Ω²r ∘ Ω²s` is homotopic to the identity, so `(Ω²s)_*` has a left inverse.
  ContinuousMap.injective_singularHomologyMap_of_homotopic_comp_id k m
    (homotopicRel_comp_map_id (homotopicRel_comp_map_id h hs hr) (map_one (map s hs))
      (map_one (map r hr))).homotopic

/-- *Double loops of a sphere mapping with degree $`\pm1` onto a sphere.* Let $`s : S^{n+2} \to Q`
and $`c : Q \to S^{n+2}` be maps such that $`c \circ s` induces a surjection on
$`H_{n+2}(S^{n+2}; \mathbb{Z})`. Then, at every base point {lean}`x` of the sphere,
$`\Omega^2s : \Omega^2S^{n+2} \to \Omega^2Q`, on Moore double loop spaces, is injective on singular
homology in every degree and with any coefficients. Neither {lean}`s` nor {lean}`c` need preserve a
chosen base point. -/
theorem injective_singularHomologyMap_map_map_of_surjective_singularHomologyMap {Q : Type}
    [TopologicalSpace Q] {n : ℕ} {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1} {q : Q}
    {s : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1, Q)}
    {c : C(Q, sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1)} (hs : s x = q)
    (h : Function.Surjective (ContinuousMap.singularHomologyMap ℤ (n + 2) (c.comp s)))
    (k : Type) [Ring k] (m : ℕ) :
    Function.Injective (ContinuousMap.singularHomologyMap k m
      (map (map s hs).toContinuousMap (map_one (map s hs))).toContinuousMap) := by
  -- A homeomorphism `a` of the sphere with `a (c q) = x` makes `δ = a ∘ c ∘ s` a self-map of
  -- degree `±1` fixing `x`, so `δ ∘ δ ≃ id` relative to `x`.
  obtain ⟨a, ha⟩ := TauCeti.Sphere.exists_homeomorph_apply_eq (c q) x
  let A : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) := a.toContinuousMap
  have hδ : (A.comp c).comp s x = x := by simp [A, hs, ha]
  have hδδ := ContinuousMap.homotopicRel_comp_self_id_of_surjective_singularHomologyMap hδ (by
    have hcomp : ⇑(ContinuousMap.singularHomologyMap ℤ (n + 2) ((A.comp c).comp s)) =
        ContinuousMap.singularHomologyMap ℤ (n + 2) A ∘
          ContinuousMap.singularHomologyMap ℤ (n + 2) (c.comp s) := by
      funext y
      simp only [ContinuousMap.comp_assoc, Function.comp_apply,
        ContinuousMap.singularHomologyMap_comp]
    rw [hcomp]
    exact (a.toHomotopyEquiv.bijective_singularHomologyMap ℤ (n + 2)).2.comp h)
  -- Then `r = δ ∘ a ∘ c` is a pointed left homotopy inverse of `s`: `r ∘ s = δ ∘ δ`.
  exact injective_singularHomologyMap_map_map_of_homotopicRel hs
    (r := ((A.comp c).comp s).comp (A.comp c)) (by simp [A, ha, hs]) hδδ k m

end TauCeti.MooreLoopSpace
