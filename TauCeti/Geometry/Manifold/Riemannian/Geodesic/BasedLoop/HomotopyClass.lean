/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.BasedLoop.Coherence
public import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation
import scripts.DocRoles

set_option doc.verso true

/-!
# Homotopy classes and homotopy groups of the based loop space from broken geodesics

Let $`M` be a Riemannian manifold whose distance is the Riemannian distance, and let $`r` be a
radius such that the tangent ball of radius $`r` at every point is a normal domain. For cut-offs
$`\delta n i < r` which grow from each stage to the next and start positive, the based distance cuts
$`\mathcal{L}^n_x M = \{q \in M^{n+1} \mid q_0 = x,\ d(q_i, q_{i-1}) \le \delta n i\}` at a point
$`x` form a sequence $`\mathcal{L}^0_x M \to \mathcal{L}^1_x M \to \cdots`
({name}`TauCeti.basedCyclicDistanceCutFunctor`), and the closed broken geodesics through the tuples,
$`\operatorname{geo}^n : \mathcal{L}^n_x M \to \Omega_x M`, form a cocone over it with apex the
Moore loops based at $`x` ({name}`TauCeti.Manifold.basedCyclicDistanceCutCocone`). This file is the
based form of
{module -checked}`TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.HomotopyClass`: for every
compact space $`T`, the free homotopy classes $`[T, \Omega_x M]` are the colimit of the classes
$`[T, \mathcal{L}^n_x M]`.

* Every map $`T \to \Omega_x M` is homotopic to $`\operatorname{geo}^n \circ \psi` for some $`n` and
  some $`\psi : T \to \mathcal{L}^n_x M`
  ({forward}`TauCeti.Manifold.exists_basedCyclicDistanceCutBrokenGeodesic_comp_homotopic_of_compactSpace`).
* If $`\operatorname{geo}^n \circ \psi_0` and $`\operatorname{geo}^n \circ \psi_1` are homotopic,
  then $`\psi_0` and $`\psi_1` become homotopic in some later based distance cut
  $`\mathcal{L}^k_x M`, after repeating their first vertices
  ({forward}`TauCeti.Manifold.exists_basedCyclicDistanceCutFunctor_map_comp_homotopic`).

For these homotopy classes, the homotopies are free homotopies of maps into $`\Omega_x M`, in which
every loop is based at $`x`, with no chosen loop as basepoint; no topology is put on a colimit of
the spaces $`\mathcal{L}^n_x M`.

The homotopy groups at a based broken geodesic $`\operatorname{geo}^n(q)` are seen as well, which
makes the map $`\operatorname{colim}_n \mathcal{L}^n_x M \to \Omega_x M` induced by the based broken
geodesics a weak homotopy equivalence, read on homotopy groups. Write $`\iota` for the maps of the
sequence of based distance cuts.

* Every class of $`\pi_N(\Omega_x M, \operatorname{geo}^n(q))` is the image under
  $`\operatorname{geo}^k` of a class of $`\pi_N(\mathcal{L}^k_x M, \iota(q))` for some $`k \ge n`
  ({forward}`TauCeti.Manifold.exists_homotopyGroupMap_basedCyclicDistanceCutBrokenGeodesic_eq`).
* Two classes of $`\pi_N(\mathcal{L}^n_x M, q)` with the same image under $`\operatorname{geo}^n`
  have the same image in $`\pi_N(\mathcal{L}^k_x M, \iota(q))` for some $`k \ge n`
  ({forward}`TauCeti.Manifold.exists_homotopyGroupMap_basedCyclicDistanceCutFunctor_map_eq`).

The first statement transports classes along the straightening and the vertex slide, which agree
up to homotopy through loops based at $`x`
({name}`TauCeti.Manifold.isCoherentCompactApprox_basedCyclicDistanceCutCocone`).

## Main results

* {forward}`TauCeti.Manifold.exists_basedCyclicDistanceCutBrokenGeodesic_comp_homotopic_of_compactSpace`:
  maps of a compact space into the based loop space are broken geodesics up to homotopy.
* {forward}`TauCeti.Manifold.exists_basedCyclicDistanceCutFunctor_map_comp_homotopic`: maps into a
  based distance cut whose broken geodesics are homotopic are homotopic in a later based distance
  cut.
* {forward}`TauCeti.Manifold.exists_homotopyGroupMap_basedCyclicDistanceCutBrokenGeodesic_eq`: every
  class of the homotopy groups of the based loop space at a based broken geodesic comes from a based
  distance cut.
* {forward}`TauCeti.Manifold.exists_homotopyGroupMap_basedCyclicDistanceCutFunctor_map_eq`: classes
  of a based distance cut with the same broken geodesics agree in a later based distance cut.

## References

* J. Milnor, _Morse theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16 (the approximation of the based path space by broken geodesics).
* M. Abouzaid, _Symplectic cohomology and Viterbo's theorem_, in *Free loop spaces in geometry and
  topology*, IRMA Lect. Math. Theor. Phys. 24, Eur. Math. Soc., 2015, §11.2, Proposition 11.2.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

open Bundle CategoryTheory Limits Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

universe u

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))
  {δ : (n : ℕ) → Fin (n + 1) → ℝ} {T : Type*} [TopologicalSpace T] [CompactSpace T]
  {N : Type*} [Finite N]

/-- *Maps of a compact space into the based loop space are broken geodesics up to homotopy.* Let the
cut-offs $`\delta n i < r` grow from each stage to the next and start positive. Every map {lean}`φ`
of a compact space into the Moore loops based at {lean}`x` is homotopic to
$`\operatorname{geo}^n \circ \psi` for some $`n` and some map $`\psi` into the based distance cut
$`\mathcal{L}^n_x M`. -/
theorem exists_basedCyclicDistanceCutBrokenGeodesic_comp_homotopic_of_compactSpace
    (hpos : 0 < δ 0 0) (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) {x : M}
    (φ : C(T, MooreLoopSpace M x)) :
    ∃ (n : ℕ) (ψ : C(T, basedCyclicDistanceCut (X := M) (δ n) x)),
      ((basedCyclicDistanceCutBrokenGeodesic hr (hlt n) x).comp ψ).Homotopic φ := by
  obtain ⟨n, ψ, h⟩ :=
    exists_ι_app_comp_homotopic (c := basedCyclicDistanceCutCocone hr hlt hpos.le hδ x)
      (fun _ hK ↦ exists_basedCyclicDistanceCutCocone_ι_app_comp_homotopic hr hpos hlt hδ hK) φ
  rw [basedCyclicDistanceCutCocone_ι_app_hom] at h
  exact ⟨n, ψ, h⟩

/-- *Maps into a based distance cut whose broken geodesics are homotopic are homotopic in a later
based distance cut.* Let the cut-offs $`\delta n i < r` grow from each stage to the next and start
positive. If two maps {lean}`ψ₀` and {lean}`ψ₁` of a compact space into the based distance cut
$`\mathcal{L}^n_x M` have homotopic broken geodesics $`\operatorname{geo}^n \circ \psi_0` and
$`\operatorname{geo}^n \circ \psi_1`, then for some $`k \ge n` their composites with the map
$`\mathcal{L}^n_x M \to \mathcal{L}^k_x M` of the sequence of based distance cuts are homotopic. -/
theorem exists_basedCyclicDistanceCutFunctor_map_comp_homotopic (hpos : 0 < δ 0 0)
    (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) {x : M} {n : ℕ}
    {ψ₀ ψ₁ : C(T, basedCyclicDistanceCut (X := M) (δ n) x)}
    (h : ((basedCyclicDistanceCutBrokenGeodesic hr (hlt n) x).comp ψ₀).Homotopic
      ((basedCyclicDistanceCutBrokenGeodesic hr (hlt n) x).comp ψ₁)) :
    ∃ (k : ℕ) (hnk : n ≤ k),
      (((basedCyclicDistanceCutFunctor M hpos.le hδ x).map (homOfLE hnk)).hom.comp ψ₀).Homotopic
        (((basedCyclicDistanceCutFunctor M hpos.le hδ x).map (homOfLE hnk)).hom.comp ψ₁) := by
  rw [← basedCyclicDistanceCutCocone_ι_app_hom hr hlt hpos.le hδ x n] at h
  exact exists_map_homOfLE_comp_homotopic_map_homOfLE_comp (fun _ _ _ _ hL hKL ↦
    exists_comp_basedCyclicDistanceCutCocone_ι_app_homotopic_map hr hpos hlt hδ hL hKL) h

/-- *Every class of the homotopy groups of the based loop space at a based broken geodesic comes
from a based distance cut.* Let the cut-offs $`\delta n i < r` grow from each stage to the next and
start positive. For a tuple {lean}`q` of the based distance cut $`\mathcal{L}^n_x M`, every class
{lean}`a` of $`\pi_N(\Omega_x M, \operatorname{geo}^n(q))` is the image under
$`\operatorname{geo}^k` of a class of $`\pi_N(\mathcal{L}^k_x M, \iota(q))` for some $`k \ge n`,
where $`\iota : \mathcal{L}^n_x M \to \mathcal{L}^k_x M` is the map of the sequence of based
distance cuts, which repeats the first vertex. -/
theorem exists_homotopyGroupMap_basedCyclicDistanceCutBrokenGeodesic_eq (hpos : 0 < δ 0 0)
    (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) {x : M} {n : ℕ}
    (q : basedCyclicDistanceCut (X := M) (δ n) x)
    (a : HomotopyGroup N (MooreLoopSpace M x)
      (basedCyclicDistanceCutBrokenGeodesic hr (hlt n) x q)) :
    ∃ (k : ℕ) (hnk : n ≤ k) (b : HomotopyGroup N (basedCyclicDistanceCut (X := M) (δ k) x)
        (((basedCyclicDistanceCutFunctor M hpos.le hδ x).map (homOfLE hnk)).hom q)),
      HomotopyGroup.map (basedCyclicDistanceCutBrokenGeodesic hr (hlt k) x)
        (basedCyclicDistanceCutBrokenGeodesic_basedCyclicDistanceCutFunctor_map hr hlt hpos.le hδ x
          _ q) b = a := by
  obtain ⟨k, f, b, hb⟩ := (isCoherentCompactApprox_basedCyclicDistanceCutCocone hr hpos hlt hδ
    x).exists_homotopyGroupMap_ι_app_eq q a
  -- Morphisms of `ℕ` are inequalities: `f` is `homOfLE (leOfHom f)`.
  exact ⟨k, leOfHom f, b, hb⟩

/-- *Classes of a based distance cut with the same broken geodesics agree in a later based distance
cut.* Let the cut-offs $`\delta n i < r` grow from each stage to the next and start positive. If two
classes {lean}`a` and {lean}`b` of $`\pi_N(\mathcal{L}^n_x M, q)` have the same image under
$`\operatorname{geo}^n` in the homotopy groups of the based loop space, then for some $`k \ge n`
they have the same image in $`\pi_N(\mathcal{L}^k_x M, \iota(q))`, where
$`\iota : \mathcal{L}^n_x M \to \mathcal{L}^k_x M` is the map of the sequence of based distance
cuts, which repeats the first vertex. -/
theorem exists_homotopyGroupMap_basedCyclicDistanceCutFunctor_map_eq (hpos : 0 < δ 0 0)
    (hlt : ∀ n i, δ n i < r) (hδ : ∀ n i j, δ n i ≤ δ (n + 1) j) {x : M} {n : ℕ}
    {q : basedCyclicDistanceCut (X := M) (δ n) x}
    {a b : HomotopyGroup N (basedCyclicDistanceCut (X := M) (δ n) x) q}
    (h : HomotopyGroup.map (basedCyclicDistanceCutBrokenGeodesic hr (hlt n) x) rfl a =
      HomotopyGroup.map (basedCyclicDistanceCutBrokenGeodesic hr (hlt n) x) rfl b) :
    ∃ (k : ℕ) (hnk : n ≤ k),
      HomotopyGroup.map ((basedCyclicDistanceCutFunctor M hpos.le hδ x).map (homOfLE hnk)).hom rfl
          a =
        HomotopyGroup.map ((basedCyclicDistanceCutFunctor M hpos.le hδ x).map (homOfLE hnk)).hom
          rfl b := by
  obtain ⟨k, f, hf⟩ := exists_homotopyGroupMap_map_eq_of_homotopyGroupMap_ι_app_eq
    (isCoherentCompactApprox_basedCyclicDistanceCutCocone hr hpos hlt hδ
      x).exists_comp_ι_app_homotopic_map h
  -- Morphisms of `ℕ` are inequalities: `f` is `homOfLE (leOfHom f)`.
  exact ⟨k, leOfHom f, hf⟩

end TauCeti.Manifold
