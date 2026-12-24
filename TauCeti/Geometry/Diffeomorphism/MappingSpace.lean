/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Homogeneity
public import TauCeti.Geometry.Diffeomorphism.LocalSection
public import TauCeti.Topology.MappingSpace.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation on mapping spaces into a closed manifold

Let $`M` be a compact connected boundaryless $`C^m` manifold modelled on a finite-dimensional space,
$`1 \le m`, and let $`(B, b_0)` be any pointed space. The group $`\operatorname{Diff}(M)` of $`C^m`
self-diffeomorphisms acts transitively on $`M`, and evaluation $`\operatorname{Diff}(M) \to M` at a
point $`x_0` has continuous local sections around every point
({name}`TauCeti.exists_continuousOn_diffeomorph_apply_eq_of_mem_orbit`). Translating maps by these
local sections trivializes evaluation

$`\operatorname{Map}_*(B, M) \to \operatorname{Map}(B, M) \to M`

at $`b_0` around every point of $`M`, with fibre the based mapping space of maps sending $`b_0` to
$`x_0` ({forward}`TauCeti.exists_trivialization_mappingSpaceEval_of_preconnectedSpace`, through
{name}`TauCeti.mappingSpaceEvalTrivialization`). So evaluation is a Serre fibration
({forward}`TauCeti.mappingSpaceEval_mem_serreFibrations_of_preconnectedSpace`). Unlike the
restriction fibrations of {module -checked}`TauCeti.Topology.MappingSpace.Fibration`, this needs
neither local compactness of $`B` nor that $`b_0` be a cofibrant point.

In the charts {name}`TauCeti.mappingSpaceEvalTrivialization` built from such a local section $`s`,
the action map
$`\operatorname{Diff}(M) \times \operatorname{Map}_*(B, M) \to \operatorname{Map}(B, M)`,
$`(\varphi, u) \mapsto \varphi \circ u` ({name}`TauCeti.BasedMap.actionMap`), is the action of the
stabilizer of $`x_0` on the fibre, read in the chart {name}`TauCeti.orbitMapTrivialization` of
$`\operatorname{Diff}(M) \to M` given by $`s`
({name}`TauCeti.mappingSpaceEvalTrivialization_actionMap`). For $`B = S^2` this is the map of
fibrations along which classes of $`\operatorname{Diff}(M)` are compared with classes of
$`\operatorname{Map}(S^2, M)`.

## Main results

* {forward}`TauCeti.exists_trivialization_mappingSpaceEval_of_preconnectedSpace`: evaluation
  $`\operatorname{Map}(B, M) \to M` is locally trivial, with fibre $`\operatorname{Map}_*(B, M)`.
* {forward}`TauCeti.mappingSpaceEval_mem_serreFibrations_of_preconnectedSpace`: evaluation
  $`\operatorname{Map}(B, M) \to M` is a Serre fibration.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4, proof of Proposition 6.29.
* R. Palais, _Local triviality of the restriction map for embeddings_, Comment. Math. Helv. 34
  (1960), 305–312.
-/

public section

open Set MulAction
open scoped Manifold ContDiff TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

universe u

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [BoundarylessManifold I M] {m : ℕ∞} [CompactSpace M] [IsManifold I m M]
  [PreconnectedSpace M]

variable (I) in
include I in
/-- *Evaluation on maps into a closed connected manifold is locally trivial.* Let {lean}`M` be a
compact connected boundaryless $`C^m` manifold modelled on a finite-dimensional space, $`1 \le m`.
For every pointed space $`(B, b_0)` and every $`x_0 : M`, evaluation
$`\operatorname{Map}(B, M) \to M` at {lean}`b₀` has, around every point of {lean}`M`, a
trivialization with fibre the space $`\operatorname{Map}_*(B, M)` of maps sending {lean}`b₀` to
{lean}`x₀`. -/
theorem exists_trivialization_mappingSpaceEval_of_preconnectedSpace (hm : 1 ≤ m) {B : Type*}
    [TopologicalSpace B] (b₀ : B) (x₀ z : M) :
    ∃ e : Bundle.Trivialization (BasedMap B M b₀ x₀) (mappingSpaceEval (X := M) b₀),
      z ∈ e.baseSet :=
  -- Evaluation `φ ↦ φ x₀` is the orbit map `φ ↦ φ • x₀` by definition (`Diffeomorph.smul_def`).
  exists_trivialization_mappingSpaceEval b₀ x₀ (fun y ↦
    exists_continuousOn_diffeomorph_apply_eq_of_mem_orbit (I := I) hm
      (by rw [orbit_diffeomorph_eq_univ hm]; exact mem_univ y)) z

variable (I) in
include I in
/-- *Evaluation on maps into a closed connected manifold is a Serre fibration.* Let {lean}`M` be a
compact connected boundaryless $`C^m` manifold modelled on a finite-dimensional space, $`1 \le m`.
For every pointed space $`(B, b_0)`, evaluation $`\operatorname{Map}(B, M) \to M` at {lean}`b₀` is a
Serre fibration. -/
theorem mappingSpaceEval_mem_serreFibrations_of_preconnectedSpace [Nonempty M] (hm : 1 ≤ m)
    {B : Type u} [TopologicalSpace B] (b₀ : B) :
    TopCat.serreFibrations
      (_root_.TopCat.ofHom (mappingSpaceEval b₀) :
        _root_.TopCat.of C(B, M) ⟶ _root_.TopCat.of M) :=
  -- Evaluation `φ ↦ φ x₀` is the orbit map `φ ↦ φ • x₀` by definition (`Diffeomorph.smul_def`).
  mappingSpaceEval_mem_serreFibrations b₀ (Classical.arbitrary M) fun y ↦
    exists_continuousOn_diffeomorph_apply_eq_of_mem_orbit (I := I) hm
      (by rw [orbit_diffeomorph_eq_univ hm]; exact mem_univ y)

end TauCeti
