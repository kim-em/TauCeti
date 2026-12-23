/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.FiberInclusion
public import TauCeti.Topology.MappingSpace.Fibration
public import TauCeti.Topology.MappingSpace.Sphere.Moore.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Sphere maps sending the base point into a highly connected subspace

Let $`Q` be a space, $`Y \subseteq Q` a subspace and $`y \in Y`. Among the maps $`S^k \to Q` of a
sphere, those sending the base point $`s_0` to $`y` form the based mapping space
$`\operatorname{Map}_*(S^k, Q)`, a copy of the iterated loop space $`\Omega^k_y Q`, and those
sending $`s_0` into $`Y` form the preimage $`ev^{-1}(Y)` of $`Y` under evaluation at $`s_0`.
Evaluation $`ev^{-1}(Y) \to Y` is a Serre fibration with fibre $`\operatorname{Map}_*(S^k, Q)` over
$`y`, so when $`Y` is highly connected the fibre carries the homology of the total space in low
degrees: if $`\pi_j(Y, y)` is trivial for every $`j \le n`, the inclusion
$`\operatorname{Map}_*(S^k, Q) \to ev^{-1}(Y)` induces isomorphisms on $`H_m` for $`m < n` and
surjections for $`m \le n`
({forward}`TauCeti.isIso_singularHomologyMap_preimageInclusion_mappingSpaceEval_sphere`,
{forward}`TauCeti.epi_singularHomologyMap_preimageInclusion_mappingSpaceEval_sphere`).

The same holds for the Moore model of these spaces, used for the DG local system of the evaluation
fibration $`\operatorname{Map}(S^2, Q) \to Q`: the space $`P_{Q\to Y} \mathcal{L}_0Q` of Moore paths
of contractible free loops starting at a constant loop and ending at a constant loop at a point of
$`Y`, projecting to that point, with fibre $`P_{Q\to y} \mathcal{L}_0Q` over $`y`. It is fibre
homotopy equivalent over $`Q` to the space of maps $`S^2 \to Q` with evaluation at the south pole
({name}`TauCeti.sphere2SouthFiberHomotopyEquivMoorePaths`), so the inclusion
$`P_{Q\to y} \mathcal{L}_0Q \to P_{Q\to Y} \mathcal{L}_0Q` is again an isomorphism on $`H_m` for
$`m < n`
({forward}`TauCeti.isIso_singularHomologyMap_preimageInclusion_constContractibleMoorePaths`) and
onto for $`m \le n`
({forward}`TauCeti.epi_singularHomologyMap_preimageInclusion_constContractibleMoorePaths`). The
Moore paths themselves need not form a Serre fibration over $`Q`: the comparison only uses the fibre
homotopy invariance of the statement
({name}`TauCeti.FiberHomotopyEquiv.isIso_singularHomologyMap_preimageInclusion_iff`).

For $`Y` a $`(d + 1)`-connected closed submanifold of a closed manifold $`Q`, this is the comparison
in the proof of Lemma 7.7 of Barraud, Damian, Humilière and Oancea: the inclusion of the fibre
$`\Omega^2Q \simeq P_{Q\to y} \mathcal{L}_0Q` into $`P_{Q\to Y} \mathcal{L}_0Q` is an isomorphism on
homology in degrees $`\le d`, which their argument reads off the Serre spectral sequence of
$`P_{Q\to Y} \mathcal{L}_0Q \to Y`. Here it follows from the exact homotopy sequence of the
evaluation fibration instead ({name}`TauCeti.TopCat.isIso_singularHomologyMap_preimageInclusion`).
Their Lemma 7.7 is one of the inputs of Theorem 7.1 on hypersurfaces of cotangent bundles knotted
with a sphere.

## Main results

* {forward}`TauCeti.isIso_singularHomologyMap_preimageInclusion_mappingSpaceEval_sphere`,
  {forward}`TauCeti.epi_singularHomologyMap_preimageInclusion_mappingSpaceEval_sphere`: the based
  maps of a sphere among the maps sending the base point into an $`n`-connected subspace.
* {forward}`TauCeti.isIso_singularHomologyMap_preimageInclusion_constContractibleMoorePaths`,
  {forward}`TauCeti.epi_singularHomologyMap_preimageInclusion_constContractibleMoorePaths`: the
  inclusion $`P_{Q\to y} \mathcal{L}_0Q \to P_{Q\to Y} \mathcal{L}_0Q` over an $`n`-connected
  subspace.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §7, Lemma 7.7.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Theorem 4.41 and Proposition 4.21.
-/

public section

open CategoryTheory AlgebraicTopology Metric
open scoped Topology Topology.Homotopy

universe u

namespace TauCeti

variable (R : Type u) [Ring R] {Q : Type u} [TopologicalSpace Q] {Y : Set Q} {y : Q} {n : ℕ}

/-! ### Maps of a sphere -/

section Sphere

variable {k : ℕ} (s₀ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

/-- *Based maps of a sphere among the maps sending the base point into a highly connected subspace.*
If $`\pi_j(Y, y)` is trivial for every $`j \le n`, the inclusion of the based maps
$`\operatorname{Map}_*(S^k, Q) = ev^{-1}(y)` into the maps $`ev^{-1}(Y)` sending the base point
{lean}`s₀` into {lean}`Y` induces isomorphisms
$`H_m(\operatorname{Map}_*(S^k, Q); R) \to H_m(ev^{-1}(Y); R)` for every $`m < n`. -/
theorem isIso_singularHomologyMap_preimageInclusion_mappingSpaceEval_sphere (hy : y ∈ Y)
    (hY : ∀ j ≤ n, Subsingleton (π_ j Y ⟨y, hy⟩)) {m : ℕ} (hm : m < n) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
      ((mappingSpaceEval (X := Q) s₀).preimageInclusion hy)) :=
  TopCat.isIso_singularHomologyMap_preimageInclusion R
    (mem_serreFibrations_restrictPreimage_mappingSpaceEval_sphere s₀ Y) hy hY hm

/-- *Based maps of a sphere among the maps sending the base point into a highly connected subspace,
in the top degree.* If $`\pi_j(Y, y)` is trivial for every $`j \le n`, the inclusion of the based
maps $`\operatorname{Map}_*(S^k, Q) = ev^{-1}(y)` into the maps $`ev^{-1}(Y)` sending the base point
{lean}`s₀` into {lean}`Y` induces surjections
$`H_m(\operatorname{Map}_*(S^k, Q); R) \to H_m(ev^{-1}(Y); R)` for every $`m \le n`. -/
theorem epi_singularHomologyMap_preimageInclusion_mappingSpaceEval_sphere (hy : y ∈ Y)
    (hY : ∀ j ≤ n, Subsingleton (π_ j Y ⟨y, hy⟩)) {m : ℕ} (hm : m ≤ n) :
    Epi (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
      ((mappingSpaceEval (X := Q) s₀).preimageInclusion hy)) :=
  TopCat.epi_singularHomologyMap_preimageInclusion R
    (mem_serreFibrations_restrictPreimage_mappingSpaceEval_sphere s₀ Y) hy hY hm

end Sphere

/-! ### Moore paths of contractible free loops -/

section Moore

/-- *The Moore paths $`P_{Q\to y} \mathcal{L}_0Q` among $`P_{Q\to Y} \mathcal{L}_0Q` over a highly
connected subspace.* Let $`P_{Q\to Y} \mathcal{L}_0Q` be the Moore paths of contractible free loops
of {lean}`Q` from a constant loop to a constant loop at a point of {lean}`Y`. If $`\pi_j(Y, y)` is
trivial for every $`j \le n`, the inclusion of the paths ending at the constant loop at {lean}`y`
induces isomorphisms $`H_m(P_{Q\to y} \mathcal{L}_0Q; R) \to H_m(P_{Q\to Y} \mathcal{L}_0Q; R)` for
every $`m < n`. -/
theorem isIso_singularHomologyMap_preimageInclusion_constContractibleMoorePaths (hy : y ∈ Y)
    (hY : ∀ j ≤ n, Subsingleton (π_ j Y ⟨y, hy⟩)) {m : ℕ} (hm : m < n) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
      ((ContinuousMap.snd.comp (constContractibleMooreEndpoints Q)).preimageInclusion hy)) :=
  ((sphere2SouthFiberHomotopyEquivMoorePaths Q).isIso_singularHomologyMap_preimageInclusion_iff
    R hy m).2
    (isIso_singularHomologyMap_preimageInclusion_mappingSpaceEval_sphere R Sphere2.south hy hY hm)

/-- *The Moore paths $`P_{Q\to y} \mathcal{L}_0Q` among $`P_{Q\to Y} \mathcal{L}_0Q` over a highly
connected subspace, in the top degree.* If $`\pi_j(Y, y)` is trivial for every $`j \le n`, the
inclusion of the Moore paths of contractible free loops ending at the constant loop at {lean}`y`
into those ending at a constant loop at a point of {lean}`Y` induces surjections
$`H_m(P_{Q\to y} \mathcal{L}_0Q; R) \to H_m(P_{Q\to Y} \mathcal{L}_0Q; R)` for every $`m \le n`. -/
theorem epi_singularHomologyMap_preimageInclusion_constContractibleMoorePaths (hy : y ∈ Y)
    (hY : ∀ j ≤ n, Subsingleton (π_ j Y ⟨y, hy⟩)) {m : ℕ} (hm : m ≤ n) :
    Epi (((singularHomologyFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)).map
      ((ContinuousMap.snd.comp (constContractibleMooreEndpoints Q)).preimageInclusion hy)) :=
  ((sphere2SouthFiberHomotopyEquivMoorePaths Q).epi_singularHomologyMap_preimageInclusion_iff
    R hy m).2
    (epi_singularHomologyMap_preimageInclusion_mappingSpaceEval_sphere R Sphere2.south hy hY hm)

end Moore

end TauCeti
