/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Height.MorseBott.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Perfect
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex orientations of the normal bundles of heights on coadjoint orbits

Let $`G` be a compact Lie group with Lie algebra $`\mathfrak{g}`, let $`\nu \in \mathfrak{g}^*`, and
let $`O = G / G_{\nu}` be its coadjoint orbit, with the Kirillov–Kostant–Souriau form and the orbit
map $`\Phi : O \to \mathfrak{g}^*`, a momentum map for the action of $`G`. For $`X \in \mathfrak{g}`
the height $`f_X = \langle\Phi, X\rangle` is a component of $`\Phi`, so it is a Morse–Bott function.
When $`X` is not regular its critical submanifolds have positive dimension. Let $`T` be a maximal
torus with Lie algebra $`\mathfrak{t}`, let $`B` be an {name}`TauCeti.Lie.Ad`-invariant bilinear
form on $`\mathfrak{g}` with trivial left radical, and suppose $`\nu = B(e(\mu))` for some
$`\mu \in \mathfrak{t}`, where $`e : \mathfrak{t} \to \mathfrak{g}` is the inclusion. For
$`X \in \mathfrak{t}` the critical submanifolds are the orbits $`Z_G(X) \cdot [n_w]` of the Weyl
group points under the adjoint stabilizer of $`X`, indexed by the double coset space
$`W_X \backslash W / W_{\mu}`
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Height.MorseBott.Family")}`TauCeti.Lie.exists_isMorseBottFamily_orbitMap_coadjointRepresentation_apply`).

This file orients the normal bundles of the critical submanifolds of $`f_X`, for every $`X`. Let
$`i : S \to O` be a nondegenerate critical submanifold of $`f_X` along which $`f_X` and $`-f_X` have
constant indices $`r` and $`r'`. A $`G`-invariant almost complex structure $`K` on $`O` compatible
with the Kirillov–Kostant–Souriau form exists, and it preserves the Hessian of $`f_X` along the
critical set
({name}`TauCeti.SmoothTwoForm.IsMomentMap.criticalHessian_apply_apply_eq_of_invariant`). So $`K`
induces complex structures on the negative normal bundle $`\nu^-`, of rank $`r`, and on the positive
normal bundle $`\nu^+`, of rank $`r'`, relative to the normal metric of a $`K`-invariant metric
({name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalComplexStructure`
and
{name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.positiveNormalComplexStructure`),
and their complex orientations orient both bundles
({forward (full := Module.Dual.exists_nonempty_negativeNormalBundleOrientation_orbitMap_coadjointRepresentation_apply)}`exists_nonempty_negativeNormalBundleOrientation_orbitMap_coadjointRepresentation_apply`
and
{forward (full := Module.Dual.exists_nonempty_positiveNormalBundleOrientation_orbitMap_coadjointRepresentation_apply)}`exists_nonempty_positiveNormalBundleOrientation_orbitMap_coadjointRepresentation_apply`,
in the namespace {name}`Module.Dual`). Orientability of $`\nu^-` does not depend on the fibre metric
({name (scope := "TauCeti.Geometry.Manifold.Morse.Bott.NegativeOrientation")}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.nonempty_vectorBundleOrientation_negativeNormalSpace_iff`,
in the namespace {name}`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`).

For $`\nu = B(e(\mu))` and $`X \in \mathfrak{t}` as above, on the critical orbit through the Weyl
group point $`[n_w]`, in a root-plane decomposition of $`\mathfrak{g}` with planes of dimension two
and roots $`\alpha_i`, the ranks are $`r = 2\,\#\{i \mid \alpha_i(w \mu)\, \alpha_i(X) > 0\}`
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Height.MorseBott.Family")}`TauCeti.IsRootPlaneDecomposition.index_eq_two_mul_card_of_mem_range`)
and $`r' = 2\,\#\{i \mid \alpha_i(w \mu)\, \alpha_i(X) < 0\}`
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Height.MorseBott.Family")}`TauCeti.IsRootPlaneDecomposition.index_neg_eq_two_mul_card_of_mem_range`),
so the complex ranks of $`\nu^-` and $`\nu^+` are the numbers of root planes on which $`f_X`
decreases and increases away from the orbit; the root planes with $`\alpha_i(w \mu) \ne 0` and
$`\alpha_i(X) = 0` are tangent to it. Crossing the level of the orbit attaches the disc bundle of
$`\nu^-`, and its orientation identifies the homology across the level with integral coefficients
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Height.MorseBott.Homology")}`Module.Dual.nonempty_singularHomology_sublevelPair_orbitMap_coadjointRepresentation_apply_iso_sigma`,
in the namespace {name}`Module.Dual`).

## Main results

In the namespace {name}`Module.Dual`:

* {forward (full := Module.Dual.exists_nonempty_negativeNormalBundleOrientation_orbitMap_coadjointRepresentation_apply)}`exists_nonempty_negativeNormalBundleOrientation_orbitMap_coadjointRepresentation_apply`:
  the negative normal bundle of a critical submanifold of $`f_X` is oriented, relative to some
  smooth fibre metric.
* {forward (full := Module.Dual.exists_nonempty_positiveNormalBundleOrientation_orbitMap_coadjointRepresentation_apply)}`exists_nonempty_positiveNormalBundleOrientation_orbitMap_coadjointRepresentation_apply`:
  the positive normal bundle of a critical submanifold of $`f_X` is oriented, relative to some
  smooth fibre metric.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281.
* F. C. Kirwan, _Cohomology of quotients in symplectic and algebraic geometry_, Mathematical Notes
  31, Princeton University Press, 1984, Section 4 (the negative normal bundles of the critical sets
  of the components of a momentum map are complex).
-/

public section

open Bundle Module TauCeti TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  isClosed_stabilizer_coadjointRepresentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G]

namespace Module.Dual

variable (ν : Module.Dual ℝ (GroupLieAlgebra I G)) (X : GroupLieAlgebra I G) (hn : (∞ : ℕ∞ω) ≠ 0)
  {F₀ H₀ S₀ P₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {J₀ : ModelWithCorners ℝ F₀ H₀} [TopologicalSpace S₀]
  [ChartedSpace H₀ S₀] [IsManifold J₀ ∞ S₀] [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
  [FiniteDimensional ℝ P₀]
  {i₀ : SmoothEmbedding J₀
    𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ∞ S₀
    (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)}
  (hi₀ : i₀.IsNondegenerateCriticalSubmanifold fun y ↦
    (coadjointRepresentation ℝ I G).orbitMap ν y X)
  (hdim : finrank ℝ P₀ =
    finrank ℝ (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) -
      finrank ℝ F₀)

/-- *The negative normal bundles of heights on coadjoint orbits are orientable.* Let {lean}`G` be a
compact Lie group, $`\nu \in \mathfrak{g}^*` and $`X \in \mathfrak{g}`, not necessarily regular, and
let $`i` be a nondegenerate critical submanifold of the height $`f_X = \langle\Phi, X\rangle` on the
coadjoint orbit $`O = G / G_{\nu}`, of constant index {lean}`r`. Then there is a smooth fibre metric
$`g` on the normal bundle of $`i` relative to which the negative normal bundle of $`i` is oriented.
-/
theorem exists_nonempty_negativeNormalBundleOrientation_orbitMap_coadjointRepresentation_apply
    {r : ℕ}
    (hr : ∀ s, manifoldMorseIndex
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) (i₀ s) = r) :
    letI := i₀.normalSpaceFiberBundle hn hdim
    letI := i₀.normalSpaceVectorBundle hn hdim
    ∃ g : ContMDiffRiemannianMetric J₀ ∞ P₀ (fun s ↦ i₀.isImmersion.NormalSpace s hn),
      Nonempty (hi₀.NegativeNormalBundleOrientation hn
        (ν.contMDiff_orbitMap_coadjointRepresentation_apply X) hdim g hr) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- The height is a component of the momentum map `Φ` of the coadjoint orbit, for its
  -- Kirillov–Kostant–Souriau form, which `G` preserves.
  exact ν.isEquivariantMomentMap_coadjointOrbitForm.toIsMomentMap
    |>.exists_nonempty_negativeNormalBundleOrientation
      ν.isSymplectic_coadjointOrbitForm.isNondegenerate
      (fun g ↦ (ν.isSymplecticMap_smul_coadjointOrbitForm g).apply) hn hi₀ hdim hr

/-- *The positive normal bundles of heights on coadjoint orbits are orientable.* Let {lean}`G` be a
compact Lie group, $`\nu \in \mathfrak{g}^*` and $`X \in \mathfrak{g}`, not necessarily regular, and
let $`i` be a nondegenerate critical submanifold of the height $`f_X = \langle\Phi, X\rangle` on the
coadjoint orbit $`O = G / G_{\nu}`, along which $`-f_X` has constant index {lean}`r'`. Then there is
a smooth fibre metric $`g` on the normal bundle of $`i` relative to which the positive normal bundle
of $`i` is oriented. -/
theorem exists_nonempty_positiveNormalBundleOrientation_orbitMap_coadjointRepresentation_apply
    {r' : ℕ}
    (hr' : ∀ s, manifoldMorseIndex
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (-fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X) (i₀ s) = r') :
    letI := i₀.normalSpaceFiberBundle hn hdim
    letI := i₀.normalSpaceVectorBundle hn hdim
    ∃ g : ContMDiffRiemannianMetric J₀ ∞ P₀ (fun s ↦ i₀.isImmersion.NormalSpace s hn),
      Nonempty (hi₀.PositiveNormalBundleOrientation hn
        (ν.contMDiff_orbitMap_coadjointRepresentation_apply X) hdim g hr') := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- The height is a component of the momentum map `Φ` of the coadjoint orbit, for its
  -- Kirillov–Kostant–Souriau form, which `G` preserves.
  exact ν.isEquivariantMomentMap_coadjointOrbitForm.toIsMomentMap
    |>.exists_nonempty_positiveNormalBundleOrientation
      ν.isSymplectic_coadjointOrbitForm.isNondegenerate
      (fun g ↦ (ν.isSymplecticMap_smul_coadjointOrbitForm g).apply) hn hi₀ hdim hr'

end Module.Dual
