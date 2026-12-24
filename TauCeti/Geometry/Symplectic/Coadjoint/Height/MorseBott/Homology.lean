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
# The homology across the critical levels of a height on a coadjoint orbit

Let $`G` be a compact Lie group with Lie algebra $`\mathfrak{g}`, let $`\nu \in \mathfrak{g}^*`, and
let $`O = G / G_{\nu}` be its coadjoint orbit, with the Kirillov–Kostant–Souriau form and the orbit
map $`\mu : O \to \mathfrak{g}^*`, a moment map for the action of $`G`. For $`X \in \mathfrak{g}`
the height $`f_X = \langle\mu, X\rangle` is a component of $`\mu`, so it is a Morse–Bott function,
whose critical submanifolds need not be points when $`X` is not regular. For a maximal torus $`T`
with Lie algebra $`\mathfrak{t}` and $`X \in \mathfrak{t}`, the critical orbits
$`Z_G(X) \cdot [n_w]` of the Weyl group points under the adjoint stabilizer of $`X`, indexed by the
double coset space $`W_X \backslash W / W_{\mu}`, form a Morse–Bott family of $`f_X`
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Height.MorseBott.Family")}`TauCeti.Lie.exists_isMorseBottFamily_orbitMap_coadjointRepresentation_apply`),
and the piece through $`[n_w]` has index $`2 \, \#\{i \mid \alpha_i(w \mu) \, \alpha_i(X) > 0\}` in
a root-plane decomposition
({name (scope := "TauCeti.Geometry.Symplectic.Coadjoint.Height.MorseBott.Family")}`TauCeti.IsRootPlaneDecomposition.index_eq_two_mul_card_of_mem_range`).

This file computes the relative homology of the sublevel sets of $`f_X` across each of its critical
values, for every Morse–Bott family of $`f_X`, with coefficients in every commutative ring $`K`, for
instance $`\mathbb{Z}`: if $`c` is the only critical value of $`f_X` in $`[a, b]` and $`a < c < b`,
then

$`H_n(\{f_X \le b\}, \{f_X \le a\}; K) \cong \coprod H_{n - \lambda_j}(S_j; K)`,

the coproduct running over the pieces $`S_j` on the level $`f_X = c` with index $`\lambda_j \le n`
({forward (full := Module.Dual.nonempty_singularHomology_sublevelPair_orbitMap_coadjointRepresentation_apply_iso_sigma)}`nonempty_singularHomology_sublevelPair_orbitMap_coadjointRepresentation_apply_iso_sigma`,
in the namespace {name}`Module.Dual`). This is Bott's description of passing a critical level as
attaching the negative disc bundles of the critical submanifolds, read in homology through their
Thom isomorphisms. The negative normal bundles need no orientability hypothesis: a $`G`-invariant
almost complex structure compatible with the Kirillov–Kostant–Souriau form preserves the Hessian of
$`f_X` along its critical set, which makes the negative normal bundles complex, hence oriented
({name}`TauCeti.SmoothTwoForm.IsMomentMap.exists_nonempty_negativeNormalBundleOrientation`). So
their Thom classes exist over every commutative ring, not only in characteristic two.

The statement is made for $`G`, the pieces and the coefficients in the lowest universe, where the
Thom isomorphism applies to the coadjoint orbit and its model space.

## Main results

* {forward (full := Module.Dual.nonempty_singularHomology_sublevelPair_orbitMap_coadjointRepresentation_apply_iso_sigma)}`nonempty_singularHomology_sublevelPair_orbitMap_coadjointRepresentation_apply_iso_sigma`,
  in the namespace {name}`Module.Dual`: the homology across a critical level of a height on a
  coadjoint orbit is the direct sum of the shifted homologies of the critical submanifolds on that
  level.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie-groups_, Bull. Soc. Math.
  France 84 (1956), 251–281.
* R. Bott, _Nondegenerate critical manifolds_, Ann. of Math. 60 (1954), 248–261.
* F. C. Kirwan, _Cohomology of quotients in symplectic and algebraic geometry_, Mathematical Notes
  31, Princeton University Press, 1984, § 5.
-/

public section

open AlgebraicTopology CategoryTheory Limits Module Set TauCeti TauCeti.Lie
open scoped Manifold ContDiff

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  isClosed_stabilizer_coadjointRepresentation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G]

namespace Module.Dual

variable (ν : Module.Dual ℝ (GroupLieAlgebra I G)) {X : GroupLieAlgebra I G}
  {ι : Type*} {F HF : ι → Type*} [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, FiniteDimensional ℝ (F j)] [∀ j, TopologicalSpace (HF j)]
  {J : ∀ j, ModelWithCorners ℝ (F j) (HF j)} [∀ j, (J j).Boundaryless] {S : ι → Type}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (HF j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  {i : ∀ j, SmoothEmbedding (J j)
    𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ∞ (S j)
    (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν)}

/-- *The homology across a critical level of a height on a coadjoint orbit.* Let {lean}`G` be a
compact Lie group, $`\nu \in \mathfrak{g}^*`, $`X \in \mathfrak{g}`, and let $`i j : S j \to O` be a
Morse–Bott family of the height $`f_X = \langle\mu, X\rangle` on the coadjoint orbit
$`O = G / G_{\nu}`, the piece $`S_j` having index $`\lambda_j`. Let $`a < c < b` be such that
{lean}`c` is the only critical value of $`f_X` in $`[a, b]`. Then for every commutative ring
{lean}`K`, for instance $`\mathbb{Z}`, $`H_n(\{f_X \le b\}, \{f_X \le a\}; K)` is isomorphic to
$`\coprod H_{n - \lambda_j}(S_j; K)`, the coproduct running over the pieces on the level $`f_X = c`
with $`\lambda_j \le n`, in every degree {lean}`n`.
-/
theorem nonempty_singularHomology_sublevelPair_orbitMap_coadjointRepresentation_apply_iso_sigma
    (hi : IsMorseBottFamily i fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X)
    (K : Type) [CommRing K] {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hcrit : ∀ x ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X),
      (coadjointRepresentation ℝ I G).orbitMap ν x X ∈ Icc a b →
        (coadjointRepresentation ℝ I G).orbitMap ν x X = c) (n : ℕ) :
    haveI : Finite {j // (∀ s, (coadjointRepresentation ℝ I G).orbitMap ν (i j s) X = c) ∧
        hi.index j ≤ n} :=
      hi.finite_subtype_of_forall_apply_eq
        (isClosed_Icc.preimage hi.contMDiff.continuous).isCompact ⟨hac.le, hcb.le⟩
        fun _ ↦ And.left
    Nonempty ((sublevelPair (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y X)
          (hac.trans hcb).le).singularHomology (ModuleCat.of K K) n ≅
      ∐ fun j : {j // (∀ s, (coadjointRepresentation ℝ I G).orbitMap ν (i j s) X = c) ∧
          hi.index j ≤ n} ↦
        ((singularHomologyFunctor (ModuleCat.{0} K) (n - hi.index j)).obj
          (ModuleCat.of K K)).obj (TopCat.of (S j))) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : SecondCountableTopology (G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :=
    ChartedSpace.secondCountable_of_sigmaCompact
      (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) _
  -- The height is a component of the moment map `μ` of the coadjoint orbit, for its
  -- Kirillov–Kostant–Souriau form, which `G` preserves.
  have hμ := ν.isEquivariantMomentMap_coadjointOrbitForm.toIsMomentMap
  exact hμ.nonempty_singularHomology_sublevelPair_iso_sigma
    ν.isSymplectic_coadjointOrbitForm.isNondegenerate
    (fun g ↦ (ν.isSymplecticMap_smul_coadjointOrbitForm g).apply) hi K hac hcb
    (isClosed_Icc.preimage hi.contMDiff.continuous).isCompact hcrit n

end Module.Dual
