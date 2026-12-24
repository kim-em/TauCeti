/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Basic
public import TauCeti.RepresentationTheory.ReflectingHyperplane.FundamentalDomain
import TauCeti.Algebra.Group.Action.Pointwise.Set
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.Torus.OrbitType
import scripts.DocRoles

set_option doc.verso true

/-!
# The principal cross-section of an equivariant moment map

Let $`T` be a maximal torus of a compact connected Lie group $`G`, let $`B` be an
{name}`TauCeti.Lie.Ad`-invariant form with trivial left radical on $`\mathfrak{g}`, and let
$`\mathfrak{g} = t + \Sigma F_i` be a root-plane decomposition over the image $`t` of the Lie
algebra of $`T`, with roots $`\alpha_i`. Fix $`X \in t` at which no root vanishes, with closed Weyl
chamber $`C = \{p \in t \mid \alpha_i(p) \alpha_i(X) \ge 0\}` ({name}`TauCeti.closedChamber`) and
open chamber $`C^\circ = \{p \in t \mid \alpha_i(p) \alpha_i(X) > 0\}`
({name}`TauCeti.openChamber`). For an action of $`G` on a set $`M` and a coadjoint-equivariant map
$`\mu : M \to \mathfrak{g}^*`, such as the moment map of a Hamiltonian $`G`-space, the *principal
cross-section* is

$`Y = \mu^{-1}(B(C^\circ)) = \{y \in M \mid \mu y = B p \text{ for some } p \in C^\circ\}`.

Kirwan's convexity theorem is proved by restricting the action to $`Y`, which is the symplectic
cross-section of Guillemin–Sternberg for the principal face of the chamber; on it the action of
$`G` reduces to an action of $`T`. This file proves the group-level comparisons that make this
reduction work, for every coadjoint-equivariant map, with no smooth or symplectic structure on $`M`.

* *$`Y` is $`T`-invariant.* The torus fixes every covector $`B p`, $`p \in t`
  ({name}`TauCeti.Lie.le_stabilizer_coadjointRepresentation_of_mem_lieSubalgebraOfSubgroup`), so
  $`\mu (g \cdot y) = \mu y` for $`g \in T` whenever $`\mu y \in B(t)`
  ({forward}`TauCeti.Lie.apply_smul_eq_of_mem_torus`). For a regular $`p`, in particular for
  $`p \in C^\circ`, the coadjoint stabilizer of $`B p` is exactly $`T`
  ({name}`TauCeti.IsRootPlaneDecomposition.stabilizer_coadjointRepresentation_apply_eq_iff`).
* *The stabilizer comparison.* If $`\mu y = B p` and $`\mu (g \cdot y) = B q` for points $`p` and
  $`q` of the closed chamber, then $`q = p` and $`g` fixes $`B p`
  ({forward (full := TauCeti.IsRootPlaneDecomposition.eq_of_apply_smul_eq_of_mem_closedChamber)}`eq_of_apply_smul_eq_of_mem_closedChamber`,
  {forward (full := TauCeti.IsRootPlaneDecomposition.mem_stabilizer_of_apply_smul_eq_of_mem_closedChamber)}`mem_stabilizer_of_apply_smul_eq_of_mem_closedChamber`).
  For $`y \in Y`, that is for $`p \in C^\circ`, this says $`g \in T`
  ({forward (full := TauCeti.IsRootPlaneDecomposition.mem_torus_of_mem_openChamber_of_apply_smul_eq)}`mem_torus_of_mem_openChamber_of_apply_smul_eq`):
  the elements of $`G` carrying a point of $`Y` into $`Y` are exactly those of $`T`
  ({forward (full := TauCeti.IsRootPlaneDecomposition.exists_mem_openChamber_apply_smul_eq_iff)}`exists_mem_openChamber_apply_smul_eq_iff`).
  So two points $`g \cdot y` and $`h \cdot y'` with $`y, y' \in Y` agree only when $`h^{-1} g \in T`
  ({forward (full := TauCeti.IsRootPlaneDecomposition.inv_mul_mem_torus_of_smul_eq_smul)}`inv_mul_mem_torus_of_smul_eq_smul`):
  the map $`G \times_T Y \to M`, $`[g, y] \mapsto g \cdot y`, is injective.
* *The comparison at a wall point.* For $`p \in t` on a wall of the chamber, the same argument
  compares with the coadjoint stabilizer $`G_p` of $`B p`: if $`\mu y = B q` for $`q \in C` in the
  open star of $`p`, every root not vanishing at $`p` not vanishing at $`q`, and
  $`\mu (g \cdot y) \in B(C)`, then $`g \in G_p`
  ({forward (full := TauCeti.IsRootPlaneDecomposition.mem_stabilizer_of_apply_smul_eq_of_forall_apply_ne_zero)}`mem_stabilizer_of_apply_smul_eq_of_forall_apply_ne_zero`),
  since $`G_q \le G_p`
  ({name}`TauCeti.IsRootPlaneDecomposition.stabilizer_coadjointRepresentation_apply_le_iff`). So two
  points $`g \cdot y` and $`h \cdot y'` agree only when $`h^{-1} g \in G_p`
  ({forward (full := TauCeti.IsRootPlaneDecomposition.inv_mul_mem_stabilizer_of_smul_eq_smul)}`inv_mul_mem_stabilizer_of_smul_eq_smul`).
  This is the group-level comparison for the symplectic cross-section at $`p` of
  {module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection.Wall`.
* *The larger cross-section $`\{x \mid \mu x \in \mathfrak{m}^\circ\}`.* Write
  $`\mathfrak{m} = \bigsqcup_i F_i` for the sum of the root planes. If $`\mu x = B p` with
  $`p \in t` regular, then the stabilizer of $`x` in $`G` lies in $`T`
  ({forward (full := TauCeti.IsRootPlaneDecomposition.stabilizer_le_of_apply_eq)}`stabilizer_le_of_apply_eq`).
  Whenever the chamber map sends $`x` into the open chamber and $`\mu x \in \mathfrak{m}^\circ`,
  $`\mu x` is such a covector
  ({forward (full := TauCeti.IsRootPlaneDecomposition.exists_eq_and_forall_apply_ne_zero_of_chamberMap)}`exists_eq_and_forall_apply_ne_zero_of_chamberMap`).
* *The saturation.* The chamber map $`\mu_+` ({name}`TauCeti.IsRootPlaneDecomposition.chamberMap`)
  is $`p` on the fibre $`\mu^{-1}(B p)` of a point $`p` of the chamber
  ({forward (full := TauCeti.IsRootPlaneDecomposition.chamberMap_eq_of_apply_eq)}`chamberMap_eq_of_apply_eq`),
  and the saturation $`G \cdot Y` is the preimage $`\mu_+^{-1}(C^\circ)` of the open chamber
  ({forward (full := TauCeti.IsRootPlaneDecomposition.chamberMap_mem_openChamber_iff)}`chamberMap_mem_openChamber_iff`).
  For continuous $`\mu` it is open
  ({forward (full := TauCeti.IsRootPlaneDecomposition.isOpen_setOf_chamberMap_mem_openChamber)}`isOpen_setOf_chamberMap_mem_openChamber`),
  and so, for any $`p \in t`, is the set of points over the open star of $`p`, where
  $`\alpha_i(\mu_+ x) \ne 0` whenever $`\alpha_i(p) \ne 0`
  ({forward (full := TauCeti.IsRootPlaneDecomposition.isOpen_setOf_forall_apply_chamberMap_ne_zero)}`isOpen_setOf_forall_apply_chamberMap_ne_zero`).

Together, $`G \cdot Y = \mu_+^{-1}(C^\circ)` is an open $`G`-invariant set on which
$`[g, y] \mapsto g \cdot y` identifies $`G \times_T Y` with $`G \cdot Y`. The smooth and symplectic
structure of $`Y` is a separate question: it is the level of $`\mu` restricted to the sum of the
root planes, which is regular along $`Y` because the Kirillov form of a regular covector is
nondegenerate on the root planes
({module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.CrossSection`).

## Main results

* {forward}`TauCeti.Lie.apply_smul_eq_of_mem_torus`: the torus preserves the values of $`\mu` in
  $`B(t)`.

The remaining results are in the namespace {name}`TauCeti.IsRootPlaneDecomposition`.

* {forward (full := TauCeti.IsRootPlaneDecomposition.eq_of_apply_smul_eq_of_mem_closedChamber)}`eq_of_apply_smul_eq_of_mem_closedChamber`,
  {forward (full := TauCeti.IsRootPlaneDecomposition.mem_stabilizer_of_apply_smul_eq_of_mem_closedChamber)}`mem_stabilizer_of_apply_smul_eq_of_mem_closedChamber`:
  the stabilizer comparison over the closed chamber.
* {forward (full := TauCeti.IsRootPlaneDecomposition.mem_torus_of_mem_openChamber_of_apply_smul_eq)}`mem_torus_of_mem_openChamber_of_apply_smul_eq`,
  {forward (full := TauCeti.IsRootPlaneDecomposition.exists_mem_openChamber_apply_smul_eq_iff)}`exists_mem_openChamber_apply_smul_eq_iff`:
  the stabilizer comparison for the principal cross-section.
* {forward (full := TauCeti.IsRootPlaneDecomposition.inv_mul_mem_torus_of_smul_eq_smul)}`inv_mul_mem_torus_of_smul_eq_smul`:
  injectivity of $`G \times_T Y \to M`.
* {forward (full := TauCeti.IsRootPlaneDecomposition.mem_stabilizer_of_apply_smul_eq_of_forall_apply_ne_zero)}`mem_stabilizer_of_apply_smul_eq_of_forall_apply_ne_zero`,
  {forward (full := TauCeti.IsRootPlaneDecomposition.inv_mul_mem_stabilizer_of_smul_eq_smul)}`inv_mul_mem_stabilizer_of_smul_eq_smul`:
  the stabilizer comparison at a point of a wall.
* {forward (full := TauCeti.IsRootPlaneDecomposition.stabilizer_le_of_apply_eq)}`stabilizer_le_of_apply_eq`,
  {forward (full := TauCeti.IsRootPlaneDecomposition.exists_eq_and_forall_apply_ne_zero_of_chamberMap)}`exists_eq_and_forall_apply_ne_zero_of_chamberMap`:
  the stabilizer comparison on $`\{x \mid \mu x \in \mathfrak{m}^\circ\}`.
* {forward (full := TauCeti.IsRootPlaneDecomposition.chamberMap_eq_of_apply_eq)}`chamberMap_eq_of_apply_eq`,
  {forward (full := TauCeti.IsRootPlaneDecomposition.chamberMap_mem_openChamber_of_apply_eq)}`chamberMap_mem_openChamber_of_apply_eq`,
  {forward (full := TauCeti.IsRootPlaneDecomposition.chamberMap_mem_openChamber_iff)}`chamberMap_mem_openChamber_iff`,
  {forward (full := TauCeti.IsRootPlaneDecomposition.isOpen_setOf_chamberMap_mem_openChamber)}`isOpen_setOf_chamberMap_mem_openChamber`:
  the saturation of $`Y` is the open set $`\mu_+^{-1}(C^\circ)`.
* {forward (full := TauCeti.IsRootPlaneDecomposition.isOpen_univ_smul_inter_setOf_exists_mem_openChamber_apply_eq)}`isOpen_univ_smul_inter_setOf_exists_mem_openChamber_apply_eq`:
  the saturation of every relatively open piece of $`Y` is open in $`M`. A regular element forces
  maximality of the torus
  ({name}`TauCeti.IsRootPlaneDecomposition.isMaximalTorus_of_forall_apply_ne_zero`).
* {forward (full := TauCeti.IsRootPlaneDecomposition.isOpen_setOf_forall_apply_chamberMap_ne_zero)}`isOpen_setOf_forall_apply_chamberMap_ne_zero`:
  the points over the open star of $`p` form an open set.

## References

* V. Guillemin and S. Sternberg, _Convexity properties of the moment mapping, II_, Invent. Math.
  77 (1984), 533–546 (the symplectic cross-section).
* E. Lerman, E. Meinrenken, S. Tolman and C. Woodward, _Nonabelian convexity by symplectic cuts_,
  Topology 37 (1998), 245–259, Section 3 (arXiv:dg-ga/9603015).
* F. Kirwan, _Convexity properties of the moment mapping, III_, Invent. Math. 77 (1984), 547–552.
-/

public section

noncomputable section

open Module (Dual finrank)
open Set
open scoped Manifold ContDiff Pointwise

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G]
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {M : Type*}

namespace TauCeti.Lie

omit [CompactSpace G] [ConnectedSpace G] in
/-- *The cross-section is torus invariant.* If {lean}`μ y = B p` for some $`p \in t`, then every
element of the torus fixes the value of {lean}`μ`: {lean}`μ (g • y) = μ y` for $`g \in T`. -/
theorem apply_smul_eq_of_mem_torus [MulAction G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)}
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
    {g : G} (hg : g ∈ T) {y : M} {p : t} (hy : μ y = B p) :
    μ (g • y) = μ y := by
  rw [hμ, hy]
  exact le_stabilizer_coadjointRepresentation_apply hB ht p hg

end TauCeti.Lie

namespace TauCeti.IsRootPlaneDecomposition

open Lie

omit [IsMulCommutative T] in
/-- *The stabilizer comparison.* Let {lean}`T` be a torus of the compact connected Lie group
{lean}`G` and {lean}`μ` a coadjoint-equivariant map. If {lean}`μ y = B p` for a point $`p \in t` at
which no root vanishes, then the stabilizer of {lean}`y` in {lean}`G` lies in {lean}`T`. -/
theorem stabilizer_le_of_apply_eq {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
    {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hV : ∀ i, F i ≠ ⊥)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    [MulAction G M] {μ : M → Dual ℝ (GroupLieAlgebra I G)}
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) {y : M} {p : t}
    (hy : μ y = B p) (hp : ∀ i, α i p ≠ 0) : MulAction.stabilizer G y ≤ T := by
  -- The coadjoint stabilizer of `B p` is `T`, and every `g` fixing `y` fixes `B p = μ y`.
  rw [← (hD.stabilizer_coadjointRepresentation_apply_eq_iff hT ht hB hsep
    (ne_zero_of_forall_apply_ne_zero hp) hV p).mpr hp]
  intro g hg
  rw [Representation.mem_stabilizer, ← hy, ← hμ, MulAction.mem_stabilizer_iff.mp hg]

end TauCeti.IsRootPlaneDecomposition

namespace TauCeti.IsRootPlaneDecomposition

open Lie

variable {ι : Type*} [Finite ι] {α : ι → Dual ℝ t} {F : ι → Submodule ℝ (GroupLieAlgebra I G)}
  {J : (i : ι) → Module.End ℝ (F i)}
  (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
  (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
  {X : t} (hX : ∀ i, α i X ≠ 0) {μ : M → Dual ℝ (GroupLieAlgebra I G)}

/-! ### The torus action on the cross-section -/

section Action

variable [MulAction G M]
  (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))

include hD hT hB hsep hF ht hX hμ in
/-- *Elements of {lean}`G` preserve chamber representatives.* If {lean}`μ y = B p` and
{lean}`μ (g • y) = B q` for points {lean}`p` and {lean}`q` of the closed Weyl chamber of {lean}`X`,
then $`q = p`: the two covectors lie in one coadjoint orbit, which meets the closed chamber once. -/
theorem eq_of_apply_smul_eq_of_mem_closedChamber {g : G} {y : M} {p q : t}
    (hp : p ∈ closedChamber α X) (hq : q ∈ closedChamber α X) (hy : μ y = B p)
    (hgy : μ (g • y) = B q) : q = p :=
  hD.eq_of_mem_closedChamber_of_orbitRel_coadjointRepresentation hT hB hsep hF ht hX hq hp
    ((Representation.orbitRel_apply _).mpr ⟨g, by rw [← hy, ← hμ, hgy]⟩)

include hD hT hB hsep hF ht hX hμ in
/-- *The stabilizer comparison over the chamber.* If {lean}`μ y = B p` and {lean}`μ (g • y) = B q`
for points {lean}`p` and {lean}`q` of the closed Weyl chamber of {lean}`X`, then {lean}`g` fixes
{lean}`B p` under the coadjoint action. -/
theorem mem_stabilizer_of_apply_smul_eq_of_mem_closedChamber {g : G} {y : M} {p q : t}
    (hp : p ∈ closedChamber α X) (hq : q ∈ closedChamber α X) (hy : μ y = B p)
    (hgy : μ (g • y) = B q) : g ∈ (coadjointRepresentation ℝ I G).stabilizer (B p) := by
  rw [Representation.mem_stabilizer, ← hy, ← hμ, hgy,
    hD.eq_of_apply_smul_eq_of_mem_closedChamber hT hB hsep hF ht hX hμ hp hq hy hgy, hy]

include hD hT hB hsep hF ht hX hμ in
/-- *The stabilizer comparison of the principal cross-section.* If {lean}`μ y = B p` for a point
{lean}`p` of the open Weyl chamber of {lean}`X`, and {lean}`μ (g • y) = B q` for a point {lean}`q`
of the closed chamber, then {lean}`g` lies in the maximal torus {lean}`T`: since {lean}`p` is
regular, {lean}`T` is the coadjoint stabilizer of {lean}`B p`
({name}`TauCeti.IsRootPlaneDecomposition.stabilizer_coadjointRepresentation_apply_eq_iff`). -/
theorem mem_torus_of_mem_openChamber_of_apply_smul_eq {g : G} {y : M} {p q : t}
    (hp : p ∈ openChamber α X) (hq : q ∈ closedChamber α X) (hy : μ y = B p)
    (hgy : μ (g • y) = B q) : g ∈ T := by
  have hp' := apply_ne_zero_of_mem_openChamber hp
  have hV (i : ι) : F i ≠ ⊥ := Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge)
  rw [← (hD.stabilizer_coadjointRepresentation_apply_eq_iff hT.isTorus ht hB hsep
    (ne_zero_of_forall_apply_ne_zero hp') hV p).mpr hp']
  exact hD.mem_stabilizer_of_apply_smul_eq_of_mem_closedChamber hT hB hsep hF ht hX hμ
    (openChamber_subset_closedChamber hp) hq hy hgy

include hD hT hB hsep hF ht hX hμ in
/-- *The elements of {lean}`G` keeping a point of the cross-section in it are those of {lean}`T`.*
If {lean}`μ y = B p` for a point {lean}`p` of the open Weyl chamber of {lean}`X`, then
$`\mu (g \cdot y) = B q` for some $`q` of the open chamber exactly when $`g \in T`. -/
theorem exists_mem_openChamber_apply_smul_eq_iff {g : G} {y : M} {p : t}
    (hp : p ∈ openChamber α X) (hy : μ y = B p) :
    (∃ q ∈ openChamber α X, μ (g • y) = B q) ↔ g ∈ T :=
  ⟨fun ⟨_, hq, hgy⟩ ↦ hD.mem_torus_of_mem_openChamber_of_apply_smul_eq hT hB hsep hF ht hX hμ
      hp (openChamber_subset_closedChamber hq) hy hgy,
    fun hg ↦ ⟨p, hp, (apply_smul_eq_of_mem_torus hB ht hμ hg hy).trans hy⟩⟩

include hD hT hB hsep hF ht hX hμ in
/-- *Injectivity of $`G \times_T Y \to M`.* If $`g \cdot y = h \cdot y'` for points {lean}`y` and
{lean}`y'` of the principal cross-section, with {lean}`μ y = B p` and {lean}`μ y' = B p'` for points
{lean}`p` and {lean}`p'` of the open Weyl chamber of {lean}`X`, then $`h^{-1} g \in T`. -/
theorem inv_mul_mem_torus_of_smul_eq_smul {g h : G} {y y' : M} {p p' : t}
    (hp : p ∈ openChamber α X) (hp' : p' ∈ openChamber α X) (hy : μ y = B p) (hy' : μ y' = B p')
    (hgh : g • y = h • y') : h⁻¹ * g ∈ T := by
  refine hD.mem_torus_of_mem_openChamber_of_apply_smul_eq hT hB hsep hF ht hX hμ hp
    (openChamber_subset_closedChamber hp') hy ?_
  rw [mul_smul, hgh, inv_smul_smul, hy']

include hD hT hB hsep hF ht hX hμ in
/-- *The stabilizer comparison at a wall point.* Let $`p \in t`, possibly on a wall of the Weyl
chamber of {lean}`X`. If {lean}`μ y = B q` for a point {lean}`q` of the closed chamber in the open
star of {lean}`p`, that is with $`\alpha_i(q) \ne 0` whenever $`\alpha_i(p) \ne 0`, and
{lean}`μ (g • y) = B q'` for a point {lean}`q'` of the closed chamber, then {lean}`g` fixes
{lean}`B p` under the coadjoint action: {lean}`g` fixes {lean}`B q`, and the stabilizer of
{lean}`B q` lies in that of {lean}`B p`
({name}`TauCeti.IsRootPlaneDecomposition.stabilizer_coadjointRepresentation_apply_le_iff`). -/
theorem mem_stabilizer_of_apply_smul_eq_of_forall_apply_ne_zero {g : G} {y : M} {p q q' : t}
    (hpq : ∀ i, α i p ≠ 0 → α i q ≠ 0) (hq : q ∈ closedChamber α X)
    (hq' : q' ∈ closedChamber α X) (hy : μ y = B q) (hgy : μ (g • y) = B q') :
    g ∈ (coadjointRepresentation ℝ I G).stabilizer (B p) := by
  have hV (i : ι) : F i ≠ ⊥ := Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge)
  exact (hD.stabilizer_coadjointRepresentation_apply_le_iff hB hsep hV q p).2
    (fun i hi ↦ by_contra fun h ↦ hpq i h hi)
    (hD.mem_stabilizer_of_apply_smul_eq_of_mem_closedChamber hT hB hsep hF ht hX hμ hq hq' hy hgy)

include hD hT hB hsep hF ht hX hμ in
/-- *Injectivity of $`G \times_{G_p} Y \to M` at a wall point.* Let $`p \in t`. If
$`g \cdot y = h \cdot y'`, where {lean}`μ y = B q` for a point {lean}`q` of the closed Weyl chamber
of {lean}`X` in the open star of {lean}`p` and {lean}`μ y' = B q'` for a point {lean}`q'` of the
closed chamber, then $`h^{-1} g` fixes {lean}`B p` under the coadjoint action. -/
theorem inv_mul_mem_stabilizer_of_smul_eq_smul {g h : G} {y y' : M} {p q q' : t}
    (hpq : ∀ i, α i p ≠ 0 → α i q ≠ 0) (hq : q ∈ closedChamber α X)
    (hq' : q' ∈ closedChamber α X) (hy : μ y = B q) (hy' : μ y' = B q') (hgh : g • y = h • y') :
    h⁻¹ * g ∈ (coadjointRepresentation ℝ I G).stabilizer (B p) := by
  refine hD.mem_stabilizer_of_apply_smul_eq_of_forall_apply_ne_zero hT hB hsep hF ht hX hμ hpq hq
    hq' hy ?_
  rw [mul_smul, hgh, inv_smul_smul, hy']

end Action

/-! ### The saturation of the cross-section -/

include hD in
/-- *The chamber map on a fibre over the chamber.* If {lean}`μ x = B p` for a point {lean}`p` of the
closed Weyl chamber of {lean}`X`, then $`\mu_+ x = p`. -/
theorem chamberMap_eq_of_apply_eq {x : M} {p : t} (hp : p ∈ closedChamber α X) (hx : μ x = B p) :
    hD.chamberMap hT hB hsep hF ht hX μ x = ⟨p, hp⟩ :=
  (hD.chamberMap_eq_iff hT hB hsep hF ht hX).mpr
    (hx ▸ (coadjointRepresentation ℝ I G).orbitRel.refl _)

include hD in
/-- If {lean}`μ x = B p` for a point {lean}`p` of the open Weyl chamber of {lean}`X`, then
$`\mu_+ x` lies in the open chamber. -/
theorem chamberMap_mem_openChamber_of_apply_eq {x : M} {p : t} (hp : p ∈ openChamber α X)
    (hx : μ x = B p) :
    ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X := by
  rw [hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX (openChamber_subset_closedChamber hp) hx]
  exact hp

/-- *The saturation of the principal cross-section.* For a coadjoint-equivariant map {lean}`μ`, the
chamber map sends {lean}`x` into the open Weyl chamber of {lean}`X` exactly when some translate
$`g \cdot x` lies in the principal cross-section, $`\mu (g \cdot x) = B q` with $`q` in the open
chamber. -/
theorem chamberMap_mem_openChamber_iff [MulAction G M]
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) {x : M} :
    ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X ↔
      ∃ g : G, ∃ q ∈ openChamber α X, μ (g • x) = B q := by
  constructor
  · -- `B (μ₊ x)` is a translate `Ad*_g (μ x) = μ (g • x)`.
    intro hx
    obtain ⟨g, hg⟩ := hD.exists_apply_smul_eq_chamberMap hT hB hsep hF ht hX hμ x
    exact ⟨g, _, hx, hg⟩
  · rintro ⟨g, q, hq, hgx⟩
    rw [← hD.chamberMap_smul hT hB hsep hF ht hX hμ g x]
    exact hD.chamberMap_mem_openChamber_of_apply_eq hT hB hsep hF ht hX hq hgx

/-- *The saturation of the principal cross-section is open.* For a continuous map {lean}`μ` into
$`\mathfrak{g}^*` with its module topology, the set of points whose chamber map lies in the open
Weyl chamber of {lean}`X` is open. -/
theorem isOpen_setOf_chamberMap_mem_openChamber [TopologicalSpace M]
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))] (hμ : Continuous μ) :
    IsOpen {x | ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈
      openChamber α X} :=
  (isOpen_openChamber (x₀ := X) fun i ↦ LinearMap.continuous_of_finiteDimensional (α i)).preimage
    (continuous_subtypeVal.comp (hD.continuous_chamberMap hT hB hsep hF ht hX hμ))

/-- *The points over the open star of {lean}`p` form an open set.* For a continuous map {lean}`μ`
into $`\mathfrak{g}^*` with its module topology and a point $`p \in t`, the points $`x` with
$`\alpha_i(\mu_+ x) \ne 0` whenever $`\alpha_i(p) \ne 0` form an open set. For regular {lean}`p`, at
which no root vanishes, this is the open set $`\mu_+^{-1}(C^\circ)` of
{name}`isOpen_setOf_chamberMap_mem_openChamber`. -/
theorem isOpen_setOf_forall_apply_chamberMap_ne_zero [TopologicalSpace M]
    [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
    [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))] (p : t) (hμ : Continuous μ) :
    IsOpen {x | ∀ i, α i p ≠ 0 →
      α i ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ≠ 0} := by
  have hs : IsOpen {q : t | ∀ i, α i p ≠ 0 → α i q ≠ 0} := by
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    by_cases hi : α i p = 0
    · simp [hi]
    · simpa [hi] using
        isOpen_ne_fun (LinearMap.continuous_of_finiteDimensional (α i)) continuous_const
  exact hs.preimage
    (continuous_subtypeVal.comp (hD.continuous_chamberMap hT hB hsep hF ht hX hμ))

/-! ### The saturation of an open piece of the principal cross-section -/

section Saturation

variable [MulAction G M]

/-- In the preimage of the open chamber, the translates of a piece $`O \cap Y` of the principal
cross-section $`Y` avoid precisely the orbits meeting $`Y` outside $`T \cdot O`. -/
private theorem univ_smul_inter_setOf_exists_mem_openChamber_apply_eq_eq
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x)) (O : Set M) :
    (univ : Set G) • (O ∩ {y | ∃ p ∈ openChamber α X, μ y = B p}) =
      {x | ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X} ∩
        ((univ : Set G) • ({y | μ y = B (hD.chamberMap hT hB hsep hF ht hX μ y : t)} ∩
          ((T : Set G) • O)ᶜ))ᶜ := by
  ext x
  rw [mem_univ_smul_iff, mem_inter_iff, mem_compl_iff, mem_univ_smul_iff]
  constructor
  · rintro ⟨g, hgO, p, hp, hgp⟩
    have hx := (hD.chamberMap_mem_openChamber_iff hT hB hsep hF ht hX hμ).mpr ⟨g, p, hp, hgp⟩
    refine ⟨hx, ?_⟩
    rintro ⟨k, hk, hkO⟩
    have hkc : (hD.chamberMap hT hB hsep hF ht hX μ (k • x) : t) ∈ openChamber α X := by
      rw [hD.chamberMap_smul hT hB hsep hF ht hX hμ]
      exact hx
    -- The two principal representatives differ by an element of the torus.
    have hkg : g * k⁻¹ ∈ T :=
      (hD.exists_mem_openChamber_apply_smul_eq_iff hT hB hsep hF ht hX hμ hkc hk).mp
        ⟨p, hp, by rwa [mul_smul, inv_smul_smul]⟩
    exact hkO (Subgroup.mem_smul_set_iff_exists_smul_mem.mpr
      ⟨_, hkg, by rwa [mul_smul, inv_smul_smul]⟩)
  · rintro ⟨hx, hxC⟩
    obtain ⟨g, q, hq, hgx⟩ :=
      (hD.chamberMap_mem_openChamber_iff hT hB hsep hF ht hX hμ).mp hx
    have hgxO : g • x ∈ (T : Set G) • O := by
      by_contra hO'
      refine hxC ⟨g, ?_, hO'⟩
      rw [mem_ofPred_eq, hD.chamberMap_eq_of_apply_eq hT hB hsep hF ht hX
        (openChamber_subset_closedChamber hq) hgx]
      exact hgx
    obtain ⟨k, hk, hkO⟩ := Subgroup.mem_smul_set_iff_exists_smul_mem.mp hgxO
    refine ⟨k * g, ?_⟩
    rw [mul_smul]
    exact ⟨hkO, (hD.exists_mem_openChamber_apply_smul_eq_iff hT hB hsep hF ht hX hμ hq hgx).mpr hk⟩

variable [TopologicalSpace M] [ContinuousSMul G M]
  [TopologicalSpace (Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Dual ℝ (GroupLieAlgebra I G))]

omit [IsMulCommutative T] [Finite ι] in
/-- *Saturations of open pieces of the principal cross-section are open.* The trace of
an open set {lean}`O` on the principal cross-section has open saturation under {lean}`G`. The trace
need not be invariant under the torus. For singular {lean}`X` the chamber is empty. Otherwise
the regular element {lean}`X` forces maximality of {lean}`T`. -/
theorem isOpen_univ_smul_inter_setOf_exists_mem_openChamber_apply_eq
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    (hμc : Continuous μ)
    (hμ : ∀ (g : G) (x : M), μ (g • x) = coadjointRepresentation ℝ I G g (μ x))
    {O : Set M} (hO : IsOpen O) :
    IsOpen ((univ : Set G) • (O ∩ {y | ∃ p ∈ openChamber α X, μ y = B p})) := by
  rcases (openChamber α X).eq_empty_or_nonempty with hempty | ⟨p, hp⟩
  · simp [hempty]
  have hX := apply_ne_zero_of_mem_openChamber_base hp
  have := hT.isMulCommutative
  have hV (i : ι) : F i ≠ ⊥ := Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge)
  have : Finite ι := WellFoundedGT.finite_of_iSupIndep hD.iSupIndep hV
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hmax := hD.isMaximalTorus_of_forall_apply_ne_zero hT ht.le (fun i _ ↦ hX i)
  rw [hD.univ_smul_inter_setOf_exists_mem_openChamber_apply_eq_eq hmax hB hsep hF ht hX hμ O]
  exact (hD.isOpen_setOf_chamberMap_mem_openChamber hmax hB hsep hF ht hX hμc).inter
    (((hD.isClosed_setOf_apply_eq_chamberMap hmax hB hsep hF ht hX hμc).inter
      hO.smul_left.isClosed_compl).smul_left_of_isCompact isCompact_univ).isOpen_compl

end Saturation

/-! ### Regular values over the open chamber -/

include hD hT hB hsep hF ht hX in
/-- *Regular values on the cross-section over the open chamber.* If the chamber map sends {lean}`x`
into the open Weyl chamber of {lean}`X` and {lean}`μ x` vanishes on the root planes, then
{lean}`μ x` is the covector $`B p` of a point $`p \in t` at which no root vanishes. -/
theorem exists_eq_and_forall_apply_ne_zero_of_chamberMap {x : M}
    (hx : ((hD.chamberMap hT hB hsep hF ht hX μ x : closedChamber α X) : t) ∈ openChamber α X)
    (hxμ : μ x ∈ (⨆ i, F i).dualAnnihilator) :
    ∃ p : t, μ x = B p ∧ ∀ i, α i p ≠ 0 := by
  obtain ⟨p, hp⟩ := hD.exists_eq_of_mem_dualAnnihilator
    (lieInvariant_of_isInvariantForm_adjointRepresentation hB) hsep
    (ne_zero_of_forall_apply_ne_zero hX) hxμ
  refine ⟨p, hp, hD.apply_ne_zero_of_orbitRel_coadjointRepresentation hT ht hB hsep
    (fun i ↦ Submodule.one_le_finrank_iff.mp (one_le_two.trans (hF i).ge))
    (apply_ne_zero_of_mem_openChamber hx) ?_⟩
  rw [← hp]
  exact hD.orbitRel_chamberMap hT hB hsep hF ht hX x

end TauCeti.IsRootPlaneDecomposition
