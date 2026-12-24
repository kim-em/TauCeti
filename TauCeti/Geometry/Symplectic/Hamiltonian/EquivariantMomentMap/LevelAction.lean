/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.Geometry.Manifold.GroupAction.Restrict
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Topology.Algebra.ProperAction.Basic

import TauCeti.GroupTheory.GroupAction.SubMulAction
import TauCeti.Topology.Algebra.GroupAction.SubMulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# The coadjoint stabilizer acting on a level of an equivariant moment map

Let a Lie group $`G` act smoothly on a manifold $`M` with a coadjoint-equivariant moment map
$`\mu : M \to \mathfrak{g}^*` ({name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), fix
$`c \in \mathfrak{g}^*` and write $`G_c = \{g \mid \operatorname{Ad}^*_g c = c\}` for its coadjoint
stabilizer
($`(\operatorname{coadjointRepresentation}(\mathbb{R}, I, G)).\operatorname{stabilizer}(c)`) and
$`Z = \mu^{-1}(c)` for the level. In Marsden–Weinstein–Meyer reduction the reduced space is the
orbit space $`Z / G_c`. This file sets up the action of $`G_c` on $`Z` and proves the properties of
it that the quotient construction needs. The invariance of $`Z`, its orbit relation and its
stabilizers follow from the equivariance $`\mu(g \cdot x) = \operatorname{Ad}^*_g(\mu(x))` alone;
properness and smoothness combine this with the corresponding hypotheses on the action, and
regularity also uses the moment-map equation.

* The stabilizer of a point lies in the coadjoint stabilizer of its value, $`G_x \le G_{\mu x}`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.stabilizer_le_stabilizer_coadjointRepresentation`).
* The level $`Z` is invariant under $`G_c`, so it is a {name}`SubMulAction` of $`G_c`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulAction`), and its inclusion
  into $`M` is equivariant along $`G_c \to G`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelSubMulActionSubtype`). Conversely, an
  element of $`G` carrying a point of $`Z` into $`Z` lies in $`G_c`.
* Two points of $`Z` lie in the same $`G_c`-orbit exactly when they lie in the same $`G`-orbit, so
  $`Z / G_c \to M / G` is injective, with image the orbits meeting $`Z`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.orbitRelQuotientMap_levelSubMulAction_injective`).
  This and the stabilizer statements below specialize the general slice results
  {name}`SubMulAction.orbitRel_iff`, {name}`SubMulAction.stabilizer_eq_bot_iff` and
  {name}`SubMulAction.discreteTopology_stabilizer_iff`. Thus the reduced space at $`c` is the space
  of $`G`-orbits in $`\mu^{-1}(G \cdot c)`.
* The stabilizer of a point of $`Z` in $`G_c` is its whole stabilizer in $`G`. So $`G_c` acts
  freely, or locally freely, on $`Z` exactly when $`G` does at every point of $`Z`. Where the form
  is nondegenerate, $`d\mu_z` is surjective exactly when the $`G_c`-stabilizer of $`z \in Z` is
  discrete
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.differential_surjective_iff_discreteTopology_stabilizer_levelSubMulAction)}`differential_surjective_iff_discreteTopology_stabilizer_levelSubMulAction`),
  so in particular *freeness implies regularity*
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.differential_surjective_of_stabilizer_levelSubMulAction_eq_bot)}`IsEquivariantMomentMap.differential_surjective_of_stabilizer_levelSubMulAction_eq_bot`).
  If $`G` acts freely at every point of $`Z`, then $`G_c` acts freely on $`Z`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_levelSubMulAction)}`IsEquivariantMomentMap.isCancelSMul_levelSubMulAction`)
  and $`c` is a regular value of $`\mu`
  ({forward (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.forall_differential_surjective_of_stabilizer_eq_bot)}`IsEquivariantMomentMap.forall_differential_surjective_of_stabilizer_eq_bot`).
* If $`G` acts properly on $`M`, then $`G_c` acts properly on $`Z`, since every element of $`G`
  carrying a point of $`Z` into $`Z` lies in $`G_c`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.properSMul_levelSubMulAction`).
* An action of a monoid $`L` on $`M` preserving $`\mu` restricts to an action on $`Z`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.levelMulAction`), which commutes with that
  of $`G_c` when $`L` commutes with $`G`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.smulCommClass_levelMulAction`). For a
  group $`L` the restricted action is proper when the action on $`M` is, and free when $`L` acts
  freely at the points of $`Z`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.properSMul_levelMulAction`,
  {forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isCancelSMul_levelMulAction`). For instance
  a torus preserves its moment map, and so acts on each of its levels.

* The action is smooth: for a manifold structure on $`G_c` with smooth inclusion into $`G`, such as
  its closed-subgroup Lie group structure, and a manifold structure on $`Z` whose inclusion into
  $`M` is a smooth embedding, such as that of a regular level, $`G_c` acts smoothly on $`Z`
  ({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.contMDiffSMul_levelSubMulAction`).

## References

* J. Marsden, A. Weinstein, _Reduction of symplectic manifolds with symmetry_, Reports on
  Mathematical Physics 5 (1974), 121–130 (reduction at a value $`c` by its coadjoint isotropy
  group $`G_c`).
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (the Marsden–Weinstein–Meyer theorem at a general value).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsEquivariantMomentMap

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I (minSmoothness ℝ 3) G]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}
  {c : Module.Dual ℝ (GroupLieAlgebra I G)}

attribute [local instance] lieGroupOne

/-! ### Stabilizers and the level -/

/-- *Stabilizers of points stabilize their values.* For an equivariant moment map, an element
fixing {lean}`x` fixes $`\mu x` under the coadjoint action: $`G_x \le G_{\mu x}`. -/
theorem stabilizer_le_stabilizer_coadjointRepresentation (h : σ.IsEquivariantMomentMap μ)
    (x : M) :
    MulAction.stabilizer G x ≤ (Lie.coadjointRepresentation ℝ I G).stabilizer (μ x) := by
  intro g hg
  rw [Representation.mem_stabilizer, ← h.apply_smul, MulAction.mem_stabilizer_iff.1 hg]

/-- *The coadjoint stabilizer preserves the level.* If {lean}`g` fixes {lean}`c` under the coadjoint
action and {lean}`μ x = c`, then {lean}`μ (g • x) = c`. -/
theorem apply_smul_eq_of_mem_stabilizer (h : σ.IsEquivariantMomentMap μ) {g : G}
    (hg : g ∈ (Lie.coadjointRepresentation ℝ I G).stabilizer c) {x : M} (hx : μ x = c) :
    μ (g • x) = c := by
  rw [h.apply_smul, hx]
  exact Representation.mem_stabilizer.1 hg

/-- *Only the coadjoint stabilizer carries points of the level into the level.* If {lean}`g` carries
a point of the level $`\mu^{-1}(c)` into the same level, then {lean}`g` fixes {lean}`c` under the
coadjoint action. -/
theorem mem_stabilizer_coadjointRepresentation_of_apply_eq (h : σ.IsEquivariantMomentMap μ)
    {g : G} {x : M} (hx : μ x = c) (hgx : μ (g • x) = c) :
    g ∈ (Lie.coadjointRepresentation ℝ I G).stabilizer c := by
  rw [Representation.mem_stabilizer, ← hx, ← h.apply_smul, hgx, hx]

variable (c) in
/-- *The level as a $`G_c`-space.* The level $`\mu^{-1}(c)` of an equivariant moment map, as a
{name}`SubMulAction` of the coadjoint stabilizer $`G_c` of {lean}`c`. Its points form the subtype of
{lean}`M` cut out by $`\mu x = c`
({forward}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_levelSubMulAction`), with the subspace
topology, and $`G_c` acts on it by restricting the action on {lean}`M`. -/
def levelSubMulAction (h : σ.IsEquivariantMomentMap μ) :
    SubMulAction ((Lie.coadjointRepresentation ℝ I G).stabilizer c) M where
  carrier := μ ⁻¹' {c}
  smul_mem' g x hx := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, Subgroup.smul_def]
    exact h.apply_smul_eq_of_mem_stabilizer g.property hx

/-- A point lies in the level exactly when {lean}`μ` takes the value {lean}`c` there. -/
@[simp]
theorem mem_levelSubMulAction (h : σ.IsEquivariantMomentMap μ) {x : M} :
    x ∈ h.levelSubMulAction c ↔ μ x = c :=
  Iff.rfl

/-- The underlying set of the level is the preimage $`\mu^{-1}(c)`. -/
@[simp]
theorem coe_levelSubMulAction (h : σ.IsEquivariantMomentMap μ) :
    (h.levelSubMulAction c : Set M) = μ ⁻¹' {c} :=
  (rfl)

variable (c) in
/-- The inclusion of the level $`\mu^{-1}(c)` into {lean}`M`, equivariant along the inclusion
$`G_c \to G` of the coadjoint stabilizer. -/
def levelSubMulActionSubtype (h : σ.IsEquivariantMomentMap μ) :
    h.levelSubMulAction c →ₑ[((↑) : (Lie.coadjointRepresentation ℝ I G).stabilizer c → G)] M where
  toFun := Subtype.val
  map_smul' k z := SubMulAction.val_smul k z

@[simp]
theorem coe_levelSubMulActionSubtype (h : σ.IsEquivariantMomentMap μ) :
    ⇑(h.levelSubMulActionSubtype c) = Subtype.val :=
  (rfl)

/-! ### Orbits -/

/-- *The reduced space is a space of {lean}`G`-orbits.* The map $`\mu^{-1}(c) / G_c \to M / G`
sending the $`G_c`-orbit of a point of the level to its {lean}`G`-orbit is injective. Its image
consists of the {lean}`G`-orbits meeting the level ({name}`SubMulAction.range_orbitRelQuotientMap`).
-/
theorem orbitRelQuotientMap_levelSubMulAction_injective (h : σ.IsEquivariantMomentMap μ) :
    Function.Injective (h.levelSubMulAction c).orbitRelQuotientMap :=
  SubMulAction.orbitRelQuotientMap_injective _ fun _ _ hy hgy ↦
    h.mem_stabilizer_coadjointRepresentation_of_apply_eq (h.mem_levelSubMulAction.1 hy)
      (h.mem_levelSubMulAction.1 hgy)

/-- *The $`G_c`-orbit relation on the level is the {lean}`G`-orbit relation.* Two points of the
level $`\mu^{-1}(c)` lie in the same orbit of the coadjoint stabilizer $`G_c` exactly when they lie
in the same {lean}`G`-orbit. -/
theorem orbitRel_levelSubMulAction_iff (h : σ.IsEquivariantMomentMap μ)
    {z z' : h.levelSubMulAction c} :
    MulAction.orbitRel ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.levelSubMulAction c) z z' ↔
      MulAction.orbitRel G M z z' :=
  SubMulAction.orbitRel_iff _ fun _ _ hy hgy ↦
    h.mem_stabilizer_coadjointRepresentation_of_apply_eq (h.mem_levelSubMulAction.1 hy)
      (h.mem_levelSubMulAction.1 hgy)

/-- *The fibres of the projection onto the reduced space are {lean}`G`-orbits.* Two points of the
level $`\mu^{-1}(c)` have the same class in $`\mu^{-1}(c) / G_c` exactly when an element of
{lean}`G` carries the second to the first in {lean}`M`. -/
theorem quotientMk_eq_quotientMk_iff_levelSubMulAction (h : σ.IsEquivariantMomentMap μ)
    (z z' : h.levelSubMulAction c) :
    Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
        (h.levelSubMulAction c)) z = Quotient.mk _ z' ↔ ∃ g : G, g • (z' : M) = z := by
  rw [Quotient.eq, h.orbitRel_levelSubMulAction_iff, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]

/-! ### Freeness -/

/-- *Stabilizers on the level.* The stabilizer in $`G_c` of a point {lean}`z` of the level
$`\mu^{-1}(c)` is its stabilizer in {lean}`G`, viewed as a subgroup of $`G_c`. -/
theorem stabilizer_levelSubMulAction (h : σ.IsEquivariantMomentMap μ)
    (z : h.levelSubMulAction c) :
    MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) z =
      (MulAction.stabilizer G (z : M)).subgroupOf
        ((Lie.coadjointRepresentation ℝ I G).stabilizer c) :=
  SubMulAction.stabilizer_eq_subgroupOf _ z

/-- *Freeness on the level.* A point {lean}`z` of the level $`\mu^{-1}(c)` has trivial stabilizer in
$`G_c` exactly when it has trivial stabilizer in {lean}`G`. So $`G_c` acts freely on the level
exactly when {lean}`G` acts freely at each of its points. -/
theorem stabilizer_levelSubMulAction_eq_bot_iff (h : σ.IsEquivariantMomentMap μ)
    (z : h.levelSubMulAction c) :
    MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) z = ⊥ ↔
      MulAction.stabilizer G (z : M) = ⊥ := by
  have hle := h.stabilizer_le_stabilizer_coadjointRepresentation (z : M)
  rw [h.mem_levelSubMulAction.1 z.property] at hle
  exact SubMulAction.stabilizer_eq_bot_iff _ hle

/-- *Local freeness on the level.* A point {lean}`z` of the level $`\mu^{-1}(c)` has discrete
stabilizer in $`G_c` exactly when it has discrete stabilizer in {lean}`G`. So $`G_c` acts locally
freely on the level exactly when {lean}`G` acts locally freely at each of its points. -/
theorem discreteTopology_stabilizer_levelSubMulAction_iff (h : σ.IsEquivariantMomentMap μ)
    (z : h.levelSubMulAction c) :
    DiscreteTopology
        (MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) z) ↔
      DiscreteTopology (MulAction.stabilizer G (z : M)) := by
  have hle := h.stabilizer_le_stabilizer_coadjointRepresentation (z : M)
  rw [h.mem_levelSubMulAction.1 z.property] at hle
  exact SubMulAction.discreteTopology_stabilizer_iff _ hle

/-- *Free action on the level.* If {lean}`G` acts freely at every point of the level $`\mu^{-1}(c)`,
then the coadjoint stabilizer $`G_c` acts freely on the level. -/
theorem isCancelSMul_levelSubMulAction (h : σ.IsEquivariantMomentMap μ)
    (hfree : ∀ x, μ x = c → MulAction.stabilizer G x = ⊥) :
    IsCancelSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c) :=
  isCancelSMul_iff_stabilizer_eq_bot.2 fun z ↦
    (h.stabilizer_levelSubMulAction_eq_bot_iff z).2 (hfree z (h.mem_levelSubMulAction.1 z.property))

/-! ### Smoothness -/

/-- *The coadjoint stabilizer acts smoothly on the level.* Give $`G_c` a manifold structure for
which its inclusion into {lean}`G` is smooth, such as its closed-subgroup Lie group structure, and
give the level $`\mu^{-1}(c)` a manifold structure for which its inclusion into {lean}`M` is a
smooth embedding, such as that of a regular level. Then the action of $`G_c` on the level is smooth.
-/
theorem contMDiffSMul_levelSubMulAction (h : σ.IsEquivariantMomentMap μ)
    {F HK : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HK]
    {J : ModelWithCorners ℝ F HK}
    [ChartedSpace HK ((Lie.coadjointRepresentation ℝ I G).stabilizer c)]
    (hGc : ContMDiff J I ∞ (Subtype.val : (Lie.coadjointRepresentation ℝ I G).stabilizer c → G))
    {EZ HZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
    {IZ : ModelWithCorners ℝ EZ HZ} [ChartedSpace HZ (h.levelSubMulAction c)]
    (hZ : Manifold.IsSmoothEmbedding IZ I' ∞ (Subtype.val : h.levelSubMulAction c → M)) :
    ContMDiffSMul J IZ ∞ ((Lie.coadjointRepresentation ℝ I G).stabilizer c)
      (h.levelSubMulAction c) :=
  hZ.contMDiffSMul hGc fun g z ↦ SubMulAction.val_smul g z

/-! ### Properness -/

/-- *Properness on the level.* If {lean}`G` acts properly on {lean}`M`, then the coadjoint
stabilizer $`G_c` acts properly on the level $`\mu^{-1}(c)`, since every element of {lean}`G`
carrying a point of the level into the level lies in $`G_c`. -/
theorem properSMul_levelSubMulAction [ProperSMul G M] (h : σ.IsEquivariantMomentMap μ) :
    ProperSMul ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c) :=
  Topology.IsEmbedding.subtypeVal.properSMul_of_isEmbedding Topology.IsEmbedding.subtypeVal
    (fun g z ↦ SubMulAction.val_smul g z)
    fun _ y y' hg ↦ ⟨⟨_, h.mem_stabilizer_coadjointRepresentation_of_apply_eq
      (h.mem_levelSubMulAction.1 y.property) (hg ▸ h.mem_levelSubMulAction.1 y'.property)⟩, rfl⟩

/-! ### Symmetries preserving the moment map -/

section Symmetry

variable {L : Type*} [Monoid L] [MulAction L M]

variable (c) in
/-- *A symmetry preserving {lean}`μ` acts on the level.* An action of {lean}`L` on {lean}`M` with
$`\mu (l \cdot x) = \mu x` preserves the level $`\mu^{-1}(c)`, and restricts to an action on it. -/
@[instance_reducible]
def levelMulAction (h : σ.IsEquivariantMomentMap μ) (hμL : ∀ (l : L) (x : M), μ (l • x) = μ x) :
    MulAction L (h.levelSubMulAction c) where
  smul l z := ⟨l • (z : M), h.mem_levelSubMulAction.2
    ((hμL l z).trans (h.mem_levelSubMulAction.1 z.property))⟩
  one_smul z := Subtype.ext (one_smul L (z : M))
  mul_smul l l' z := Subtype.ext (mul_smul l l' (z : M))

/-- The action of {lean}`L` on the level is the restriction of its action on {lean}`M`. -/
@[simp]
theorem coe_smul_levelMulAction (h : σ.IsEquivariantMomentMap μ)
    (hμL : ∀ (l : L) (x : M), μ (l • x) = μ x) (l : L) (z : h.levelSubMulAction c) :
    letI := h.levelMulAction c hμL
    ((l • z : h.levelSubMulAction c) : M) = l • (z : M) :=
  (rfl)

/-- The inclusion of the level intertwines the actions of {lean}`L` on the level and on {lean}`M`.
-/
theorem coe_comp_smul_levelMulAction (h : σ.IsEquivariantMomentMap μ)
    (hμL : ∀ (l : L) (x : M), μ (l • x) = μ x) (l : L) :
    letI := h.levelMulAction c hμL
    (Subtype.val : h.levelSubMulAction c → M) ∘ (fun z ↦ l • z) =
      (fun x : M ↦ l • x) ∘ Subtype.val :=
  letI := h.levelMulAction c hμL
  funext (h.coe_smul_levelMulAction hμL l)

variable (c) in
/-- *The symmetry commutes with the stabilizer on the level.* Since {lean}`L` commutes with
{lean}`G`, its action on the level $`\mu^{-1}(c)` commutes with that of the coadjoint stabilizer
$`G_c`. -/
theorem smulCommClass_levelMulAction [SMulCommClass L G M] (h : σ.IsEquivariantMomentMap μ)
    (hμL : ∀ (l : L) (x : M), μ (l • x) = μ x) :
    letI := h.levelMulAction c hμL
    SMulCommClass L ((Lie.coadjointRepresentation ℝ I G).stabilizer c) (h.levelSubMulAction c) :=
  letI := h.levelMulAction c hμL
  ⟨fun l k z ↦ Subtype.ext (smul_comm l (k : G) (z : M))⟩

end Symmetry

section GroupSymmetry

variable {L : Type*} [Group L] [MulAction L M]

/-- *A proper symmetry preserving {lean}`μ` acts properly on the level.* If a group {lean}`L` acts
properly on {lean}`M` preserving {lean}`μ`, then it acts properly on the level $`\mu^{-1}(c)`. -/
theorem properSMul_levelMulAction [TopologicalSpace L] [ProperSMul L M]
    (h : σ.IsEquivariantMomentMap μ) (hμL : ∀ (l : L) (x : M), μ (l • x) = μ x) :
    letI := h.levelMulAction c hμL
    ProperSMul L (h.levelSubMulAction c) :=
  letI := h.levelMulAction c hμL
  Topology.IsEmbedding.subtypeVal.properSMul (h.coe_smul_levelMulAction hμL)

/-- *A free symmetry preserving {lean}`μ` acts freely on the level.* If a group {lean}`L` preserving
{lean}`μ` acts freely at every point of the level $`\mu^{-1}(c)`, then it acts freely on the level.
-/
theorem isCancelSMul_levelMulAction (h : σ.IsEquivariantMomentMap μ)
    (hμL : ∀ (l : L) (x : M), μ (l • x) = μ x)
    (hfree : ∀ x, μ x = c → MulAction.stabilizer L x = ⊥) :
    letI := h.levelMulAction c hμL
    IsCancelSMul L (h.levelSubMulAction c) :=
  letI := h.levelMulAction c hμL
  isCancelSMul_iff_stabilizer_eq_bot.2 fun z ↦ eq_bot_iff.2 fun l hl ↦ by
    rw [← hfree z (h.mem_levelSubMulAction.1 z.property)]
    exact MulAction.mem_stabilizer_iff.2 <| (h.coe_smul_levelMulAction hμL l z).symm.trans
      (congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 hl))

end GroupSymmetry

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-! ### Regularity -/

variable [T2Space M] [BoundarylessManifold I' M] [FiniteDimensional ℝ E']

/-- *Locally free points of the level are regular.* At a point {lean}`z` of the level $`\mu^{-1}(c)`
where the form is nondegenerate, the differential $`d\mu_z` is surjective exactly when the
stabilizer of {lean}`z` in the coadjoint stabilizer $`G_c` is discrete. -/
theorem differential_surjective_iff_discreteTopology_stabilizer_levelSubMulAction
    (h : σ.IsEquivariantMomentMap μ)
    {z : h.levelSubMulAction c} (hσ : (σ.bilinFormAt (z : M)).Nondegenerate) :
    Function.Surjective (h.differential (z : M)) ↔
      DiscreteTopology
        (MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) z) := by
  rw [h.discreteTopology_stabilizer_levelSubMulAction_iff,
    h.toIsMomentMap.differential_surjective_iff_discreteTopology_stabilizer hσ]

/-- *Freeness implies regularity.* If the coadjoint stabilizer $`G_c` acts freely at a point
{lean}`z` of the level $`\mu^{-1}(c)` and the form is nondegenerate at {lean}`z`, then the
differential $`d\mu_z` is surjective. So if $`G_c` acts freely on the level of a symplectic form,
then {lean}`c` is a regular value of {lean}`μ`. -/
theorem differential_surjective_of_stabilizer_levelSubMulAction_eq_bot
    (h : σ.IsEquivariantMomentMap μ)
    {z : h.levelSubMulAction c} (hσ : (σ.bilinFormAt (z : M)).Nondegenerate)
    (hz : MulAction.stabilizer ((Lie.coadjointRepresentation ℝ I G).stabilizer c) z = ⊥) :
    Function.Surjective (h.differential (z : M)) :=
  h.toIsMomentMap.differential_surjective_of_stabilizer_eq_bot hσ
    ((h.stabilizer_levelSubMulAction_eq_bot_iff z).1 hz)

/-- *A free level is a regular level.* If {lean}`G` acts freely at every point of the level
$`\mu^{-1}(c)` of a nondegenerate form, then {lean}`c` is a regular value of {lean}`μ`. -/
theorem forall_differential_surjective_of_stabilizer_eq_bot (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate) (hfree : ∀ x, μ x = c → MulAction.stabilizer G x = ⊥) :
    ∀ x, μ x = c → Function.Surjective (h.differential x) :=
  fun x hx ↦ h.toIsMomentMap.differential_surjective_of_stabilizer_eq_bot
    (hσ.nondegenerate_bilinFormAt x) (hfree x hx)

end IsEquivariantMomentMap

end SmoothTwoForm

end TauCeti
