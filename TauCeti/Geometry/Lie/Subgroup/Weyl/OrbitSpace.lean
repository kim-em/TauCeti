/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.OrbitSpace
public import TauCeti.Geometry.Lie.Adjoint.Representation.OrbitSpace
public import TauCeti.Geometry.Lie.Subgroup.Weyl.AdjointOrbit
public import TauCeti.RepresentationTheory.InvariantForm
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.LinearAlgebra.SesquilinearForm.Separating
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Homeomorph.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjoint and coadjoint orbit spaces of a compact Lie group

Let $`T` be a maximal torus of a compact Lie group $`G`, with Lie algebra
$`\mathfrak{t} \subseteq \mathfrak{g}`, and let $`W = N(T) / T` be its Weyl group, acting on
$`\mathfrak{t}` by the adjoint action ({name}`Subgroup.weylAdjointRepresentation`). This file
identifies the space of adjoint orbits $`\mathfrak{g} / \operatorname{Ad} G` with the orbit space
$`\mathfrak{t} / W`, as topological spaces. The orbit spaces are the quotients by
{name}`Representation.orbitRel` of the adjoint representation of $`G` on $`\mathfrak{g}` and of the
Weyl representation on $`\mathfrak{t}`, with the quotient topologies.

The inclusion $`\mathfrak{t} \to \mathfrak{g}` induces a map
$`\mathfrak{t} / W \to \mathfrak{g} / \operatorname{Ad} G`. It is surjective because every adjoint
orbit meets $`\mathfrak{t}`
({name}`TauCeti.Lie.IsMaximalTorus.exists_Ad_mem_lieSubalgebraOfSubgroup`), and injective because
two elements of $`\mathfrak{t}` in one adjoint orbit are related by the Weyl group
({name}`TauCeti.Lie.IsMaximalTorus.exists_weylAdjointRepresentation_eq_iff`). Neither space need be
compact, so a continuous bijection between them need not be a homeomorphism. Instead, the map
$`\mathfrak{t} \to \mathfrak{g} / \operatorname{Ad} G` is proper: $`\mathfrak{t}` is a closed
subspace of $`\mathfrak{g}`, and the orbit map of the compact group $`G` is proper
({name}`Representation.isProperMap_orbitRel_mk`). The induced bijection
$`\mathfrak{t} / W \to \mathfrak{g} / \operatorname{Ad} G` is then continuous and closed, hence a
homeomorphism. The adjoint orbit space is Hausdorff
({name}`TauCeti.Lie.t2Space_quotient_orbitRel_continuousAdjointRepresentation`).

No connectedness of $`G` is needed. The restriction of the proper map
$`\mathfrak{t} \to \mathfrak{g} / \operatorname{Ad} G` to a closed subset of $`\mathfrak{t}` meeting
every Weyl orbit exactly once is again proper and is bijective onto
$`\mathfrak{g} / \operatorname{Ad} G`. When $`G` is connected, a closed Weyl chamber is such a
subset; this is how adjoint orbits are parametrized by a chamber.

The coadjoint orbit space $`\mathfrak{g}^* / \operatorname{Ad}^* G`, the orbit space of the
coadjoint representation on the real dual $`\mathfrak{g}^*` ({name}`Module.Dual`) of the tangent
Lie algebra, is identified with $`\mathfrak{t} / W` in the same way, once $`\mathfrak{t}` is
placed in $`\mathfrak{g}^*` by a form. Let $`B` be a form on $`\mathfrak{g}` invariant under the
adjoint action with trivial left radical, such as an invariant inner product
({name}`TauCeti.Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant`). The injective
linear map $`\mathfrak{t} \to \mathfrak{g}^*`, $`X \mapsto B (X, \cdot)`, intertwines the adjoint
action with the coadjoint action: $`\operatorname{Ad}^*_g(B(X)) = B(\operatorname{Ad}_g(X))`. So
every coadjoint orbit meets its image, because every adjoint orbit meets $`\mathfrak{t}` and $`B` is
onto $`\mathfrak{g}^*` in finite dimension
({forward}`TauCeti.Lie.IsMaximalTorus.exists_coadjointRepresentation_apply_eq`), and two covectors
$`B (X, \cdot)`, $`B (Y, \cdot)` with $`X, Y \in \mathfrak{t}` are in one coadjoint orbit exactly
when $`X` and $`Y` are in one Weyl orbit
({forward}`TauCeti.Lie.IsMaximalTorus.orbitRel_coadjointRepresentation_iff`). With the module
topology on $`\mathfrak{g}^*`, the map $`\mathfrak{t} \to \mathfrak{g}^* / \operatorname{Ad}^* G` is
proper, as an injective linear map out of a finite-dimensional space followed by the orbit map of a
compact group, so the induced bijection
$`\mathfrak{t} / W \to \mathfrak{g}^* / \operatorname{Ad}^* G` is a homeomorphism. Here
$`\mathfrak{t}` consists of left-invariant derivations, and is placed in $`\mathfrak{g}` by
evaluation at the identity ({name}`leftInvariantDerivationLieEquivGroupLieAlgebra`).

## Main results

* {forward}`TauCeti.Lie.IsMaximalTorus.orbitRel_weylAdjointRepresentation_iff`: two elements of
  $`\mathfrak{t}` are in one Weyl orbit exactly when they are in one adjoint orbit.
* {forward}`TauCeti.Lie.IsMaximalTorus.isProperMap_orbitRel_mk_coe`: the map
  $`\mathfrak{t} \to \mathfrak{g} / \operatorname{Ad} G` is proper.
* {forward}`TauCeti.Lie.IsMaximalTorus.weylOrbitHomeomorph`: the homeomorphism
  $`\mathfrak{t} / W \simeq_{t} \mathfrak{g} / \operatorname{Ad} G`.
* {forward}`TauCeti.Lie.IsMaximalTorus.exists_coadjointRepresentation_apply_eq`: every coadjoint
  orbit meets the image of $`\mathfrak{t}` under an invariant form.
* {forward}`TauCeti.Lie.IsMaximalTorus.orbitRel_coadjointRepresentation_iff`: two covectors
  $`B (X, \cdot)` and $`B (Y, \cdot)` with $`X, Y \in \mathfrak{t}` are in one coadjoint orbit
  exactly when $`X` and $`Y` are in one Weyl orbit.
* {forward}`TauCeti.Lie.isProperMap_orbitRel_mk_coadjointRepresentation`: the map
  $`\mathfrak{t} \to \mathfrak{g}^* / \operatorname{Ad}^* G` is proper.
* {forward}`TauCeti.Lie.IsMaximalTorus.weylCoadjointOrbitHomeomorph`: the homeomorphism
  $`\mathfrak{t} / W \simeq_{t} \mathfrak{g}^* / \operatorname{Ad}^* G`.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter IV.
-/

public section

noncomputable section

namespace TauCeti.Lie

open Topology
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### The adjoint orbit space -/

section Compact

variable [CompactSpace G]

variable {T : Subgroup G} [IsMulCommutative T]

/-- *Weyl orbits are the traces of adjoint orbits on a torus Lie algebra.* Two elements of the
Lie algebra of a maximal torus {lean}`T` of a compact Lie group are in one orbit of the Weyl group
$`N(T) / T` exactly when they are in one adjoint orbit of {lean}`G`. -/
theorem IsMaximalTorus.orbitRel_weylAdjointRepresentation_iff (hT : IsMaximalTorus T)
    (X Y : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    (T.weylAdjointRepresentation (I := I)).orbitRel X Y ↔
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.orbitRel
        (X : LeftInvariantDerivation I G) Y := by
  simp only [Representation.orbitRel_apply, ContRepresentation.toRepresentation_apply,
    continuousAdjointRepresentation_apply]
  exact hT.exists_weylAdjointRepresentation_eq_iff Y X

omit [IsMulCommutative T] in
/-- *The map from a torus Lie algebra to the adjoint orbit space is proper.* For a maximal torus
{lean}`T` of a compact Lie group {lean}`G`, the map
$`\mathfrak{t} \to \mathfrak{g} / \operatorname{Ad} G` sending $`X` to its adjoint orbit is proper.
-/
theorem IsMaximalTorus.isProperMap_orbitRel_mk_coe (hT : IsMaximalTorus T) :
    IsProperMap fun X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule ↦
      Quotient.mk (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.orbitRel
        (X : LeftInvariantDerivation I G) :=
  (Representation.isProperMap_orbitRel_mk _ continuous_continuousAdjointRepresentation_apply).comp
    (isClosed_lieSubalgebraOfSubgroup hT.isTorus.isClosed).isClosedEmbedding_subtypeVal.isProperMap

/-- *The adjoint orbit space of a compact Lie group is the quotient of a torus Lie algebra by the
Weyl group.* For a maximal torus {lean}`T` of a compact Lie group {lean}`G`, the inclusion of its
Lie algebra $`\mathfrak{t}` into $`\mathfrak{g}` induces a homeomorphism
$`\mathfrak{t} / W \simeq_{t} \mathfrak{g} / \operatorname{Ad} G` from the orbit space of the Weyl
group $`W = N(T) / T` onto the adjoint orbit space. -/
def IsMaximalTorus.weylOrbitHomeomorph (hT : IsMaximalTorus T) :
    Quotient (T.weylAdjointRepresentation (I := I)).orbitRel ≃ₜ
      Quotient (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.orbitRel :=
  have hp := hT.isProperMap_orbitRel_mk_coe
  have hsurj : Function.Surjective fun X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule ↦
      Quotient.mk (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.orbitRel
        (X : LeftInvariantDerivation I G) := fun y ↦ by
    induction y using Quotient.inductionOn with | h X => ?_
    obtain ⟨g, hg⟩ := hT.exists_Ad_mem_lieSubalgebraOfSubgroup X
    refine ⟨⟨Ad (I := I) g X, hg⟩,
      Quotient.sound' ((Representation.orbitRel_apply _).mpr ⟨g, ?_⟩)⟩
    simp
  (Homeomorph.Quotient.congrRight fun X Y ↦
      (hT.orbitRel_weylAdjointRepresentation_iff X Y).trans Quotient.eq.symm).trans
    ((hp.isClosedMap.isQuotientMap hp.continuous hsurj).homeomorph (f := ⟨_, hp.continuous⟩))

/-- The homeomorphism {name}`IsMaximalTorus.weylOrbitHomeomorph` sends the Weyl orbit of
$`X \in \mathfrak{t}` to the adjoint orbit of {lean}`X`. -/
@[simp]
theorem IsMaximalTorus.weylOrbitHomeomorph_mk (hT : IsMaximalTorus T)
    (X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    hT.weylOrbitHomeomorph (Quotient.mk _ X) =
      Quotient.mk (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.orbitRel
        (X : LeftInvariantDerivation I G) := by
  simp only [weylOrbitHomeomorph, Homeomorph.trans_apply, Homeomorph.Quotient.congrRight_mk,
    Topology.IsQuotientMap.homeomorph_apply (f := ⟨_, _⟩), ContinuousMap.coe_mk, Setoid.kerLift_mk]

end Compact

/-! ### The coadjoint orbit space -/

section Coadjoint

local instance instFiniteDimensionalLeftInvariantDerivationCoadjoint :
    FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

/-- Evaluation at the identity, the Lie algebra isomorphism from left-invariant derivations to the
tangent Lie algebra `𝔤` on which the coadjoint representation is defined. -/
local notation "evalOne" => leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
  (BoundarylessManifold.isInteriorPoint (x := (1 : G)))

variable {T : Subgroup G} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

omit [T2Space G] in
private theorem injective_apply_evalOne (hB' : LinearMap.SeparatingLeft B) :
    Function.Injective fun X : LeftInvariantDerivation I G ↦ B (evalOne X) :=
  hB'.injective.comp (evalOne).injective

/-- The linear map $`\mathfrak{t} \to \mathfrak{g}^*`, $`X \mapsto B (X(1), \cdot)`, sending an
element of the Lie algebra of {lean}`T` to its covector for the form {lean}`B`. -/
private def torusCovector (T : Subgroup G) (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) :
    (lieSubalgebraOfSubgroup (I := I) T).toSubmodule →ₗ[ℝ] Module.Dual ℝ (GroupLieAlgebra I G) :=
  B ∘ₗ (evalOne).toLinearEquiv.toLinearMap ∘ₗ
    (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.subtype

private theorem torusCovector_apply (X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    torusCovector T B X = B (evalOne (X : LeftInvariantDerivation I G)) :=
  rfl

variable [CompactSpace G]

/-- *Every coadjoint orbit meets a torus Lie algebra.* Let {lean}`B` be an invariant form with
trivial left radical on the Lie algebra $`\mathfrak{g}` of a compact Lie group, and {lean}`T` a
maximal torus with Lie algebra $`\mathfrak{t}`. Then every covector $`\nu \in \mathfrak{g}^*` is
carried by the coadjoint action to the covector $`B (X, \cdot)` of some $`X \in \mathfrak{t}`. -/
theorem IsMaximalTorus.exists_coadjointRepresentation_apply_eq (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hB' : LinearMap.SeparatingLeft B) (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    ∃ g : G, ∃ X ∈ lieSubalgebraOfSubgroup (I := I) T,
      coadjointRepresentation ℝ I G g ν = B (evalOne X) := by
  -- In finite dimension, a form with trivial left radical identifies `𝔤` with `𝔤*`.
  obtain ⟨Z, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := GroupLieAlgebra I G)).symm).mp
    hB'.injective ν
  obtain ⟨X, rfl⟩ := (evalOne).surjective Z
  obtain ⟨g, hg⟩ := hT.exists_Ad_mem_lieSubalgebraOfSubgroup X
  exact ⟨g, _, hg, (Representation.orbitMap_mk _ _ g).symm.trans
    (orbitMap_coadjointRepresentation_bilinForm_mk hB X g)⟩

variable [IsMulCommutative T]

/-- *Coadjoint orbits through a torus Lie algebra are Weyl orbits.* Let {lean}`B` be an invariant
form with trivial left radical on the Lie algebra $`\mathfrak{g}` of a compact Lie group, and
{lean}`T` a maximal torus with Lie algebra $`\mathfrak{t}`. Two elements $`X, Y \in \mathfrak{t}`
are in one orbit of the Weyl group $`N(T) / T` exactly when their covectors $`B (X, \cdot)` and
$`B (Y, \cdot)` are in one coadjoint orbit. -/
theorem IsMaximalTorus.orbitRel_coadjointRepresentation_iff (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hB' : LinearMap.SeparatingLeft B) (X Y : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    (coadjointRepresentation ℝ I G).orbitRel (B (evalOne (X : LeftInvariantDerivation I G)))
        (B (evalOne (Y : LeftInvariantDerivation I G))) ↔
      (T.weylAdjointRepresentation (I := I)).orbitRel X Y := by
  rw [hT.orbitRel_weylAdjointRepresentation_iff, Representation.orbitRel_apply,
    Representation.orbitRel_apply]
  refine exists_congr fun g ↦ ?_
  rw [← Representation.orbitMap_mk, orbitMap_coadjointRepresentation_bilinForm_mk hB,
    ContRepresentation.toRepresentation_apply,
    continuousAdjointRepresentation_apply]
  exact (injective_apply_evalOne hB').eq_iff

variable [TopologicalSpace (Module.Dual ℝ (GroupLieAlgebra I G))]
  [IsModuleTopology ℝ (Module.Dual ℝ (GroupLieAlgebra I G))]

omit [IsMulCommutative T] in
/-- *The map from a subgroup Lie algebra to the coadjoint orbit space is proper.* For a subgroup
{lean}`T` of a compact Lie group with Lie algebra $`\mathfrak{t}`, and a form {lean}`B` with trivial
left radical on the Lie algebra $`\mathfrak{g}`, the map
$`\mathfrak{t} \to \mathfrak{g}^* / \operatorname{Ad}^* G` sending $`X` to the coadjoint orbit of
$`B (X, \cdot)` is proper, for the module topology on $`\mathfrak{g}^*`. -/
theorem isProperMap_orbitRel_mk_coadjointRepresentation (hB' : LinearMap.SeparatingLeft B) :
    IsProperMap fun X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule ↦
      Quotient.mk (coadjointRepresentation ℝ I G).orbitRel
        (B (evalOne (X : LeftInvariantDerivation I G))) := by
  have := IsModuleTopology.isTopologicalAddGroup ℝ (Module.Dual ℝ (GroupLieAlgebra I G))
  have := ModuleTopology.t2Space (Module.finBasis ℝ (Module.Dual ℝ (GroupLieAlgebra I G)))
  -- An injective linear map out of the finite-dimensional space `𝔱` is a closed embedding.
  have hφ : IsClosedEmbedding (torusCovector (I := I) T B) :=
    LinearMap.isClosedEmbedding_of_injective <| LinearMap.ker_eq_bot.mpr fun X Y hXY ↦
      Subtype.val_injective <| injective_apply_evalOne hB' <| by
        rwa [torusCovector_apply, torusCovector_apply] at hXY
  simpa only [Function.comp_def, torusCovector_apply] using
    (Representation.isProperMap_orbitRel_mk _ continuous_coadjointRepresentation_apply).comp
      hφ.isProperMap

/-- *The coadjoint orbit space of a compact Lie group is the quotient of a torus Lie algebra by the
Weyl group.* Let {lean}`T` be a maximal torus of a compact Lie group {lean}`G`, with Lie algebra
$`\mathfrak{t}`, and {lean}`B` an invariant form with trivial left radical on the Lie algebra
$`\mathfrak{g}`, such as an invariant inner product
({name}`TauCeti.Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant`). Then
$`X \mapsto B (X, \cdot)` induces a homeomorphism
$`\mathfrak{t} / W \simeq_{t} \mathfrak{g}^* / \operatorname{Ad}^* G` from the orbit space of the
Weyl group $`W = N(T) / T` onto the coadjoint orbit space, for the module topology on
$`\mathfrak{g}^*`. -/
def IsMaximalTorus.weylCoadjointOrbitHomeomorph (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hB' : LinearMap.SeparatingLeft B) :
    Quotient (T.weylAdjointRepresentation (I := I)).orbitRel ≃ₜ
      Quotient (coadjointRepresentation ℝ I G).orbitRel :=
  have hp := isProperMap_orbitRel_mk_coadjointRepresentation (T := T) hB'
  have hsurj : Function.Surjective fun X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule ↦
      Quotient.mk (coadjointRepresentation ℝ I G).orbitRel
        (B (evalOne (X : LeftInvariantDerivation I G))) := fun y ↦ by
    induction y using Quotient.inductionOn with | h ν => ?_
    obtain ⟨g, X, hX, hgX⟩ := hT.exists_coadjointRepresentation_apply_eq hB hB' ν
    refine ⟨⟨X, hX⟩, ?_⟩
    dsimp only
    rw [← hgX, Representation.orbitRel_mk_apply]
  (Homeomorph.Quotient.congrRight fun X Y ↦
      (hT.orbitRel_coadjointRepresentation_iff hB hB' X Y).symm.trans Quotient.eq.symm).trans
    ((hp.isClosedMap.isQuotientMap hp.continuous hsurj).homeomorph (f := ⟨_, hp.continuous⟩))

/-- The homeomorphism {name}`IsMaximalTorus.weylCoadjointOrbitHomeomorph` sends the Weyl orbit of
$`X \in \mathfrak{t}` to the coadjoint orbit of $`B (X, \cdot)`. -/
@[simp]
theorem IsMaximalTorus.weylCoadjointOrbitHomeomorph_mk (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hB' : LinearMap.SeparatingLeft B) (X : (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) :
    hT.weylCoadjointOrbitHomeomorph hB hB' (Quotient.mk _ X) =
      Quotient.mk (coadjointRepresentation ℝ I G).orbitRel
        (B (evalOne (X : LeftInvariantDerivation I G))) := by
  simp only [weylCoadjointOrbitHomeomorph, Homeomorph.trans_apply,
    Homeomorph.Quotient.congrRight_mk, Topology.IsQuotientMap.homeomorph_apply (f := ⟨_, _⟩),
    ContinuousMap.coe_mk, Setoid.kerLift_mk]

end Coadjoint

end TauCeti.Lie
