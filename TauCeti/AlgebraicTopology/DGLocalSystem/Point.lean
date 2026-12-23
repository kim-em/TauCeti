/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.MonoidHomotopy
public import TauCeti.Topology.PathSpace.Moore.DurationScaling
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Augmentation
import scripts.DocRoles

set_option doc.verso true

/-!
# The loop chain algebra and the DG local systems of a point

The Moore loop space $`\Omega(pt)` of a point is not a point: a Moore loop of a point is determined
by its duration, and the duration is a homeomorphism $`\Omega(pt) \simeq_{t} [0, \infty)`
({name}`TauCeti.MooreLoopSpace.lengthHomeomorph`) under which concatenation of loops is addition of
durations. So the DG algebra $`C^\square_*(\Omega(pt); R)` over which DG local systems on a point
are modules is the DG algebra of cubical chains of the additive monoid $`[0, \infty)`, written
multiplicatively as $`\operatorname{Multiplicative}(\mathbb{R}_{\ge 0})`:

* for every space $`X` and $`x \in X`, the chains on the constant loops are a retract of the loop
  chains, $`C_*(\operatorname{length}) \circ C_*(\operatorname{const}) = \operatorname{id}`
  ({forward}`TauCeti.cubicalChainDGAlgHom_lengthHom_comp_constOfLengthHom`);
* when $`X` is a point, the two are inverse isomorphisms of DG algebras
  ({forward}`TauCeti.cubicalChainDGAlgHom_constOfLengthHom_comp_lengthHom`,
  {forward}`TauCeti.bijective_cubicalChainDGAlgHom_lengthHom`), compatible with the augmentations as
  every morphism induced by a continuous monoid homomorphism is
  ({name}`TauCeti.cubicalChainAugmentation_comp_dgAlgHom`).

The augmentation $`C_*(\Omega_x X; R) \to R` is a quasi-isomorphism whenever $`\Omega_x X` is
contractible ({forward}`TauCeti.bijective_cohomologyMap_loopChainAugmentation`). Since $`\Omega(pt)`
is contractible
({name (scope := "TauCeti.Topology.PathSpace.Moore.Homotopy")}`TauCeti.MooreLoopSpace.contractibleSpace_of_subsingleton`),
the loop chains of a point are the ground ring up to quasi-isomorphism, $`C_*(\Omega(pt)) \simeq R`,
although they are not $`R` itself.

The DG local systems on a point are therefore the chain complexes, up to quasi-isomorphism: scaling
durations, $`(t, \gamma) \mapsto \operatorname{const}_{t L(\gamma)}`, contracts $`\Omega(pt)`
through monoid endomorphisms ({name}`TauCeti.MooreLoopSpace.durationScaling`), so derived
restriction along the augmentation is an equivalence from the derived category of DG modules over
$`R` to that of DG local systems on a point, with inverse the derived restriction along the unit
({forward}`TauCeti.loopChainAugmentationDerivedEquivalence`, an instance of
{name}`TauCeti.MonoidHomotopy.augmentationDerivedEquivalence`).

## Main definitions

* {forward}`TauCeti.loopChainAugmentationDerivedEquivalence`: the derived category of DG local
  systems on a point is that of DG modules over $`R`.

## Main results

* {forward}`TauCeti.bijective_cubicalChainDGAlgHom_lengthHom`:
  $`C^\square_*(\Omega(pt); R) \cong C^\square_*([0, \infty); R)` as DG algebras, through the
  duration of loops.
* {forward}`TauCeti.bijective_cohomologyMap_loopChainAugmentation`: the augmentation of the loop
  chains is a quasi-isomorphism when the loop space is contractible, in particular for a point.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2.
* J. C. Moore, *Le théorème de Freudenthal, la suite exacte de James et l'invariant de Hopf
  généralisé*, Séminaire Henri Cartan 7 (1954–1955), exposé 22.
-/

public section

open scoped NNReal

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] (x : X) (R : Type*) [CommRing R]

open MooreLoopSpace

/-- *The chains on the constant loops are a retract of the loop chains*: pushing chains of
$`[0, \infty)` forward to the constant loops of these durations and back along the duration is the
identity of $`C^\square_*([0, \infty); R)`. -/
theorem cubicalChainDGAlgHom_lengthHom_comp_constOfLengthHom :
    (cubicalChainDGAlgHom R (lengthHom x)).comp (cubicalChainDGAlgHom R (constOfLengthHom x)) =
      DGAlgHom.id (cubicalChain_isDGAlgebra (Multiplicative ℝ≥0) R) := by
  rw [← cubicalChainDGAlgHom_comp, lengthHom_comp_constOfLengthHom, cubicalChainDGAlgHom_id]

/-- *The loop chains of a point are the chains on the constant loops*: when {lean}`X` is a point,
pushing loop chains forward along the duration and back to the constant loops is the identity of
$`C^\square_*(\Omega_x X; R)`. -/
theorem cubicalChainDGAlgHom_constOfLengthHom_comp_lengthHom [Subsingleton X] :
    (cubicalChainDGAlgHom R (constOfLengthHom x)).comp (cubicalChainDGAlgHom R (lengthHom x)) =
      DGAlgHom.id (loopChain_isDGAlgebra X x R) := by
  rw [← cubicalChainDGAlgHom_comp, constOfLengthHom_comp_lengthHom, cubicalChainDGAlgHom_id]

/-- *$`C^\square_*(\Omega(pt); R) \cong C^\square_*([0, \infty); R)`*: when {lean}`X` is a point,
the DG algebra morphism induced by the duration of Moore loops, from the loop chains to the chains
of the half-line under addition of durations, is bijective. Its inverse is induced by the constant
loops ({name}`TauCeti.cubicalChainDGAlgHom_constOfLengthHom_comp_lengthHom`). -/
theorem bijective_cubicalChainDGAlgHom_lengthHom [Subsingleton X] :
    Function.Bijective (cubicalChainDGAlgHom R (lengthHom x)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨cubicalChainDGAlgHom R (constOfLengthHom x),
    fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [← DGAlgHom.comp_apply, cubicalChainDGAlgHom_constOfLengthHom_comp_lengthHom,
      DGAlgHom.id_apply]
  · rw [← DGAlgHom.comp_apply, cubicalChainDGAlgHom_lengthHom_comp_constOfLengthHom,
      DGAlgHom.id_apply]

/-- *The loop chains of a contractible loop space are quasi-isomorphic to the ground ring*: when the
Moore loop space $`\Omega_x X` is contractible, the augmentation $`C_*(\Omega_x X; R) \to R` induces
a bijection on cohomology. This applies to a point, whose Moore loop space is contractible
({name (scope := "TauCeti.Topology.PathSpace.Moore.Homotopy")}`TauCeti.MooreLoopSpace.contractibleSpace_of_subsingleton`).
-/
theorem bijective_cohomologyMap_loopChainAugmentation [ContractibleSpace (MooreLoopSpace X x)] :
    Function.Bijective (loopChainAugmentation X x R).cohomologyMap := by
  rw [loopChainAugmentation_def]
  exact bijective_cohomologyMap_cubicalChainAugmentation

section DerivedEquivalence

universe u w uM

variable {X : Type u} [TopologicalSpace X] [Subsingleton X] (x : X) (R : Type w) [CommRing R]

/-- *The DG local systems on a point are the chain complexes*: derived restriction along the
augmentation $`C_*(\Omega(pt); R) \to R` is an equivalence from the derived category of DG modules
over {lean}`R` to the derived category of DG local systems on a point, with inverse the derived
restriction along the unit $`R \to C_*(\Omega(pt); R)`. The Moore loop space of a point is the
half-line $`[0, \infty)` of durations, contracted through monoid endomorphisms by scaling
({name}`TauCeti.MooreLoopSpace.durationScaling`). -/
noncomputable def loopChainAugmentationDerivedEquivalence :
    DGRightModuleCat.DerivedCategory.{w, w, max u w uM} (isDGAlgebra_trivialGrading R) ≌
      DGRightModuleCat.DerivedCategory.{w, max u w, max u w uM} (loopChain_isDGAlgebra X x R) :=
  MonoidHomotopy.augmentationDerivedEquivalence.{u, w, uM} R (MooreLoopSpace.durationScaling x)

/-- The functor of {name}`TauCeti.loopChainAugmentationDerivedEquivalence` is derived restriction
along the augmentation of the loop chains. -/
@[simp]
theorem loopChainAugmentationDerivedEquivalence_functor :
    (loopChainAugmentationDerivedEquivalence.{u, w, uM} x R).functor =
      DGRightModuleCat.DerivedCategory.restrictScalars (loopChainAugmentation X x R) := by
  rw [loopChainAugmentationDerivedEquivalence,
    MonoidHomotopy.augmentationDerivedEquivalence_functor, loopChainAugmentation_def]

/-- The inverse of {name}`TauCeti.loopChainAugmentationDerivedEquivalence` is derived restriction
along the unit of the loop chains. -/
@[simp]
theorem loopChainAugmentationDerivedEquivalence_inverse :
    (loopChainAugmentationDerivedEquivalence.{u, w, uM} x R).inverse =
      DGRightModuleCat.DerivedCategory.restrictScalars (loopChain_isDGAlgebra X x R).unitHom := by
  rw [loopChainAugmentationDerivedEquivalence,
    MonoidHomotopy.augmentationDerivedEquivalence_inverse]

end DerivedEquivalence

end TauCeti
