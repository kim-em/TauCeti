/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient.QuotientCovering.Tensor
public import TauCeti.AlgebraicTopology.LocalCoefficient.UniversalCover
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Character.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting a local system by the orientation character

Let $`E \to B` be a real vector bundle of rank $`\operatorname{card} \iota` over a path-connected,
locally path-connected, semilocally simply connected space $`B` with a basepoint $`b`, and let $`k`
be a commutative ring. The orientation character $`w_1 \colon \pi_1(B, b) \to \mathbb{Z}^\times`, a
monoid homomorphism, of $`E` ({name}`TauCeti.VectorBundleOrientationCover.orientationCharacter`),
read in $`k^x`, gives the rank-one representation $`k_{w_1}` of $`\pi_1(B, b)` on $`k`. This file
identifies the local systems that $`k_{w_1}` and its tensor products produce on $`B` through the
universal cover ({name}`IsQuotientCoveringMap.associatedLocalSystem` for
{name}`TauCeti.UniversalCover.projTopHom`):

* $`L_{k_{w_1}} \cong o(E)`
  ({forward}`TauCeti.VectorBundleOrientationCover.associatedLocalSystemOrientationCharacterIso`),
  since the monodromy representation of the orientation local system $`o(E)` at $`b` is $`k_{w_1}`,
  by evaluation at an orientation $`o` of the fibre $`E_b`
  ({name}`TauCeti.VectorBundleOrientationCover.monodromySignLocalSystemIso`): transport around a
  loop $`g` multiplies by $`w_1(g)`.
* For every local system $`L` on $`B`, with monodromy representation $`D_L` on $`L_b`,

  $`L_{D_L \otimes k_{w_1}} \cong L \otimes o(E)`

  ({forward}`TauCeti.VectorBundleOrientationCover.associatedLocalSystemTensorOrientationCharacterIso`),
  naturally in $`L`
  ({forward (full := TauCeti.VectorBundleOrientationCover.associatedLocalSystemTensorOrientationCharacterIso_hom_naturality)}`associatedLocalSystemTensorOrientationCharacterIso_hom_naturality`).
  This combines the identification $`L_{D_L} \cong L`
  ({name}`TauCeti.UniversalCover.associatedLocalSystemMonodromyIso`) with the tensor law
  $`L_{A \otimes A'} \cong L_A \otimes L_{A'}`
  ({name}`IsQuotientCoveringMap.associatedLocalSystemTensorIso`).

The equivariant descent of the Thom isomorphism along a cover of the base that lifts to the
orientation double cover equivariantly for a character $`\rho`
({name (scope := "TauCeti.Topology.VectorBundle.Thom.EquivariantCap")}`TauCeti.quotientTwistedHomologyThomIso`)
has as its target the homology of the base with coefficients in $`L_{D \otimes k_{\rho}}`. For the
universal cover, $`\rho = w_1` and $`D = D_L`, the last isomorphism identifies these coefficients
with $`L \otimes o(E)`, the coefficients of the Thom isomorphism
$`H_{q + r}(E, E_0; \pi^*L) \cong H_q(B; L \otimes o(E))` with arbitrary local coefficients; that
Thom isomorphism is proved in
{module -checked}`TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.UniversalCover`
({name (scope := "TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.UniversalCover")}`TauCeti.VectorBundleOrientationCover.nonempty_twistedHomology_thomPair_iso_twistedHomology`).
No orientation of $`E` and no hypothesis on $`2` in $`k` is needed. The identifications involving
$`o(E)` depend on the chosen orientation $`o` of $`E_b`: the opposite orientation changes them by
the sign $`-1`.

Representations and their associated local systems need the fundamental group, the space and the
ring in one universe, so the base, the fibres and the ring lie in a common universe here.

## Main definitions

* {forward}`TauCeti.VectorBundleOrientationCover.associatedLocalSystemOrientationCharacterIso`:
  $`L_{k_{w_1}} \cong o(E)`.
* {forward}`TauCeti.VectorBundleOrientationCover.associatedLocalSystemTensorOrientationCharacterIso`:
  $`L_{D_L \otimes k_{w_1}} \cong L \otimes o(E)`.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §12 (the orientation double cover and twisted coefficients).
* E. H. Spanier, _Algebraic Topology_, McGraw-Hill (1966), Chapter 5, Section 7 (the Thom
  isomorphism with local coefficients).
* A. Hatcher, _Algebraic Topology_, Cambridge University Press (2002), Section 3.H (local
  coefficient systems and modules over the group ring of $`\pi_1`).
-/

public section

noncomputable section

open Bundle CategoryTheory Module MonoidalCategory

namespace TauCeti.VectorBundleOrientationCover

universe u

variable {B : Type u} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type u} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F)
  (k : Type u) [CommRing k]

/-! ### The orientation local system through the universal cover -/

variable [LocallyPathConnectedSpace B] [PathConnectedSpace B] [SemilocallySimplyConnectedSpace B]

/-- *The orientation local system is associated to the orientation character.* Through the universal
cover of {lean}`B`, the local system associated to the rank-one representation $`k_{w_1}` of
$`\pi_1(B, b)` given by the orientation character is the orientation local system $`o(E)`. The
isomorphism depends on the orientation {lean}`o` of $`E_b`: it is the identification of every local
system with the one associated to its monodromy
({name}`TauCeti.UniversalCover.associatedLocalSystemMonodromyIso`), after
{name}`monodromySignLocalSystemIso`. -/
def associatedLocalSystemOrientationCharacterIso {b : B} (o : Orientation ℝ (E b) ι) :
    (UniversalCover.isQuotientCoveringMap_projTopHom (X := TopCat.of B) b).associatedLocalSystem k
        (Rep.of (Representation.ofLinearCharacter
          ((Units.map (Int.castRingHom k).toMonoidHom).comp (orientationCharacter F E hι b)))) ≅
      signLocalSystem F E k hι :=
  ((UniversalCover.isQuotientCoveringMap_projTopHom (X := TopCat.of B) b
      ).associatedLocalSystemFunctor k).mapIso (monodromySignLocalSystemIso hι k o).symm ≪≫
    UniversalCover.associatedLocalSystemMonodromyIso (X := TopCat.of B) b k
      (signLocalSystem F E k hι)

/-- In the coordinates of a sheet {lean}`e` of the universal cover, a path class from {lean}`b`, the
isomorphism $`L_{k_{w_1}} \cong o(E)` is the identity of {lean}`k`, read on $`o(E)` by transport
back along {lean}`e` followed by evaluation at the chosen orientation {lean}`o`. -/
@[reassoc]
theorem associatedLocalSystemOrientationCharacterIso_hom_app_comp {b : B}
    (o : Orientation ℝ (E b) ι) {x : FundamentalGroupoid (TopCat.of B)}
    (e : UniversalCover.projTopHom (X := TopCat.of B) b ⁻¹' {x.as}) :
    (associatedLocalSystemOrientationCharacterIso hι k o).hom.app x ≫
        (UniversalCover.sheetCoordinates k (signLocalSystem F E k hι) e).hom ≫
          ModuleCat.ofHom (signLocalSystemFiberEquiv hι o).toLinearMap =
      ((UniversalCover.isQuotientCoveringMap_projTopHom (X := TopCat.of B) b
        ).associatedLocalSystemFiberIso k _ e).hom := by
  rw [associatedLocalSystemOrientationCharacterIso, Iso.trans_hom, NatTrans.comp_app,
    Category.assoc, UniversalCover.associatedLocalSystemMonodromyIso_hom_app_comp_assoc,
    Functor.mapIso_hom, Iso.symm_hom, IsQuotientCoveringMap.associatedLocalSystemFunctor_map,
    IsQuotientCoveringMap.associatedLocalSystemFiberIso_hom_naturality_assoc]
  conv_rhs =>
    rw [← Category.comp_id (IsQuotientCoveringMap.associatedLocalSystemFiberIso _ _ _ e).hom]
  congr 1
  -- The inverse of `monodromySignLocalSystemIso` is the inverse of evaluation at `o`.
  ext
  exact (congrArg (signLocalSystemFiberEquiv hι o)
    (monodromySignLocalSystemIso_inv_apply hι k o 1)).trans
      ((signLocalSystemFiberEquiv hι o).apply_symm_apply 1)

/-! ### Twisting by the orientation character -/

/-- *Twisting by the orientation character tensors with the orientation local system.* For a local
system {lean}`L` on {lean}`B` with monodromy representation $`D_L` on $`L_b`, the local system
associated through the universal cover to $`D_L \otimes k_{w_1}`, the monodromy of {lean}`L` twisted
by the orientation character, is $`L \otimes o(E)`. This is the tensor law of associated local
systems ({name}`IsQuotientCoveringMap.associatedLocalSystemTensorIso`) followed by
$`L_{D_L} \cong L` ({name}`TauCeti.UniversalCover.associatedLocalSystemMonodromyIso`) and
$`L_{k_{w_1}} \cong o(E)` ({name}`associatedLocalSystemOrientationCharacterIso`). -/
def associatedLocalSystemTensorOrientationCharacterIso {b : B} (o : Orientation ℝ (E b) ι)
    (L : LocalCoefficientSystem.{u, u, u} k (TopCat.of B)) :
    (UniversalCover.isQuotientCoveringMap_projTopHom (X := TopCat.of B) b).associatedLocalSystem k
        ((LocalCoefficientSystem.monodromyFunctor k (TopCat.of B) b).obj L ⊗
          Rep.of (Representation.ofLinearCharacter
            ((Units.map (Int.castRingHom k).toMonoidHom).comp (orientationCharacter F E hι b)))) ≅
      L ⊗ signLocalSystem F E k hι :=
  (UniversalCover.isQuotientCoveringMap_projTopHom (X := TopCat.of B) b
      ).associatedLocalSystemTensorIso k _ _ ≪≫
    (UniversalCover.associatedLocalSystemMonodromyIso (X := TopCat.of B) b k L ⊗ᵢ
      associatedLocalSystemOrientationCharacterIso hι k o)

/-- The isomorphism $`L_{D_L \otimes k_{w_1}} \cong L \otimes o(E)` is the tensor law of associated
local systems followed by the identifications of both factors. -/
theorem associatedLocalSystemTensorOrientationCharacterIso_hom {b : B}
    (o : Orientation ℝ (E b) ι) (L : LocalCoefficientSystem.{u, u, u} k (TopCat.of B)) :
    (associatedLocalSystemTensorOrientationCharacterIso hι k o L).hom =
      ((UniversalCover.isQuotientCoveringMap_projTopHom (X := TopCat.of B) b
        ).associatedLocalSystemTensorIso k _ _).hom ≫
        ((UniversalCover.associatedLocalSystemMonodromyIso (X := TopCat.of B) b k L).hom ⊗ₘ
          (associatedLocalSystemOrientationCharacterIso hι k o).hom) :=
  (rfl)

/-- The isomorphism $`L_{D_L \otimes k_{w_1}} \cong L \otimes o(E)` is natural in the local system
{lean}`L`. -/
@[reassoc]
theorem associatedLocalSystemTensorOrientationCharacterIso_hom_naturality {b : B}
    (o : Orientation ℝ (E b) ι) {L L' : LocalCoefficientSystem.{u, u, u} k (TopCat.of B)}
    (η : L ⟶ L') :
    (UniversalCover.isQuotientCoveringMap_projTopHom (X := TopCat.of B) b).associatedLocalSystemMap
        k ((LocalCoefficientSystem.monodromyFunctor k (TopCat.of B) b).map η ▷ _) ≫
      (associatedLocalSystemTensorOrientationCharacterIso hι k o L').hom =
    (associatedLocalSystemTensorOrientationCharacterIso hι k o L).hom ≫
      (η ▷ signLocalSystem F E k hι) := by
  rw [associatedLocalSystemTensorOrientationCharacterIso_hom,
    associatedLocalSystemTensorOrientationCharacterIso_hom, ← tensorHom_id, ← tensorHom_id,
    IsQuotientCoveringMap.associatedLocalSystemTensorIso_hom_naturality_assoc,
    IsQuotientCoveringMap.associatedLocalSystemMap_id, tensorHom_comp_tensorHom, Category.assoc,
    tensorHom_comp_tensorHom, UniversalCover.associatedLocalSystemMonodromyIso_hom_naturality,
    Category.id_comp, Category.comp_id]

end TauCeti.VectorBundleOrientationCover
