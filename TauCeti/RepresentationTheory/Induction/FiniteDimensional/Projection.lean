/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Induction.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# The projection formula on finite-dimensional representations

For a finite-index subgroup $`S \le G` over a field $`k`, this file specializes the projection
formula {name}`TauCeti.indProjection` of {module}`TauCeti.RepresentationTheory.Induction.Projection`
to finite-dimensional representations, as

$`\operatorname{Ind}_S^G(A \otimes \operatorname{Res}_S^G B) \cong (\operatorname{Ind}_S^G A) \otimes B`
in {name}`FDRep` $`k` $`G`.

The forgetful functor {name}`CategoryTheory.forget₂` from {name}`FDRep` $`k` $`G` to {name}`Rep`
$`k` $`G` is fully faithful, so the isomorphism is obtained as the preimage of its {name}`Rep` $`k`
$`G` counterpart, conjugated by the comparison {name}`TauCeti.indFDRepForgetIso` between the small
carrier chosen by {name}`TauCeti.indFDRep` and Mathlib's.

## Main definitions

* {forward}`TauCeti.indFDRepProjection`: the projection formula in {name}`FDRep` $`k` $`G` for a
  finite-index subgroup.

## Main statements

* {forward}`TauCeti.forget₂_map_indFDRepProjection_hom`: what {forward}`TauCeti.indFDRepProjection`
  is, read through the forgetful functor.

## Implementation notes

The subgroup has finite index because that is what keeps an induced representation
finite-dimensional. The ambient group is confined to the universe of $`k` by the proof route
through the {name}`Rep`-level {name}`TauCeti.indProjection`, not by the statement:
{name}`FDRep` $`k` $`G` is monoidal for $`G` in any universe, so both sides
of the isomorphism elaborate with $`G` free.
Lifting the restriction would mean rebuilding the isomorphism at the universe-polymorphic
{name}`Representation.Equiv` level, which needs a tensor-congruence for {name}`Representation.Equiv`
that the library does not have.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u

variable {k G : Type u} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]

/-- *The projection formula on finite-dimensional representations*,
$`\operatorname{Ind}_S^G(A \otimes \operatorname{Res}_S^G B) \cong (\operatorname{Ind}_S^G A) \otimes B`
in {lean}`FDRep k G`.

On isomorphism classes this becomes the statement that induction is a homomorphism of modules over
the representation ring,
{name (scope := "TauCeti.RepresentationTheory.RepresentationRing.Induction")}`TauCeti.repRingInd_mul_repRingRes`.
-/
noncomputable def indFDRepProjection (A : FDRep k S) (B : FDRep k G) :
    indFDRep (A ⊗ (Action.res (FGModuleCat k) S.subtype).obj B) ≅ indFDRep A ⊗ B :=
  (forget₂ (FDRep k G) (Rep k G)).preimageIso
    ((indFDRepForgetIso _).trans
      ((indProjection S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A)
          ((forget₂ (FDRep k G) (Rep k G)).obj B)).trans
        (((indFDRepForgetIso A).symm ⊗ᵢ Iso.refl ((forget₂ (FDRep k G) (Rep k G)).obj B)).trans
          -- The closing `eqToIso` only renames the tensor product of the forgotten objects. The
          -- two are definitionally equal, but the unifier does not find that equality on its own:
          -- an `Iso.refl` in this position exhausts the heartbeat budget in `whnf`.
          (eqToIso (FDRep.forget₂_obj_tensor (indFDRep A) B).symm))))

/-- Read through the fully faithful {lean}`forget₂ (FDRep k G) (Rep k G)`, the forward direction of
{name}`TauCeti.indFDRepProjection` is the {name}`Rep`-level projection formula conjugated by the
small-carrier comparisons {name}`TauCeti.indFDRepForgetIso`. -/
theorem forget₂_map_indFDRepProjection_hom (A : FDRep k S) (B : FDRep k G) :
    (forget₂ (FDRep k G) (Rep k G)).map (indFDRepProjection A B).hom =
      (indFDRepForgetIso (A ⊗ (Action.res (FGModuleCat k) S.subtype).obj B)).hom ≫
        (indProjection S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A)
            ((forget₂ (FDRep k G) (Rep k G)).obj B)).hom ≫
          (((indFDRepForgetIso A).symm ⊗ᵢ
              Iso.refl ((forget₂ (FDRep k G) (Rep k G)).obj B)).hom ≫
            eqToHom (FDRep.forget₂_obj_tensor (indFDRep A) B).symm) :=
  (forget₂ (FDRep k G) (Rep k G)).map_preimage _

end TauCeti
