/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative spectrum of the symmetric algebra of a direct sum

For quasicoherent sheaves $`F` and $`G` on a scheme $`X`, the linear scheme
$`\mathbb{V}(F \oplus G) = \operatorname{Spec}_X (\operatorname{Sym} (F \oplus G))` is the fibre
product $`\mathbb{V}(F) \times_X \mathbb{V}(G)`, with projections the relative spectra of the
symmetric algebras of the inclusions $`F \longrightarrow F \oplus G \longleftarrow G` (Stacks
Project, Tag 01M1, and EGA II, 1.7). On points this is the statement that a module map
$`F \oplus G \longrightarrow q_* \mathcal{O}_T` is the same as a pair of module maps
$`F \longrightarrow q_* \mathcal{O}_T` and $`G \longrightarrow q_* \mathcal{O}_T`: by the universal
property {forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativeSpecSymmetricAlgebraHomEquiv`,
these are the points of $`\mathbb{V}(F \oplus G)`, $`\mathbb{V}(F)` and $`\mathbb{V}(G)` over a
scheme $`q : T \longrightarrow X`. The direct sum is given by any bilimit bicone in the category of
quasicoherent sheaves, for instance the chosen biproduct $`F \boxplus G`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraBinaryFanIsLimit`:
  $`\operatorname{Spec}_X (\operatorname{Sym} (F \oplus G))` is the product of
  $`\operatorname{Spec}_X(\operatorname{Sym} F)` and $`\operatorname{Spec}_X(\operatorname{Sym} G)`
  in schemes over $`X`;
* {forward}`TauCeti.AlgebraicGeometry.isPullback_relativeSpec_map_symmetricAlgebra_map_inl_inr`: the
  same statement as a pullback square of schemes.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} {F G : QuasicoherentSheaf X} {b : BinaryBicone F G}

/-- *The relative spectrum of the symmetric algebra of a direct sum is a fibre product.* For a
direct sum $`F \oplus G` of quasicoherent sheaves on {lean}`X`, given by a bilimit bicone {lean}`b`,
$`\operatorname{Spec}_X (\operatorname{Sym} (F \oplus G))` is the product of
$`\operatorname{Spec}_X(\operatorname{Sym} F)` and $`\operatorname{Spec}_X(\operatorname{Sym} G)` in
schemes over {lean}`X`, with projections the relative spectra of the symmetric algebras of the
inclusions $`F \longrightarrow F \oplus G \longleftarrow G`. A pair of points of
$`\operatorname{Spec}_X(\operatorname{Sym} F)` and $`\operatorname{Spec}_X(\operatorname{Sym} G)`
over $`T` lifts to the point of $`\operatorname{Spec}_X (\operatorname{Sym} (F \oplus G))` whose
module map $`F \oplus G \longrightarrow q_* \mathcal{O}_T` restricts to their module maps on
{lean}`F` and {lean}`G`. -/
def relativeSpecSymmetricAlgebraBinaryFanIsLimit (hb : b.IsBilimit) :
    IsLimit (BinaryFan.mk
      ((MorphismProperty.Over.forget _ _ X).map
        ((relativeSpec X).map ((symmetricAlgebra X).map b.inl).op))
      ((MorphismProperty.Over.forget _ _ X).map
        ((relativeSpec X).map ((symmetricAlgebra X).map b.inr).op))) :=
  -- The inclusion of quasicoherent sheaves into all `𝒪_X`-modules is additive, so `b` is also a
  -- coproduct of `𝒪_X`-modules, which are the targets of the universal property of `Sym`.
  haveI := preservesBinaryBiproducts_of_preservesBiproducts
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf))
  have hc := (isBinaryBilimitOfPreserves
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf)) hb).isColimit
  BinaryFan.IsLimit.mk _
    (fun {T} t₁ t₂ ↦ (relativeSpecSymmetricAlgebraHomEquiv b.pt T).symm
      (hc.desc (BinaryCofan.mk (relativeSpecSymmetricAlgebraHomEquiv F T t₁)
        (relativeSpecSymmetricAlgebraHomEquiv G T t₂))))
    (fun {T} _ _ ↦ (relativeSpecSymmetricAlgebraHomEquiv F T).injective <|
      (relativeSpecSymmetricAlgebraHomEquiv_comp_relativeSpec_map b.inl T _).trans
        ((congrArg (b.inl.hom ≫ ·) (Equiv.apply_symm_apply _ _)).trans (hc.fac _ ⟨.left⟩)))
    (fun {T} _ _ ↦ (relativeSpecSymmetricAlgebraHomEquiv G T).injective <|
      (relativeSpecSymmetricAlgebraHomEquiv_comp_relativeSpec_map b.inr T _).trans
        ((congrArg (b.inr.hom ≫ ·) (Equiv.apply_symm_apply _ _)).trans (hc.fac _ ⟨.right⟩)))
    (fun {T} t₁ t₂ m h₁ h₂ ↦ (relativeSpecSymmetricAlgebraHomEquiv b.pt T).eq_symm_apply.2 <|
      BinaryCofan.IsColimit.hom_ext hc
        (((relativeSpecSymmetricAlgebraHomEquiv_comp_relativeSpec_map b.inl T m).symm.trans
            (congrArg _ h₁)).trans
          (hc.fac (BinaryCofan.mk (relativeSpecSymmetricAlgebraHomEquiv F T t₁)
            (relativeSpecSymmetricAlgebraHomEquiv G T t₂)) ⟨.left⟩).symm)
        (((relativeSpecSymmetricAlgebraHomEquiv_comp_relativeSpec_map b.inr T m).symm.trans
            (congrArg _ h₂)).trans
          (hc.fac (BinaryCofan.mk (relativeSpecSymmetricAlgebraHomEquiv F T t₁)
            (relativeSpecSymmetricAlgebraHomEquiv G T t₂)) ⟨.right⟩).symm))

/-- For a direct sum $`F \oplus G` of quasicoherent sheaves on {lean}`X`, given by a bilimit bicone
{lean}`b`, the square of schemes formed by
$`\operatorname{Spec}_X (\operatorname{Sym} (F \oplus G))`,
$`\operatorname{Spec}_X(\operatorname{Sym} F)`, $`\operatorname{Spec}_X(\operatorname{Sym} G)` and
{lean}`X` is a pullback square:
$`\operatorname{Spec}_X (\operatorname{Sym} (F \oplus G)) \cong \operatorname{Spec}_X(\operatorname{Sym} F) \times_X \operatorname{Spec}_X(\operatorname{Sym} G)`.
-/
theorem isPullback_relativeSpec_map_symmetricAlgebra_map_inl_inr (hb : b.IsBilimit) :
    IsPullback ((relativeSpec X).map ((symmetricAlgebra X).map b.inl).op).left
      ((relativeSpec X).map ((symmetricAlgebra X).map b.inr).op).left
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))).hom
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj G))).hom :=
  Over.isPullback_of_binaryFan_isLimit _ (relativeSpecSymmetricAlgebraBinaryFanIsLimit hb)

end

end TauCeti.AlgebraicGeometry
