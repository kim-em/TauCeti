/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeSpec.Equivalence
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The total space of a direct sum of vector bundles

For finite locally free sheaves $`E` and $`F` on a scheme $`X`, the geometric total space
$`\mathbb{V}(E \oplus F) = \operatorname{Spec}_X(\operatorname{Sym}(E \oplus F)^\vee)` of their
direct sum is the fibre product $`\mathbb{V}(E) \times_X \mathbb{V}(F)`, with projections the maps
of total spaces induced by the projections $`E \longleftarrow E \oplus F \longrightarrow F` (Stacks
Project, Tag 01M1, and EGA II, 1.7). On points this is the statement that a section of
$`q^*(E \oplus F)` is a pair of sections of $`q^* E` and $`q^* F`: by
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`totalSpaceHomEquiv`, these are the points of
$`\mathbb{V}(E \oplus F)`, $`\mathbb{V}(E)` and $`\mathbb{V}(F)` over a scheme
$`q : T \longrightarrow X`, and pullback of modules preserves direct sums. The direct sum is given
by any bilimit bicone of finite locally free sheaves; for the chosen biproduct $`E \boxplus F` this
gives an isomorphism $`\mathbb{V}(E \boxplus F) \cong \mathbb{V}(E) \times_X \mathbb{V}(F)` of
schemes over $`X`, natural in $`E` and $`F`
({forward (full := TauCeti.AlgebraicGeometry.totalSpaceSchemeBiprodIso)}`totalSpaceSchemeBiprodIso`).

More generally, the functor {forward_lean (ns := TauCeti.AlgebraicGeometry)}`totalSpaceScheme X`
preserves finite products
({forward (full := TauCeti.AlgebraicGeometry.preservesFiniteProducts_totalSpaceScheme)}`preservesFiniteProducts_totalSpaceScheme`);
in particular the total space of the zero bundle is $`X`. Indeed
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`totalSpaceScheme X` is the composite of
dualization, an anti-equivalence; of the inclusion into quasicoherent sheaves, which is additive; of
the symmetric algebra, a left adjoint
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`symmetricAlgebraAdjunction`); and of relative
Spec, an anti-equivalence onto affine schemes over $`X`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.totalSpaceSchemeBinaryFanIsLimit`: the total space of a direct
  sum is the product of the total spaces in schemes over $`X`;
* {forward}`TauCeti.AlgebraicGeometry.isPullback_totalSpaceScheme_map_fst_snd`: the same statement
  as a pullback square of schemes;
* {forward}`TauCeti.AlgebraicGeometry.totalSpaceSchemeBiprodIso`: the isomorphism
  $`\mathbb{V}(E \boxplus F) \cong \mathbb{V}(E) \times_X \mathbb{V}(F)` over $`X`, with naturality
  {forward (full := TauCeti.AlgebraicGeometry.totalSpaceSchemeBiprodIso_hom_naturality)}`totalSpaceSchemeBiprodIso_hom_naturality`;
* {forward}`TauCeti.AlgebraicGeometry.preservesFiniteProducts_totalSpaceScheme`: the total space
  functor preserves finite products.

## References

These use the convention $`V(F) = \operatorname{Spec}_X(\operatorname{Sym} F)`, in which the total
space of $`E` is $`V(E^\vee)`; see {name}`TauCeti.AlgebraicGeometry.totalSpaceScheme`.

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

/-- *The total space of a vector bundle preserves finite products.* In particular the total
space of a direct sum of finite locally free sheaves is the product of their total spaces in affine
schemes over {lean}`X`, and the total space of the zero bundle is {lean}`X`. -/
instance preservesFiniteProducts_totalSpaceScheme (X : Scheme.{u}) :
    PreservesFiniteProducts (totalSpaceScheme X) :=
  have : (dualFunctor (X := X)).rightOp.IsEquivalence := dualEquiv.isEquivalence_functor
  have := preservesFiniteProducts_op (toQuasicoherent X)
  have := preservesFiniteProducts_op (symmetricAlgebra X)
  inferInstanceAs (PreservesFiniteProducts (dualFunctor.rightOp ⋙
    (toQuasicoherent X).op ⋙ (symmetricAlgebra X).op ⋙ relativeSpec X))

variable {X : Scheme.{u}}

/-- *The total space of a direct sum of vector bundles is a fibre product.* For a direct sum
$`E \oplus F` of finite locally free sheaves on {lean}`X`, given by a bilimit bicone {lean}`b`, the
total space $`\mathbb{V}(E \oplus F)` is the product of $`\mathbb{V}(E)` and $`\mathbb{V}(F)` in
schemes over {lean}`X`, with projections the maps of total spaces induced by the projections
$`E \longleftarrow E \oplus F \longrightarrow F`. A pair of points of $`\mathbb{V}(E)` and
$`\mathbb{V}(F)` over $`q : T \longrightarrow X` lifts to the point of $`\mathbb{V}(E \oplus F)`
whose section of $`q^*(E \oplus F)` projects to their sections of $`q^* E` and $`q^* F`. -/
def totalSpaceSchemeBinaryFanIsLimit {E F : FiniteLocallyFreeSheaf X} {b : BinaryBicone E F}
    (hb : b.IsBilimit) :
    IsLimit (BinaryFan.mk
      ((MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map b.fst))
      ((MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map b.snd))) :=
  -- Pullback of modules along `q : T ⟶ X` is additive, so `q^* b` is a product of `𝒪_T`-modules,
  -- whose sections are the points of the total spaces over `T`.
  have hl (T : Over X) :=
    haveI := preservesBinaryBiproducts_of_preservesBiproducts
      (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X) ⋙ Scheme.Modules.pullback T.hom)
    (isBinaryBilimitOfPreserves
      (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree X) ⋙ Scheme.Modules.pullback T.hom)
      hb).isLimit
  BinaryFan.IsLimit.mk _
    (fun {T} t₁ t₂ ↦ (totalSpaceHomEquiv b.pt T).symm
      ((hl T).lift (BinaryFan.mk (totalSpaceHomEquiv E T t₁) (totalSpaceHomEquiv F T t₂))))
    (fun {T} _ _ ↦ (totalSpaceHomEquiv E T).injective <|
      (totalSpaceHomEquiv_comp_map b.fst T _).trans
        ((congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans ((hl T).fac _ ⟨.left⟩)))
    (fun {T} _ _ ↦ (totalSpaceHomEquiv F T).injective <|
      (totalSpaceHomEquiv_comp_map b.snd T _).trans
        ((congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans ((hl T).fac _ ⟨.right⟩)))
    (fun {T} t₁ t₂ m h₁ h₂ ↦ (totalSpaceHomEquiv b.pt T).eq_symm_apply.2 <|
      BinaryFan.IsLimit.hom_ext (hl T)
        (((totalSpaceHomEquiv_comp_map b.fst T m).symm.trans (congrArg _ h₁)).trans
          ((hl T).fac (BinaryFan.mk (totalSpaceHomEquiv E T t₁) (totalSpaceHomEquiv F T t₂))
            ⟨.left⟩).symm)
        (((totalSpaceHomEquiv_comp_map b.snd T m).symm.trans (congrArg _ h₂)).trans
          ((hl T).fac (BinaryFan.mk (totalSpaceHomEquiv E T t₁) (totalSpaceHomEquiv F T t₂))
            ⟨.right⟩).symm))

/-- For a direct sum $`E \oplus F` of finite locally free sheaves on {lean}`X`, given by a bilimit
bicone {lean}`b`, the square of schemes formed by $`\mathbb{V}(E \oplus F)`, $`\mathbb{V}(E)`,
$`\mathbb{V}(F)` and {lean}`X` is a pullback square:
$`\mathbb{V}(E \oplus F) \cong \mathbb{V}(E) \times_X \mathbb{V}(F)`. -/
theorem isPullback_totalSpaceScheme_map_fst_snd {E F : FiniteLocallyFreeSheaf X}
    {b : BinaryBicone E F} (hb : b.IsBilimit) :
    IsPullback ((totalSpaceScheme X).map b.fst).left ((totalSpaceScheme X).map b.snd).left
      ((totalSpaceScheme X).obj E).hom ((totalSpaceScheme X).obj F).hom :=
  Over.isPullback_of_binaryFan_isLimit _ (totalSpaceSchemeBinaryFanIsLimit hb)

variable (E F : FiniteLocallyFreeSheaf X)

/-- *The total space of a direct sum of vector bundles.* The total space $`\mathbb{V}(E \boxplus F)`
of the biproduct of finite locally free sheaves {lean}`E` and {lean}`F` is isomorphic over {lean}`X`
to the fibre product $`\mathbb{V}(E) \times_X \mathbb{V}(F)`, the cartesian product in schemes over
{lean}`X`. Its components are the maps of total spaces induced by the projections
$`E \longleftarrow E \boxplus F \longrightarrow F` ({forward}`totalSpaceSchemeBiprodIso_hom`). -/
def totalSpaceSchemeBiprodIso :
    (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj (E ⊞ F)) ≅
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E) ⊗
        (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj F) :=
  (totalSpaceSchemeBinaryFanIsLimit (BinaryBiproduct.isBilimit E F)).conePointUniqueUpToIso
    (tensorProductIsBinaryProduct _ _)

/-- The isomorphism $`\mathbb{V}(E \boxplus F) \cong \mathbb{V}(E) \times_X \mathbb{V}(F)` is the
pair of maps of total spaces induced by the projections
$`E \longleftarrow E \boxplus F \longrightarrow F`. -/
@[simp]
lemma totalSpaceSchemeBiprodIso_hom :
    (totalSpaceSchemeBiprodIso E F).hom =
      lift ((MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map biprod.fst))
        ((MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map biprod.snd)) := by
  refine hom_ext _ _ ?_ ?_
  · rw [lift_fst]
    exact (totalSpaceSchemeBinaryFanIsLimit _).conePointUniqueUpToIso_hom_comp _ ⟨.left⟩
  · rw [lift_snd]
    exact (totalSpaceSchemeBinaryFanIsLimit _).conePointUniqueUpToIso_hom_comp _ ⟨.right⟩

/-- The inverse of $`\mathbb{V}(E \boxplus F) \cong \mathbb{V}(E) \times_X \mathbb{V}(F)` followed
by the map of total spaces induced by the first projection {lean}`E ⊞ F ⟶ E` is the first projection
of the fibre product. Not a {tactic}`simp` lemma: {tactic}`simp` unfolds the map of total spaces by
{name}`totalSpaceScheme_map`. -/
@[reassoc]
lemma totalSpaceSchemeBiprodIso_inv_comp_map_fst :
    (totalSpaceSchemeBiprodIso E F).inv ≫
        (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map biprod.fst) =
      fst _ _ := by
  rw [Iso.inv_comp_eq, totalSpaceSchemeBiprodIso_hom, lift_fst]

/-- The inverse of $`\mathbb{V}(E \boxplus F) \cong \mathbb{V}(E) \times_X \mathbb{V}(F)` followed
by the map of total spaces induced by the second projection {lean}`E ⊞ F ⟶ F` is the second
projection of the fibre product. Not a {tactic}`simp` lemma: {tactic}`simp` unfolds the map of total
spaces by {name}`totalSpaceScheme_map`. -/
@[reassoc]
lemma totalSpaceSchemeBiprodIso_inv_comp_map_snd :
    (totalSpaceSchemeBiprodIso E F).inv ≫
        (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map biprod.snd) =
      snd _ _ := by
  rw [Iso.inv_comp_eq, totalSpaceSchemeBiprodIso_hom, lift_snd]

variable {E F} in
/-- *Naturality of $`\mathbb{V}(E \boxplus F) \cong \mathbb{V}(E) \times_X \mathbb{V}(F)`.* For
morphisms $`a : E \longrightarrow E'` and $`c : F \longrightarrow F'` of finite locally free
sheaves, the map of total spaces induced by $`a \boxplus c` corresponds to the product of the maps
of total spaces induced by {lean}`a` and {lean}`c`.
-/
@[reassoc]
lemma totalSpaceSchemeBiprodIso_hom_naturality {E' F' : FiniteLocallyFreeSheaf X} (a : E ⟶ E')
    (c : F ⟶ F') :
    (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (biprod.map a c)) ≫
        (totalSpaceSchemeBiprodIso E' F').hom =
      (totalSpaceSchemeBiprodIso E F).hom ≫
        ((MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map a) ⊗ₘ
          (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map c)) := by
  refine hom_ext _ _ ?_ ?_ <;>
    simp only [Category.assoc, totalSpaceSchemeBiprodIso_hom, lift_fst, lift_snd, tensorHom_fst,
      tensorHom_snd, lift_fst_assoc, lift_snd_assoc, ← Functor.map_comp, biprod.map_fst,
      biprod.map_snd]

end

end TauCeti.AlgebraicGeometry
