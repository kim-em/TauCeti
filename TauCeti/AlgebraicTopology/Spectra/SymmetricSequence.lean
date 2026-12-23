/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.CategoryTheory.WithTerminal.Cone
public import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Closed
public import TauCeti.CategoryTheory.FiniteBijection.Shuffle
public import TauCeti.CategoryTheory.Monoidal.DayConvolution.Braided
public import TauCeti.CategoryTheory.Monoidal.DayConvolution.Closed
public import TauCeti.CategoryTheory.Monoidal.DayConvolution.Colimits
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric sequences of pointed simplicial sets

A symmetric sequence of pointed simplicial sets is a functor $`X` from the finite-bijection groupoid
to pointed simplicial sets: a sequence of pointed simplicial sets $`X_n`, the value at the standard
finite set {forward_lean}`Fin n`, with a based action of the symmetric group $`\Sigma_n` on each.

Symmetric sequences carry the Day convolution product along the block sum of finite sets. Its
$`n`-th level is the left Kan extension
$`(X \otimes Y)_n = \operatorname{colim}_{\operatorname{Fin}(p) \sqcup \operatorname{Fin}(q) \simeq \operatorname{Fin}(n)} X_p \wedge Y_q`,
which Hovey, Shipley and Smith write as the wedge
$`\bigvee_{p+q=n} (\Sigma_n)_+ \wedge_{\Sigma_p \times \Sigma_q} (X_p \wedge Y_q)` of induced
representations. This wedge formula is
{name (full := CategoryTheory.MonoidalCategory.DayFunctor.isColimitShuffleCofan)}`DayFunctor.isColimitShuffleCofan`:
the level $`(X \otimes Y)_n` is the wedge over the subsets $`S` of {forward_lean}`Fin n` of
$`X_{\#S} \wedge Y_{\#S^c}`, included along the shuffles of $`S`, which represent the cosets
$`\Sigma_n / (\Sigma_p \times \Sigma_q)`. We define
{forward (full := TauCeti.SymmetricSequence)}`SymmetricSequence` as Mathlib's type synonym
$`\operatorname{FiniteBijection} \circledast\!\Rightarrow \operatorname{PointedSSet}` carrying the
Day convolution monoidal structure, and check that the hypotheses of Mathlib's construction hold:

* pointed simplicial sets have all small colimits, as an undercategory of simplicial sets, so
  the Day convolution and its unit exist as pointwise left Kan extensions;
* the smash product of pointed simplicial sets is closed and symmetric, so smashing with a fixed
  pointed simplicial set on either side preserves colimits.

As the block sum on finite sets and the smash product are symmetric, Day convolution makes symmetric
sequences a symmetric monoidal category. Its unit is the zero sphere $`S^0` in level zero and the
point in every positive level: the instance
{name (full := CategoryTheory.MonoidalCategory.DayFunctor.isIso_ν)}`DayFunctor.isIso_ν` identifies
level zero with $`S^0`, and
{forward (full := TauCeti.SymmetricSequence.isInitialUnitObj)}`SymmetricSequence.isInitialUnitObj`
shows that each positive level, which receives no bijection from {lean}`Fin 0`, is initial, that is,
isomorphic to the one-point pointed simplicial set.

Pointed simplicial sets are complete and closed, so this symmetric monoidal structure is closed: the
internal hom of symmetric sequences has levels
$`\operatorname{Hom}(X, Y)_n = \int_k \operatorname{Map}_*(X_k, Y_{k+n})`, the end over the
finite-bijection groupoid. Hovey, Shipley and Smith write it as the product
$`\prod_k \operatorname{Map}_{\Sigma_k}(X_k, Y_{k+n})` of equivariant mapping spaces; that
identification is not formalized here.

Symmetric spectra are the modules over the commutative monoid of spheres in this symmetric monoidal
category. Limits and colimits of symmetric sequences are computed levelwise, using the equivalence
{name (full := CategoryTheory.MonoidalCategory.DayFunctor.equiv)}`DayFunctor.equiv` with the
underlying functor category. Day convolution preserves colimits separately in each variable.

## Main definitions

* {forward (full := TauCeti.SymmetricSequence)}`SymmetricSequence`: symmetric sequences of pointed
  simplicial sets, with the Day convolution product.
* The symmetric monoidal structure on
  {forward (full := TauCeti.SymmetricSequence)}`SymmetricSequence`, the instance
  {name (full := CategoryTheory.MonoidalCategory.DayFunctor.symmetricCategory)}`DayFunctor.symmetricCategory`,
  and its closed structure, the instance
  {name (full := CategoryTheory.MonoidalCategory.DayFunctor.monoidalClosed)}`DayFunctor.monoidalClosed`.

## Main statements

* {forward (full := TauCeti.SymmetricSequence.isInitialUnitObj)}`SymmetricSequence.isInitialUnitObj`:
  the unit symmetric sequence is initial in every positive level.

## References

* M. Hovey, B. Shipley and J. Smith, _Symmetric spectra_, J. Amer. Math. Soc. 13 (2000),
  Section 2.1.
-/

public section

universe v w u

open CategoryTheory MonoidalCategory Limits

namespace TauCeti

open scoped DayFunctor

/-- Symmetric sequences of pointed simplicial sets: functors from the finite-bijection groupoid
to pointed simplicial sets, with the Day convolution product along the block sum. -/
abbrev SymmetricSequence := FiniteBijection ⊛⥤ PointedSSet.{u}

/-- Limits of symmetric sequences are the limits of their underlying functors. -/
noncomputable instance SymmetricSequence.hasLimitsOfShape (J : Type w) [Category.{v} J]
    [HasLimitsOfShape J PointedSSet.{u}] : HasLimitsOfShape J SymmetricSequence.{u} :=
  Adjunction.hasLimitsOfShape_of_equivalence
    (DayFunctor.equiv FiniteBijection PointedSSet.{u}).functor

/-- Symmetric sequences of small pointed simplicial sets have all small limits. -/
noncomputable instance SymmetricSequence.hasLimits : HasLimits SymmetricSequence.{u} where
  has_limits_of_shape := inferInstance

/-- Colimits of symmetric sequences are the colimits of their underlying functors. -/
noncomputable instance SymmetricSequence.hasColimitsOfShape (J : Type w) [Category.{v} J]
    [HasColimitsOfShape J PointedSSet.{u}] : HasColimitsOfShape J SymmetricSequence.{u} :=
  Adjunction.hasColimitsOfShape_of_equivalence
    (DayFunctor.equiv FiniteBijection PointedSSet.{u}).functor

/-- Symmetric sequences have all colimits small in the universe of their simplices. -/
noncomputable instance SymmetricSequence.hasColimits : HasColimits SymmetricSequence.{u} where
  has_colimits_of_shape := inferInstance

/-- Day convolution with a fixed symmetric sequence preserves levelwise colimits. -/
instance SymmetricSequence.preservesColimitsOfShape_tensorLeft
    (J : Type w) [Category.{v} J] [HasColimitsOfShape J PointedSSet.{u}]
    (X : SymmetricSequence.{u}) : PreservesColimitsOfShape J (tensorLeft X) := by
  have : PreservesColimitsOfShape J
      (LawfulDayConvolutionMonoidalCategoryStruct.ι
        FiniteBijection PointedSSet.{u} SymmetricSequence.{u}) :=
    inferInstanceAs (PreservesColimitsOfShape J
      (DayFunctor.equiv FiniteBijection PointedSSet.{u}).functor)
  have : ReflectsColimitsOfShape J
      (LawfulDayConvolutionMonoidalCategoryStruct.ι
        FiniteBijection PointedSSet.{u} SymmetricSequence.{u}) :=
    inferInstanceAs (ReflectsColimitsOfShape J
      (DayFunctor.equiv FiniteBijection PointedSSet.{u}).functor)
  exact LawfulDayConvolutionMonoidalCategoryStruct.preservesColimitsOfShape_tensorLeft
    FiniteBijection PointedSSet.{u} SymmetricSequence.{u} X

/-- Day convolution preserves all colimits small in the simplex universe. -/
instance SymmetricSequence.preservesColimits_tensorLeft (X : SymmetricSequence.{u}) :
    PreservesColimits (tensorLeft X) where
  preservesColimitsOfShape := inferInstance

/-- Day convolution with a fixed symmetric sequence on the right also preserves colimits small in
the simplex universe, by the braiding. -/
instance SymmetricSequence.preservesColimits_tensorRight (X : SymmetricSequence.{u}) :
    PreservesColimits (tensorRight X) where
  preservesColimitsOfShape := { preservesColimit := inferInstance }

/- Day convolution makes symmetric sequences of pointed simplicial sets a symmetric monoidal
category, through the instance `DayFunctor.symmetricCategory`. -/
noncomputable example : SymmetricCategory SymmetricSequence.{u} := inferInstance

/- The wedge formula `DayFunctor.isColimitShuffleCofan` applies to symmetric sequences. -/
noncomputable example (X Y : SymmetricSequence.{u}) (n : FiniteBijection) :=
  DayFunctor.isColimitShuffleCofan X Y n

/- The Day convolution of symmetric sequences is closed, through the instance
`DayFunctor.monoidalClosed`, with the internal hom `DayFunctor.internalHom`. -/
noncomputable example : MonoidalClosed SymmetricSequence.{u} := inferInstance

/-- The unit symmetric sequence is initial, the point, in every positive level $`n + 1`: no
bijection reaches {lean}`Fin (n + 1)` from {lean}`Fin 0`. -/
noncomputable def SymmetricSequence.isInitialUnitObj (n : ℕ) :
    Limits.IsInitial ((𝟙_ SymmetricSequence.{u}).functor.obj (FiniteBijection.mk (n + 1))) :=
  letI := LawfulDayConvolutionMonoidalCategoryStruct.convolutionUnit
    FiniteBijection PointedSSet.{u} SymmetricSequence.{u}
  DayFunctor.ι_obj (𝟙_ SymmetricSequence.{u}) ▸ Functor.isInitialDayConvolutionUnitObj _

end TauCeti
