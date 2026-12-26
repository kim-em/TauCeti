/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.Res
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius reciprocity through coinvariants for smooth parabolic induction

Let $`G` be a topological group (with separately continuous multiplication), $`B \le G` a subgroup,
$`N \triangleleft B` a normal subgroup, $`X` (of type {name}`TauCeti.SmoothRep` over $`A` and $`G`)
a smooth representation of $`G` over a commutative ring $`A`, and
$`Y : \operatorname{SmoothRep}(A, B)` a smooth representation of $`B` on which $`N` acts trivially.

Composing the universal property of $`N`-coinvariants ({name}`Rep.toCoinvariantsHomEquiv`) with
Frobenius reciprocity for smooth induction ({name}`TauCeti.SmoothRep.resIndHomEquiv`) identifies
$`G`-equivariant maps $`X \longrightarrow \operatorname{Ind}_B^G Y` with $`B`-equivariant maps from
the $`N`-coinvariants $`(X|_B)_N` to $`Y`:

* Forward: $`f : (X|_B)_N \longrightarrow Y` corresponds to
  $`x \mapsto (g \mapsto f(\operatorname{pr}_N(X(g, x))))`.
* Inverse: $`F : X \longrightarrow \operatorname{Ind}_B^G Y` corresponds to $`pr_N x \mapsto F x 1`.

When $`Z` (of type {name}`TauCeti.SmoothRep` over $`A` and $`B / N`) is a smooth representation of
the quotient $`B / N` (a Levi factor of a parabolic subgroup $`B = M N`), inflating $`Z` along the
continuous quotient homomorphism from $`B` to $`B / N` yields a smooth $`B`-representation, and
composing {name}`Rep.quotientToCoinvariantsHomEquiv` with {name}`TauCeti.SmoothRep.resIndHomEquiv`
identifies $`B / N`-equivariant maps $`(X|_B)_N \longrightarrow Z` with $`G`-equivariant maps
$`X \longrightarrow \operatorname{Ind}_B^G(\operatorname{Inf}_{B / N}^B Z)`.

## Main definitions

* {forward}`TauCeti.SmoothRep.toCoinvariantsIndHomEquiv`: the bijection
  $`((X|_B)_N \longrightarrow Y) \simeq (X \longrightarrow \operatorname{Ind}_B^G Y)`.
* {forward}`TauCeti.SmoothRep.quotientToCoinvariantsIndHomEquiv`: the bijection between
  $`(X|_B)_N \longrightarrow Z` and
  $`X \longrightarrow \operatorname{Ind}_B^G(\operatorname{Inf}_{B / N}^B Z)`.

## Main results

* {forward}`TauCeti.SmoothRep.toCoinvariantsIndHomEquiv_apply_hom_hom_apply_val_val`,
  {forward}`TauCeti.SmoothRep.toCoinvariantsIndHomEquiv_symm_apply_hom_mk`: pointwise evaluation of
  {forward (full := TauCeti.SmoothRep.toCoinvariantsIndHomEquiv)}`toCoinvariantsIndHomEquiv` and its
  inverse.
* {forward}`TauCeti.SmoothRep.toCoinvariantsIndHomEquiv_comp`,
  {forward}`TauCeti.SmoothRep.toCoinvariantsIndHomEquiv_symm_comp`: naturality of
  {forward (full := TauCeti.SmoothRep.toCoinvariantsIndHomEquiv)}`toCoinvariantsIndHomEquiv` in $`Y`
  and $`X`.
* {forward}`TauCeti.SmoothRep.quotientToCoinvariantsIndHomEquiv_apply_hom_hom_apply_val_val`,
  {forward}`TauCeti.SmoothRep.quotientToCoinvariantsIndHomEquiv_symm_apply_hom_mk`: pointwise
  evaluation of
  {forward (full := TauCeti.SmoothRep.quotientToCoinvariantsIndHomEquiv)}`quotientToCoinvariantsIndHomEquiv`
  and its inverse.
* {forward}`TauCeti.SmoothRep.quotientToCoinvariantsIndHomEquiv_comp`,
  {forward}`TauCeti.SmoothRep.quotientToCoinvariantsIndHomEquiv_symm_comp`: naturality of
  {forward (full := TauCeti.SmoothRep.quotientToCoinvariantsIndHomEquiv)}`quotientToCoinvariantsIndHomEquiv`
  in $`Z` and $`X`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of $`p`-adic reductive
  groups* (unpublished notes, 1995), §2.4 and §3.2.
* C. Bushnell and G. Henniart, _The Local Langlands Conjecture for GL(2)_, Grundlehren der
  mathematischen Wissenschaften *335*, Springer (2006), §2.4 and §9.1.
-/

public section

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe u v w

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {B : Subgroup G}

/-- *Frobenius reciprocity through coinvariants for smooth induction.* For a subgroup $`B \le G`, a
normal subgroup $`N \triangleleft B`, a smooth representation {lean}`X` of {lean}`G`, and a smooth
representation {lean}`Y` of {lean}`B` on which {lean}`N` acts trivially, {lean}`B`-equivariant maps
from the {lean}`N`-coinvariants $`(X|_B)_N` to {lean}`Y` correspond bijectively to
{lean}`G`-equivariant maps $`X \longrightarrow \operatorname{Ind}_B^G Y`, sending $`f` to
$`x \mapsto (g \mapsto f(\operatorname{pr}_N(X(g, x))))` and $`F` to $`pr_N x \mapsto F x 1`. -/
noncomputable def toCoinvariantsIndHomEquiv (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A B}
    [Representation.IsTrivial (Y.obj.ρ.comp N.subtype)] :
    ((Rep.res B.subtype X.obj).toCoinvariants N ⟶ Y.obj) ≃ (X ⟶ (indFunctor A B).obj Y) :=
  (Rep.toCoinvariantsHomEquiv N).trans (resIndHomEquiv X Y)

/-- Forward direction of {name}`toCoinvariantsIndHomEquiv`: $`f : (X|_B)_N \longrightarrow Y` maps
to $`x \mapsto (g \mapsto f(\operatorname{pr}_N(X(g, x))))`. -/
@[simp]
theorem toCoinvariantsIndHomEquiv_apply_hom_hom_apply_val_val (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A B}
    [Representation.IsTrivial (Y.obj.ρ.comp N.subtype)]
    (f : (Rep.res B.subtype X.obj).toCoinvariants N ⟶ Y.obj) (x : X.obj) (g : G) :
    ((toCoinvariantsIndHomEquiv N f).hom.hom x).val.val g =
      f.hom (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ g x)) :=
  (resIndHomEquiv_apply_hom_hom_apply_val_val
    (Rep.toCoinvariantsHomEquiv N f) x g).trans
    (Rep.toCoinvariantsHomEquiv_apply_hom_apply N f (X.obj.ρ g x))

/-- Inverse direction of {name}`toCoinvariantsIndHomEquiv`:
$`F : X \longrightarrow \operatorname{Ind}_B^G Y` maps to $`pr_N x \mapsto F x 1`. -/
@[simp]
theorem toCoinvariantsIndHomEquiv_symm_apply_hom_mk (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A B}
    [Representation.IsTrivial (Y.obj.ρ.comp N.subtype)]
    (F : X ⟶ (indFunctor A B).obj Y) (x : X.obj) :
    ((toCoinvariantsIndHomEquiv N).symm F).hom
        (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) x) =
      (F.hom.hom x).val.val 1 := by
  rw [toCoinvariantsIndHomEquiv, Equiv.symm_trans_apply,
    Rep.toCoinvariantsHomEquiv_symm_apply_hom_mk, resIndHomEquiv_symm_apply_hom_apply]

/-- Naturality of {name}`toCoinvariantsIndHomEquiv` in the target representation {lean}`Y` of
{lean}`B`. -/
theorem toCoinvariantsIndHomEquiv_comp (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Y Y' : SmoothRep.{max v w} A B}
    [Representation.IsTrivial (Y.obj.ρ.comp N.subtype)]
    [Representation.IsTrivial (Y'.obj.ρ.comp N.subtype)]
    (f : (Rep.res B.subtype X.obj).toCoinvariants N ⟶ Y.obj) (g : Y ⟶ Y') :
    toCoinvariantsIndHomEquiv N (f ≫ g.hom) =
      toCoinvariantsIndHomEquiv N f ≫ (indFunctor A B).map g := by
  simp only [toCoinvariantsIndHomEquiv, Equiv.trans_apply]
  rw [Rep.toCoinvariantsHomEquiv_comp, resIndHomEquiv_comp]

/-- Naturality of {lean}`(toCoinvariantsIndHomEquiv N (X := X) (Y := Y)).symm` in the source
representation {lean}`X` of {lean}`G`. -/
theorem toCoinvariantsIndHomEquiv_symm_comp (N : Subgroup B) [N.Normal]
    {X' X : SmoothRep.{max v w} A G} {Y : SmoothRep.{max v w} A B}
    [Representation.IsTrivial (Y.obj.ρ.comp N.subtype)]
    (f : X' ⟶ X) (F : X ⟶ (indFunctor A B).obj Y) :
    (toCoinvariantsIndHomEquiv N).symm (f ≫ F) =
      Rep.resMap (QuotientGroup.mk' N)
          ((Rep.quotientToCoinvariantsFunctor A N).map (Rep.resMap B.subtype f.hom)) ≫
        (toCoinvariantsIndHomEquiv N).symm F := by
  simp only [toCoinvariantsIndHomEquiv, Equiv.symm_trans_apply]
  rw [resIndHomEquiv_symm_comp, Rep.toCoinvariantsHomEquiv_symm_comp]

/-- *Frobenius reciprocity for parabolic induction from a Levi quotient.* For a subgroup $`B \le G`,
a normal subgroup $`N \triangleleft B`, a smooth representation {lean}`X` of {lean}`G`, and a smooth
representation {lean}`Z` of the quotient $`B / N`, $`B / N`-equivariant maps from the
{lean}`N`-coinvariants $`(X|_B)_N` to {lean}`Z` correspond bijectively to {lean}`G`-equivariant maps
from {lean}`X` into the smooth induction of the inflation of {lean}`Z` to {lean}`B`. -/
noncomputable def quotientToCoinvariantsIndHomEquiv (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Z : SmoothRep.{max v w} A (B ⧸ N)} :
    ((Rep.res B.subtype X.obj).quotientToCoinvariants N ⟶ Z.obj) ≃
      (X ⟶ (indFunctor A B).obj
        ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)) :=
  -- `((resFunctor A _).obj Z).obj` is definitionally `Rep.res (QuotientGroup.mk' N) Z.obj`
  -- (`resFunctor_obj_obj`).
  (Rep.quotientToCoinvariantsHomEquiv N (Rep.res B.subtype X.obj) Z.obj).trans
    (resIndHomEquiv X ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z))

/-- Forward direction of {name}`quotientToCoinvariantsIndHomEquiv`:
$`f : (X|_B)_N \longrightarrow Z` maps to $`x \mapsto (g \mapsto f(\operatorname{pr}_N(X(g, x))))`.
-/
@[simp]
theorem quotientToCoinvariantsIndHomEquiv_apply_hom_hom_apply_val_val (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Z : SmoothRep.{max v w} A (B ⧸ N)}
    (f : (Rep.res B.subtype X.obj).quotientToCoinvariants N ⟶ Z.obj) (x : X.obj) (g : G) :
    ((quotientToCoinvariantsIndHomEquiv N f).hom.hom x).val.val g =
      f.hom (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) (X.obj.ρ g x)) :=
  (resIndHomEquiv_apply_hom_hom_apply_val_val _ x g).trans
    (Rep.quotientToCoinvariantsHomEquiv_apply_hom_apply N _ Z.obj f _)

/-- Inverse direction of {name}`quotientToCoinvariantsIndHomEquiv`:
$`F : X \longrightarrow \operatorname{Ind}_B^G(\operatorname{Inf} Z)` maps to
$`pr_N x \mapsto F x 1`. -/
@[simp]
theorem quotientToCoinvariantsIndHomEquiv_symm_apply_hom_mk (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Z : SmoothRep.{max v w} A (B ⧸ N)}
    (F : X ⟶ (indFunctor A B).obj
      ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)) (x : X.obj) :
    ((quotientToCoinvariantsIndHomEquiv N).symm F).hom
        (Coinvariants.mk ((Rep.res B.subtype X.obj).ρ.comp N.subtype) x) =
      (F.hom.hom x).val.val 1 :=
  (Rep.quotientToCoinvariantsHomEquiv_symm_apply_hom_mk N _ Z.obj
    ((resIndHomEquiv X _).symm F) x).trans (resIndHomEquiv_symm_apply_hom_apply F x)

/-- Naturality of {name}`quotientToCoinvariantsIndHomEquiv` in the target representation {lean}`Z`
of $`B / N`. -/
theorem quotientToCoinvariantsIndHomEquiv_comp (N : Subgroup B) [N.Normal]
    {X : SmoothRep.{max v w} A G} {Z Z' : SmoothRep.{max v w} A (B ⧸ N)}
    (f : (Rep.res B.subtype X.obj).quotientToCoinvariants N ⟶ Z.obj) (g : Z ⟶ Z') :
    quotientToCoinvariantsIndHomEquiv N (f ≫ g.hom) =
      quotientToCoinvariantsIndHomEquiv N f ≫
        (indFunctor A B).map
          ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).map g) :=
  -- `((resFunctor A _).map g).hom` is definitionally `Rep.resMap (QuotientGroup.mk' N) g.hom`
  -- (`resFunctor_map_hom`).
  (congrArg (resIndHomEquiv X _) (Rep.quotientToCoinvariantsHomEquiv_comp N _ f g.hom)).trans
    (resIndHomEquiv_comp _ ((resFunctor A _).map g))

/-- Naturality of {lean}`(quotientToCoinvariantsIndHomEquiv N (X := X) (Z := Z)).symm` in the source
representation {lean}`X` of {lean}`G`. -/
theorem quotientToCoinvariantsIndHomEquiv_symm_comp (N : Subgroup B) [N.Normal]
    {X' X : SmoothRep.{max v w} A G} {Z : SmoothRep.{max v w} A (B ⧸ N)}
    (f : X' ⟶ X)
    (F : X ⟶ (indFunctor A B).obj
      ((resFunctor A ⟨QuotientGroup.mk' N, continuous_quot_mk⟩).obj Z)) :
    (quotientToCoinvariantsIndHomEquiv N).symm (f ≫ F) =
      (Rep.quotientToCoinvariantsFunctor A N).map (Rep.resMap B.subtype f.hom) ≫
        (quotientToCoinvariantsIndHomEquiv N).symm F :=
  (congrArg (Rep.quotientToCoinvariantsHomEquiv N _ Z.obj).symm
    (resIndHomEquiv_symm_comp f F)).trans
    (Rep.quotientToCoinvariantsHomEquiv_symm_comp N Z.obj _ _)

end TauCeti.SmoothRep
