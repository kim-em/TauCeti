/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Abelian
import TauCeti.RepresentationTheory.Rep.Colimits
import scripts.DocRoles

set_option doc.verso true

/-!
# Colimits of smooth representations

Let $`A` be a ring and $`G` a topological group with separately continuous multiplication. A
representation whose underlying module is spanned by the images of intertwining maps out of smooth
representations is smooth ({name}`Representation.isSmooth_of_iSup_range_eq_top`): the smooth vectors
form a submodule, and an intertwining map sends smooth vectors to smooth vectors. The legs of a
colimit cocone in $`\operatorname{Rep}(A, G)` jointly span its point
({name}`TauCeti.Rep.iSup_range_eq_top_of_isColimit`). So the property "smooth" on
$`\operatorname{Rep}(A, G)` is closed under colimits of every shape, in any universe, in particular
under arbitrary direct sums and filtered colimits. Hence $`\operatorname{SmoothRep}(A, G)` has all
colimits, computed in {forward_lean (ns := TauCeti)}`Rep A G`, and the inclusion from
{forward_lean (ns := TauCeti)}`SmoothRep A G` to {forward_lean (ns := TauCeti)}`Rep A G`
preserves them. (That it preserves finite limits and finite colimits, so is exact, is the general
{name}`CategoryTheory.ObjectProperty.preservesFiniteLimits_ι` and
{name}`CategoryTheory.ObjectProperty.preservesFiniteColimits_ι`.)

## Main results

* {forward}`TauCeti.SmoothRep.isClosedUnderColimitsOfShape`: smoothness is closed under colimits in
  {forward_lean (ns := TauCeti)}`Rep A G`.
* {forward}`TauCeti.SmoothRep.hasColimitsOfSize`:
  {forward_lean (ns := TauCeti)}`SmoothRep A G` has all colimits.
* {forward}`TauCeti.SmoothRep.preservesColimitsOfSize_ι`: the inclusion into
  {forward_lean (ns := TauCeti)}`Rep A G` preserves all colimits.

## References

* J. Bernstein, _Representations of p-adic groups_, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.1 and §2.
-/

@[expose] public section

open CategoryTheory Limits Representation

universe w u v

namespace TauCeti

namespace SmoothRep

variable (A : Type u) [Ring A] (G : Type v) [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- *Smoothness passes to colimits*: the point of a colimit cocone in {lean}`Rep A G` over a diagram
of smooth representations is smooth, since the images of the legs span it. -/
instance isClosedUnderColimitsOfShape (J : Type*) [Category* J] :
    (isSmoothProperty.{w} A G).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    have : ∀ j, IsSmooth (p.diag.obj j).ρ := p.prop_diag_obj
    exact isSmooth_of_iSup_range_eq_top (fun j ↦ (p.ι.app j).hom)
      (Rep.iSup_range_eq_top_of_isColimit p.isColimit)

/-- The category of smooth representations has all colimits, computed in {lean}`Rep A G`. -/
instance hasColimitsOfSize : HasColimitsOfSize.{w, w} (SmoothRep.{w} A G) where
  has_colimits_of_shape _ _ := inferInstance

/-- The inclusion {lean}`SmoothRep A G ⥤ Rep A G` preserves all colimits. -/
instance preservesColimitsOfSize_ι : PreservesColimitsOfSize.{w, w} (ι.{w} A G) where
  preservesColimitsOfShape := inferInstance

end SmoothRep

end TauCeti
