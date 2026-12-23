/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.MayerVietoris
public import TauCeti.CategoryTheory.Sites.SheafCohomology.SectionsQuotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# First cohomology as a quotient of sections on a two-open cover

For a sheaf of modules $`M` and a cover $`X = U \cup V` with vanishing $`H^1(U, M)` and
$`H^1(V, M)`, this file identifies $`H^1(X, M)` additively with

$`\Gamma(M, U \cap V) / \{s|_{U \cap V} - t|_{U \cap V} : s \in \Gamma(M, U), t \in \Gamma(M, V)\}`.

The equivalence is induced by the Mayer–Vietoris connecting map. The coefficients
need not be quasi-coherent, and no vanishing on the overlap is required. Thus the
same computation applies whenever acyclicity of the two members is available.
This computes first cohomology directly from the Mayer–Vietoris sequence; it does
not identify a Čech complex with derived cohomology.

Use {forward}`TauCeti.AlgebraicGeometry.sectionsQuotientEquivCohomologyOne` applied to $`M`, $`U`,
$`V` and the hypotheses $`\mathit{hUV}`, $`\mathit{hU}`, $`\mathit{hV}` for the comparison, where
$`\mathit{hUV}` states that the opens cover and $`\mathit{hU}`, $`\mathit{hV}` state vanishing of
first cohomology on the two opens.

Without any acyclicity of the two opens, vanishing of $`H^1(X, M)` alone makes every section over
the overlap a difference of restrictions
({forward}`TauCeti.AlgebraicGeometry.exists_sub_eq_of_subsingleton_cohomology_one`).

## References

* R. Hartshorne, _Algebraic Geometry_, Chapter III, §4.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} (M : X.Modules) (U V : Opens X)

/-- The difference of restrictions to the overlap of two open subsets, with sign $`s| - t|`
matching the Mayer–Vietoris sequence. This is the negative of the standard Čech differential. -/
def mayerVietorisSectionsDifference : (Γ(M, U) × Γ(M, V)) →+ Γ(M, U ⊓ V) :=
  TauCeti.CategoryTheory.mayerVietorisSectionsDifference (Opens.mayerVietorisSquare U V)
    ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M)

@[simp]
lemma mayerVietorisSectionsDifference_apply (s : Γ(M, U)) (t : Γ(M, V)) :
    mayerVietorisSectionsDifference M U V (s, t) =
      M.val.map (CategoryTheory.homOfLE inf_le_left).op s -
        M.val.map (CategoryTheory.homOfLE inf_le_right).op t :=
  TauCeti.CategoryTheory.mayerVietorisSectionsDifference_apply
    (Opens.mayerVietorisSquare U V) ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) s t

/-- The two-open quotient description in degree one: if the members cover the scheme and
have vanishing first cohomology, the quotient of overlap sections by coboundaries is
first cohomology of the scheme. -/
def sectionsQuotientEquivCohomologyOne (hUV : U ⊔ V = ⊤)
    (hU : Subsingleton (cohomologyOn M 1 U)) (hV : Subsingleton (cohomologyOn M 1 V)) :
    (Γ(M, U ⊓ V) ⧸ (mayerVietorisSectionsDifference M U V).range) ≃+ Cohomology M 1 :=
  (mayerVietorisSectionsQuotientEquiv
    (Opens.mayerVietorisSquare U V) ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M)
    hU hV).trans <|
      (eqToIso (congrArg (cohomologyOn M 1) hUV)).addCommGroupIsoToAddEquiv.trans
        (cohomologyOnTopIso M 1).addCommGroupIsoToAddEquiv

/-- The quotient comparison sends an overlap section to its Mayer–Vietoris connecting class,
transported from the union to the whole scheme. -/
@[simp]
lemma sectionsQuotientEquivCohomologyOne_mk (hUV : U ⊔ V = ⊤)
    (hU : Subsingleton (cohomologyOn M 1 U)) (hV : Subsingleton (cohomologyOn M 1 V))
    (s : Γ(M, U ⊓ V)) :
    sectionsQuotientEquivCohomologyOne M U V hUV hU hV (QuotientAddGroup.mk s) =
      (cohomologyOnTopIso M 1).hom
        ((eqToIso (congrArg (cohomologyOn M 1) hUV)).hom
          (mayerVietorisSectionClass
            (Opens.mayerVietorisSquare U V)
            ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) s)) := by
  exact congrArg
    (fun x ↦ (cohomologyOnTopIso M 1).hom ((eqToIso (congrArg (cohomologyOn M 1) hUV)).hom x))
    (mayerVietorisSectionsQuotientEquiv_mk
      (Opens.mayerVietorisSquare U V) ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M)
      hU hV s)

/-- *Mayer–Vietoris in degree one.* If $`H^1(X, M) = 0` and the opens {lean}`U` and {lean}`V` cover
{lean}`X`, then every section of {lean}`M` over $`U \cap V` is the difference of the restrictions of
a section over {lean}`U` and a section over {lean}`V`. No acyclicity of {lean}`U` or {lean}`V` is
needed. -/
theorem exists_sub_eq_of_subsingleton_cohomology_one (hUV : U ⊔ V = ⊤)
    [Subsingleton (Cohomology M 1)] (c : Γ(M, U ⊓ V)) :
    ∃ (a : Γ(M, U)) (b : Γ(M, V)),
      M.presheaf.map (homOfLE inf_le_left).op a - M.presheaf.map (homOfLE inf_le_right).op b =
        c := by
  -- The first cohomology over `U ⊔ V = ⊤` is that of `X`, hence zero.
  have hsub : Subsingleton (cohomologyOn M 1 (U ⊔ V)) :=
    ((eqToIso (congrArg (cohomologyOn M 1) hUV)) ≪≫
      cohomologyOnTopIso M 1).addCommGroupIsoToAddEquiv.subsingleton_congr.mpr inferInstance
  exact (mayerVietorisSectionClass_eq_zero_iff
    (Opens.mayerVietorisSquare U V) ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).obj M) c).mp
    (@Subsingleton.elim _ hsub _ _)

end TauCeti.AlgebraicGeometry
