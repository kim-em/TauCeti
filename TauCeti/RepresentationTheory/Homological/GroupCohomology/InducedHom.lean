/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import TauCeti.RepresentationTheory.Induction.IndHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Cohomology of the maps out of an induced representation

Let $`S` be a subgroup of a group $`G`, let $`X` be a representation of $`S`, and let $`M` be a
representation of $`G`. The isomorphism
$`\operatorname{Hom}(\operatorname{Ind}_S^G X, M) \cong \operatorname{Coind}_S^G \operatorname{Hom}(X, \operatorname{Res} M)`
and Shapiro's lemma identify $`H^n(G, \operatorname{Hom}(\operatorname{Ind}_S^G X, M))` with
$`H^n(S, \operatorname{Hom}(X, \operatorname{Res} M))`. This file makes the identification explicit:
it is the map induced by the inclusion of $`S` and by $`F \mapsto (x \mapsto F⟦1 \otimes x⟧)`
({name}`MonoidHom.indHomEval`).

This is the cohomological form of
{name (scope := "TauCeti.RepresentationTheory.Homological.GroupHomology.Induced.Tensor")}`TauCeti.groupHomology.indTensorIso`.

## Main definitions and results

* {forward}`TauCeti.groupCohomology.ihomIndIso`: the isomorphism
  $`H^n(G, \operatorname{Hom}(\operatorname{Ind}_S^G X, M)) \cong H^n(S, \operatorname{Hom}(X, \operatorname{Res} M))`.
* {forward}`TauCeti.groupCohomology.isIso_map_indHomEval`: the explicit map is an isomorphism.
* {forward}`TauCeti.groupCohomology.map_ihom_map_comp_map_indHomEval`: it is natural in $`M`.

## References

* K. S. Brown, _Cohomology of Groups_, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, §§5–6.
-/

public section

noncomputable section

open CategoryTheory Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (S : Subgroup G) (X : Rep.{u} k S) (M : Rep.{u} k G)

/-- *Shapiro's lemma for the maps out of an induced representation.* The map
$`H^n(G, \operatorname{Hom}(\operatorname{Ind}_S^G X, M)) \longrightarrow H^n(S, \operatorname{Hom}(X, \operatorname{Res} M))`
induced by the inclusion of {lean}`S` and by $`F \mapsto (x \mapsto F⟦1 \otimes x⟧)` is an
isomorphism. -/
instance isIso_map_indHomEval (n : ℕ) : IsIso (map S.subtype (S.subtype.indHomEval X M) n) := by
  rw [← map_resCoindToHom_comp_coindIso_hom, MonoidHom.resCoindToHom_indHomEval]
  exact IsIso.comp_isIso' ((functor k G n).map_isIso (S.subtype.indHomCoindIso X M).hom)
    inferInstance

/-- *Shapiro's lemma for the maps out of an induced representation*, as an isomorphism
$`H^n(G, \operatorname{Hom}(\operatorname{Ind}_S^G X, M)) \cong H^n(S, \operatorname{Hom}(X, \operatorname{Res} M))`.
It is the map induced by the inclusion of {lean}`S` and by $`F \mapsto (x \mapsto F⟦1 \otimes x⟧)`
({forward}`TauCeti.groupCohomology.ihomIndIso_hom`). -/
def ihomIndIso (n : ℕ) :
    groupCohomology ((Rep.ihom (ind S.subtype X)).obj M) n ≅
      groupCohomology ((Rep.ihom X).obj (res S.subtype M)) n :=
  asIso (map S.subtype (S.subtype.indHomEval X M) n)

/-- The isomorphism is the map induced by the inclusion of {lean}`S` and by
$`F \mapsto (x \mapsto F⟦1 \otimes x⟧)`.
-/
@[simp]
theorem ihomIndIso_hom (n : ℕ) :
    (ihomIndIso S X M n).hom = map S.subtype (S.subtype.indHomEval X M) n :=
  asIso_hom _

variable {M}

/-- The map
$`H^n(G, \operatorname{Hom}(\operatorname{Ind}_S^G X, M)) \longrightarrow H^n(S, \operatorname{Hom}(X, \operatorname{Res} M))`
is natural in {lean}`M`. -/
@[reassoc]
theorem map_ihom_map_comp_map_indHomEval {M' : Rep.{u} k G} (g : M ⟶ M') (n : ℕ) :
    map (MonoidHom.id G) ((Rep.ihom (ind S.subtype X)).map g) n ≫
        map S.subtype (S.subtype.indHomEval X M') n =
      map S.subtype (S.subtype.indHomEval X M) n ≫
        map (MonoidHom.id S) ((Rep.ihom X).map ((resFunctor S.subtype).map g)) n := by
  rw [← map_comp, ← map_comp]
  refine map_congr rfl ?_ n
  refine LinearMap.ext fun (F : Representation.IndV S.subtype X.ρ →ₗ[k] M) ↦
    LinearMap.ext fun (x : X) ↦ ?_
  -- By definition, `(Rep.ihom A).map g` sends a linear map `F` to `g ∘ F`.
  change DFunLike.coe (F := X →ₗ[k] M')
      ((S.subtype.indHomEval X M').hom (g.hom.toLinearMap ∘ₗ F)) x =
    g.hom (DFunLike.coe (F := X →ₗ[k] M) ((S.subtype.indHomEval X M).hom F) x)
  rw [MonoidHom.indHomEval_hom_apply, MonoidHom.indHomEval_hom_apply, LinearMap.comp_apply]
  simp

end TauCeti.groupCohomology
