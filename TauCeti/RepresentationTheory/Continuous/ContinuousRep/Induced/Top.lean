/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.FrobeniusReciprocity
import scripts.DocRoles

set_option doc.verso true

/-!
# Induction from the whole group

For a continuous representation $`\rho` of a locally compact group $`\Gamma` on $`U`, continuous
induction from $`H = \Gamma` returns $`\rho`: evaluation at $`1` is an isomorphism of continuous
representations $`\operatorname{Ind}_{\Gamma}^{\Gamma}(\operatorname{Res}\rho) \cong \rho`, and as a
map of topological modules it is a homeomorphism from the induced module, with the compact-open
topology, onto $`U`, with inverse $`u \mapsto (x \mapsto \rho(x) u)`. The inverse is the coinduction
form of Frobenius reciprocity {name}`TauCeti.ContinuousRep.resIndHomEquiv` applied to the identity
of the restriction.

The restriction is along the inclusion {name}`TauCeti.ContinuousMonoidHom.subgroupSubtype` $`\top`
of the top subgroup, so that $`\operatorname{Ind}_{\Gamma}^{\Gamma}` is literally
{name}`TauCeti.ContinuousRep.ind` $`\top`.

## Main definitions

* {forward}`TauCeti.ContinuousRep.indTopIso`: the isomorphism
  $`\operatorname{Ind}_{\Gamma}^{\Gamma}(\operatorname{Res}\rho) \cong \rho`, evaluation at $`1`.

## Main results

* {forward}`TauCeti.ContinuousRep.indTopIso_apply`: $`\operatorname{indTopIso}(\rho)(f) = f(1)`.
* {forward}`TauCeti.ContinuousRep.indTopIso_symm_apply`: the inverse is
  {name}`TauCeti.ContinuousRep.resIndHomEquiv` applied to the identity of the restriction.
* {forward}`TauCeti.ContinuousRep.indTopIso_symm_apply_apply`: the inverse sends $`u` to
  $`x \mapsto \rho x u`.
-/

public section

namespace TauCeti

namespace ContinuousRep

variable {Γ A U : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [LocallyCompactSpace Γ] [Ring A] [TopologicalSpace A] [AddCommGroup U] [Module A U]
  [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul A U]

omit [IsTopologicalGroup Γ] [LocallyCompactSpace Γ] in
/-- An element {lean}`f` of the module induced from {lean}`Γ` to {lean}`Γ` is determined by
{lean}`(f : C(Γ, U)) 1`: $`f x = \rho x (f 1)`. -/
private theorem indV_top_apply (ρ : ContinuousRep Γ A U)
    (f : indV ⊤ (ρ.res (ContinuousMonoidHom.subgroupSubtype ⊤))) (x : Γ) :
    (f : C(Γ, U)) x = ρ x ((f : C(Γ, U)) 1) := by
  simpa using (mem_indV _).1 f.property ⟨x, Subgroup.mem_top x⟩ 1

/-- *Induction from the whole group.* Evaluation at $`1` is an isomorphism of continuous
representations from $`\operatorname{Ind}_{\Gamma}^{\Gamma}` of the restriction of {lean}`ρ` to the
top subgroup onto {lean}`ρ`; its inverse sends $`u` to the orbit map $`x \mapsto \rho x u`. -/
noncomputable def indTopIso (ρ : ContinuousRep Γ A U) :
    Iso (ind ⊤ (ρ.res (ContinuousMonoidHom.subgroupSubtype ⊤))) ρ where
  toFun f := (f : C(Γ, U)) 1
  invFun := resIndHomEquiv (Hom.id _)
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  left_inv f := Subtype.ext <| ContinuousMap.ext fun x => by
    simp [indV_top_apply ρ f x]
  right_inv _ := by simp
  isIntertwining' g := LinearMap.ext fun f => by
    simp [indV_top_apply ρ f g]
  continuous_toFun := (continuous_eval_const (1 : Γ)).comp continuous_subtypeVal
  continuous_invFun := map_continuous (resIndHomEquiv (Hom.id _))

/-- *Evaluation at $`1`*: {lean}`indTopIso ρ` sends {lean}`f` to {lean}`(f : C(Γ, U)) 1`. -/
@[simp]
theorem indTopIso_apply (ρ : ContinuousRep Γ A U)
    (f : indV ⊤ (ρ.res (ContinuousMonoidHom.subgroupSubtype ⊤))) :
    indTopIso ρ f = (f : C(Γ, U)) 1 :=
  (rfl)

/-- The inverse of {lean}`indTopIso ρ` is Frobenius reciprocity {name}`resIndHomEquiv` applied to
the identity of the restriction. -/
theorem indTopIso_symm_apply (ρ : ContinuousRep Γ A U) (u : U) :
    (indTopIso ρ).symm u = resIndHomEquiv (Hom.id _) u :=
  -- This is the `invFun` field, but `Iso.symm` is not exposed outside its module, so `rfl` fails;
  -- compare both sides under the injective forward map, using the `right_inv` field.
  (indTopIso ρ).injective <| ((indTopIso ρ).apply_symm_apply u).trans
    ((indTopIso ρ).right_inv u).symm

/-- *The inverse of {name}`indTopIso`* sends {lean}`u` to the orbit map $`x \mapsto \rho x u`. -/
@[simp]
theorem indTopIso_symm_apply_apply (ρ : ContinuousRep Γ A U) (u : U) (x : Γ) :
    ((indTopIso ρ).symm u : C(Γ, U)) x = ρ x u := by
  rw [indTopIso_symm_apply, resIndHomEquiv_apply_apply_apply, Hom.id_apply]

end ContinuousRep

end TauCeti
