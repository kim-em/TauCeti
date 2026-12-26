/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.Functoriality
public import TauCeti.Topology.Sheaves.Equivariant
import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech cohomology of equivariant presheaves

Let a group $`\Gamma` act on a space $`X` together with a presheaf $`Q`, as a functor
$`E` from {name}`CategoryTheory.SingleObj` of $`\Gamma` to
{name}`AlgebraicGeometry.PresheafedSpace` over $`A`: each $`g \in \Gamma` acts by a
homeomorphism $`g : X \longrightarrow X` and a coefficient morphism $`Q \longrightarrow g_* Q`,
compatibly with composition. This is a $`\Gamma`-equivariant presheaf on $`X`. Then $`\Gamma` acts
on the Čech cohomology $`H^n(X; Q)`, where $`g` acts by pullback along $`g^{-1}` with its
coefficient morphism ({forward}`TauCeti.Topology.cechCohomologyAction`).

For a map $`\pi : X \longrightarrow Y` that is invariant, $`g \gg \pi = \pi` for every $`g`,
pullback $`H^n(Y; \pi_* Q) \longrightarrow H^n(X; Q)` along $`\pi` intertwines this action with the
action of $`\Gamma` on the direct image $`\pi_* Q` ({name}`TauCeti.Topology.pushforwardAction`, from
{module}`TauCeti.Topology.Sheaves.Equivariant`):
{forward}`TauCeti.Topology.cechCohomology_map_pushforwardAction_map_comp_cechCohomologyPullback`.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

universe u v w

namespace TauCeti.Topology

variable {A : Type v} [Category.{w} A] {Γ : Type*} [Group Γ]
  (E : SingleObj Γ ⥤ PresheafedSpace.{w, v, u} A)

section Action

variable [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A]
  [HasColimitsOfShape (PointOpenCover (E.obj (SingleObj.star Γ)).carrier) A] (n : ℕ)

/-- *The action of a group on the Čech cohomology of an equivariant presheaf.* An action
{lean}`E : SingleObj Γ ⥤ PresheafedSpace A` of a group {lean}`Γ` on a space $`X` with a presheaf
$`Q` consists of homeomorphisms $`g : X \longrightarrow X` with coefficient morphisms
$`Q \longrightarrow g_* Q`; then $`g` acts on $`H^n(X; Q)` by pullback along $`g^{-1}`. -/
@[expose, simps]
def cechCohomologyAction : SingleObj Γ ⥤ A where
  obj _ := (cechCohomology (E.obj (SingleObj.star Γ)).carrier A n).obj
    (E.obj (SingleObj.star Γ)).presheaf
  map g := TopCat.Hom.cechCohomologyPullback
    (E.map (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)).base n
    (E.map (inv (X := SingleObj.star Γ) (Y := SingleObj.star Γ) g)).c
  map_id X := by
    obtain rfl : X = SingleObj.star Γ := rfl
    rw [IsIso.inv_id, E.map_id]
    -- transport the coefficient morphism of `𝟙 (E.obj _)` along `(𝟙 _).base = 𝟙 X`
    rw [TopCat.Hom.cechCohomologyPullback_congr _ n _ (PresheafedSpace.id_base _),
      PresheafedSpace.id_c_comp_pushforwardEq_hom, TopCat.Hom.cechCohomologyPullback_id]
  map_comp {X Y Z} f g := by
    obtain rfl : X = SingleObj.star Γ := rfl
    obtain rfl : Y = SingleObj.star Γ := rfl
    obtain rfl : Z = SingleObj.star Γ := rfl
    rw [IsIso.inv_comp, E.map_comp]
    refine Eq.trans ?_ (TopCat.Hom.cechCohomologyPullback_comp (E.map (inv g)).base n
      (E.map (inv g)).c (E.map (inv f)).base (E.map (inv f)).c)
    -- the base of a composite of presheafed spaces is the composite of the bases
    exact congrArg (TopCat.Hom.cechCohomologyPullback _ n)
      (PresheafedSpace.comp_c_eq_comp_pushforwardComp_inv _ _)

end Action

section Equivariance

variable [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A] {Y : TopCat.{u}}
  (π : (E.obj (SingleObj.star Γ)).carrier ⟶ Y)
  (hπ : ∀ g, (E.map g).base ≫ π = π)
  [HasColimitsOfShape (PointOpenCover (E.obj (SingleObj.star Γ)).carrier) A]
  [HasColimitsOfShape (PointOpenCover Y) A] (n : ℕ)

/-- *Pullback along an invariant map is equivariant.* Pullback
$`H^n(Y; \pi_* Q) \longrightarrow H^n(X; Q)` along {lean}`π` intertwines the action of {lean}`Γ` on
$`\pi_* Q` with its action on $`H^n(X; Q)` by pullback.
-/
@[reassoc]
theorem cechCohomology_map_pushforwardAction_map_comp_cechCohomologyPullback
    (g : SingleObj.star Γ ⟶ SingleObj.star Γ) :
    (cechCohomology Y A n).map ((pushforwardAction E π hπ).map g) ≫
        TopCat.Hom.cechCohomologyPullback π n
          (𝟙 ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf)) =
      TopCat.Hom.cechCohomologyPullback π n
          (𝟙 ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf)) ≫
        (cechCohomologyAction E n).map g := by
  -- the objects of `pushforwardAction E π hπ` are `π_* Q` only by unfolding: state the type once
  calc ((cechCohomology Y A n).map ((pushforwardAction E π hπ).map g) ≫
        TopCat.Hom.cechCohomologyPullback π n (𝟙 _) :
          (cechCohomology Y A n).obj
              ((TopCat.Presheaf.pushforward A π).obj (E.obj (SingleObj.star Γ)).presheaf) ⟶
            (cechCohomology _ A n).obj (E.obj (SingleObj.star Γ)).presheaf)
      -- absorb the action of `g` on `π_* Q` into the coefficient morphism, and unfold it
      _ = TopCat.Hom.cechCohomologyPullback π n
          ((𝟙 _ ≫ (TopCat.Presheaf.pushforward A π).map (E.map (inv g)).c ≫
            (TopCat.Presheaf.Pushforward.comp (E.map (inv g)).base π _).inv) ≫
              (TopCat.Presheaf.pushforwardEq (hπ (inv g)) _).hom) :=
        (TopCat.Hom.cechCohomology_map_comp_cechCohomologyPullback π n _ _).trans <|
          congrArg (TopCat.Hom.cechCohomologyPullback π n) <| by
            rw [pushforwardAction_map]
            -- the trailing `𝟙` is at the folded object, so it is cancelled by a term
            exact (Category.comp_id _).trans (by rw [Category.id_comp, Category.assoc])
      -- pulling back along `π` is pulling back along `g⁻¹ ≫ π = π`
      _ = TopCat.Hom.cechCohomologyPullback ((E.map (inv g)).base ≫ π) n
          (𝟙 _ ≫ (TopCat.Presheaf.pushforward A π).map (E.map (inv g)).c ≫
            (TopCat.Presheaf.Pushforward.comp (E.map (inv g)).base π _).inv) :=
        (TopCat.Hom.cechCohomologyPullback_congr _ n _ (hπ (inv g))).symm
      -- which is pulling back along `π` and then along `g⁻¹`
      _ = _ := TopCat.Hom.cechCohomologyPullback_comp _ n _ π _

end Equivariance

end TauCeti.Topology
