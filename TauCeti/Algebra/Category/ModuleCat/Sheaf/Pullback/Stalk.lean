/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pullback.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.Stalk
import scripts.DocRoles

set_option doc.verso true

/-!
# Stalks of the pullback of a sheaf of modules

Let $`(f, \varphi) : (Y, \mathcal{O}_Y) \to (X, \mathcal{O}_X)` be a morphism of ringed spaces, $`G`
an $`\mathcal{O}_X`-module and $`y \in Y`. The stalk of the pullback $`f^* G`, the image of $`G`
under {name}`SheafOfModules.pullback` along $`\varphi`, at $`y` is the extension of scalars of the
stalk of $`G` at $`f(y)` along the stalk map $`\mathcal{O}_{X,f(y)} \to \mathcal{O}_{Y,y}`:
$`\mathcal{O}_{Y,y} \otimes_{\mathcal{O}_{X,f(y)}} G_{f(y)} \cong (f^* G)_y`,
$`a \otimes m_{f(y)} \mapsto a \cdot (\eta m)_y`, where $`\eta` is the unit of the adjunction
between pullback and pushforward (Stacks Project, Tag 0098). No hypothesis is made on $`G`.

The adjunction defining $`f^*` is available on the small sites of opens. We use its universal
property to compute the stalk. For an $`\mathcal{O}_{Y,y}`-module $`T`, linear maps
$`(f^* G)_y \to T` are morphisms $`f^* G \longrightarrow y_* T` into the skyscraper, hence morphisms
$`G \longrightarrow f_* y_* T = (f(y))_* T`, hence $`\mathcal{O}_{X,f(y)}`-linear maps
$`G_{f(y)} \to T` ({forward}`TauCeti.SheafOfModules.pullbackStalkHomEquiv`). Both sides of the
comparison therefore have the same linear maps into every $`T`, and the comparison is the map
inducing this bijection.

## Main declarations

* {forward}`TauCeti.SheafOfModules.pullbackStalkHomEquiv`: linear maps out of $`(f^* G)_y` are the
  $`\mathcal{O}_{X,f(y)}`-linear maps out of $`G_{f(y)}`, for $`T` with $`\mathcal{O}_{X,f(y)}`
  acting through the stalk map, through the germs of the unit;
* {forward}`TauCeti.SheafOfModules.pullbackStalkEquiv`: the linear equivalence
  $`\mathcal{O}_{Y,y} \otimes_{\mathcal{O}_{X,f(y)}} G_{f(y)} \simeq (f^* G)_y`, computed on pure
  tensors by {forward}`TauCeti.SheafOfModules.pullbackStalkEquiv_tmul_germ`;
* {forward}`TauCeti.SheafOfModules.pullbackStalk_isBaseChange`: equivalently, the map
  {forward}`TauCeti.SheafOfModules.toPullbackStalk`, $`G_{f(y)} \to (f^* G)_y`,
  $`m_{f(y)} \mapsto (\eta m)_y`, exhibits $`(f^* G)_y` as a scalar extension of $`G_{f(y)}`;
* {forward}`TauCeti.SheafOfModules.pullbackStalkEquiv_naturality`: its naturality in $`G`.

## References

* The Stacks Project, _Sheaves on Spaces_, Tag 0098.
-/

public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules (pullback pullbackPushforwardAdjunction)
open PresheafOfModules (presheaf_obj_coe)
open scoped TensorProduct

universe u

namespace TauCeti

noncomputable section

namespace SheafOfModules

variable {X Y : TopCat.{u}} {𝒪X : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}}
  {𝒪Y : Sheaf (Opens.grothendieckTopology Y) CommRingCat.{u}} {f : Y ⟶ X}
  (φ : ringCatSheaf 𝒪X ⟶
    ((Opens.map f).sheafPushforwardContinuous RingCat.{u} _ _).obj (ringCatSheaf 𝒪Y))
  (G : SheafOfModules.{u} (ringCatSheaf 𝒪X)) (y : Y)

/-- The unit $`G \longrightarrow f_* f^* G` of the adjunction between pullback and pushforward along
{lean}`φ`, on sections over {lean}`U`, with values in the sections of $`f^* G` over $`f^{-1} U`. -/
abbrev pullbackUnitApp (U : Opens X) (m : G.val.obj (op U)) :
    ((pullback φ).obj G).val.obj (op ((Opens.map f).obj U)) :=
  ((pullbackPushforwardAdjunction φ).unit.app G).val.app (op U) m

section HomEquiv

variable (T : Type u) [AddCommGroup T] [Module ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) T]
  [Module ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)) T]
  (hT : ∀ (a : ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))) (t : T),
    a • t = ringStalkMap φ y a • t)

/-- For an $`\mathcal{O}_{Y,y}`-module {lean}`T` on which $`\mathcal{O}_{X,f(y)}` acts through the
stalk map of $`(f, \varphi)`, $`\mathcal{O}_{Y,y}`-linear maps $`(f^* G)_y \to T` correspond to
$`\mathcal{O}_{X,f(y)}`-linear maps $`G_{f(y)} \to T`. The bijection is the composite of the
adjunction between stalk and skyscraper on {lean}`Y`, of the adjunction between pullback and
pushforward, of $`f_* y_* T \cong (f(y))_* T`, and of the adjunction between stalk and skyscraper on
{lean}`X`. -/
def pullbackStalkHomEquiv :
    (↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y)
        →ₗ[↑(TopCat.Presheaf.stalk 𝒪Y.obj y)] T) ≃
      (↑(TopCat.Presheaf.stalk G.val.presheaf (f y))
        →ₗ[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))] T) :=
  (skyscraperHomEquiv y T _).trans <|
    ((pullbackPushforwardAdjunction φ).homEquiv G
      (skyscraper 𝒪Y y T)).trans <|
      ((Iso.refl G).homCongr (pushforwardSkyscraperIso φ y T hT)).trans
        (skyscraperHomEquiv (f y) T G).symm

/-- The $`\mathcal{O}_{X,f(y)}`-linear map attached to {lean}`g` sends the germ of {lean}`m` at
{lean}`f y` to {lean}`g` of the germ at {lean}`y` of the image of {lean}`m` under the unit. -/
@[simp]
theorem pullbackStalkHomEquiv_apply_germ
    (g : ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y)
      →ₗ[↑(TopCat.Presheaf.stalk 𝒪Y.obj y)] T)
    (U : Opens X) (hy : f y ∈ U) (m : G.val.obj (op U)) :
    dsimp% only [sheafCompose_obj_obj, presheaf_obj_coe,
      Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (pullbackStalkHomEquiv φ G y T hT g (TopCat.Presheaf.germ G.val.presheaf U (f y) hy m) =
      g (TopCat.Presheaf.germ ((pullback φ).obj G).val.presheaf
        ((Opens.map f).obj U) y hy (pullbackUnitApp φ G U m))) := by
  simp only [pullbackStalkHomEquiv, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv,
    Category.id_comp, Adjunction.homEquiv_unit]
  rw [skyscraperHomEquiv_symm_apply_germ]
  exact (pushforwardSkyscraperIso_hom_val_app_apply φ y T hT (op U) _ ⟨hy⟩).trans
    (skyscraperHomEquiv_apply_val_app_apply y T _ g _ _ ⟨hy⟩)

end HomEquiv

/-- $`\mathcal{O}_{X,f(y)}` acts on the stalk $`(f^* G)_y` through the stalk map of $`(f, \varphi)`.
-/
abbrev pullbackStalkModule :
    Module ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))
      ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y) :=
  Module.compHom _ (ringStalkMap φ y).hom

/-- The actions of $`\mathcal{O}_{X,f(y)}` and $`\mathcal{O}_{Y,y}` on $`(f^* G)_y` form a scalar
tower. -/
theorem pullbackStalk_isScalarTower :
    letI := stalkAlgebra φ y
    letI := pullbackStalkModule φ G y
    IsScalarTower ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)) ↑(TopCat.Presheaf.stalk 𝒪Y.obj y)
      ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y) :=
  letI := stalkAlgebra φ y
  letI := pullbackStalkModule φ G y
  -- Both actions of `𝒪_{X,f(y)}` are the action of `𝒪_{Y,y}` through the stalk map.
  .of_algebraMap_smul fun _ _ ↦ rfl

/-- The $`\mathcal{O}_{X,f(y)}`-linear map $`G_{f(y)} \to (f^* G)_y`,
$`m_{f(y)} \mapsto (\eta m)_y`.
-/
def toPullbackStalk :
    letI := pullbackStalkModule φ G y
    ↑(TopCat.Presheaf.stalk G.val.presheaf (f y)) →ₗ[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]
      ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y) :=
  letI := pullbackStalkModule φ G y
  pullbackStalkHomEquiv φ G y _ (fun _ _ ↦ rfl) LinearMap.id

/-- The map $`G_{f(y)} \to (f^* G)_y` sends the germ of {lean}`m` to the germ of its image under the
unit. -/
theorem toPullbackStalk_germ (U : Opens X) (hy : f y ∈ U) (m : G.val.obj (op U)) :
    toPullbackStalk φ G y (TopCat.Presheaf.germ G.val.presheaf U (f y) hy m) =
      TopCat.Presheaf.germ ((pullback φ).obj G).val.presheaf
        ((Opens.map f).obj U) y hy (pullbackUnitApp φ G U m) :=
  letI := pullbackStalkModule φ G y
  pullbackStalkHomEquiv_apply_germ φ G y _ (fun _ _ ↦ rfl) LinearMap.id U hy m

/-- The comparison $`\mathcal{O}_{Y,y} \otimes_{\mathcal{O}_{X,f(y)}} G_{f(y)} \to (f^* G)_y`,
$`a \otimes m_{f(y)} \mapsto a \cdot (\eta m)_y`, where $`\eta : G \longrightarrow f_* f^* G` is the
unit of the adjunction between pullback and pushforward. -/
private def pullbackStalkComparison :
    letI := stalkAlgebra φ y
    ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) ⊗[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]
        ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))
      →ₗ[↑(TopCat.Presheaf.stalk 𝒪Y.obj y)]
        ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y) :=
  letI := stalkAlgebra φ y
  letI := pullbackStalkModule φ G y
  haveI := pullbackStalk_isScalarTower φ G y
  (toPullbackStalk φ G y).liftBaseChange _

private lemma pullbackStalkComparison_tmul_germ (a : ↑(TopCat.Presheaf.stalk 𝒪Y.obj y))
    (U : Opens X) (hy : f y ∈ U) (m : G.val.obj (op U)) :
    letI := stalkAlgebra φ y
    pullbackStalkComparison φ G y (a ⊗ₜ TopCat.Presheaf.germ G.val.presheaf U (f y) hy m) =
      a • TopCat.Presheaf.germ ((pullback φ).obj G).val.presheaf
        ((Opens.map f).obj U) y hy (pullbackUnitApp φ G U m) :=
  congrArg (a • ·) (toPullbackStalk_germ φ G y U hy m)

/-- The inverse of the comparison: the $`\mathcal{O}_{Y,y}`-linear map
$`(f^* G)_y \to \mathcal{O}_{Y,y} \otimes G_{f(y)}` corresponding to
$`m_{f(y)} \mapsto 1 \otimes m_{f(y)}` under {name}`pullbackStalkHomEquiv`. -/
private def ofPullbackStalk :
    letI := stalkAlgebra φ y
    ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y)
      →ₗ[↑(TopCat.Presheaf.stalk 𝒪Y.obj y)]
        ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) ⊗[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]
          ↑(TopCat.Presheaf.stalk G.val.presheaf (f y)) :=
  letI := stalkAlgebra φ y
  (pullbackStalkHomEquiv φ G y _ fun a t ↦ (algebraMap_smul _ a t).symm).symm
    (TensorProduct.mk _ _ _ 1)

private lemma ofPullbackStalk_germ (U : Opens X) (hy : f y ∈ U) (m : G.val.obj (op U)) :
    letI := stalkAlgebra φ y
    ofPullbackStalk φ G y (TopCat.Presheaf.germ
        ((pullback φ).obj G).val.presheaf ((Opens.map f).obj U) y hy
          (pullbackUnitApp φ G U m)) =
      1 ⊗ₜ TopCat.Presheaf.germ G.val.presheaf U (f y) hy m := by
  let := stalkAlgebra φ y
  have hT : ∀ (a : ↑(TopCat.Presheaf.stalk 𝒪X.obj (f y)))
      (t : ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) ⊗[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]
        ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))), a • t = ringStalkMap φ y a • t :=
    fun a t ↦ (algebraMap_smul _ a t).symm
  refine (pullbackStalkHomEquiv_apply_germ φ G y _ hT _ U hy m).symm.trans ?_
  rw [ofPullbackStalk, Equiv.apply_symm_apply]
  exact TensorProduct.mk_apply _ _

/-- The stalk of the pullback of a sheaf of modules along a morphism of ringed spaces
$`(f, \varphi)` is the extension of scalars of the stalk at {lean}`f y` along the stalk map
$`\mathcal{O}_{X,f(y)} \to \mathcal{O}_{Y,y}`:
$`\mathcal{O}_{Y,y} \otimes_{\mathcal{O}_{X,f(y)}} G_{f(y)} \simeq (f^* G)_y`,
$`a \otimes m_{f(y)} \mapsto a \cdot (\eta m)_y`, for every $`\mathcal{O}_X`-module {lean}`G`
(Stacks Project, Tag 0098). -/
def pullbackStalkEquiv :
    letI := stalkAlgebra φ y
    ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) ⊗[↑(TopCat.Presheaf.stalk 𝒪X.obj (f y))]
        ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))
      ≃ₗ[↑(TopCat.Presheaf.stalk 𝒪Y.obj y)]
        ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y) :=
  letI := stalkAlgebra φ y
  letI := pullbackStalkModule φ G y
  LinearEquiv.ofLinearMap (pullbackStalkComparison φ G y) (ofPullbackStalk φ G y)
    ((pullbackStalkHomEquiv φ G y _ fun _ _ ↦ rfl).injective <| LinearMap.ext fun s ↦ by
      obtain ⟨U, hy, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf s
      -- Both sides send `m_{f(y)}` to `(η m)_y`.
      refine (pullbackStalkHomEquiv_apply_germ φ G y _ _ _ U hy m).trans ?_
      refine (congrArg (pullbackStalkComparison φ G y) (ofPullbackStalk_germ φ G y U hy m)).trans ?_
      refine (pullbackStalkComparison_tmul_germ φ G y 1 U hy m).trans ?_
      rw [one_smul]
      exact (toPullbackStalk_germ φ G y U hy m).symm)
    (TensorProduct.AlgebraTensorModule.ext fun a s ↦ by
      obtain ⟨U, hy, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf s
      -- Both sides send `a ⊗ m_{f(y)}` to `a ⊗ m_{f(y)}`.
      refine (congrArg (ofPullbackStalk φ G y)
        (pullbackStalkComparison_tmul_germ φ G y a U hy m)).trans ?_
      refine ((ofPullbackStalk φ G y).map_smul a _).trans ?_
      refine (congrArg (a • ·) (ofPullbackStalk_germ φ G y U hy m)).trans ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearMap.id_apply])

/-- The equivalence sends $`a \otimes m_{f(y)}` to $`a \cdot (\eta m)_y`. -/
@[simp]
theorem pullbackStalkEquiv_tmul_germ (a : ↑(TopCat.Presheaf.stalk 𝒪Y.obj y))
    (U : Opens X) (hy : f y ∈ U) (m : G.val.obj (op U)) :
    dsimp% only [sheafCompose_obj_obj, presheaf_obj_coe,
      Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (letI := stalkAlgebra φ y
    pullbackStalkEquiv φ G y (a ⊗ₜ TopCat.Presheaf.germ G.val.presheaf U (f y) hy m) =
      a • TopCat.Presheaf.germ ((pullback φ).obj G).val.presheaf
        ((Opens.map f).obj U) y hy (pullbackUnitApp φ G U m)) :=
  pullbackStalkComparison_tmul_germ φ G y a U hy m

/-- The inverse equivalence sends $`(\eta m)_y` to $`1 \otimes m_{f(y)}`. -/
@[simp]
theorem pullbackStalkEquiv_symm_germ (U : Opens X) (hy : f y ∈ U) (m : G.val.obj (op U)) :
    dsimp% only [sheafCompose_obj_obj, presheaf_obj_coe,
      Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (letI := stalkAlgebra φ y
    (pullbackStalkEquiv φ G y).symm (TopCat.Presheaf.germ
        ((pullback φ).obj G).val.presheaf ((Opens.map f).obj U) y hy
          (pullbackUnitApp φ G U m)) =
      1 ⊗ₜ TopCat.Presheaf.germ G.val.presheaf U (f y) hy m) :=
  ofPullbackStalk_germ φ G y U hy m

/-- The map $`G_{f(y)} \to (f^* G)_y` is $`m \mapsto 1 \otimes m` followed by the stalk equivalence.
-/
theorem toPullbackStalk_apply (m : ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))) :
    letI := stalkAlgebra φ y
    toPullbackStalk φ G y m = pullbackStalkEquiv φ G y (1 ⊗ₜ m) := by
  let := stalkAlgebra φ y
  obtain ⟨U, hy, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf m
  -- Both sides are the germ of the image of `m` under the unit.
  exact (toPullbackStalk_germ φ G y U hy m).trans
    ((pullbackStalkComparison_tmul_germ φ G y 1 U hy m).trans (one_smul _ _)).symm

/-- The stalk $`(f^* G)_y` is the extension of scalars of $`G_{f(y)}` along the stalk map
$`\mathcal{O}_{X,f(y)} \to \mathcal{O}_{Y,y}`, through $`m \mapsto (\eta m)_y` (Stacks Project, Tag
0098). -/
theorem pullbackStalk_isBaseChange :
    letI := stalkAlgebra φ y
    letI := pullbackStalkModule φ G y
    haveI := pullbackStalk_isScalarTower φ G y
    IsBaseChange ↑(TopCat.Presheaf.stalk 𝒪Y.obj y) (toPullbackStalk φ G y) :=
  letI := stalkAlgebra φ y
  letI := pullbackStalkModule φ G y
  haveI := pullbackStalk_isScalarTower φ G y
  IsBaseChange.of_equiv (pullbackStalkEquiv φ G y) fun m ↦ (toPullbackStalk_apply φ G y m).symm

/-- The map $`G_{f(y)} \to (f^* G)_y`, $`m_{f(y)} \mapsto (\eta m)_y`, as a semilinear map along the
stalk map $`\mathcal{O}_{X,f(y)} \to \mathcal{O}_{Y,y}`. -/
def toPullbackStalkSemilinear :
    ↑(TopCat.Presheaf.stalk G.val.presheaf (f y)) →ₛₗ[(ringStalkMap φ y).hom]
      ↑(TopCat.Presheaf.stalk ((pullback φ).obj G).val.presheaf y) :=
  letI := pullbackStalkModule φ G y
  { toFun := toPullbackStalk φ G y
    map_add' := map_add _
    -- `𝒪_{X,f(y)}` acts on `(f^* G)_y` through the stalk map, by `pullbackStalkModule`.
    map_smul' := (toPullbackStalk φ G y).map_smul }

/-- The semilinear form of {name}`toPullbackStalk` has the same underlying function. -/
@[simp]
theorem toPullbackStalkSemilinear_apply (m : ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))) :
    toPullbackStalkSemilinear φ G y m = toPullbackStalk φ G y m :=
  (rfl)

/-- The stalk equivalence is natural in the $`\mathcal{O}_X`-module, on pure tensors: for
$`g : G \longrightarrow G'`, it sends $`a \otimes g_{f(y)}(s)` to the image under the stalk map of
$`f^* g` of the image of $`a \otimes s`. -/
theorem pullbackStalkEquiv_naturality_apply {G' : SheafOfModules.{u} (ringCatSheaf 𝒪X)}
    (g : G ⟶ G') (a : ↑(TopCat.Presheaf.stalk 𝒪Y.obj y))
    (s : ↑(TopCat.Presheaf.stalk G.val.presheaf (f y))) :
    letI := stalkAlgebra φ y
    pullbackStalkEquiv φ G' y
        (a ⊗ₜ PresheafOfModules.stalkMapCommRing (S := 𝒪X.obj) (f y) g.val s) =
      PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
        ((pullback φ).map g).val (pullbackStalkEquiv φ G y (a ⊗ₜ s)) := by
  let := stalkAlgebra φ y
  obtain ⟨U, hy, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf s
  -- The unit is natural: `η_{G'} (g m) = (f_* f^* g) (η_G m)`.
  have hη : pullbackUnitApp φ G' U (g.val.app (op U) m) =
      ((pullback φ).map g).val.app (op ((Opens.map f).obj U))
        (pullbackUnitApp φ G U m) :=
    congr(($((pullbackPushforwardAdjunction φ).unit.naturality g)).val.app
      (op U) m)
  dsimp only [presheaf_obj_coe] at m hη ⊢
  rw [PresheafOfModules.stalkMapCommRing_germ, pullbackStalkEquiv_tmul_germ,
    pullbackStalkEquiv_tmul_germ, map_smul, hη]
  exact congrArg (a • ·) (PresheafOfModules.stalkMapCommRing_germ (S := 𝒪Y.obj) y _ _ hy _).symm

/-- The stalk equivalence is natural in the $`\mathcal{O}_X`-module: for
$`g : G \longrightarrow G'`, it intertwines the base change of the stalk map of {lean}`g` at
{lean}`f y` with the stalk map of $`f^* g` at {lean}`y`. -/
theorem pullbackStalkEquiv_naturality {G' : SheafOfModules.{u} (ringCatSheaf 𝒪X)}
    (g : G ⟶ G') :
    letI := stalkAlgebra φ y
    (pullbackStalkEquiv φ G' y).toLinearMap ∘ₗ
        LinearMap.baseChange _ (PresheafOfModules.stalkMapCommRing (S := 𝒪X.obj) (f y) g.val) =
      PresheafOfModules.stalkMapCommRing (S := 𝒪Y.obj) y
          ((pullback φ).map g).val ∘ₗ
        (pullbackStalkEquiv φ G y).toLinearMap := by
  let := stalkAlgebra φ y
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul a s => exact pullbackStalkEquiv_naturality_apply φ G y g a s
  | add t t' ht ht' => rw [map_add, map_add, ht, ht']

end SheafOfModules

end

end TauCeti
