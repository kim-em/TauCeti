/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.CategoryTheory.Thin
import scripts.DocRoles

set_option doc.verso true

/-!
# The fibre of a quasi-coherent module at a point

For a point $`x` of a scheme $`X`, write $`\iota : \operatorname{Spec} \kappa(x) \longrightarrow X`
for the canonical morphism
{name (full := AlgebraicGeometry.Scheme.fromSpecResidueField)}`Scheme.fromSpecResidueField`. For a
quasi-coherent $`\mathcal{O}_X`-module $`M`, the global sections of the pullback $`\iota^* M` are
the fibre $`\kappa(x) \otimes_{\mathcal{O}_{X,x}} M_x` of $`M` at $`x`, as $`\kappa(x)`-vector
spaces
({forward (full := AlgebraicGeometry.Scheme.Modules.residueFieldPullbackSectionsEquiv)}`Scheme.Modules.residueFieldPullbackSectionsEquiv`).
Under this identification, the value $`c \otimes m_x` of the germ of a local section $`m` of $`M`
near $`x` is $`c` times the pullback of $`m`
({forward (full := AlgebraicGeometry.Scheme.Modules.residueFieldPullbackSectionsEquiv_tmul_germ)}`Scheme.Modules.residueFieldPullbackSectionsEquiv_tmul_germ`).

The map
$`\kappa(x) \otimes_{\mathcal{O}_{X,x}} M_x \to \Gamma(\operatorname{Spec} \kappa(x), \iota^* M)` is
defined without choices, from the pullback of local sections. It is bijective because on an affine
open $`U \ni x` both sides are the base change $`\kappa(x) \otimes_{\Gamma(X, U)} \Gamma(M, U)`: the
target by the affine computation of sections of a pullback
({name (full := AlgebraicGeometry.Scheme.Hom.pullbackSectionsEquiv)}`Scheme.Hom.pullbackSectionsEquiv`),
the source because $`M_x` is the base change
$`\mathcal{O}_{X,x} \otimes_{\Gamma(X, U)} \Gamma(M, U)`
({name (full := AlgebraicGeometry.Scheme.Modules.isBaseChange_germₗ)}`Scheme.Modules.isBaseChange_germₗ`).
Both computations use that $`\iota` sends a function near $`x` to its value at $`x`
({name (full := AlgebraicGeometry.Scheme.fromSpecResidueField_appLE)}`Scheme.fromSpecResidueField_appLE`).

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Modules.residueFieldPullbackSectionsEquiv`: the identification
  $`\kappa(x) \otimes_{\mathcal{O}_{X,x}} M_x \simeq \Gamma(\operatorname{Spec} \kappa(x), \iota^* M)`
  for quasi-coherent $`M`.

## References

* R. Hartshorne, _Algebraic Geometry_, Propositions II.5.1(b) and II.5.2(e).
* The Stacks Project, [Tag 01I9](https://stacks.math.columbia.edu/tag/01I9).
-/

public section

open CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (x : X) (M : X.Modules)

private lemma top_le_preimage {V : X.Opens} (hx : x ∈ V) :
    (⊤ : (Spec (X.residueField x)).Opens) ≤ X.fromSpecResidueField x ⁻¹ᵁ V :=
  (fromSpecResidueField_preimage_eq_top x hx).ge

/-- The global sections of $`\iota^* M` over $`\operatorname{Spec} \kappa(x)` as an
$`\mathcal{O}_{X,x}`-module, through $`\mathcal{O}_{X,x} \longrightarrow \kappa(x)`. -/
private local instance stalkModuleFibre :
    Module (X.presheaf.stalk x) Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) :=
  Module.compHom _ (algebraMap (X.presheaf.stalk x) (X.residueField x))

private local instance isScalarTower_stalk_fibre : IsScalarTower (X.presheaf.stalk x)
    (X.residueField x) Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) :=
  IsScalarTower.of_compHom _ _ _

/-- An element of $`\kappa(x)` acts on the global sections of $`\iota^* M` as the corresponding
global function on $`\operatorname{Spec} \kappa(x)`. -/
private lemma residueField_smul_fibre (c : X.residueField x)
    (t : Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤)) :
    c • t = (Scheme.ΓSpecIso (X.residueField x)).inv c • t := by
  rw [smul_Spec_def, Functor.map_apply_eq_self]

/-- A function near {lean}`x` acts on pulled-back sections through its germ at {lean}`x`. -/
private lemma pullbackSectionsLE_smul {V : X.Opens} (hx : x ∈ V) (r : Γ(X, V)) (m : Γ(M, V)) :
    Scheme.Hom.pullbackSectionsLE (X.fromSpecResidueField x) M V ⊤ (top_le_preimage x hx)
        (r • m) =
      X.presheaf.germ V x hx r • Scheme.Hom.pullbackSectionsLE (X.fromSpecResidueField x) M V ⊤
        (top_le_preimage x hx) m := by
  have hr : ((X.fromSpecResidueField x).appLE V ⊤ (top_le_preimage x hx)).hom r =
      (Scheme.ΓSpecIso (X.residueField x)).inv (X.evaluation V x hx r) := by
    rw [fromSpecResidueField_appLE x hx, CommRingCat.comp_apply]
  rw [map_smulₛₗ, hr]
  exact (residueField_smul_fibre x M _ _).symm

/-- The value at {lean}`x` of local sections near {lean}`x`: a germ $`m_x` goes to the pullback of
$`m` along $`\iota : \operatorname{Spec} \kappa(x) \longrightarrow X`. -/
private def fibreStalkMap :
    M.presheaf.stalk x →ₗ[X.presheaf.stalk x] Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) :=
  M.val.stalkLiftCommRing (S := X.presheaf) x
    (fun V hx ↦ (Scheme.Hom.pullbackSectionsLE (X.fromSpecResidueField x) M V ⊤
      (top_le_preimage x hx)).toAddMonoidHom)
    (fun i hx m ↦ Scheme.Hom.pullbackSectionsLE_map _ M _ ⊤ _ i (top_le_preimage x hx) m)
    (fun _ hx r m ↦ pullbackSectionsLE_smul x M hx r m)

private lemma fibreStalkMap_germ {V : X.Opens} (hx : x ∈ V) (m : Γ(M, V)) :
    fibreStalkMap x M (M.presheaf.germ V x hx m) =
      Scheme.Hom.pullbackSectionsLE (X.fromSpecResidueField x) M V ⊤ (top_le_preimage x hx) m :=
  M.val.stalkLiftCommRing_germ (S := X.presheaf) x _
    (fun i hx m ↦ Scheme.Hom.pullbackSectionsLE_map _ M _ ⊤ _ i (top_le_preimage x hx) m) _ V hx m

/-- The fibre map
$`\kappa(x) \otimes_{\mathcal{O}_{X,x}} M_x \to \Gamma(\operatorname{Spec} \kappa(x), \iota^* M)`,
$`c \otimes m_x \mapsto c \cdot \iota^* m`. -/
private def fibreMap :
    X.residueField x ⊗[X.presheaf.stalk x] M.presheaf.stalk x →ₗ[X.residueField x]
      Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) :=
  (fibreStalkMap x M).liftBaseChange (X.residueField x)

section AffineOpen

/-! Fix an open $`U` and a point $`y \in U`, and write
$`\iota : \operatorname{Spec} \kappa(y) \longrightarrow X`. Through evaluation at $`y` and through
$`\iota`, the residue field $`\kappa(y)`, the sections of $`\iota^* M` and the functions on
$`\iota^{-1} U` are $`\Gamma(X, U)`-modules. -/

variable {U : X.Opens} (y : U)

private local instance algebraSectionResidueField : Algebra Γ(X, U) (X.residueField y) :=
  (X.evaluation U y y.property).hom.toAlgebra

private local instance moduleSectionFibre :
    Module Γ(X, U) Γ((pullback (X.fromSpecResidueField y)).obj M, ⊤) :=
  Module.compHom _ (algebraMap Γ(X, U) (X.residueField y))

private local instance isScalarTower_section_fibre : IsScalarTower Γ(X, U) (X.residueField y)
    Γ((pullback (X.fromSpecResidueField y)).obj M, ⊤) :=
  IsScalarTower.of_compHom _ _ _

private local instance algebraSectionPreimage :
    Algebra Γ(X, U) Γ(Spec (X.residueField y), X.fromSpecResidueField y ⁻¹ᵁ U) :=
  ((X.fromSpecResidueField y).app U).hom.toAlgebra

private lemma isAffineOpen_preimage : IsAffineOpen (X.fromSpecResidueField y ⁻¹ᵁ U) := by
  rw [fromSpecResidueField_preimage_eq_top (y : X) y.property]
  exact isAffineOpen_top _

/-- Restriction from {lean}`(⊤ : (Spec (X.residueField y)).Opens)` to $`\iota^{-1} U = \top` is an
isomorphism. -/
private instance isIso_homOfLE_preimage :
    IsIso (homOfLE le_top : X.fromSpecResidueField y ⁻¹ᵁ U ⟶ ⊤) :=
  homOfLE_isIso_of_eq _ (fromSpecResidueField_preimage_eq_top (y : X) y.property)

/-- $`\kappa(y) \cong \Gamma(\operatorname{Spec} \kappa(y), \iota^{-1} U)` as
$`\Gamma(X, U)`-modules: the inverse of {name}`Scheme.residueFieldSectionsIso`, which is restriction
from {lean}`(⊤ : (Spec (X.residueField y)).Opens)` to $`\iota^{-1} U = \top`. -/
private def residueFieldEquivPreimage :
    X.residueField y ≃ₗ[Γ(X, U)] Γ(Spec (X.residueField y), X.fromSpecResidueField y ⁻¹ᵁ U) :=
  LinearEquiv.ofBijective
    { toFun := (X.residueFieldSectionsIso (y : X) y.property).inv
      map_add' := by simp
      map_smul' r c := by
        -- `ι` acts on `r` as the global function given by its value at `y`.
        have h := (Iso.eq_comp_inv _).2
          (fromSpecResidueField_app_residueFieldSectionsIso_hom (y : X) y.property)
        rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply, map_mul]
        exact congrArg (· * _) (ConcreteCategory.congr_hom h r).symm }
    (ConcreteCategory.bijective_of_isIso (X.residueFieldSectionsIso (y : X) y.property).inv)

private lemma residueFieldEquivPreimage_apply (c : X.residueField y) :
    residueFieldEquivPreimage y c = (Spec (X.residueField y)).presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso (X.residueField y)).inv c) := by
  rw [residueFieldEquivPreimage, LinearEquiv.ofBijective_apply, LinearMap.coe_mk, AddHom.coe_mk,
    residueFieldSectionsIso_inv, CommRingCat.comp_apply]

/-- Sections of $`\iota^* M` over $`\iota^{-1} U` as the base change
$`\Gamma(\operatorname{Spec} \kappa(y), \iota^{-1} U) \otimes_{\Gamma(X, U)} \Gamma(M, U)`, which is
Mathlib's {name}`Scheme.Hom.pullbackSectionsEquiv`. -/
private def preimageSectionsEquiv [M.IsQuasicoherent] (hU : IsAffineOpen U) :
    Γ(Spec (X.residueField y), X.fromSpecResidueField y ⁻¹ᵁ U) ⊗[Γ(X, U)] Γ(M, U) ≃ₗ[Γ(Spec
      (X.residueField y), X.fromSpecResidueField y ⁻¹ᵁ U)]
      Γ((pullback (X.fromSpecResidueField y)).obj M, X.fromSpecResidueField y ⁻¹ᵁ U) :=
  (X.fromSpecResidueField y).pullbackSectionsEquiv M hU (isAffineOpen_preimage y)

/-- Restriction from {lean}`(⊤ : (Spec (X.residueField y)).Opens)` to $`\iota^{-1} U = \top` turns
$`c \otimes m \mapsto c \cdot \iota^* m` into the base change computation of
{name}`Scheme.Hom.pullbackSectionsEquiv`, after
$`\kappa(y) \cong \Gamma(\operatorname{Spec} \kappa(y), \iota^{-1} U)` on the left tensor factor. -/
private lemma map_liftBaseChange_eq [M.IsQuasicoherent] (hU : IsAffineOpen U)
    (f : Γ(M, U) →ₗ[Γ(X, U)] Γ((pullback (X.fromSpecResidueField y)).obj M, ⊤))
    (hf : ∀ m, f m = Scheme.Hom.pullbackSectionsLE (X.fromSpecResidueField y) M U ⊤
      (top_le_preimage (y : X) y.property) m)
    (t : X.residueField y ⊗[Γ(X, U)] Γ(M, U)) :
    ((pullback (X.fromSpecResidueField y)).obj M).presheaf.map (homOfLE le_top).op
        (f.liftBaseChange (X.residueField y) t) =
      preimageSectionsEquiv M y hU ((residueFieldEquivPreimage y).rTensor Γ(M, U) t) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c m =>
    have h1 : ((pullback (X.fromSpecResidueField y)).obj M).presheaf.map (homOfLE le_top).op
        (f m) = (X.fromSpecResidueField y).pullbackSections M U m := by
      rw [hf, Scheme.Hom.pullbackSectionsLE_apply, ← ConcreteCategory.comp_apply,
        ← Functor.map_comp, Functor.map_apply_eq_self]
    have h2 : preimageSectionsEquiv M y hU (1 ⊗ₜ m) =
        (X.fromSpecResidueField y).pullbackSections M U m :=
      (X.fromSpecResidueField y).pullbackSectionsEquiv_one_tmul M hU (isAffineOpen_preimage y) m
    -- Both sides are `c • ι^* m`, after writing `c ⊗ m = c • (1 ⊗ m)` on the right.
    rw [LinearEquiv.rTensor_tmul,
      TensorProduct.tmul_eq_smul_one_tmul (residueFieldEquivPreimage y c)]
    simp [h1, h2, residueField_smul_fibre, residueFieldEquivPreimage_apply]

/-- On an affine open $`U \ni y`, the base change $`\kappa(y) \otimes_{\Gamma(X, U)} \Gamma(M, U)`
maps bijectively onto the sections of $`\iota^* M` by $`c \otimes m \mapsto c \cdot \iota^* m`; this
is {name}`Scheme.Hom.pullbackSectionsEquiv`, transported along
$`\Gamma(\operatorname{Spec} \kappa(y), \iota^{-1} U) = \Gamma(\operatorname{Spec} \kappa(y), \top) \cong \kappa(y)`.
-/
private lemma bijective_liftBaseChange_pullbackSectionsLE [M.IsQuasicoherent]
    (hU : IsAffineOpen U)
    (f : Γ(M, U) →ₗ[Γ(X, U)] Γ((pullback (X.fromSpecResidueField y)).obj M, ⊤))
    (hf : ∀ m, f m = Scheme.Hom.pullbackSectionsLE (X.fromSpecResidueField y) M U ⊤
      (top_le_preimage (y : X) y.property) m) :
    Function.Bijective (f.liftBaseChange (X.residueField y)) := by
  -- Restriction from `⊤` to `ι⁻¹ U = ⊤` is bijective.
  have hρ : Function.Bijective (((pullback (X.fromSpecResidueField y)).obj M).presheaf.map
      (homOfLE le_top : X.fromSpecResidueField y ⁻¹ᵁ U ⟶ ⊤).op) :=
    ConcreteCategory.bijective_of_isIso _
  refine (hρ.of_comp_iff' _).1 ?_
  rw [show _ ∘ _ = _ from funext (map_liftBaseChange_eq M y hU f hf)]
  exact (preimageSectionsEquiv M y hU).bijective.comp
    ((residueFieldEquivPreimage y).rTensor Γ(M, U)).bijective

/-- The fibre map is bijective, by the base change computations on an affine open $`U \ni y`. -/
private lemma bijective_fibreMap_of_isAffineOpen [M.IsQuasicoherent] (hU : IsAffineOpen U) :
    Function.Bijective (fibreMap (y : X) M) := by
  -- Evaluation `Γ(X, U) → κ(y)` is the germ `Γ(X, U) → 𝒪_{X,y}` followed by the residue map.
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk y) (X.residueField y) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (X.germ_residue (U := U) y y.property)).symm
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk y)
      Γ((pullback (X.fromSpecResidueField y)).obj M, ⊤) :=
    IsScalarTower.to₁₂₄ _ _ (X.residueField y) _
  -- The composite `Γ(M, U) → M_y → Γ(Spec κ(y), ι^* M)` is pullback of sections, which is a
  -- base change to `κ(y)`; since `M_y` is the base change to `𝒪_{X,y}`, so is the fibre map.
  let f := (fibreStalkMap (y : X) M).restrictScalars Γ(X, U) ∘ₗ M.germₗ y
  have hc : IsBaseChange (X.residueField y) f := by
    refine IsBaseChange.of_equiv (LinearEquiv.ofBijective (f.liftBaseChange _)
      (bijective_liftBaseChange_pullbackSectionsLE M y hU f fun m ↦ by
        rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, germₗ_apply]
        exact fibreStalkMap_germ _ M y.property m)) fun m ↦ ?_
    rw [LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul, one_smul]
  exact (IsBaseChange.of_comp (M.isBaseChange_germₗ y hU) hc).liftBaseChange_bijective

end AffineOpen

/-- *The fibre of a quasi-coherent module at a point.* For a quasi-coherent $`\mathcal{O}_X`-module
{lean}`M` and a point {lean}`x` of {lean}`X`, the global sections of the pullback of {lean}`M` along
$`\iota : \operatorname{Spec} \kappa(x) \longrightarrow X` are the fibre
$`\kappa(x) \otimes_{\mathcal{O}_{X,x}} M_x`, as $`\kappa(x)`-vector spaces. The value
$`c \otimes m_x` of the germ of a section $`m` near {lean}`x` is $`c` times the pullback of $`m`
({forward}`residueFieldPullbackSectionsEquiv_tmul_germ`). -/
def residueFieldPullbackSectionsEquiv [M.IsQuasicoherent] :
    X.residueField x ⊗[X.presheaf.stalk x] M.presheaf.stalk x ≃ₗ[X.residueField x]
      Γ((pullback (X.fromSpecResidueField x)).obj M, ⊤) :=
  LinearEquiv.ofBijective (fibreMap x M) (by
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    exact bijective_fibreMap_of_isAffineOpen M ⟨x, hxU⟩ hU)

/-- The identification of the fibre $`\kappa(x) \otimes_{\mathcal{O}_{X,x}} M_x` with the sections
of the pullback of {lean}`M` to $`\operatorname{Spec} \kappa(x)` sends $`c \otimes m_x`, for a
section {lean}`m` of {lean}`M` over an open $`V \ni x`, to {lean}`c` times the pullback of
{lean}`m`. -/
@[simp]
theorem residueFieldPullbackSectionsEquiv_tmul_germ [M.IsQuasicoherent] {V : X.Opens}
    (hx : x ∈ V) (c : X.residueField x) (m : Γ(M, V)) :
    residueFieldPullbackSectionsEquiv x M (c ⊗ₜ M.presheaf.germ V x hx m) =
      c • Scheme.Hom.pullbackSectionsLE (X.fromSpecResidueField x) M V ⊤
        (fromSpecResidueField_preimage_eq_top x hx).ge m := by
  rw [residueFieldPullbackSectionsEquiv, LinearEquiv.ofBijective_apply, fibreMap,
    LinearMap.liftBaseChange_tmul, fibreStalkMap_germ]

end AlgebraicGeometry.Scheme.Modules
