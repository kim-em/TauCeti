/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Points
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Scalar
public import TauCeti.LinearAlgebra.SymmetricAlgebra.LinearPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# Recognizing linear morphisms of affine linear spectra

For arbitrary modules $`M` and $`N` over a commutative ring $`R`, a scheme morphism
$`\operatorname{Spec}(\operatorname{Sym} M) \longrightarrow \operatorname{Spec}(\operatorname{Sym} N)`
over $`\operatorname{Spec} R` is induced by a unique linear map $`N \to M` if its action on points
commutes with multiplication by $`X` at the constant extension of the universal point to
$`(\operatorname{Sym}_R M)[X]` ({name}`TauCeti.SymmetricAlgebra.PreservesUniversalSMul`). This one
equality forces additivity and equivariance under every scalar in every test algebra. No
characteristic or finiteness hypothesis is needed.

{forward_lean (ns := TauCeti.AlgebraicGeometry)}`specSymmetricAlgebraHomEquiv` (in
{module}`TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Points`) identifies affine-scheme
points with linear functionals, naturally in the test algebra. The recognition theorem transports
{name}`TauCeti.SymmetricAlgebra.existsUnique_linearMap_of_preservesUniversalSMul` along this
identification.

The same holds for the relative spectra
$`\mathbb{V}(F) = \operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} F)` of
quasicoherent sheaves on $`\operatorname{Spec} R`, with the scalar condition replaced by the module
structure of $`\mathbb{V}(F)` over the affine line $`\mathbb{A}^1_{\operatorname{Spec} R}`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`modObjRelativeSpecSymmetricAlgebra`): a morphism
$`\mathbb{V}(F) \longrightarrow \mathbb{V}(F')` over $`\operatorname{Spec} R` commuting with the
actions of $`\mathbb{A}^1_{\operatorname{Spec} R}` is the relative spectrum of
$`\operatorname{Sym} a` for a unique $`a : F' \longrightarrow F`
({forward (full := TauCeti.AlgebraicGeometry.existsUnique_relativeSpec_map_of_isModHom)}`existsUnique_relativeSpec_map_of_isModHom`).
Under the comparison
$`\operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} \widetilde{M}) \cong \operatorname{Spec} (\operatorname{Sym}_R M)`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativeSpecSymmetricAlgebraTildeIsoSpec`), points
over $`\operatorname{Spec} S` become $`R`-linear maps $`M \to S` (the comparison lemmas of
{module}`TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Points`) and the action of
$`c \in S` becomes multiplication by $`c`
({name (full := TauCeti.AlgebraicGeometry.specSymmetricAlgebraHomEquiv_smul_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_hom)}`specSymmetricAlgebraHomEquiv_smul_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_hom`
in {module}`TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Scalar`), so this follows from
the affine criterion above.

The morphisms $`\operatorname{Spec}_X(\operatorname{Sym} a)` are the underlying morphisms of the
morphisms of linear schemes
$`\operatorname{linearSpec}(X)(F) \longrightarrow \operatorname{linearSpec}(X)(F')`, that is of the
morphisms preserving the gradings of the coordinate algebras, since $`\operatorname{linearSpec}(X)`
is full
({name (scope := "TauCeti.AlgebraicGeometry.VectorBundle.LinearScheme")}`TauCeti.AlgebraicGeometry.linearSpecEquiv`).
Over $`\operatorname{Spec} R` the results here therefore identify the morphisms commuting with
scalar multiplication with the grading-preserving ones. They assume an affine base, as they
are deduced from the comparison with $`\operatorname{Spec}(\operatorname{Sym}_R M)`.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.specSymmetricAlgebraPointsMap`: the action of a morphism
  $`\operatorname{Spec}(\operatorname{Sym}_R M) \longrightarrow \operatorname{Spec}(\operatorname{Sym}_R N)`
  on linear points;
* {forward}`TauCeti.AlgebraicGeometry.existsUnique_specSymmetricAlgebraMap_of_preservesUniversalSMul`
  recognizes morphisms of affine linear spectra by a single scalar identity.
* {forward (full := TauCeti.AlgebraicGeometry.specSymmetricAlgebraPointsMap_app_smul_of_isModHom)}`specSymmetricAlgebraPointsMap_app_smul_of_isModHom`:
  a morphism commuting with the actions of the affine line commutes with scalars on points;
* {forward}`TauCeti.AlgebraicGeometry.existsUnique_relativeSpec_map_tilde_of_isModHom` and
  {forward}`TauCeti.AlgebraicGeometry.existsUnique_relativeSpec_map_of_isModHom`: a morphism
  $`\operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} F) \longrightarrow \operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} F')`
  commuting with the actions of the affine line is the relative spectrum of $`\operatorname{Sym} a`
  for a unique $`a : F' \longrightarrow F`, and
  {forward}`TauCeti.AlgebraicGeometry.isModHom_iff_exists_relativeSpec_map` states the equivalence.

## References

* The Stacks Project, Tag 01M1 (vector bundles).
* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique II_, §1.7.
-/

public section

open CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {R : CommRingCat.{u}} {M : Type u} [AddCommMonoid M] [Module R M]
  {N : Type u} [AddCommMonoid N] [Module R N]
variable (ψ : (algSpec R).obj (op (CommAlgCat.of R (SymmetricAlgebra R M))) ⟶
  (algSpec R).obj (op (CommAlgCat.of R (SymmetricAlgebra R N))))

/-- A morphism of affine linear spectra induces a natural transformation of linear point
functors, without any assumption that the morphism itself is linear. -/
def specSymmetricAlgebraPointsMap :
    SymmetricAlgebra.linearPoints R M ⟶ SymmetricAlgebra.linearPoints R N where
  app S := TypeCat.ofHom fun g ↦ specSymmetricAlgebraHomEquiv N S
    ((specSymmetricAlgebraHomEquiv M S).symm g ≫ ψ)
  naturality S T h := by
    apply ConcreteCategory.hom_ext
    intro g
    simp only [CategoryTheory.comp_apply, TypeCat.ofHom_apply,
      specSymmetricAlgebraHomEquiv_symm_comp,
      Category.assoc, specSymmetricAlgebraHomEquiv_map_comp]

/-- The induced transformation is computed by composing the corresponding scheme point. -/
@[simp]
theorem specSymmetricAlgebraPointsMap_app (S : CommAlgCat.{u} R) (g : M →ₗ[R] S) :
    (specSymmetricAlgebraPointsMap ψ).app S g = specSymmetricAlgebraHomEquiv N S
      ((specSymmetricAlgebraHomEquiv M S).symm g ≫ ψ) :=
  (rfl)

/-- Scheme morphisms are determined by their action on affine linear-spectrum points. -/
theorem specSymmetricAlgebraPointsMap_injective :
    Function.Injective (specSymmetricAlgebraPointsMap (R := R) (M := M) (N := N)) := by
  intro ψ χ h
  let S := CommAlgCat.of R (SymmetricAlgebra R M)
  let p := specSymmetricAlgebraHomEquiv M S (𝟙 _)
  have hp : (specSymmetricAlgebraPointsMap ψ).app S p =
      (specSymmetricAlgebraPointsMap χ).app S p :=
    congrArg (fun τ : SymmetricAlgebra.linearPoints R M ⟶
      SymmetricAlgebra.linearPoints R N ↦ τ.app S p) h
  rw [specSymmetricAlgebraPointsMap_app, specSymmetricAlgebraPointsMap_app] at hp
  have hp' := (specSymmetricAlgebraHomEquiv N S).injective hp
  simpa only [p, Equiv.symm_apply_apply, Category.id_comp] using hp'

/-- The transformation induced by the spectrum of $`\operatorname{Sym} f` is precomposition with
{lean}`f`. -/
@[simp]
theorem specSymmetricAlgebraPointsMap_specSymmetricAlgebraMap (f : N →ₗ[R] M) :
    specSymmetricAlgebraPointsMap (specSymmetricAlgebraMap f) =
      SymmetricAlgebra.linearPointsMap R f := by
  apply NatTrans.ext
  funext S
  apply ConcreteCategory.hom_ext
  intro g
  simp only [specSymmetricAlgebraPointsMap_app (R := R),
    specSymmetricAlgebraHomEquiv_comp_specSymmetricAlgebraMap (R := R),
    Equiv.apply_symm_apply, SymmetricAlgebra.linearPointsMap_app_apply R f]

/-- A morphism is the spectrum of the map induced by {lean}`f` exactly when its action on points
is precomposition with {lean}`f`. -/
theorem specSymmetricAlgebraPointsMap_eq_linearPointsMap_iff (f : N →ₗ[R] M) :
    specSymmetricAlgebraPointsMap ψ = SymmetricAlgebra.linearPointsMap R f ↔
      ψ = specSymmetricAlgebraMap f := by
  rw [← specSymmetricAlgebraPointsMap_specSymmetricAlgebraMap,
    specSymmetricAlgebraPointsMap_injective.eq_iff]

/-- A morphism of affine linear spectra is induced by a unique linear map if it commutes
with multiplication by $`X` at the constant extension of the universal point. -/
theorem existsUnique_specSymmetricAlgebraMap_of_preservesUniversalSMul
    (hψ : SymmetricAlgebra.PreservesUniversalSMul R (specSymmetricAlgebraPointsMap ψ)) :
    ∃! f : N →ₗ[R] M, ψ = specSymmetricAlgebraMap f :=
  (existsUnique_congr (specSymmetricAlgebraPointsMap_eq_linearPointsMap_iff ψ)).mp
    (SymmetricAlgebra.existsUnique_linearMap_of_preservesUniversalSMul R
      (specSymmetricAlgebraPointsMap ψ) hψ)

/-- The scalar-equivariance criterion is equivalent to being induced by a linear map. -/
theorem specSymmetricAlgebraPointsMap_smul_iff_exists_specSymmetricAlgebraMap :
    (∀ (S : CommAlgCat.{u} R) (c : S) (g : M →ₗ[R] S),
      (specSymmetricAlgebraPointsMap ψ).app S (c • g) =
        c • ((specSymmetricAlgebraPointsMap ψ).app S g : N →ₗ[R] S)) ↔
      ∃ f : N →ₗ[R] M, ψ = specSymmetricAlgebraMap f := by
  rw [SymmetricAlgebra.linearPoints_smul_iff_exists_linearMap]
  exact exists_congr (specSymmetricAlgebraPointsMap_eq_linearPointsMap_iff ψ)

end

/-! ### Relative spectra over an affine base -/

noncomputable section

open MonoidalCategory CartesianMonoidalCategory

variable {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}

/-- *Module morphisms act linearly on points.* Under
$`\operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} \widetilde{M}) \cong \operatorname{Spec} (\operatorname{Sym}_R M)`,
a morphism
$`\operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} \widetilde{M}) \longrightarrow \operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} \widetilde{N})`
over {lean}`Spec R` commuting with the actions of the affine line becomes a morphism
$`\operatorname{Spec}(\operatorname{Sym}_R M) \longrightarrow \operatorname{Spec}(\operatorname{Sym}_R N)`
whose action on points commutes with every scalar of every commutative test algebra. -/
theorem specSymmetricAlgebraPointsMap_app_smul_of_isModHom
    (g : (MorphismProperty.Over.forget _ _ (Spec R)).obj ((relativeSpec (Spec R)).obj
        (op ((symmetricAlgebra (Spec R)).obj ((tildeEquiv (R := R)).functor.obj M)))) ⟶
      (MorphismProperty.Over.forget _ _ (Spec R)).obj ((relativeSpec (Spec R)).obj
        (op ((symmetricAlgebra (Spec R)).obj ((tildeEquiv (R := R)).functor.obj N)))))
    [IsModHom (𝔸(PUnit.{u + 1}; Spec R).asOver (Spec R)) g]
    (S : CommAlgCat.{u} R) (c : S) (φ : M →ₗ[R] S) :
    (specSymmetricAlgebraPointsMap ((relativeSpecSymmetricAlgebraTildeIsoSpec M).inv ≫ g ≫
        (relativeSpecSymmetricAlgebraTildeIsoSpec N).hom)).app S (c • φ) =
      c • ((specSymmetricAlgebraPointsMap ((relativeSpecSymmetricAlgebraTildeIsoSpec M).inv ≫ g ≫
        (relativeSpecSymmetricAlgebraTildeIsoSpec N).hom)).app S φ : N →ₗ[R] S) := by
  let eM := relativeSpecSymmetricAlgebraTildeIsoSpec M
  let eN := relativeSpecSymmetricAlgebraTildeIsoSpec N
  let ψ := eM.inv ≫ g ≫ eN.hom
  -- `φ` is the point `t ≫ eM.hom` and `c` the function `a` on `Spec S`, so `c • φ` is the point
  -- `(a • t) ≫ eM.hom`; then `g` commutes with `a •` because it is a module morphism
  let t := (specSymmetricAlgebraHomEquiv M S).symm φ ≫ eM.inv
  let a := (AffineSpace.homAsOverEquiv ((algSpec R).obj (op S))).symm
    fun _ : PUnit.{u + 1} ↦ (Scheme.ΓSpecIso (CommRingCat.of S)).inv c
  have ha : (Scheme.ΓSpecIso (CommRingCat.of S)).hom
      (AffineSpace.homAsOverEquiv ((algSpec R).obj (op S)) a .unit) = c :=
    (congrArg _ (congrFun (Equiv.apply_symm_apply _ _) PUnit.unit)).trans
      (Iso.inv_hom_id_apply _ _)
  -- composites are combined as terms: neither `rw` nor `simp` can reassociate across the
  -- `MorphismProperty.Over` wrapper and the cartesian monoidal structure
  have ht : t ≫ eM.hom = (specSymmetricAlgebraHomEquiv M S).symm φ := (eM.comp_inv_eq.1 rfl).symm
  have hφ : (specSymmetricAlgebraHomEquiv M S).symm (c • φ) = (a • t) ≫ eM.hom :=
    (Equiv.symm_apply_eq _).2
      ((specSymmetricAlgebraHomEquiv_smul_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_hom
        M S a t).trans
          (congrArg₂ (· • ·) ha ((congrArg _ ht).trans (Equiv.apply_symm_apply _ _)))).symm
  have hsmul : ((a • t) ≫ eM.hom) ≫ ψ = (a • (t ≫ g)) ≫ eN.hom :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eM.hom_inv_id_assoc _)).trans
      (IsModHom.map_smul_assoc g a t _))
  calc (specSymmetricAlgebraPointsMap ψ).app S (c • φ)
      = specSymmetricAlgebraHomEquiv N S ((a • (t ≫ g)) ≫ eN.hom) :=
        (congrArg (fun x ↦ specSymmetricAlgebraHomEquiv N S (x ≫ ψ)) hφ).trans
          (congrArg _ hsmul)
    _ = c • specSymmetricAlgebraHomEquiv N S ((t ≫ g) ≫ eN.hom) :=
        (specSymmetricAlgebraHomEquiv_smul_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_hom
          N S a (t ≫ g)).trans (congrArg (· • _) ha)
    _ = c • ((specSymmetricAlgebraPointsMap ψ).app S φ : N →ₗ[R] S) :=
        congrArg (fun x ↦ c • specSymmetricAlgebraHomEquiv N S x)
          ((Category.assoc _ _ _).trans (Category.assoc _ _ _))

/-- *Linear morphisms of linear spectra over {lean}`Spec R`.* For {lean}`R`-modules {lean}`M` and
{lean}`N`, a morphism
$`\operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} \widetilde{M}) \longrightarrow \operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} \widetilde{N})`
over {lean}`Spec R` that commutes with the actions of the affine line
$`\mathbb{A}^1_{\operatorname{Spec} R}` is the relative spectrum of
$`\operatorname{Sym} \widetilde{f}` for a unique linear map $`f : N \longrightarrow M`. -/
theorem existsUnique_relativeSpec_map_tilde_of_isModHom
    (g : (MorphismProperty.Over.forget _ _ (Spec R)).obj ((relativeSpec (Spec R)).obj
        (op ((symmetricAlgebra (Spec R)).obj ((tildeEquiv (R := R)).functor.obj M)))) ⟶
      (MorphismProperty.Over.forget _ _ (Spec R)).obj ((relativeSpec (Spec R)).obj
        (op ((symmetricAlgebra (Spec R)).obj ((tildeEquiv (R := R)).functor.obj N)))))
    [IsModHom (𝔸(PUnit.{u + 1}; Spec R).asOver (Spec R)) g] :
    ∃! f : N ⟶ M, g = (MorphismProperty.Over.forget _ _ (Spec R)).map ((relativeSpec (Spec R)).map
      ((symmetricAlgebra (Spec R)).map ((tildeEquiv (R := R)).functor.map f)).op) := by
  -- Transport to affine spectra and specialize scalar equivariance to the universal point.
  let eM := relativeSpecSymmetricAlgebraTildeIsoSpec M
  let eN := relativeSpecSymmetricAlgebraTildeIsoSpec N
  let ψ := eM.inv ≫ g ≫ eN.hom
  obtain ⟨f, hf, hu⟩ := existsUnique_specSymmetricAlgebraMap_of_preservesUniversalSMul ψ
    ((SymmetricAlgebra.preservesUniversalSMul_iff_linearPoints_smul R _).mpr
      (specSymmetricAlgebraPointsMap_app_smul_of_isModHom g))
  have hm (f' : N ⟶ M) :
      eM.inv ≫ (MorphismProperty.Over.forget _ _ (Spec R)).map ((relativeSpec (Spec R)).map
        ((symmetricAlgebra (Spec R)).map ((tildeEquiv (R := R)).functor.map f')).op) ≫ eN.hom =
      specSymmetricAlgebraMap f'.hom :=
    (Iso.inv_comp_eq eM).2 (relativeSpec_map_comp_relativeSpecSymmetricAlgebraTildeIsoSpec_hom f')
  refine ⟨ModuleCat.ofHom f, ?_, fun f' hf' ↦ ModuleCat.hom_ext (hu f'.hom ?_)⟩
  · have h := (hf.trans (hm (ModuleCat.ofHom f)).symm)
    exact (cancel_epi eM.inv).1 ((cancel_mono eN.hom).1
      ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)))
  · exact (congrArg (fun x ↦ eM.inv ≫ x ≫ eN.hom) hf').trans (hm f')

/-- *Linear morphisms of linear spectra over {lean}`Spec R`.* For quasicoherent sheaves {lean}`F`
and {lean}`F'` on {lean}`Spec R`, a morphism
$`\operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} F) \longrightarrow \operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} F')`
over {lean}`Spec R` that commutes with the actions of the affine line
$`\mathbb{A}^1_{\operatorname{Spec} R}` is the relative spectrum of $`\operatorname{Sym} a` for a
unique $`a : F' \longrightarrow F`. -/
theorem existsUnique_relativeSpec_map_of_isModHom {F F' : QuasicoherentSheaf (Spec R)}
    (g : (MorphismProperty.Over.forget _ _ (Spec R)).obj
        ((relativeSpec (Spec R)).obj (op ((symmetricAlgebra (Spec R)).obj F))) ⟶
      (MorphismProperty.Over.forget _ _ (Spec R)).obj
        ((relativeSpec (Spec R)).obj (op ((symmetricAlgebra (Spec R)).obj F'))))
    [IsModHom (𝔸(PUnit.{u + 1}; Spec R).asOver (Spec R)) g] :
    ∃! a : F' ⟶ F, g = (MorphismProperty.Over.forget _ _ (Spec R)).map
      ((relativeSpec (Spec R)).map ((symmetricAlgebra (Spec R)).map a).op) := by
  -- transport `g` along `M~ ≅ F` and `N~ ≅ F'`, for `M` and `N` the global sections
  let e : (tildeEquiv (R := R)).functor.obj ((tildeEquiv (R := R)).inverse.obj F) ≅ F :=
    (tildeEquiv (R := R)).counitIso.app F
  let e' : (tildeEquiv (R := R)).functor.obj ((tildeEquiv (R := R)).inverse.obj F') ≅ F' :=
    (tildeEquiv (R := R)).counitIso.app F'
  let m {G G' : QuasicoherentSheaf (Spec R)} (a : G' ⟶ G) :=
    (MorphismProperty.Over.forget _ _ (Spec R)).map
      ((relativeSpec (Spec R)).map ((symmetricAlgebra (Spec R)).map a).op)
  have hm {G G' G'' : QuasicoherentSheaf (Spec R)} (a : G'' ⟶ G') (b : G' ⟶ G) :
      m (a ≫ b) = m b ≫ m a := by
    simp only [m, Functor.map_comp, op_comp]
  have hm₁ (G : QuasicoherentSheaf (Spec R)) : m (𝟙 G) = 𝟙 _ := by
    simp only [m, CategoryTheory.Functor.map_id, op_id]
  have : IsModHom (𝔸(PUnit.{u + 1}; Spec R).asOver (Spec R)) (m e.inv) :=
    isModHom_relativeSpec_map e.inv
  have : IsModHom (𝔸(PUnit.{u + 1}; Spec R).asOver (Spec R)) (m e'.hom) :=
    isModHom_relativeSpec_map e'.hom
  obtain ⟨f, hf, hu⟩ := existsUnique_relativeSpec_map_tilde_of_isModHom (m e.inv ≫ g ≫ m e'.hom)
  refine ⟨e'.inv ≫ (tildeEquiv (R := R)).functor.map f ≫ e.hom, ?_, fun a ha ↦ ?_⟩
  · have h₁ : m e.hom ≫ m e.inv = 𝟙 _ :=
      (hm e.inv e.hom).symm.trans ((congrArg m e.inv_hom_id).trans (hm₁ F))
    have h₂ : m e'.hom ≫ m e'.inv = 𝟙 _ :=
      (hm e'.inv e'.hom).symm.trans ((congrArg m e'.inv_hom_id).trans (hm₁ F'))
    calc g = (m e.hom ≫ m e.inv) ≫ g ≫ m e'.hom ≫ m e'.inv := by
          rw [h₁, h₂, Category.id_comp, Category.comp_id]
      _ = m e.hom ≫ (m e.inv ≫ g ≫ m e'.hom) ≫ m e'.inv := by
          simp only [Category.assoc]
      _ = m e.hom ≫ m ((tildeEquiv (R := R)).functor.map f) ≫ m e'.inv :=
          congrArg (fun x ↦ m e.hom ≫ x ≫ m e'.inv) hf
      _ = _ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m e'.inv)
          (hm _ e.hom).symm).trans (hm e'.inv _).symm)
  · let b := e'.hom ≫ a ≫ e.inv
    have hb := (tildeEquiv (R := R)).functor.map_preimage b
    have k₁ : m e.inv ≫ g ≫ m e'.hom = m e.inv ≫ m a ≫ m e'.hom :=
      congrArg (fun x ↦ m e.inv ≫ x ≫ m e'.hom) ha
    have k₂ : m b = m e.inv ≫ m a ≫ m e'.hom := by
      simp only [b, hm, Category.assoc]
    have k₃ : m ((tildeEquiv (R := R)).functor.map ((tildeEquiv (R := R)).functor.preimage b)) =
        m b :=
      congrArg m hb
    have hf₀ := hu ((tildeEquiv (R := R)).functor.preimage b) (k₁.trans (k₂.symm.trans k₃.symm))
    rw [hf₀] at hb
    simp [hb, b]

/-- Over {lean}`Spec R`, a morphism
$`\operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} F) \longrightarrow \operatorname{Spec}_{\operatorname{Spec} R} (\operatorname{Sym} F')`
commutes with the actions of the affine line exactly when it is the relative spectrum of
$`\operatorname{Sym} a` for some $`a : F' \longrightarrow F`. -/
theorem isModHom_iff_exists_relativeSpec_map {F F' : QuasicoherentSheaf (Spec R)}
    (g : (MorphismProperty.Over.forget _ _ (Spec R)).obj
        ((relativeSpec (Spec R)).obj (op ((symmetricAlgebra (Spec R)).obj F))) ⟶
      (MorphismProperty.Over.forget _ _ (Spec R)).obj
        ((relativeSpec (Spec R)).obj (op ((symmetricAlgebra (Spec R)).obj F')))) :
    IsModHom (𝔸(PUnit.{u + 1}; Spec R).asOver (Spec R)) g ↔
      ∃ a : F' ⟶ F, g = (MorphismProperty.Over.forget _ _ (Spec R)).map
        ((relativeSpec (Spec R)).map ((symmetricAlgebra (Spec R)).map a).op) := by
  refine ⟨fun _ ↦ (existsUnique_relativeSpec_map_of_isModHom g).exists, ?_⟩
  rintro ⟨a, rfl⟩
  infer_instance

end

end TauCeti.AlgebraicGeometry
