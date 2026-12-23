/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Quotient.Bundle
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of classified quotients

Let $`R` be a commutative ring, $`M` an $`R`-module and $`k` a natural number, and write $`G(k, M)`
(that is, {name}`Module.Grassmannian.scheme` applied to $`R`, $`M` and $`k`) for the Grassmannian
scheme over $`\operatorname{Spec} R`. For a scheme $`Y` over $`\operatorname{Spec} R` with structure
morphism $`\pi` and a morphism $`f : Y \longrightarrow G(k, M)` over $`\operatorname{Spec} R`,
{name}`Module.Grassmannian.classifiedQuotient` (with arguments f and hf) is the finite locally free
quotient $`Q_f` of $`\pi^* \widetilde{M}` classified by $`f`. This file proves that the formation of
$`Q_f` commutes with arbitrary base change: for a morphism of schemes $`g : Y' \longrightarrow Y`,
the quotient of $`(g \gg \pi)^* \widetilde{M}` classified by $`g \gg f` is the pullback $`g^* Q_f`,
compatibly with the projections from $`(g \gg \pi)^* \widetilde{M} \cong g^* \pi^* \widetilde{M}`.
Taking $`f` to be the identity of $`G(k, M)`, the quotient classified by any $`f` is the pullback
along $`f` of the universal quotient.

Over affine opens $`U` of $`Y` and $`V \le g^{-1} U` of $`Y'`, the point of the Grassmannian
classified by the restriction of $`g \gg f` to $`V` is the base change of the point classified by
the restriction of $`f` to $`U` ({forward}`Module.Grassmannian.sectionsPoint_comp`), and the
sections of $`g^* Q_f` over $`V` are the base change of the sections of $`Q_f` over $`U`
({name}`AlgebraicGeometry.Scheme.Hom.isBaseChange_pullbackSectionsLE`). By right exactness of the
tensor product, the kernel of $`(g \gg \pi)^* \widetilde{M} \longrightarrow g^* Q_f` over $`V` is
therefore the classified kernel of $`g \gg f`
({forward}`Module.Grassmannian.ker_pullbackClassifiedQuotientπ`), and the induced morphism
$`Q_{g \gg f} \longrightarrow g^* Q_f` is bijective on the sections over such $`V`, which cover
$`Y'`.

## Main definitions

* {forward}`Module.Grassmannian.pullbackClassifiedQuotientπ` (with arguments g, hπ, f, hf): the
  pullback along $`g` of the projection $`\pi^* \widetilde{M} \longrightarrow Q_f`, as a morphism
  $`\pi'^* \widetilde{M} \longrightarrow g^* Q_f` for $`\pi' = g \gg \pi`.
* {forward}`Module.Grassmannian.classifiedQuotientPullbackIso` (with arguments g, hπ, f, hf, hf',
  h): for $`g \gg f = f'`, the isomorphism $`Q_{f'} \cong g^* Q_f`.
* {forward}`Module.Grassmannian.classifiedQuotientIsoPullbackSchemeUniversalQuotient` (with
  arguments f and hf): the isomorphism of $`Q_f` with the pullback along $`f` of the universal
  quotient.

## Main results

* {forward}`Module.Grassmannian.sectionsPoint_comp`: naturality of the classified points along $`g`.
* {forward}`Module.Grassmannian.ker_pullbackClassifiedQuotientπ`: over affine opens
  $`V \le g^{-1} U`, the kernel of the pulled-back projection is the point classified by the
  restriction of $`g \gg f`.
* {forward}`Module.Grassmannian.classifiedQuotientπ_classifiedQuotientPullbackIso_hom`: the
  isomorphism carries the classified projection of $`g \gg f` to the pullback of the classified
  projection of $`f`.

## References

* [The Stacks Project, Tag 089R](https://stacks.math.columbia.edu/tag/089R), for the Grassmannian
  functor and the pullback of its universal quotient.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct

namespace Module.Grassmannian

variable {R : CommRingCat.{u}} {M : ModuleCat.{u} R} {k : ℕ}
  {Y Y' : Scheme.{u}} {π : Y ⟶ Spec R} {π' : Y' ⟶ Spec R} (g : Y' ⟶ Y) (hπ : g ≫ π = π')
  (f : Y ⟶ scheme R M k) (hf : f ≫ toSpec R M k = π) {f' : Y' ⟶ scheme R M k}
  (hf' : f' ≫ toSpec R M k = π')

/-- *Naturality of the classified points along a morphism of schemes.* For
$`g : Y' \longrightarrow Y` and affine opens {lean}`U` of {lean}`Y` and $`V \le g^{-1} U` of
{lean}`Y'`, the point classified by the restriction of $`g \gg f` to {lean}`V` is the base change of
the point classified by the restriction of {lean}`f` to {lean}`U`. -/
theorem sectionsPoint_comp (h : g ≫ f = f') {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    letI := π.sectionsAlgebra U
    letI := π'.sectionsAlgebra V
    sectionsPoint f' hf' hV = map (Scheme.Hom.appLEₐ g hπ hVU) (sectionsPoint f hf hU) := by
  subst hπ h
  let := π.sectionsAlgebra U
  let := (g ≫ π).sectionsAlgebra V
  refine toSchemeHom_injective ?_
  rw [toSchemeHom_map, ← AlgHom.toRingHom_eq_coe, Scheme.Hom.appLEₐ_toRingHom,
    CommRingCat.ofHom_hom]
  exact toSchemeHom_sectionsPoint_comp f hf g hU hV hVU

/-- The pullback along {lean}`g` of the projection onto the quotient classified by {lean}`f`, as a
quotient of $`\pi'^* \widetilde{M}` for $`\pi' = g \gg \pi`. -/
def pullbackClassifiedQuotientπ :
    (Scheme.Modules.pullback π').obj (tilde M) ⟶
      (Scheme.Modules.pullback g).obj (classifiedQuotient f hf) :=
  (Scheme.Modules.pullbackCongr hπ.symm).hom.app _ ≫
    (Scheme.Modules.pullbackComp g π).inv.app _ ≫
    (Scheme.Modules.pullback g).map (classifiedQuotientπ f hf)

/-- The pulled-back projection is the pullback along {lean}`g` of {lean}`classifiedQuotientπ f hf`,
read on $`\pi'^* \widetilde{M}` through
$`\pi'^* \widetilde{M} \cong (g \gg \pi)^* \widetilde{M} \cong g^* \pi^* \widetilde{M}`. -/
theorem pullbackClassifiedQuotientπ_def :
    pullbackClassifiedQuotientπ g hπ f hf =
      (Scheme.Modules.pullbackCongr hπ.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp g π).inv.app _ ≫
        (Scheme.Modules.pullback g).map (classifiedQuotientπ f hf) := by
  rw [pullbackClassifiedQuotientπ]

instance : Epi (pullbackClassifiedQuotientπ g hπ f hf) := by
  rw [pullbackClassifiedQuotientπ]
  have : (Scheme.Modules.pullback g).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).isLeftAdjoint
  infer_instance

/-- The pulled-back projection sends the pullback of a global section {lean}`m` of $`\widetilde{M}`
to the pullback along {lean}`g` of the image of {lean}`m` in the classified quotient. -/
theorem pullbackClassifiedQuotientπ_app_pullbackTildeSections {U : Y.Opens} {V : Y'.Opens}
    (hVU : V ≤ g ⁻¹ᵁ U) (m : M) :
    (pullbackClassifiedQuotientπ g hπ f hf).app V (π'.pullbackTildeSections M V m) =
      g.pullbackSectionsLE (classifiedQuotient f hf) U V hVU
        ((classifiedQuotientπ f hf).app U (π.pullbackTildeSections M U m)) := by
  subst hπ
  rw [pullbackClassifiedQuotientπ, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    Scheme.Hom.pullbackTildeSections_apply, Scheme.Hom.pullbackTildeSections_apply]
  have h1 := Scheme.Hom.pullbackSectionsLE_congr (g ≫ π) (tilde M) ⊤ V le_top
    (rfl : g ≫ π = g ≫ π) (tildeToTop M m)
  rw [h1, Scheme.Hom.pullbackSectionsLE_comp π (tilde M) ⊤ g U le_top hVU,
    Scheme.Hom.pullbackSectionsLE_naturality]

/-- *The kernel of the pulled-back projection over an affine open.* For affine opens {lean}`U` of
{lean}`Y` and $`V \le g^{-1} U` of {lean}`Y'`, the kernel of the pulled-back projection on the
sections over {lean}`V`, read on $`\Gamma(Y', V) \otimes_{R} M`, is the point classified by the
restriction of $`g \gg f` to {lean}`V`. -/
theorem ker_pullbackClassifiedQuotientπ (h : g ≫ f = f') {U : Y.Opens} (hU : IsAffineOpen U)
    {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    letI := π'.sectionsAlgebra V
    LinearMap.ker
        (((Scheme.Modules.sectionsFunctor V).map (pullbackClassifiedQuotientπ g hπ f hf)).hom ∘ₗ
          (π'.pullbackTildeSectionsEquiv M hV).toLinearMap) =
      (sectionsPoint f' hf' hV).toSubmodule := by
  let := π.sectionsAlgebra U
  let := π'.sectionsAlgebra V
  algebraize [(Scheme.Hom.appLEₐ g hπ hVU).toRingHom]
  have hA (x : Γ(Y, U)) : algebraMap Γ(Y, U) Γ(Y', V) x = g.appLE U V hVU x :=
    Scheme.Hom.appLEₐ_apply g hπ hVU x
  have hφ : IsScalarTower.toAlgHom R Γ(Y, U) Γ(Y', V) = Scheme.Hom.appLEₐ g hπ hVU :=
    AlgHom.ext fun x ↦ by rw [IsScalarTower.toAlgHom_apply, hA, Scheme.Hom.appLEₐ_apply]
  rw [sectionsPoint_comp g hπ f hf hf' h hU hV hVU, ← hφ, map_toAlgHom_toSubmodule]
  -- `Γ(g^* Q, V)` is the base change of `Γ(Q, U)` along `Γ(Y, U) → Γ(Y', V)`
  let P := (Scheme.Modules.pullback g).obj (classifiedQuotient f hf)
  let : Module Γ(Y, U) Γ(P, V) := Module.compHom _ (algebraMap Γ(Y, U) Γ(Y', V))
  have : IsScalarTower Γ(Y, U) Γ(Y', V) Γ(P, V) := IsScalarTower.of_compHom _ _ _
  let ψ : Γ(classifiedQuotient f hf, U) →ₗ[Γ(Y, U)] Γ(P, V) :=
    { toFun := g.pullbackSectionsLE (classifiedQuotient f hf) U V hVU
      map_add' := map_add _
      -- `r` acts on `Γ(P, V)` as `algebraMap _ _ r`, by definition of `Module.compHom`
      map_smul' r s :=
        ((g.pullbackSectionsLE _ U V hVU).map_smulₛₗ r s).trans congr($((hA r).symm) • _) }
  have hψ_apply (s : Γ(classifiedQuotient f hf, U)) : ψ s = g.pullbackSectionsLE _ U V hVU s :=
    rfl
  have hψ : IsBaseChange Γ(Y', V) ψ :=
    g.isBaseChange_pullbackSectionsLE (classifiedQuotient f hf) hU hV hVU hA ψ hψ_apply
  let e := (LinearEquiv.baseChange Γ(Y, U) Γ(Y', V) _ _
    (sectionsClassifiedQuotientEquiv f hf ⟨U, hU⟩).symm).trans hψ.equiv
  have hQ (m : M) : (sectionsClassifiedQuotientEquiv f hf ⟨U, hU⟩).symm
      (Submodule.Quotient.mk (1 ⊗ₜ m)) =
        (classifiedQuotientπ f hf).app U (π.pullbackTildeSections M U m) := by
    rw [LinearEquiv.symm_apply_eq]
    have := sectionsClassifiedQuotientEquiv_π_app f hf ⟨U, hU⟩ (1 ⊗ₜ m)
    exact this.symm.trans (congrArg (fun x ↦ (sectionsClassifiedQuotientEquiv f hf ⟨U, hU⟩)
      ((classifiedQuotientπ f hf).app U x))
        ((Scheme.Hom.pullbackTildeSectionsEquiv_tmul π M hU 1 m).trans (one_smul _ _)))
  have key (x : Γ(Y', V) ⊗[R] M) :
      (pullbackClassifiedQuotientπ g hπ f hf).app V (π'.pullbackTildeSectionsEquiv M hV x) =
        e (baseChangeMkQ Γ(Y', V) (sectionsPoint f hf hU).toSubmodule x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul b m =>
      rw [Scheme.Hom.pullbackTildeSectionsEquiv_tmul, Scheme.Modules.Hom.app_smul,
        baseChangeMkQ_tmul]
      simp only [e, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, hQ,
        IsBaseChange.equiv_tmul]
      rw [pullbackClassifiedQuotientπ_app_pullbackTildeSections g hπ f hf hVU, hψ_apply]
  ext x
  -- `LinearMap.comp_apply` cannot rewrite here: the composite is type-correct only after unfolding
  -- `(sectionsFunctor V).obj N` to `Γ(N, V)`, so unfold it and the kernel memberships by hand
  change (pullbackClassifiedQuotientπ g hπ f hf).app V (π'.pullbackTildeSectionsEquiv M hV x) = 0 ↔
    baseChangeMkQ Γ(Y', V) (sectionsPoint f hf hU).toSubmodule x = 0
  rw [key, LinearEquiv.map_eq_zero_iff]

/-- Over affine opens {lean}`U` of {lean}`Y` and $`V \le g^{-1} U` of {lean}`Y'`, the pulled-back
projection kills a section of $`\pi'^* \widetilde{M}` exactly when it lies in the classified kernel
of $`g \gg f`.
-/
theorem pullbackClassifiedQuotientπ_app_eq_zero_iff (h : g ≫ f = f') {U : Y.Opens}
    (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (s : Γ((Scheme.Modules.pullback π').obj (tilde M), V)) :
    (pullbackClassifiedQuotientπ g hπ f hf).app V s = 0 ↔
      s ∈ classifiedSectionsKernel f' hf' ⟨V, hV⟩ := by
  let := π'.sectionsAlgebra V
  obtain ⟨x, rfl⟩ := (π'.pullbackTildeSectionsEquiv M hV).surjective s
  have h₁ : (pullbackClassifiedQuotientπ g hπ f hf).app V (π'.pullbackTildeSectionsEquiv M hV x) =
      0 ↔ x ∈ (sectionsPoint f' hf' hV).toSubmodule :=
    SetLike.ext_iff.1 (ker_pullbackClassifiedQuotientπ g hπ f hf hf' h hU hV hVU) x
  rw [h₁, ← classifiedSectionsKernel_map_symm f' hf' ⟨V, hV⟩]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨_, hx, LinearEquiv.symm_apply_apply _ x⟩⟩
  rwa [← hyx, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- *The pulled-back projection kills the classified kernel of $`g \gg f`.* -/
theorem classifiedKernelι_pullbackClassifiedQuotientπ (h : g ≫ f = f') :
    classifiedKernelι f' hf' ≫ pullbackClassifiedQuotientπ g hπ f hf = 0 :=
  classifiedKernelι_comp_eq_zero_of_app_eq_zero f' hf' _
    (U := fun V : {V : Y'.affineOpens // ∃ U : Y.affineOpens, V.val ≤ g ⁻¹ᵁ U.val} ↦ V.val.val)
    (fun V ↦ V.val.property) g.iSup_affineOpens_le_preimage_eq_top fun ⟨V, U, hVU⟩ s hs ↦
      (pullbackClassifiedQuotientπ_app_eq_zero_iff g hπ f hf hf' h U.property V.property hVU
        s).2 hs

/-- The morphism from the quotient classified by $`g \gg f` to the pullback along {lean}`g` of the
quotient classified by {lean}`f`, induced by the pulled-back projection. -/
def classifiedQuotientPullbackHom (h : g ≫ f = f') :
    classifiedQuotient f' hf' ⟶ (Scheme.Modules.pullback g).obj (classifiedQuotient f hf) :=
  classifiedQuotientDesc f' hf' (pullbackClassifiedQuotientπ g hπ f hf)
    (classifiedKernelι_pullbackClassifiedQuotientπ g hπ f hf hf' h)

@[reassoc (attr := simp)]
theorem classifiedQuotientπ_classifiedQuotientPullbackHom (h : g ≫ f = f') :
    classifiedQuotientπ f' hf' ≫ classifiedQuotientPullbackHom g hπ f hf hf' h =
      pullbackClassifiedQuotientπ g hπ f hf :=
  classifiedQuotientπ_classifiedQuotientDesc _ _ _ _

instance isIso_classifiedQuotientPullbackHom (h : g ≫ f = f') :
    IsIso (classifiedQuotientPullbackHom g hπ f hf hf' h) :=
  isIso_classifiedQuotientDesc f' hf' _ _
    (U := fun V : {V : Y'.affineOpens // ∃ U : Y.affineOpens, V.val ≤ g ⁻¹ᵁ U.val} ↦ V.val.val)
    (fun V ↦ V.val.property) g.iSup_affineOpens_le_preimage_eq_top fun ⟨V, U, hVU⟩ s ↦
      (pullbackClassifiedQuotientπ_app_eq_zero_iff g hπ f hf hf' h U.property V.property hVU s).1

/-- *Base change of classified quotients.* For a morphism $`g : Y' \longrightarrow Y` and
$`f : Y \longrightarrow G(k, M)` over {lean}`Spec R`, the quotient of $`\pi'^* \widetilde{M}`
classified by $`g \gg f` is the pullback along {lean}`g` of the quotient classified by {lean}`f`,
compatibly with the projections
({forward}`Module.Grassmannian.classifiedQuotientπ_classifiedQuotientPullbackIso_hom`). -/
def classifiedQuotientPullbackIso (h : g ≫ f = f') :
    classifiedQuotient f' hf' ≅ (Scheme.Modules.pullback g).obj (classifiedQuotient f hf) :=
  asIso (classifiedQuotientPullbackHom g hπ f hf hf' h)

/-- Under the base change isomorphism, the classified projection of $`g \gg f` is the pullback of
the classified projection of {lean}`f`. -/
@[reassoc (attr := simp)]
theorem classifiedQuotientπ_classifiedQuotientPullbackIso_hom (h : g ≫ f = f') :
    classifiedQuotientπ f' hf' ≫ (classifiedQuotientPullbackIso g hπ f hf hf' h).hom =
      pullbackClassifiedQuotientπ g hπ f hf :=
  classifiedQuotientπ_classifiedQuotientPullbackHom g hπ f hf hf' h

/-- *The classified quotient is the pullback of the universal quotient.* For
$`f : Y \longrightarrow G(k, M)` over {lean}`Spec R`, the quotient classified by {lean}`f` is the
pullback along {lean}`f` of the universal quotient of $`G(k, M)`. -/
def classifiedQuotientIsoPullbackSchemeUniversalQuotient :
    classifiedQuotient f hf ≅ (Scheme.Modules.pullback f).obj (schemeUniversalQuotient R M k) :=
  classifiedQuotientPullbackIso f hf (𝟙 _) (Category.id_comp _) hf (Category.comp_id f)

/-- Under the isomorphism with the pullback of the universal quotient, the classified projection of
{lean}`f` is the pullback along {lean}`f` of the universal projection. -/
@[reassoc (attr := simp)]
theorem classifiedQuotientπ_classifiedQuotientIsoPullbackSchemeUniversalQuotient_hom :
    classifiedQuotientπ f hf ≫ (classifiedQuotientIsoPullbackSchemeUniversalQuotient f hf).hom =
      pullbackClassifiedQuotientπ f hf (𝟙 _) (Category.id_comp _) :=
  classifiedQuotientπ_classifiedQuotientPullbackIso_hom f hf (𝟙 _) (Category.id_comp _) hf
    (Category.comp_id f)

end Module.Grassmannian
