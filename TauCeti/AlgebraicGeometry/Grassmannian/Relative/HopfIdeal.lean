/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.HopfIdeal
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.IdealLocus
public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Properties
public import TauCeti.AlgebraicGeometry.Modules.Tilde.PullbackSections
public import TauCeti.Algebra.Bialgebra.BaseChange

import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import scripts.DocRoles

set_option doc.verso true

/-!
# The closed subscheme of Hopf ideals in the relative Grassmannian

Let $`E` be a quasi-coherent $`\mathcal{O}_X`-module on a scheme $`X` whose sections over the affine
opens are Hopf algebras, compatibly with restriction: for each affine open $`U` a Hopf algebra
$`H(U)` over $`\Gamma(X, U)` with a linear equivalence $`e U : \Gamma(E, U) \simeq H U`, and for
affine opens $`V \le U` an isomorphism of bialgebras
$`\varphi h : \Gamma(X, V) \otimes_{\Gamma(X, U)} H U \simeq H V` extending the restriction of
sections. The motivating example is the pushforward $`\pi_* \mathcal{O}_G` of the structure sheaf of
an affine group scheme $`\pi : G \longrightarrow X`, whose sections over $`U` are the coordinate
Hopf algebra of $`\pi^{-1} U`. The example treated here is the pullback $`f^* \widetilde{H}` of a
Hopf algebra $`H` over $`R` along $`f : X \longrightarrow \operatorname{Spec} R`, the case of the
base change of $`\operatorname{Spec} H` to $`X`: its sections over $`U` are
$`\Gamma(X, U) \otimes_{R} H`, and restriction is the bialgebra isomorphism comparing the two-step
and one-step base changes of $`H`.

This file cuts out the closed subscheme of the relative Grassmannian $`G(k, E)` over which the
universal submodule is a Hopf ideal
({forward}`AlgebraicGeometry.Scheme.Modules.grassmannianHopfIdealLocus`). Over each affine open
$`U`, the condition is Tau Ceti's closed condition {name}`Module.Grassmannian.hopfIdealLocus` on the
points of the Grassmannian of $`H(U)`, read through $`e(U)`. Being a Hopf ideal is preserved by the
comparison of the Grassmannians of $`\Gamma(E, V)` and $`\Gamma(E, U)` because $`\varphi h` is an
isomorphism of bialgebras ({name}`IsBaseChange.hopfIdealLocus_grassmannianEquiv`), so these
conditions glue along the affine opens of $`X`
({name}`AlgebraicGeometry.Scheme.Modules.grassmannianIdealLocus`). Its part over an affine open $`U`
is the closed subscheme of Hopf ideals {name}`Module.Grassmannian.schemeHopfIdealLocus` of the
Grassmannian scheme of $`H(U)`, transported along the isomorphism
$`G(k, \Gamma(E, U)) \cong G(k, H U)` induced by $`e(U)`.

For $`E` of finite type the closed subscheme is proper over $`X`, as a closed subscheme of the
relative Grassmannian, which is proper
({name}`AlgebraicGeometry.Scheme.Modules.isProper_grassmannianToBase`); instance inference finds
this. If $`E` is of finite presentation, the Hopf-ideal locus is of finite presentation over $`X`
({forward}`AlgebraicGeometry.Scheme.Modules.locallyOfFinitePresentation_subschemeι_grassmannianHopfIdealLocus_toBase`).

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianHopfIdealLocus` applied to E, k, H, e, φ
  and hφ: the closed subscheme of Hopf ideals in the relative Grassmannian $`G(k, E)`.
* {forward}`AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHopfIdealLocus` applied to f, H
  and k: the closed subscheme of Hopf ideals in $`G(k, f^* \widetilde{H})` for a Hopf algebra $`H`
  over $`R`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Modules.comap_grassmannianι_grassmannianHopfIdealLocus`: its
  inverse image on the part $`G(k, \Gamma(E, U))` over an affine open $`U` is the closed subscheme
  of Hopf ideals of $`G(k, H(U))`, transported along $`e(U)`.
* {forward}`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianHopfIdealLocus_fromSpec`: its
  part over an affine open $`U` is the closed subscheme of Hopf ideals of $`G(k, H(U))`, over
  $`\operatorname{Spec} \Gamma(X, U)`.
* {forward}`AlgebraicGeometry.Scheme.Modules.grassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff`:
  *the universal property on points*; the morphism from $`\operatorname{Spec} A` classifying a point
  $`N` over an affine open $`U` factors through the closed subscheme exactly when the image of $`N`
  in $`A \otimes_{\Gamma(X, U)} H U` underlies a two-sided Hopf ideal.
* {forward}`AlgebraicGeometry.Scheme.Hom.baseChangeTowerBialgEquiv_one_tmul_pullbackTildeSectionsEquiv_symm`:
  the sections $`\Gamma(X, U) \otimes_{R} H` of $`f^* \widetilde{H}` are compatible with
  restriction;
  {forward}`AlgebraicGeometry.Scheme.Hom.pullbackTildeGrassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff`
  is the universal property on points in that case.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, §1.1 and §6.5, for finite
  locally free subgroup schemes and their parameter scheme.
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique I_ (Springer, 1971), 9.7, for
  closed conditions on the Grassmannian.
-/

public section

universe u

open CategoryTheory Limits TensorProduct AlgebraicGeometry Module.Grassmannian
  Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (E : X.Modules) (k : ℕ)
  (H : X.affineOpens → Type u) [∀ U, Ring (H U)] [∀ U, HopfAlgebra Γ(X, U.val) (H U)]
  (e : ∀ U : X.affineOpens, Γ(E, U.val) ≃ₗ[Γ(X, U.val)] H U)
  (φ : ∀ {U V : X.affineOpens} (h : V.val ≤ U.val),
    letI := restrictionAlgebra h
    Γ(X, V.val) ⊗[Γ(X, U.val)] H U ≃ₐc[Γ(X, V.val)] H V)
  (hφ : ∀ {U V : X.affineOpens} (h : V.val ≤ U.val) (s : Γ(E, U.val)),
    letI := restrictionAlgebra h
    φ h (1 ⊗ₜ e U s) = e V (E.presheaf.map (homOfLE h).op s))

section

variable [E.IsQuasicoherent]

/-- The closed condition over an affine open {lean}`U`: the ideal cutting out the Hopf ideals of
{lean}`A ⊗[Γ(X, U)] H U`, at the image of a point under
{lean}`A ⊗[Γ(X, U)] Γ(E, U) ≃ A ⊗[Γ(X, U)] H U`. -/
private noncomputable def hopfPointIdeal (U : X.affineOpens) {A : Type u} [CommRing A]
    [Algebra Γ(X, U.val) A] (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)) : Ideal A :=
  (((e U).baseChange Γ(X, U.val) A _ _).grassmannianCongr N).hopfIdealLocus

omit [E.IsQuasicoherent] in
private theorem hopfPointIdeal_map (U : X.affineOpens) {A B : Type u} [CommRing A]
    [Algebra Γ(X, U.val) A] [CommRing B] [Algebra Γ(X, U.val) B] (f : A →ₐ[Γ(X, U.val)] B)
    (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)) :
    hopfPointIdeal E k H e U (map f N) = Ideal.map f (hopfPointIdeal E k H e U N) := by
  rw [hopfPointIdeal, hopfPointIdeal, ← map_grassmannianCongr_baseChange, hopfIdealLocus_map]

include hφ in
/-- The closed conditions over affine opens $`V \le U` are compatible: the restriction of sections,
read through {lean}`e U` and {lean}`e V`, extends to the bialgebra isomorphism {lean}`φ h`, so it
preserves the locus of Hopf ideals. -/
private theorem hopfPointIdeal_restrict {U V : X.affineOpens} (h : V.val ≤ U.val) :
    letI := restrictionAlgebra h
    letI := restrictionModule E h
    haveI := isScalarTower_restriction E h
    ∀ {A : Type u} [CommRing A] [Algebra Γ(X, V.val) A] [Algebra Γ(X, U.val) A]
      [IsScalarTower Γ(X, U.val) Γ(X, V.val) A] (N : G(k, A ⊗[Γ(X, V.val)] Γ(E, V.val); A)),
      hopfPointIdeal E k H e U ((E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h
        fun _ ↦ rfl).grassmannianEquiv A N) = hopfPointIdeal E k H e V N := by
  let := restrictionAlgebra h
  let := restrictionModule E h
  have := isScalarTower_restriction E h
  intro A _ _ _ _ N
  -- `H V` is a `Γ(X, U)`-module through restriction of functions, and `f = φ h (1 ⊗ₜ -)` exhibits
  -- it as the base change of `H U`
  let _ : Module Γ(X, U.val) (H V) := Module.compHom _ (algebraMap Γ(X, U.val) Γ(X, V.val))
  have _ : IsScalarTower Γ(X, U.val) Γ(X, V.val) (H V) := .of_algebraMap_smul fun _ _ ↦ rfl
  let f : H U →ₗ[Γ(X, U.val)] H V :=
    ((φ h).toLinearMap.restrictScalars Γ(X, U.val)) ∘ₗ TensorProduct.mk _ _ _ 1
  have hf : IsBaseChange Γ(X, V.val) f := IsBaseChange.of_equiv (φ h).toLinearEquiv fun _ ↦ rfl
  have hbc := E.isBaseChange_sectionsRestrictionLinearMap U.property V.property h fun _ ↦ rfl
  -- reading a point through `e V` and then cancelling the base change of `H U` is cancelling the
  -- base change of `Γ(E, U)` and then reading it through `e U`
  have hpt : ((e U).baseChange Γ(X, U.val) A _ _).grassmannianCongr (hbc.grassmannianEquiv A N) =
      hf.grassmannianEquiv A (((e V).baseChange Γ(X, V.val) A _ _).grassmannianCongr N) := by
    ext : 1
    simp only [LinearEquiv.toSubmodule_grassmannianCongr_apply,
      IsBaseChange.toSubmodule_grassmannianEquiv, ← Submodule.map_comp]
    congr 1
    refine LinearMap.ext fun x ↦ ?_
    induction x using hbc.tensorProduct_induction A with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a s =>
      have hs : e V (E.sectionsRestrictionLinearMap h (fun _ ↦ rfl) s) = f (e U s) := by
        simp [f, hφ]
      simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        IsBaseChange.cancelBaseChange_tmul, LinearEquiv.baseChange_tmul, hs]
  rw [hopfPointIdeal, hpt, hf.hopfIdealLocus_grassmannianEquiv (φ h) fun _ ↦ rfl, hopfPointIdeal]

/-- The *closed subscheme of Hopf ideals in the relative Grassmannian* $`G(k, E)` of a
quasi-coherent sheaf {lean}`E` whose sections over the affine opens $`U` are identified with Hopf
algebras $`H(U)` by $`e(U)`, compatibly with restriction ({lean}`φ`, {lean}`hφ`). Its part over an
affine open $`U` is the closed subscheme of Hopf ideals of the Grassmannian of $`H(U)`
({forward}`AlgebraicGeometry.Scheme.Modules.isPullback_grassmannianHopfIdealLocus_fromSpec`), and a
point over $`U` lies in it exactly when it is a two-sided Hopf ideal of
$`A \otimes_{\Gamma(X, U)} H U`
({forward}`AlgebraicGeometry.Scheme.Modules.grassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff`).
-/
noncomputable def grassmannianHopfIdealLocus : (grassmannian E k).IdealSheafData :=
  grassmannianIdealLocus E (fun U _ _ _ N ↦ hopfPointIdeal E k H e U N)
    (fun U _ _ _ _ _ _ f N ↦ hopfPointIdeal_map E k H e U f N)
    (fun h ↦ hopfPointIdeal_restrict E k H e φ hφ h)

/-- The inverse image of {name}`grassmannianHopfIdealLocus` on the part $`G(k, \Gamma(E, U))` of the
relative Grassmannian over an affine open {lean}`U` is the closed subscheme of Hopf ideals of
$`G(k, H(U))`, transported along the isomorphism $`G(k, \Gamma(E, U)) \cong G(k, H U)` induced by
{lean}`e U`. -/
@[simp]
theorem comap_grassmannianι_grassmannianHopfIdealLocus (U : X.affineOpens) :
    (grassmannianHopfIdealLocus E k H e φ hφ).comap (grassmannianι E k U) =
      (schemeHopfIdealLocus Γ(X, U.val) (H U) k).comap
        (schemeIsoOfLinearEquiv k (e U)).hom := by
  rw [comap_schemeIsoOfLinearEquiv_hom_schemeHopfIdealLocus]
  exact comap_grassmannianι_grassmannianIdealLocus E _ _ (hopfPointIdeal_restrict E k H e φ hφ) U

/-- Transporting the affine chart of the relative Hopf-ideal locus to $`G(k, H(U))` gives the
affine Hopf-ideal locus of {lean}`H U`. -/
theorem comap_schemeIsoOfLinearEquiv_inv_grassmannianι_grassmannianHopfIdealLocus
    (U : X.affineOpens) :
    (grassmannianHopfIdealLocus E k H e φ hφ).comap
        ((schemeIsoOfLinearEquiv k (e U)).inv ≫ grassmannianι E k U) =
      schemeHopfIdealLocus Γ(X, U.val) (H U) k := by
  rw [comap_comp, comap_grassmannianι_grassmannianHopfIdealLocus, ← comap_comp,
    Iso.inv_hom_id, comap_id]

/-- *The closed subscheme of Hopf ideals over an affine open.* For an affine open {lean}`U` of
{lean}`X`, the part of {name}`grassmannianHopfIdealLocus` over {lean}`U` is the closed subscheme of
Hopf ideals of the Grassmannian scheme $`G(k, H(U))` over {lean}`Spec Γ(X, U)`: the square formed by
{lean}`Spec Γ(X, U) ⟶ X` and the structure morphisms of the two closed subschemes is a pullback
square. -/
theorem isPullback_grassmannianHopfIdealLocus_fromSpec (U : X.affineOpens) :
    IsPullback
      (subschemeMap (schemeHopfIdealLocus Γ(X, U.val) (H U) k)
        (grassmannianHopfIdealLocus E k H e φ hφ)
        ((schemeIsoOfLinearEquiv k (e U)).inv ≫ grassmannianι E k U)
        (le_map_iff_comap_le.2
          (comap_schemeIsoOfLinearEquiv_inv_grassmannianι_grassmannianHopfIdealLocus
            E k H e φ hφ U).le))
      ((schemeHopfIdealLocus Γ(X, U.val) (H U) k).subschemeι ≫ toSpec Γ(X, U.val) (H U) k)
      ((grassmannianHopfIdealLocus E k H e φ hφ).subschemeι ≫ grassmannianToBase E k)
      U.property.fromSpec := by
  -- the isomorphism `G(k, H U) ≅ G(k, Γ(E, U))` lies over `Spec Γ(X, U)`
  have h₁ : IsPullback (schemeIsoOfLinearEquiv k (e U)).inv (toSpec Γ(X, U.val) (H U) k)
      (toSpec Γ(X, U.val) Γ(E, U.val) k) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [Category.comp_id, schemeIsoOfLinearEquiv_inv,
      schemeIsoOfLinearEquiv_hom_toSpec]⟩
  refine isPullback_subschemeMap_of_eq ?_ ?_
  · exact (comap_schemeIsoOfLinearEquiv_inv_grassmannianι_grassmannianHopfIdealLocus
      E k H e φ hφ U).symm
  · simpa only [Category.id_comp] using
      h₁.paste_horiz (isPullback_grassmannianι_fromSpec E k U).flip

/-- *The universal property of {name}`grassmannianHopfIdealLocus` on points.* For an affine open
{lean}`U` of {lean}`X`, a $`\Gamma(X, U)`-algebra {lean}`A` and a point {lean}`N` of
{lean}`G(k, A ⊗[Γ(X, U)] Γ(E, U); A)`, the morphism $`\operatorname{Spec} A \longrightarrow G(k, E)`
classifying {lean}`N` through the part over {lean}`U` factors through the closed subscheme of Hopf
ideals exactly when the image of {lean}`N` under {lean}`A ⊗[Γ(X, U)] Γ(E, U) ≃ A ⊗[Γ(X, U)] H U`
underlies a two-sided Hopf ideal. -/
theorem grassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff (U : X.affineOpens) {A : Type u}
    [CommRing A] [Algebra Γ(X, U.val) A] (N : G(k, A ⊗[Γ(X, U.val)] Γ(E, U.val); A)) :
    grassmannianHopfIdealLocus E k H e φ hφ ≤ (toSchemeHom N ≫ grassmannianι E k U).ker ↔
      ∃ I : Ideal (A ⊗[Γ(X, U.val)] H U),
        I.restrictScalars A = N.toSubmodule.map ((e U).baseChange Γ(X, U.val) A _ _).toLinearMap ∧
          I.IsTwoSided ∧ I.IsHopfIdeal A := by
  refine (grassmannianIdealLocus_le_ker_toSchemeHom_comp_iff E _ _
    (hopfPointIdeal_restrict E k H e φ hφ) U N).trans ?_
  rw [hopfPointIdeal, hopfIdealLocus_eq_bot_iff, LinearEquiv.toSubmodule_grassmannianCongr_apply]

end

/-- The relative Hopf-ideal locus of a finitely presented sheaf is of finite
presentation over the base. Together with its properness, this gives the finiteness properties
of the scheme parametrising finite locally free Hopf quotients. -/
instance locallyOfFinitePresentation_subschemeι_grassmannianHopfIdealLocus_toBase
    [E.IsFinitePresentation] :
    LocallyOfFinitePresentation
      ((grassmannianHopfIdealLocus E k H e φ hφ).subschemeι ≫ grassmannianToBase E k) := by
  refine locallyOfFinitePresentation_subschemeι_grassmannianIdealLocus_toBase E _
    (fun U ↦ hopfPointIdeal_map E k H e U) (hopfPointIdeal_restrict E k H e φ hφ) ?_
  intro U A _ _ N
  have := E.finitePresentation_sections_of_isAffineOpen U.val U.property
  have : Module.Finite Γ(X, U.val) (H U) := Module.Finite.equiv (e U)
  exact hopfIdealLocus_fg (((e U).baseChange Γ(X, U.val) A _ _).grassmannianCongr N)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R) (H : Type u) [Ring H]
  [HopfAlgebra R H]

/-- *The sections of a pulled-back Hopf algebra are compatible with restriction.* For a Hopf algebra
{lean}`H` over {lean}`R` and affine opens $`V \le U` of {lean}`X`, the bialgebra isomorphism
$`\Gamma(X, V) \otimes_{\Gamma(X, U)} (\Gamma(X, U) \otimes_{R} H) \simeq \Gamma(X, V) \otimes_{R} H`
extends, through the identifications
$`\Gamma(f^* \widetilde{H}, U) \simeq \Gamma(X, U) \otimes_{R} H`
({name}`AlgebraicGeometry.Scheme.Hom.pullbackTildeSectionsEquiv`), the restriction of sections of
$`f^* \widetilde{H}`. -/
theorem baseChangeTowerBialgEquiv_one_tmul_pullbackTildeSectionsEquiv_symm {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (s : Γ((Modules.pullback f).obj (tilde (.of R H)), U)) :
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra V
    letI := Scheme.restrictionAlgebra h
    haveI := f.isScalarTower_restrictionAlgebra h
    TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R Γ(X, U) H Γ(X, V)
        (1 ⊗ₜ (f.pullbackTildeSectionsEquiv (.of R H) hU).symm s) =
      (f.pullbackTildeSectionsEquiv (.of R H) hV).symm
        (((Modules.pullback f).obj (tilde (.of R H))).presheaf.map (homOfLE h).op s) := by
  let := f.sectionsAlgebra U
  let := f.sectionsAlgebra V
  let := Scheme.restrictionAlgebra h
  have := f.isScalarTower_restrictionAlgebra h
  -- the structure map of `Γ(X, V)` over `Γ(X, U)` is restriction of functions
  have hres : IsScalarTower.toAlgHom R Γ(X, U) Γ(X, V) = f.resₐ h :=
    AlgHom.ext fun x ↦ (RingHom.congr_fun (f.resₐ_toRingHom h) x).symm
  rw [TensorProduct.baseChangeTowerBialgEquiv_one_tmul, LinearEquiv.eq_symm_apply, hres]
  conv_rhs => rw [← (f.pullbackTildeSectionsEquiv (.of R H) hU).apply_symm_apply s]
  rw [← f.pullbackTildeSectionsEquiv_rTensor (.of R H) hU hV h]
  -- `resₐ h ⊗ id` as a map of algebras is `resₐ h ⊗ id` as a linear map
  have hmap : (Algebra.TensorProduct.map (f.resₐ h) (AlgHom.id R H)).toLinearMap =
      (f.resₐ h).toLinearMap.rTensor H := by
    rw [Algebra.TensorProduct.toLinearMap_map, TensorProduct.AlgebraTensorModule.map_eq,
      AlgHom.toLinearMap_id, LinearMap.rTensor]
  exact congrArg _ (LinearMap.congr_fun hmap _)

variable (k : ℕ)

/-- The *closed subscheme of Hopf ideals in the relative Grassmannian of a pulled-back Hopf
algebra*: for a Hopf algebra {lean}`H` over {lean}`R` and {lean}`f : X ⟶ Spec R`, the sections of
$`f^* \widetilde{H}` over an affine open $`U` are the Hopf algebra $`\Gamma(X, U) \otimes_{R} H`,
compatibly with restriction
({name}`AlgebraicGeometry.Scheme.Hom.baseChangeTowerBialgEquiv_one_tmul_pullbackTildeSectionsEquiv_symm`),
and this is {name}`AlgebraicGeometry.Scheme.Modules.grassmannianHopfIdealLocus` for these Hopf
algebras. A point over an affine open $`U` lies in it exactly when the corresponding submodule of
$`A \otimes_{\Gamma(X, U)} (\Gamma(X, U) \otimes_{R} H)` is a two-sided Hopf ideal
({forward}`pullbackTildeGrassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff`). -/
noncomputable def pullbackTildeGrassmannianHopfIdealLocus :
    (((Modules.pullback f).obj (tilde (.of R H))).grassmannian k).IdealSheafData :=
  letI (U : X.Opens) : Algebra R Γ(X, U) := f.sectionsAlgebra U
  Modules.grassmannianHopfIdealLocus _ k (fun U ↦ Γ(X, U.val) ⊗[R] H)
    (fun U ↦ (f.pullbackTildeSectionsEquiv (.of R H) U.property).symm)
    (fun h ↦
      letI := Scheme.restrictionAlgebra h
      haveI := f.isScalarTower_restrictionAlgebra h
      TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R _ H _)
    (fun h s ↦ f.baseChangeTowerBialgEquiv_one_tmul_pullbackTildeSectionsEquiv_symm H _ _ h s)

/-- The locus for a pulled-back Hopf algebra is the general relative Hopf-ideal locus for its
tensor-product sections, with restriction given by the tower bialgebra equivalence. -/
theorem pullbackTildeGrassmannianHopfIdealLocus_def :
    letI (U : X.Opens) : Algebra R Γ(X, U) := f.sectionsAlgebra U
    f.pullbackTildeGrassmannianHopfIdealLocus H k =
      Modules.grassmannianHopfIdealLocus _ k (fun U ↦ Γ(X, U.val) ⊗[R] H)
        (fun U ↦ (f.pullbackTildeSectionsEquiv (.of R H) U.property).symm)
        (fun h ↦
          letI := Scheme.restrictionAlgebra h
          haveI := f.isScalarTower_restrictionAlgebra h
          TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv R _ H _)
        (fun h s ↦
          f.baseChangeTowerBialgEquiv_one_tmul_pullbackTildeSectionsEquiv_symm H _ _ h s) := (rfl)

/-- *The universal property of {name}`pullbackTildeGrassmannianHopfIdealLocus` on points.* For an
affine open {lean}`U` of {lean}`X`, a $`\Gamma(X, U)`-algebra {lean}`A` and a point {lean}`N` of
$`G(k, A \otimes_{\Gamma(X, U)} \Gamma(f^* \widetilde{H}, U); A)`, the morphism
$`\operatorname{Spec} A \longrightarrow G(k, f^* \widetilde{H})` classifying {lean}`N` through the
part over {lean}`U` factors through the closed subscheme of Hopf ideals exactly when the image of
{lean}`N` in $`A \otimes_{\Gamma(X, U)} (\Gamma(X, U) \otimes_{R} H)` underlies a two-sided Hopf
ideal. -/
theorem pullbackTildeGrassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff (U : X.affineOpens)
    {A : Type u} [CommRing A] [Algebra Γ(X, U.val) A]
    (N : G(k, A ⊗[Γ(X, U.val)] Γ((Modules.pullback f).obj (tilde (.of R H)), U.val); A)) :
    letI := f.sectionsAlgebra U.val
    f.pullbackTildeGrassmannianHopfIdealLocus H k ≤
        (Module.Grassmannian.toSchemeHom N ≫ Modules.grassmannianι _ k U).ker ↔
      ∃ I : Ideal (A ⊗[Γ(X, U.val)] (Γ(X, U.val) ⊗[R] H)),
        I.restrictScalars A = N.toSubmodule.map
          ((f.pullbackTildeSectionsEquiv (.of R H) U.property).symm.baseChange Γ(X, U.val) A _
            _).toLinearMap ∧
          I.IsTwoSided ∧ I.IsHopfIdeal A :=
  letI (U : X.Opens) : Algebra R Γ(X, U) := f.sectionsAlgebra U
  Modules.grassmannianHopfIdealLocus_le_ker_toSchemeHom_comp_iff _ k _ _ _
    (fun h s ↦ f.baseChangeTowerBialgEquiv_one_tmul_pullbackTildeSectionsEquiv_symm H _ _ h s) U N

end AlgebraicGeometry.Scheme.Hom
