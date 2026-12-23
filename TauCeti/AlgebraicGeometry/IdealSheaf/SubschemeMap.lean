/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps of closed subschemes

A morphism factors uniquely through the closed subscheme cut out by an ideal sheaf if and only if
its kernel contains that ideal
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.existsUnique_lift_iff_le_ker)}`existsUnique_lift_iff_le_ker`).

The range of the composite $`V(I) \longrightarrow X \longrightarrow Y` is the image of the support
of $`I`
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι_comp)}`range_subschemeι_comp`).

Let $`f : X \longrightarrow Y` be a morphism of schemes, and let $`I` and $`J` be ideal sheaves on
$`X` and $`Y` with $`J \le \operatorname{map}(I, f)`, so that $`f` restricts to the morphism
$`\operatorname{subschemeMap}(I, J, f, H) : V(I) \longrightarrow V(J)` of closed subschemes. This
file describes that morphism on sections.

For opens $`U \subseteq Y` and $`V \subseteq f^{-1} U`, restricting sections to the closed
subschemes commutes with the section maps of $`f` and of
{forward_lean (ns := AlgebraicGeometry.Scheme.IdealSheafData)}`subschemeMap I J f H`
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.subschemeι_app_subschemeMap_appLE)}`subschemeι_app_subschemeMap_appLE`).
Consequently, when $`U` and $`V` are affine, the section map
$`\Gamma(Y, U) \longrightarrow \Gamma(X, V)` of $`f` carries $`J(U)` into $`I(V)`
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.ideal_le_comap_ideal_of_le_map)}`ideal_le_comap_ideal_of_le_map`),
and under the identifications $`\Gamma(V(J), U) \cong \Gamma(Y, U) / J(U)` and
$`\Gamma(V(I), V) \cong \Gamma(X, V) / I(V)` the section map of
{forward_lean (ns := AlgebraicGeometry.Scheme.IdealSheafData)}`subschemeMap I J f H` is the induced
map of quotients
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.subschemeMap_appLE)}`subschemeMap_appLE`).

For the pullback ideal sheaf {name}`AlgebraicGeometry.Scheme.IdealSheafData.comap` of $`I` along
$`f`, the square formed by
{forward_lean (ns := AlgebraicGeometry.Scheme.IdealSheafData)}`subschemeMap`, $`f` and the two
closed immersions is cartesian
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.isPullback_comap_subschemeι)}`isPullback_comap_subschemeι`).
Consequently, if $`X = Y \times_S Z` and $`V(I)` maps isomorphically onto $`S`, then
$`V(\operatorname{comap}(I, f))` maps isomorphically onto $`Z`
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.isIso_comap_subschemeι_comp_of_isPullback)}`isIso_comap_subschemeι_comp_of_isPullback`),
and the two have the same topological Krull dimension
({forward (full := AlgebraicGeometry.Scheme.IdealSheafData.topologicalKrullDim_comap_subscheme_eq_of_isPullback)}`topologicalKrullDim_comap_subscheme_eq_of_isPullback`).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- A morphism lifts uniquely through a closed subscheme exactly when its kernel
contains the defining ideal sheaf. -/
theorem existsUnique_lift_iff_le_ker {A B : Scheme.{u}} (D : B.IdealSheafData) (f : A ⟶ B) :
    (∃! h : A ⟶ D.subscheme, h ≫ D.subschemeι = f) ↔ D ≤ f.ker := by
  constructor
  · rintro ⟨h, rfl, _⟩
    exact (ker_subschemeι D).ge.trans (Scheme.Hom.le_ker_comp _ _)
  · intro h
    refine ⟨IsClosedImmersion.lift D.subschemeι f (by rwa [ker_subschemeι]),
      IsClosedImmersion.lift_fac _ _ _, fun t ht ↦ ?_⟩
    rw [← cancel_mono D.subschemeι, ht, IsClosedImmersion.lift_fac]

/-- The range of the inclusion of the closed subscheme cut out by {lean}`I` followed by {lean}`f`
is the image of the support of {lean}`I` under {lean}`f`. -/
theorem range_subschemeι_comp {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : X ⟶ Y) :
    Set.range (I.subschemeι ≫ f) = f '' I.support := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, I.range_subschemeι]

/-- Transport along an equality of ideal sheaves commutes with the closed immersions of their
subschemes. -/
@[reassoc]
theorem eqToHom_subschemeι {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I = J) :
    eqToHom (congrArg subscheme h) ≫ J.subschemeι = I.subschemeι := by
  subst h
  exact Category.id_comp _

variable {X Y : Scheme.{u}} {I : X.IdealSheafData} {J : Y.IdealSheafData} {f : X ⟶ Y}

/-- On points, the map of closed subschemes agrees with the ambient morphism. -/
@[simp]
theorem subschemeMap_apply_subschemeι (h : J ≤ I.map f) (y : I.subscheme) :
    J.subschemeι (subschemeMap I J f h y) = f (I.subschemeι y) := by
  rw [← Scheme.Hom.comp_apply, subschemeMap_subschemeι, Scheme.Hom.comp_apply]

/-- The inverse image under {lean}`subschemeMap I J f H` of the part of $`V(J)` over an open
{lean}`U` of {lean}`Y` is the part of $`V(I)` over $`f^{-1} U`. -/
theorem preimage_subschemeMap (H : J ≤ I.map f) (U : Y.Opens) :
    subschemeMap I J f H ⁻¹ᵁ (J.subschemeι ⁻¹ᵁ U) = I.subschemeι ⁻¹ᵁ (f ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, subschemeMap_subschemeι, Scheme.Hom.comp_preimage]

/-- *Restriction to closed subschemes commutes with section maps.* For opens $`U \subseteq Y` and
$`V \subseteq f^{-1} U`, restricting a section of $`\mathcal{O}_Y` over {lean}`U` to $`V(J)` and
then applying {lean}`subschemeMap I J f H` agrees with applying {lean}`f` and then restricting to
$`V(I)`. -/
@[reassoc]
theorem subschemeι_app_subschemeMap_appLE (H : J ≤ I.map f) (U : Y.Opens) (V : X.Opens)
    (hVU : V ≤ f ⁻¹ᵁ U) :
    J.subschemeι.app U ≫ (subschemeMap I J f H).appLE (J.subschemeι ⁻¹ᵁ U)
        (I.subschemeι ⁻¹ᵁ V)
        ((I.subschemeι.preimage_mono hVU).trans (preimage_subschemeMap H U).ge) =
      f.appLE U V hVU ≫ I.subschemeι.app V := by
  rw [I.subschemeι.app_eq_appLE]
  refine ((Scheme.Hom.comp_appLE (subschemeMap I J f H) J.subschemeι U _ _).symm.trans ?_).trans
    (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
  -- The two composites agree as morphisms; their section maps then agree by proof irrelevance.
  congr 1
  exact subschemeMap_subschemeι I J f H

/-- If {lean}`J ≤ I.map f`, the section map of {lean}`f` over affine opens {lean}`U` and
$`V \subseteq f^{-1} U` carries the ideal $`J(U)` into $`I(V)`. -/
theorem ideal_le_comap_ideal_of_le_map (H : J ≤ I.map f) (U : Y.affineOpens)
    (V : X.affineOpens) (hVU : V.val ≤ f ⁻¹ᵁ U.val) :
    J.ideal U ≤ (I.ideal V).comap (f.appLE U V hVU).hom := by
  intro a ha
  rw [← ker_subschemeι_app, RingHom.mem_ker] at ha
  have h := congr($(subschemeι_app_subschemeMap_appLE H U V hVU) a)
  simpa [← ker_subschemeι_app, ha] using h.symm

/-- *The map of closed subschemes on affine charts.* If {lean}`J ≤ I.map f`, then over affine opens
{lean}`U` and $`V \subseteq f^{-1} U`, the section map of {lean}`subschemeMap I J f H` is, under the
identifications $`\Gamma(V(J), U) \cong \Gamma(Y, U) / J(U)` and
$`\Gamma(V(I), V) \cong \Gamma(X, V) / I(V)`, the map of quotients induced by the section map
{lean}`f.appLE U V` of {lean}`f`. -/
theorem subschemeMap_appLE (H : J ≤ I.map f) (U : Y.affineOpens) (V : X.affineOpens)
    (hVU : V.val ≤ f ⁻¹ᵁ U.val) :
    (subschemeMap I J f H).appLE (J.subschemeι ⁻¹ᵁ U.val) (I.subschemeι ⁻¹ᵁ V.val)
        ((I.subschemeι.preimage_mono hVU).trans (preimage_subschemeMap H U.val).ge) =
      (J.subschemeObjIso U).hom ≫
        CommRingCat.ofHom (Ideal.quotientMap (I.ideal V) (f.appLE U V hVU).hom
          (ideal_le_comap_ideal_of_le_map H U V hVU)) ≫
        (I.subschemeObjIso V).inv := by
  have := ConcreteCategory.epi_of_surjective _ (J.subschemeι_app_surjective U)
  rw [← cancel_epi (J.subschemeι.app U), subschemeι_app_subschemeMap_appLE H U V hVU]
  ext a
  simp [subschemeι_app]

/-- *The pullback square of a pullback ideal sheaf.* The closed subscheme of {lean}`I.comap f` is
the fibre product of {lean}`f` with the closed immersion of {lean}`I`, along the maps
{lean}`(I.comap f).subschemeι` and {name}`subschemeMap`. -/
theorem isPullback_comap_subschemeι (I : Y.IdealSheafData) (f : X ⟶ Y) :
    IsPullback (I.comap f).subschemeι (subschemeMap (I.comap f) I f (I.le_map_comap f)) f
      I.subschemeι :=
  .of_iso_pullback ⟨(subschemeMap_subschemeι _ _ _ _).symm⟩ (I.comapIso f) (by simp) (by simp)

/-- Restricting the pullback square of a pullback ideal sheaf to opens {lean}`W ≤ f ⁻¹ᵁ U` gives
the corresponding pullback square of open parts of its closed subschemes. -/
theorem isPullback_resLE_subschemeMap (I : Y.IdealSheafData) (f : X ⟶ Y)
    (U : Y.Opens) (W : X.Opens) (hWU : W ≤ f ⁻¹ᵁ U)
    (hZ : (I.comap f).subschemeι ⁻¹ᵁ W ≤
      subschemeMap (I.comap f) I f (I.le_map_comap f) ⁻¹ᵁ (I.subschemeι ⁻¹ᵁ U)) :
    IsPullback ((I.comap f).subschemeι.resLE W ((I.comap f).subschemeι ⁻¹ᵁ W) le_rfl)
      ((subschemeMap (I.comap f) I f (I.le_map_comap f)).resLE
        (I.subschemeι ⁻¹ᵁ U) ((I.comap f).subschemeι ⁻¹ᵁ W) hZ)
      (f.resLE U W hWU) (I.subschemeι.resLE U (I.subschemeι ⁻¹ᵁ U) le_rfl) :=
  Scheme.Hom.isPullback_resLE (I.isPullback_comap_subschemeι f)
    (UX := W) (UT := I.subschemeι ⁻¹ᵁ U) le_rfl hWU (inf_eq_left.mpr hZ).symm

/-- *The fibre of a fibre product over a section of the base.* Let $`X = Y \times_S Z` with
projections {lean}`f` and {lean}`g`. If the closed subscheme $`V(I)` of {lean}`Y` maps
isomorphically onto {lean}`S`, for instance a rational point of a scheme over a field, then its
inverse image $`V(\operatorname{comap}(I, f))` maps isomorphically onto {lean}`Z` along {lean}`g`.
-/
theorem isIso_comap_subschemeι_comp_of_isPullback (I : Y.IdealSheafData) {Z S : Scheme.{u}}
    {g : X ⟶ Z} {p : Y ⟶ S} {q : Z ⟶ S} (h : IsPullback f g p q) [IsIso (I.subschemeι ≫ p)] :
    IsIso ((I.comap f).subschemeι ≫ g) :=
  ((isPullback_comap_subschemeι I f).flip.paste_vert h).isIso_snd_of_isIso

/-- *The fibre of a fibre product over a section of the base has the dimension of the other factor.*
Let $`X = Y \times_S Z` with projections {lean}`f` and {lean}`g`. If the closed subscheme $`V(I)` of
{lean}`Y` maps isomorphically onto {lean}`S`, then $`V(\operatorname{comap}(I, f))` is homeomorphic
to {lean}`Z`, so the two have the same topological Krull dimension. -/
theorem topologicalKrullDim_comap_subscheme_eq_of_isPullback (I : Y.IdealSheafData)
    {Z S : Scheme.{u}} {g : X ⟶ Z} {p : Y ⟶ S} {q : Z ⟶ S} (h : IsPullback f g p q)
    [IsIso (I.subschemeι ≫ p)] :
    topologicalKrullDim (I.comap f).subscheme = topologicalKrullDim Z := by
  have := I.isIso_comap_subschemeι_comp_of_isPullback h
  exact ((I.comap f).subschemeι ≫ g).homeomorph.isHomeomorph.topologicalKrullDim_eq

end AlgebraicGeometry.Scheme.IdealSheafData
