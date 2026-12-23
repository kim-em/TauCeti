/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Subscheme
public import TauCeti.Algebra.Category.Ring.Pullback

import TauCeti.RingTheory.Ideal.Quotient.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Sections of the conductor square

Let $`f : X \longrightarrow Y` be a finite morphism of schemes, $`I` =
{name (full := AlgebraicGeometry.Scheme.Hom.conductor)}`conductor` of $`f` its conductor ideal sheaf
on $`Y` and $`J` = {name (full := AlgebraicGeometry.Scheme.IdealSheafData.comap)}`comap` of $`I`
along $`f`. The conductor subschemes $`C = V(I)` and $`D = V(J)` form, with $`f`, the conductor map
$`g : D \longrightarrow C` and the two closed immersions, the cartesian square of
{name (full := AlgebraicGeometry.Scheme.Hom.isPullback_conductorSubschemeMap)}`isPullback_conductorSubschemeMap`.
This file computes its sections, chiefly over an affine open $`U` of $`Y`.

Put $`A = \Gamma(Y, U)`, $`B = \Gamma(X, f^{-1} U)`, $`C_U = \Gamma(C, U)` and
$`D_U = \Gamma(D, f^{-1} U)`. The square of section rings

```
  A ───f───▶ B
  │          │
  ▼          ▼
 C_U ──g──▶ D_U
```

is a pullback square in {name}`CommRingCat` exactly when $`f` is injective on sections over $`U`
({forward (full := AlgebraicGeometry.Scheme.Hom.isPullback_conductorSubschemeMap_appLE_iff)}`isPullback_conductorSubschemeMap_appLE_iff`).
Under the chart identifications $`C_U \cong A / I(U)` and $`D_U \cong B / K`, where $`K` is the
ambient conductor of the image of $`A`, this is the quotient square of $`f_U` along $`I(U)` and
$`K`. The image of $`I(U)` is always the ideal $`K`, and the kernel of $`f_U` always lies in
$`I(U)`, so injectivity is the only condition. Hence the square is cartesian over every affine open
exactly when $`f` is scheme-theoretically dominant
({forward (full := AlgebraicGeometry.Scheme.Hom.isSchemeTheoreticallyDominant_iff_isPullback_conductorSubschemeMap_appLE)}`isSchemeTheoreticallyDominant_iff_isPullback_conductorSubschemeMap_appLE`).
In that case $`\Gamma(Y, U)` is recovered from the conductor rings as the fibre product
$`B \times_{D_U} C_U`
({forward (full := AlgebraicGeometry.Scheme.Hom.conductorSectionsIso)}`conductorSectionsIso`).

Additively, the same sections form the conductor sequence $`A \to B \times C_U \to D_U`: the first
map is $`a \mapsto (f a, a|_C)` and the second is the signed conductor difference
$`(b, c) \mapsto b|_D - g c`
({forward (full := AlgebraicGeometry.Scheme.Hom.conductorSectionDiff)}`conductorSectionDiff`),
defined over every open. Over an affine open the difference is surjective and the sequence is exact
at $`B \times C_U` for every finite $`f`
({forward (full := AlgebraicGeometry.Scheme.Hom.exact_conductorSectionDiff)}`exact_conductorSectionDiff`);
the first map is injective exactly when $`f` is injective on sections. Surjectivity of the
difference over arbitrary opens is not claimed.

No reducedness, Noetherian or birationality hypothesis is used, and the rings may be zero or have
nilpotents. These are the affine section identities from which the target of a finite
scheme-theoretically dominant morphism is reconstructed by pinching its source along the
conductor.

## Main definitions

All declarations are in the namespace {name}`AlgebraicGeometry.Scheme.Hom`.


* {forward (full := AlgebraicGeometry.Scheme.Hom.conductorSectionsIso)}`conductorSectionsIso` $`f`
  $`U`: for $`f` scheme-theoretically dominant and $`U` affine, the isomorphism of $`\Gamma(Y, U)`
  with the fibre product of $`\Gamma(X, f^{-1} U)` and $`\Gamma(V(I), U)` over
  $`\Gamma(V(J), f^{-1} U)`, whose coordinates are the actual section maps.
* {forward (full := AlgebraicGeometry.Scheme.Hom.conductorSectionDiff)}`conductorSectionDiff` $`f`
  $`U`: the signed conductor difference over an open $`U`.

## Main results

* {forward (full := AlgebraicGeometry.Scheme.Hom.isPullback_conductorSubschemeMap_appLE_iff)}`isPullback_conductorSubschemeMap_appLE_iff`:
  over an affine open, the square of section rings is a pullback square exactly when $`f` is
  injective on sections.
* {forward (full := AlgebraicGeometry.Scheme.Hom.isPullback_conductorSubschemeMap_appLE)}`isPullback_conductorSubschemeMap_appLE`:
  it is a pullback square when $`f` is scheme-theoretically dominant.
* {forward (full := AlgebraicGeometry.Scheme.Hom.isSchemeTheoreticallyDominant_iff_isPullback_conductorSubschemeMap_appLE)}`isSchemeTheoreticallyDominant_iff_isPullback_conductorSubschemeMap_appLE`:
  it is a pullback square over every affine open exactly when $`f` is scheme-theoretically dominant.
* {forward (full := AlgebraicGeometry.Scheme.Hom.map_conductorSectionDiff)}`map_conductorSectionDiff`:
  the signed conductor difference commutes with restriction.
* {forward (full := AlgebraicGeometry.Scheme.Hom.conductorSectionDiff_surjective)}`conductorSectionDiff_surjective`,
  {forward (full := AlgebraicGeometry.Scheme.Hom.exact_conductorSectionDiff)}`exact_conductorSectionDiff`:
  over an affine open the difference is surjective and the conductor sequence is exact.

## References

* D. Ferrand, _Conducteur, descente et pincement_, Bull. Soc. Math. France 131 (2003),
  553–585, Introduction, Lemme 1.3 and Théorème 5.1.
* [Stacks Project, Lemma 0C6L](https://stacks.math.columbia.edu/tag/0C6L).
* [Stacks Project, Lemma 0ET0](https://stacks.math.columbia.edu/tag/0ET0).
-/

public section

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]

/-- *The conductor square on affine sections.* Over an affine open {lean}`U` of {lean}`Y`, the
square of section rings formed by {lean}`f`, the two conductor closed immersions and the conductor
map is a pullback square in {name}`CommRingCat` exactly when the section map of {lean}`f` over
{lean}`U` is injective. -/
theorem isPullback_conductorSubschemeMap_appLE_iff (U : Y.affineOpens) :
    IsPullback (f.app U) (f.conductor.subschemeι.app U)
        ((f.conductor.comap f).subschemeι.app (f ⁻¹ᵁ U))
        (f.conductorSubschemeMap.appLE (f.conductor.subschemeι ⁻¹ᵁ U)
          ((f.conductor.comap f).subschemeι ⁻¹ᵁ (f ⁻¹ᵁ U))
          (f.preimage_conductorSubschemeMap U).ge) ↔
      Function.Injective (f.app U) := by
  have hq := RingHom.isPullback_quotient_iff (f.app U).hom (f.app U).hom.range.conductor
    (f.conductor_ideal_le_comap U)
  rw [CommRingCat.ofHom_hom, inf_eq_left.mpr (f.ker_apply U ▸ f.ker_le_conductor U),
    ← f.image_conductor_ideal U, ← RingHom.injective_iff_ker_eq_bot] at hq
  simp only [subset_refl, and_true] at hq
  rw [← hq]
  have hsnd : f.conductor.subschemeι.app U ≫ (f.conductor.subschemeObjIso U).hom =
      CommRingCat.ofHom (Ideal.Quotient.mk (f.conductor.ideal U)) := by
    rw [Scheme.IdealSheafData.subschemeι_app, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  -- Both squares differ only by the chart isomorphisms of the two conductor subschemes.
  refine ⟨fun h ↦ h.of_iso (Iso.refl _) (Iso.refl _) (f.conductor.subschemeObjIso U)
      (f.conductorComapObjIso U) (by simp) (by simpa using hsnd)
      (by simp) (f.conductorSubschemeMap_appLE U),
    fun h ↦ h.of_iso' (Iso.refl _) (Iso.refl _) (f.conductor.subschemeObjIso U)
      (f.conductorComapObjIso U) (by simp) (by simpa using hsnd.symm)
      (by simp) (f.conductorSubschemeMap_appLE U).symm⟩

/-- Over every affine open, the square of section rings of the conductor square of a finite
scheme-theoretically dominant morphism is a pullback square in {name}`CommRingCat`. -/
theorem isPullback_conductorSubschemeMap_appLE [IsSchemeTheoreticallyDominant f]
    (U : Y.affineOpens) :
    IsPullback (f.app U) (f.conductor.subschemeι.app U)
      ((f.conductor.comap f).subschemeι.app (f ⁻¹ᵁ U))
      (f.conductorSubschemeMap.appLE (f.conductor.subschemeι ⁻¹ᵁ U)
        ((f.conductor.comap f).subschemeι ⁻¹ᵁ (f ⁻¹ᵁ U))
        (f.preimage_conductorSubschemeMap U).ge) :=
  (f.isPullback_conductorSubschemeMap_appLE_iff U).mpr (f.app_injective U)

/-- A finite morphism is scheme-theoretically dominant exactly when the square of section rings of
its conductor square is a pullback square over every affine open of the target. -/
theorem isSchemeTheoreticallyDominant_iff_isPullback_conductorSubschemeMap_appLE :
    IsSchemeTheoreticallyDominant f ↔ ∀ U : Y.affineOpens,
      IsPullback (f.app U) (f.conductor.subschemeι.app U)
        ((f.conductor.comap f).subschemeι.app (f ⁻¹ᵁ U))
        (f.conductorSubschemeMap.appLE (f.conductor.subschemeι ⁻¹ᵁ U)
          ((f.conductor.comap f).subschemeι ⁻¹ᵁ (f ⁻¹ᵁ U))
          (f.preimage_conductorSubschemeMap U).ge) := by
  simp_rw [isPullback_conductorSubschemeMap_appLE_iff, isSchemeTheoreticallyDominant_iff,
    Scheme.IdealSheafData.ext_iff, funext_iff, f.ker_apply, Scheme.IdealSheafData.ideal_bot,
    Pi.bot_apply, ← RingHom.injective_iff_ker_eq_bot]

section Iso

variable [IsSchemeTheoreticallyDominant f] (U : Y.affineOpens)

/-- *Reconstruction of sections from the conductor rings.* For a finite scheme-theoretically
dominant $`f : X \longrightarrow Y` and an affine open {lean}`U` of {lean}`Y`, the ring
$`\Gamma(Y, U)` is the fibre product of $`\Gamma(X, f^{-1} U)` and the sections of the target
conductor subscheme over {lean}`U`, over the sections of the source conductor subscheme over
$`f^{-1} U`. Its two coordinates are the section map of {lean}`f` and restriction to the target
conductor subscheme. -/
def conductorSectionsIso :
    Γ(Y, U) ≅ CommRingCat.of (((f.conductor.comap f).subschemeι.app (f ⁻¹ᵁ U)).hom.pullback
      (f.conductorSubschemeMap.appLE (f.conductor.subschemeι ⁻¹ᵁ U)
        ((f.conductor.comap f).subschemeι ⁻¹ᵁ (f ⁻¹ᵁ U))
        (f.preimage_conductorSubschemeMap U).ge).hom) :=
  (f.isPullback_conductorSubschemeMap_appLE U).isoIsPullback _ _ (RingHom.isPullback_pullback _ _)

/-- The first coordinate of {name}`conductorSectionsIso` is the section map of {lean}`f`. -/
@[reassoc]
theorem conductorSectionsIso_hom_fst :
    (f.conductorSectionsIso U).hom ≫ CommRingCat.ofHom (RingHom.pullbackFst _ _) = f.app U :=
  IsPullback.isoIsPullback_hom_fst ..

/-- The second coordinate of {name}`conductorSectionsIso` is restriction to the target conductor
subscheme. -/
@[reassoc]
theorem conductorSectionsIso_hom_snd :
    (f.conductorSectionsIso U).hom ≫ CommRingCat.ofHom (RingHom.pullbackSnd _ _) =
      f.conductor.subschemeι.app U :=
  IsPullback.isoIsPullback_hom_snd ..

/-- The first coordinate of the image of a section under {name}`conductorSectionsIso` is its image
under {lean}`f`. -/
@[simp]
theorem coe_conductorSectionsIso_hom_apply_fst (a : Γ(Y, U)) :
    ((f.conductorSectionsIso U).hom a :
      Γ(X, f ⁻¹ᵁ U) × Γ(f.conductor.subscheme, f.conductor.subschemeι ⁻¹ᵁ U)).1 = f.app U a :=
  ConcreteCategory.congr_hom (f.conductorSectionsIso_hom_fst U) a

/-- The second coordinate of the image of a section under {name}`conductorSectionsIso` is its
restriction to the target conductor subscheme. -/
@[simp]
theorem coe_conductorSectionsIso_hom_apply_snd (a : Γ(Y, U)) :
    ((f.conductorSectionsIso U).hom a :
      Γ(X, f ⁻¹ᵁ U) × Γ(f.conductor.subscheme, f.conductor.subschemeι ⁻¹ᵁ U)).2 =
      f.conductor.subschemeι.app U a :=
  ConcreteCategory.congr_hom (f.conductorSectionsIso_hom_snd U) a

/-- The section map of {lean}`f` sends the inverse of {name}`conductorSectionsIso` to the first
coordinate. -/
@[reassoc (attr := simp)]
theorem conductorSectionsIso_inv_app :
    (f.conductorSectionsIso U).inv ≫ f.app U = CommRingCat.ofHom (RingHom.pullbackFst _ _) :=
  IsPullback.isoIsPullback_inv_fst ..

/-- Restriction to the target conductor subscheme sends the inverse of {name}`conductorSectionsIso`
to the second coordinate. -/
@[reassoc (attr := simp)]
theorem conductorSectionsIso_inv_subschemeι_app :
    (f.conductorSectionsIso U).inv ≫ f.conductor.subschemeι.app U =
      CommRingCat.ofHom (RingHom.pullbackSnd _ _) :=
  IsPullback.isoIsPullback_inv_snd ..

/-- The section map of {lean}`f` sends the preimage of a point {lean}`p` of the fibre product under
{name}`conductorSectionsIso` to the first coordinate of {lean}`p`. -/
@[simp]
theorem conductorSectionsIso_inv_app_apply (p) :
    f.app U ((f.conductorSectionsIso U).inv p) =
      (p : Γ(X, f ⁻¹ᵁ U) × Γ(f.conductor.subscheme, f.conductor.subschemeι ⁻¹ᵁ U)).1 :=
  ConcreteCategory.congr_hom (f.conductorSectionsIso_inv_app U) p

/-- Restriction to the target conductor subscheme sends the preimage of a point {lean}`p` of the
fibre product under {name}`conductorSectionsIso` to the second coordinate of {lean}`p`. -/
@[simp]
theorem conductorSectionsIso_inv_subschemeι_app_apply (p) :
    f.conductor.subschemeι.app U ((f.conductorSectionsIso U).inv p) =
      (p : Γ(X, f ⁻¹ᵁ U) × Γ(f.conductor.subscheme, f.conductor.subschemeι ⁻¹ᵁ U)).2 :=
  ConcreteCategory.congr_hom (f.conductorSectionsIso_inv_subschemeι_app U) p

/-- A section over {lean}`U` whose image under {lean}`f` is the first coordinate of a point
{lean}`p` of the fibre product is the preimage of {lean}`p` under {name}`conductorSectionsIso`. The
second coordinate of {lean}`p` is then determined by the first. -/
theorem conductorSectionsIso_inv_apply_eq {p} {a : Γ(Y, U)}
    (ha : f.app U a = RingHom.pullbackFst _ _ p) :
    (f.conductorSectionsIso U).inv p = a := by
  apply f.app_injective U
  rw [ha]
  exact f.conductorSectionsIso_inv_app_apply U p

end Iso

section Difference

/-- The *signed conductor difference* over an open {lean}`U` of {lean}`Y`: the additive map
$`\Gamma(X, f^{-1} U) \times \Gamma(V(I), U) \to \Gamma(V(J), f^{-1} U)` sending $`(b, c)` to the
restriction of $`b` to the source conductor subscheme minus the image of $`c` under the conductor
map. It is additive but not multiplicative. -/
def conductorSectionDiff (U : Y.Opens) :
    Γ(X, f ⁻¹ᵁ U) × Γ(f.conductor.subscheme, f.conductor.subschemeι ⁻¹ᵁ U) →+
      Γ((f.conductor.comap f).subscheme, (f.conductor.comap f).subschemeι ⁻¹ᵁ (f ⁻¹ᵁ U)) :=
  ((f.conductor.comap f).subschemeι.app (f ⁻¹ᵁ U)).hom.toAddMonoidHom.comp
      (AddMonoidHom.fst _ _) -
    (f.conductorSubschemeMap.appLE (f.conductor.subschemeι ⁻¹ᵁ U)
      ((f.conductor.comap f).subschemeι ⁻¹ᵁ (f ⁻¹ᵁ U))
      (f.preimage_conductorSubschemeMap U).ge).hom.toAddMonoidHom.comp (AddMonoidHom.snd _ _)

/-- The signed conductor difference of $`(b, c)` is $`b|_D - g c`. -/
@[simp]
theorem conductorSectionDiff_apply (U : Y.Opens)
    (p : Γ(X, f ⁻¹ᵁ U) × Γ(f.conductor.subscheme, f.conductor.subschemeι ⁻¹ᵁ U)) :
    f.conductorSectionDiff U p = (f.conductor.comap f).subschemeι.app (f ⁻¹ᵁ U) p.1 -
      f.conductorSubschemeMap.appLE (f.conductor.subschemeι ⁻¹ᵁ U)
        ((f.conductor.comap f).subschemeι ⁻¹ᵁ (f ⁻¹ᵁ U))
        (f.preimage_conductorSubschemeMap U).ge p.2 :=
  (rfl)

/-- On a pair whose second coordinate is the restriction of a section {lean}`a` of {lean}`Y`, the
signed conductor difference is the restriction to the source conductor subscheme of $`b - f(a)`. -/
theorem conductorSectionDiff_apply_subschemeι_app (U : Y.Opens) (b : Γ(X, f ⁻¹ᵁ U))
    (a : Γ(Y, U)) :
    f.conductorSectionDiff U (b, f.conductor.subschemeι.app U a) =
      (f.conductor.comap f).subschemeι.app (f ⁻¹ᵁ U) (b - f.app U a) := by
  rw [conductorSectionDiff_apply, ← CommRingCat.comp_apply,
    subschemeι_app_conductorSubschemeMap_appLE, CommRingCat.comp_apply, map_sub]

/-- The signed conductor difference vanishes on the two images of a section of {lean}`Y`. -/
theorem conductorSectionDiff_app_subschemeι_app (U : Y.Opens) (a : Γ(Y, U)) :
    f.conductorSectionDiff U (f.app U a, f.conductor.subschemeι.app U a) = 0 := by
  rw [conductorSectionDiff_apply_subschemeι_app, sub_self, map_zero]

/-- Restricting the signed conductor difference over {lean}`V` to an open $`U \le V` gives the
signed conductor difference over {lean}`U` of the restricted sections. -/
theorem map_conductorSectionDiff {U V : Y.Opens} (hUV : U ≤ V)
    (p : Γ(X, f ⁻¹ᵁ V) × Γ(f.conductor.subscheme, f.conductor.subschemeι ⁻¹ᵁ V)) :
    (f.conductor.comap f).subscheme.presheaf.map
        (homOfLE ((f.conductor.comap f).subschemeι.preimage_mono (f.preimage_mono hUV))).op
        (f.conductorSectionDiff V p) =
      f.conductorSectionDiff U (X.presheaf.map (homOfLE (f.preimage_mono hUV)).op p.1,
        f.conductor.subscheme.presheaf.map
          (homOfLE (f.conductor.subschemeι.preimage_mono hUV)).op p.2) := by
  simp only [conductorSectionDiff_apply, map_sub, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map,
    Scheme.Hom.map_appLE, Scheme.Hom.naturality]
  -- The two sides restrict along the same inclusion of opens, and inclusions of opens are proofs.
  rfl

/-- Over an affine open, the signed conductor difference is surjective. -/
theorem conductorSectionDiff_surjective (U : Y.affineOpens) :
    Function.Surjective (f.conductorSectionDiff U) := fun d ↦ by
  obtain ⟨b, rfl⟩ := (f.conductor.comap f).subschemeι_app_surjective
    ⟨f ⁻¹ᵁ U, U.property.preimage f⟩ d
  exact ⟨(b, 0), by simp⟩

/-- *The conductor sequence on affine sections.* Over an affine open {lean}`U`, a pair of sections
of {lean}`X` over $`f^{-1} U` and of the target conductor subscheme over {lean}`U` has signed
conductor difference zero exactly when it is the pair of images of a section of {lean}`Y` over
{lean}`U`. -/
theorem exact_conductorSectionDiff (U : Y.affineOpens) :
    Function.Exact ((f.app U).hom.prod (f.conductor.subschemeι.app U).hom)
      (f.conductorSectionDiff U) := by
  rintro ⟨b, c⟩
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := f.conductor.subschemeι_app_surjective U c
    rw [conductorSectionDiff_apply_subschemeι_app, ← RingHom.mem_ker] at h
    have hK : b - f.app U a ∈ ((f.app U).hom.range.conductor : Set Γ(X, f ⁻¹ᵁ U)) := by
      rwa [← ideal_comap_conductor, ← Scheme.IdealSheafData.ker_subschemeι_app]
    rw [← f.image_conductor_ideal U] at hK
    obtain ⟨i, hi, hfi⟩ := hK
    refine ⟨a + i, Prod.ext ?_ ?_⟩
    · simp [hfi]
    · rw [SetLike.mem_coe, ← f.conductor.ker_subschemeι_app U, RingHom.mem_ker] at hi
      simp [hi]
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact f.conductorSectionDiff_app_subschemeι_app U a

end Difference

end AlgebraicGeometry.Scheme.Hom
