/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily.Basic
import TauCeti.Algebra.Category.Grp.Adjunctions
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed-locus density for families of ideals

Building on {module}`TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily.Basic`, we prove
the cohomological density of the closed locus {name}`CategoryTheory.IdealFamily.botLocus` of $`I`
for the quotient {name}`CategoryTheory.IdealFamily.zerosCoeff` of $`I` and $`G` of a coefficient
functor $`G` along a family of ideals $`I`, an {name}`CategoryTheory.IdealFamily` over $`\iota`:

* {forward}`CategoryTheory.IdealFamily.eq_zero_of_whiskerRight_botLocus_comp_eq_zero`: a morphism
  from $`\mathbb{Z}[R]` to {name}`CategoryTheory.IdealFamily.zerosCoeff` of $`I` and $`G` that
  vanishes on the preimage ({name}`CategoryTheory.Subfunctor.preimage`) of
  {name}`CategoryTheory.IdealFamily.botLocus` of $`I` along $`y` is zero.
* {forward}`CategoryTheory.IdealFamily.injective_precomp_botLocus_zerosCoeff_zero`: degree-0
  injectivity of restriction to the preimage ({name}`CategoryTheory.Subfunctor.preimage`) of
  {name}`CategoryTheory.IdealFamily.botLocus` of $`I` along $`y` for an arbitrary functor
  $`R : C \to \operatorname{Type}_w`.
* {forward}`CategoryTheory.IdealFamily.bijective_precomp_botLocus_zerosCoeff` and
  {forward}`CategoryTheory.IdealFamily.isDenseFor_botLocus`: closed-locus density for
  {name}`CategoryTheory.IdealFamily.zerosCoeff` of $`I` and $`G`.

## References

* J. S. Milne, _Étale Cohomology_, Princeton University Press, 1980, Chapter VI.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), [src/Lib/Cohomology/TorsionTheories.lean][TorsionTheories]
  (the source's Zariski-local triviality lemma for the kernel of the map to the zeros coefficient,
  the source's cohomological density theorem for the closed locus, the source's definition onZeros).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[TorsionTheories]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/TorsionTheories.lean
-/

public section

open CategoryTheory Abelian

universe t t' w w' v u

namespace CategoryTheory.IdealFamily

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{w'}} (I : IdealFamily ι)

/-- Any morphism $`u` from $`\mathbb{Z}[R]` to {name}`CategoryTheory.IdealFamily.zerosCoeff` of
$`I` and $`G` whose restriction to {lean}`I.botLocus.preimage y` vanishes is zero. -/
theorem eq_zero_of_whiskerRight_botLocus_comp_eq_zero (G : C ⥤ AddCommGrpCat.{w})
    {R : C ⥤ Type w} (y : R ⟶ (Functor.const C).obj PUnit.{w + 1})
    {u : R ⋙ AddCommGrpCat.free ⟶ I.zerosCoeff G}
    (hu0 : Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι AddCommGrpCat.free ≫ u = 0) :
    u = 0 := by
  refine AddCommGrpCat.free_natTrans_ext fun c r ↦ ?_
  obtain ⟨x, hx⟩ := I.toZerosCoeff_app_surjective G c (u.app c (AddCommGrpCat.freeMk r))
  simp only [NatTrans.app_zero, AddCommGrpCat.zero_apply, ← hx]
  refine (I.toZerosCoeff_app_eq_zero_iff G x).mpr fun d f hd ↦ ?_
  refine (I.toZerosCoeff_app_bijective G hd).injective ?_
  have hmem : R.map f r ∈ ((I.botLocus.{w}).preimage y).obj d := (I.mem_botLocus_iff _).mpr hd
  have hfx := congrArg (fun w ↦ w.app d (AddCommGrpCat.freeMk ⟨R.map f r, hmem⟩)) hu0
  have hnat : (I.toZerosCoeff G).app d (G.map f x) =
      u.app d (AddCommGrpCat.freeMk (R.map f r)) := by
    rw [NatTrans.naturality_apply (I.toZerosCoeff G) f x, hx, ← NatTrans.naturality_apply u f]
    exact congrArg (u.app d) (AddCommGrpCat.free_map_apply (R.map f) r)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, ConcreteCategory.comp_apply,
    NatTrans.app_zero, AddCommGrpCat.zero_apply] at hfx
  rw [AddCommGrpCat.free_map_apply] at hfx
  rw [hnat, map_zero]
  exact hfx

/-- In degree $`0`, restriction from any functor {lean}`R : C ⥤ Type w` to
{lean}`I.botLocus.preimage y` is injective on $`\operatorname{Ext}^0` into {lean}`I.zerosCoeff G`.
-/
theorem injective_precomp_botLocus_zerosCoeff_zero [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    (G : C ⥤ AddCommGrpCat.{w}) {R : C ⥤ Type w}
    (y : R ⟶ (Functor.const C).obj PUnit.{w + 1}) :
    Function.Injective ((Ext.mk₀ (Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι
      AddCommGrpCat.free)).precomp (I.zerosCoeff G) (zero_add 0)) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
  obtain ⟨u, rfl⟩ := Ext.addEquiv₀.symm.surjective a
  simp only [Ext.precomp, Ext.bilinearComp_apply_apply, Ext.addEquiv₀_symm_apply,
    Ext.mk₀_comp_mk₀] at ha
  have hu0 : Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι AddCommGrpCat.free ≫ u = 0 :=
    Ext.addEquiv₀.symm.injective (by rw [Ext.addEquiv₀_symm_apply, ha, map_zero])
  rw [I.eq_zero_of_whiskerRight_botLocus_comp_eq_zero G y hu0, map_zero]

/-- Restriction from a functor {lean}`R` with projective free abelianization $`\mathbb{Z}[R]` to
{lean}`I.botLocus.preimage y` is bijective on $`\operatorname{Ext}^n` into {lean}`I.zerosCoeff G`
whenever the corresponding restriction on $`\operatorname{Ext}^n(-, G)` is surjective. -/
theorem bijective_precomp_botLocus_zerosCoeff [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    (G : C ⥤ AddCommGrpCat.{w}) {R : C ⥤ Type w} [Projective (R ⋙ AddCommGrpCat.free)]
    (y : R ⟶ (Functor.const C).obj PUnit.{w + 1})
    [HasExt.{t'} (((I.botLocus.{w}).preimage y).toFunctor.Elements ⥤ AddCommGrpCat.{w})] (n : ℕ)
    (hsurj : Function.Surjective ((Ext.mk₀ (Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι
      AddCommGrpCat.free)).precomp G (zero_add n))) :
    Function.Bijective ((Ext.mk₀ (Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι
      AddCommGrpCat.free)).precomp (I.zerosCoeff G) (zero_add n)) := by
  have hpush : Function.Bijective ((Ext.mk₀ (I.toZerosCoeff G)).postcomp
      (((I.botLocus.{w}).preimage y).toFunctor ⋙ AddCommGrpCat.free) (add_zero n)) :=
    Functor.bijective_postcomp_of_isIso_of_nonempty.{t, t'} ((I.botLocus.{w}).preimage y).toFunctor
      (I.toZerosCoeff G) (fun d hd ↦ (ConcreteCategory.isIso_iff_bijective _).mpr
        (I.toZerosCoeff_app_bijective G ((I.mem_botLocus_iff _).mp hd.property))) n
  refine ⟨?_, fun b ↦ ?_⟩
  · cases n with
    | zero => exact I.injective_precomp_botLocus_zerosCoeff_zero G y
    | succ m =>
      have := Ext.subsingleton_of_projective (R ⋙ AddCommGrpCat.free) (I.zerosCoeff G) m
      exact Function.injective_of_subsingleton _
  · obtain ⟨b', rfl⟩ := hpush.surjective b
    obtain ⟨a', rfl⟩ := hsurj b'
    exact ⟨(Ext.mk₀ (I.toZerosCoeff G)).postcomp (R ⋙ AddCommGrpCat.free) (add_zero n) a',
      (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add n)).symm⟩

/-- *Closed-locus density.* If restriction to {lean}`I.botLocus` is surjective on
$`\operatorname{Ext}^n(-, G)` from every corepresentable functor, then {lean}`I.botLocus` is dense
for {lean}`I.zerosCoeff G`. -/
theorem isDenseFor_botLocus [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    [∀ X : C ⥤ Type w, HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    (G : C ⥤ AddCommGrpCat.{w})
    (hsurj : ∀ ⦃R : C ⥤ Type w⦄ [R.IsCorepresentable]
      (y : R ⟶ (Functor.const C).obj PUnit.{w + 1}) (n : ℕ),
      Function.Surjective ((Ext.mk₀ (Functor.whiskerRight ((I.botLocus.{w}).preimage y).ι
        AddCommGrpCat.free)).precomp G (zero_add n))) :
    (I.botLocus.{w}).IsDenseFor.{t} (I.zerosCoeff G) := by
  rw [Subfunctor.isDenseFor_iff_forall_subsingleton_ext]
  intro R _ y n
  have hS := ((I.botLocus.{w}).preimage y).shortExact_free
  have hbij := fun m ↦ I.bijective_precomp_botLocus_zerosCoeff.{t, t'} G y m (hsurj y m)
  have hinj := hS.precomp_mk₀_g_injective (I.zerosCoeff G) (n := n) fun m _ ↦ (hbij m).surjective
  refine ⟨fun x x' ↦ hinj ((hbij n).injective ?_)⟩
  simp [Ext.mk₀_comp_mk₀_assoc]

end CategoryTheory.IdealFamily
