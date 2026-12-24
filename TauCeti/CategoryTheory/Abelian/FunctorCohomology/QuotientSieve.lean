/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import TauCeti.CategoryTheory.Subfunctor.Representable
import TauCeti.Algebra.Category.Grp.Adjunctions
import TauCeti.Algebra.Homology.Ext.EquivFor

set_option doc.verso true

/-!
# Quotient sieves cut out by a map to an acyclic object

Given a functor $`\varphi : C' \to C`, corepresentable functors $`H_A : C' \to \mathrm{Type}_w`
(corepresented by $`A`) and $`H_b : C \to \mathrm{Type}_w` (corepresented by $`b`), and a morphism
$`q : \varphi(A) \to b`, consider a subfunctor (sieve) $`R` of $`H_A` cut out by factoring through
$`q` along $`\varphi`: a morphism $`f : A \to d` belongs to $`R` if and only if $`\varphi(f)`
factors (uniquely) through $`q`.

Using {name}`CategoryTheory.Subfunctor.quotientSieveIso`, which identifies $`H_b \circ \varphi`
with the functor underlying $`R` when $`\varphi` is full and faithful, we prove for a coefficient
functor $`F` from $`C` to {name}`AddCommGrpCat`:

* If sections of $`F` at $`b` are detected by restriction along $`\varphi` (in particular, if the
  degree-0 comparison map
  {name (full := CategoryTheory.Functor.extComparison)}`Functor.extComparison` at
  $`\mathbb{Z}[H_b]` is injective), then any section $`x \in F(\varphi(A))` vanishing along every
  morphism in $`R` satisfies $`F(q)(x) = 0`
  ({forward}`CategoryTheory.Subfunctor.map_eq_zero_of_quotientSieve`,
  {forward}`CategoryTheory.Subfunctor.map_eq_zero_of_extComparison_injective`).
* If $`F(q)` is surjective and $`\mathbb{Z}[H_b \circ \varphi]` has surjective restriction from
  $`F(b)` in degree 0 and vanishing higher $`\operatorname{Ext}` into $`F \circ \varphi` (in
  particular, if the comparison maps
  {name (full := CategoryTheory.Functor.extComparison)}`Functor.extComparison` at
  $`\mathbb{Z}[H_b]` are surjective in all degrees), then restriction along the inclusion
  $`\iota_R : R \to H_A` induces a surjection
  $`\operatorname{Ext}^n(\mathbb{Z}[H_A], F \circ \varphi) \to \operatorname{Ext}^n(\mathbb{Z}[R], F \circ \varphi)`
  in every degree $`n`
  ({forward}`CategoryTheory.Subfunctor.precomp_whiskerRight_ι_surjective_of_quotientSieve`,
  {forward}`CategoryTheory.Subfunctor.precomp_whiskerRight_ι_surjective_of_extComparison_surjective`).

## References

* \[ShortProof\]: grh-lean, https://github.com/lsernau/grh-lean, file
  src/Lib/Cohomology/TorsionTheories.lean (the source's lemmas on surjective restriction along a
  quotient sieve and on vanishing along a quotient sieve, and the lemma combining them); Apache
  2.0, Copyright 2026 Anthropic, PBC. Generalized from the source's {name}`ULift`-wrapped hom
  functors and its acyclicity predicate to arbitrary
  {name}`CategoryTheory.Functor.CorepresentableBy` functors and sharp injectivity/surjectivity
  hypotheses on {name}`CategoryTheory.Functor.extComparison`.
-/

public section

open CategoryTheory Abelian

universe t t' w v u v' u'

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C)
  {H_A : C' ⥤ Type w} {A : C'} (e_A : H_A.CorepresentableBy A)
  {H_b : C ⥤ Type w} {b : C} (e_b : H_b.CorepresentableBy b)
  (R : Subfunctor H_A) (q : φ.obj A ⟶ b)

/-- Pulling back the free-abelian morphism corresponding to {lean}`x : F.obj (φ.obj A)` along
{name (scope := "TauCeti.CategoryTheory.Subfunctor.Representable")}`CategoryTheory.Subfunctor.quotientSieveIso`
of $`R` and {lean}`R.ι` yields the restriction along {lean}`φ` of the morphism corresponding to
{lean}`F.map q x : F.obj b`. -/
theorem quotientSieveIso_hom_comp_freeHomAddEquiv_symm [φ.Full] [φ.Faithful]
    {F : C ⥤ AddCommGrpCat.{w}}
    (h_factor : ∀ {d : C'} (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d →
      ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d)
    (x : F.obj (φ.obj A)) :
    Functor.whiskerRight (R.quotientSieveIso φ e_A e_b q h_factor h_mem).hom AddCommGrpCat.free ≫
      Functor.whiskerRight R.ι AddCommGrpCat.free ≫
      (e_A.freeHomAddEquiv (φ ⋙ F)).symm x =
    φ.whiskerLeft ((e_b.freeHomAddEquiv F).symm (F.map q x)) := by
  rw [← Category.assoc, ← Functor.whiskerRight_comp]
  ext d : 2
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  refine AddCommGrpCat.free_hom_ext fun g ↦ ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  rw [AddCommGrpCat.free_map_apply]
  simp only [ConcreteCategory.comp_apply, ι_app, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk, Functor.comp_obj, toFunctor_obj, quotientSieveIso_hom_app_apply,
    AddCommGrpCat.freeMk_eq_of, e_A.freeHomAddEquiv_symm_apply_app_of, Equiv.symm_apply_apply,
    e_b.freeHomAddEquiv_symm_apply_app_of, Functor.comp_map, φ.map_preimage, Functor.map_comp,
    AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]

/-- If {lean}`φ : C' ⥤ C` is full, {lean}`R : Subfunctor H_A` contains every morphism
$`f : A \longrightarrow d` whose image $`\varphi(f)` factors through {lean}`q : φ.obj A ⟶ b`, and
sections of {lean}`F` at {lean}`b` are determined by their restrictions along {lean}`φ`, then any
section {lean}`x : F.obj (φ.obj A)` vanishing along every morphism in {lean}`R` satisfies
{lean}`F.map q x = 0`. -/
theorem map_eq_zero_of_quotientSieve [φ.Full] {F : C ⥤ AddCommGrpCat.{w}}
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d)
    (h_inj : Function.Injective fun x : F.obj b ↦ φ.whiskerLeft ((e_b.freeHomAddEquiv F).symm x))
    (x : F.obj (φ.obj A))
    (h_dies : ∀ (d : C') (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d → (φ ⋙ F).map f x = 0) :
    F.map q x = 0 := by
  refine h_inj ?_
  ext d : 2
  simp only [Functor.whiskerLeft_app]
  refine AddCommGrpCat.free_hom_ext fun g ↦ ?_
  rw [AddCommGrpCat.freeMk_eq_of, e_b.freeHomAddEquiv_symm_apply_app_of,
    e_b.freeHomAddEquiv_symm_apply_app_of, map_zero]
  simpa only [Functor.comp_map, φ.map_preimage, Functor.map_comp,
    AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] using
    h_dies d (φ.preimage (q ≫ e_b.homEquiv.symm g)) (h_mem _ _ (φ.map_preimage _).symm)

/-- If {lean}`φ : C' ⥤ C` is full and faithful, {lean}`R : Subfunctor H_A` is cut out uniquely by
factoring through $`q : \varphi(A) \longrightarrow b`, every map
$`\mathbb{Z}[\varphi \ggg H_b] \longrightarrow \varphi \ggg F` comes from a section of {lean}`F` at
{lean}`b`, higher {name}`Ext` groups of $`\mathbb{Z}[\varphi \ggg H_b]` into {lean}`φ ⋙ F` vanish,
and {lean}`F.map q` is surjective, then restriction
$`\operatorname{Ext}^n(\mathbb{Z}[H_A], \varphi \ggg F) \to \operatorname{Ext}^n(\mathbb{Z}[R], \varphi \ggg F)`
is surjective in every degree {lean}`n`. -/
theorem precomp_whiskerRight_ι_surjective_of_quotientSieve [φ.Full] [φ.Faithful]
    [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})] {F : C ⥤ AddCommGrpCat.{w}}
    (h_factor : ∀ {d : C'} (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d →
      ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d)
    (h_surj : Function.Surjective fun x : F.obj b ↦ φ.whiskerLeft ((e_b.freeHomAddEquiv F).symm x))
    (h_vanish : ∀ n : ℕ, Subsingleton (Ext.{t'} ((φ ⋙ H_b) ⋙ AddCommGrpCat.free) (φ ⋙ F) (n + 1)))
    (h_onto : Function.Surjective (F.map q)) (n : ℕ) :
    Function.Surjective ((Ext.mk₀ (Functor.whiskerRight R.ι AddCommGrpCat.free)).precomp
      (φ ⋙ F) (zero_add n)) := by
  let v := (R.quotientSieveIso φ e_A e_b q h_factor h_mem).hom
  refine (Function.Surjective.of_comp_iff'
    ((isExtEquivFor_of_isIso (Functor.whiskerRight v AddCommGrpCat.free)).bijective n) _).mp ?_
  cases n with
  | zero =>
    intro y
    obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective y
    obtain ⟨z, hz⟩ := h_surj f
    obtain ⟨x, hx⟩ := h_onto z
    refine ⟨Ext.mk₀ ((e_A.freeHomAddEquiv (φ ⋙ F)).symm x), ?_⟩
    have h_maps : Functor.whiskerRight v AddCommGrpCat.free ≫
        Functor.whiskerRight R.ι AddCommGrpCat.free ≫
        (e_A.freeHomAddEquiv (φ ⋙ F)).symm x = f := by
      rw [← hz, ← hx]
      exact R.quotientSieveIso_hom_comp_freeHomAddEquiv_symm φ e_A e_b q h_factor h_mem x
    simp only [Function.comp_apply, Ext.precomp, Ext.bilinearComp_apply_apply, Ext.mk₀_comp_mk₀]
    exact (congrArg Ext.mk₀ h_maps).trans (Ext.addEquiv₀_symm_apply f).symm
  | succ n =>
    have := h_vanish n
    exact Function.surjective_to_subsingleton _

include e_b in
/-- Corollary of {name}`Subfunctor.map_eq_zero_of_quotientSieve` when the degree-0 comparison map
{name}`Functor.extComparison` at $`\mathbb{Z}[H_b]` is injective. -/
theorem map_eq_zero_of_extComparison_injective [φ.Full]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}}
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d)
    (h_inj0 : Function.Injective (Functor.extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ (H_b ⋙ AddCommGrpCat.free))) 0))
    (x : F.obj (φ.obj A))
    (h_dies : ∀ (d : C') (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d → (φ ⋙ F).map f x = 0) :
    F.map q x = 0 := by
  refine R.map_eq_zero_of_quotientSieve φ e_A e_b q h_mem ?_ x h_dies
  have h_whisker : Function.Injective (fun f : (H_b ⋙ AddCommGrpCat.free) ⟶ F ↦ φ.whiskerLeft f) :=
    fun f₁ f₂ h ↦ Ext.addEquiv₀.symm.injective <| h_inj0 <| Ext.addEquiv₀.injective <| by
      simpa only [Functor.extComparison_id_zero_addEquiv₀, AddEquiv.apply_symm_apply] using h
  exact h_whisker.comp (e_b.freeHomAddEquiv F).symm.injective

include e_b in
/-- Corollary of {name}`Subfunctor.precomp_whiskerRight_ι_surjective_of_quotientSieve` when the
comparison maps {name}`Functor.extComparison` at $`\mathbb{Z}[H_b]` are surjective in every degree.
-/
theorem precomp_whiskerRight_ι_surjective_of_extComparison_surjective
    [φ.Full] [φ.Faithful]
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (C' ⥤ AddCommGrpCat.{w})]
    {F : C ⥤ AddCommGrpCat.{w}}
    (h_factor : ∀ {d : C'} (f : A ⟶ d), e_A.homEquiv f ∈ R.obj d →
      ∃! g : b ⟶ φ.obj d, q ≫ g = φ.map f)
    (h_mem : ∀ {d : C'} (f : A ⟶ d) (g : b ⟶ φ.obj d), q ≫ g = φ.map f →
      e_A.homEquiv f ∈ R.obj d)
    (h_surj : ∀ m : ℕ, Function.Surjective (Functor.extComparison.{t, t'} φ (𝟙 (φ ⋙ F))
      (𝟙 (φ ⋙ (H_b ⋙ AddCommGrpCat.free))) m))
    (h_onto : Function.Surjective (F.map q)) (n : ℕ) :
    Function.Surjective ((Ext.mk₀ (Functor.whiskerRight R.ι AddCommGrpCat.free)).precomp
      (φ ⋙ F) (zero_add n)) := by
  have : H_b.IsCorepresentable := ⟨b, ⟨e_b⟩⟩
  refine R.precomp_whiskerRight_ι_surjective_of_quotientSieve φ e_A e_b q h_factor h_mem
    ?_ ?_ h_onto n
  · have h_whisker : Function.Surjective
        (fun f : (H_b ⋙ AddCommGrpCat.free) ⟶ F ↦ φ.whiskerLeft f) := fun f ↦ by
      obtain ⟨e, he⟩ := h_surj 0 (Ext.addEquiv₀.symm f)
      exact ⟨Ext.addEquiv₀ e, by
        simpa only [Functor.extComparison_id_zero_addEquiv₀, AddEquiv.apply_symm_apply]
          using congrArg Ext.addEquiv₀ he⟩
    exact h_whisker.comp (e_b.freeHomAddEquiv F).symm.surjective
  · intro m
    have := Ext.subsingleton_of_projective.{t} (H_b ⋙ AddCommGrpCat.free) F m
    exact (h_surj (m + 1)).subsingleton

end CategoryTheory.Subfunctor
