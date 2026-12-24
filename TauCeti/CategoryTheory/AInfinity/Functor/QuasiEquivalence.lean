/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.Hom.Iso
public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.CategoryTheory.AInfinity.Functor.Comp
public import TauCeti.CategoryTheory.AInfinity.Functor.HomotopyCategory
import scripts.DocRoles

set_option doc.verso true

/-!
# Quasi-equivalences of A-infinity categories

An $`A_\infty` functor $`\mathcal{F} : \mathcal{B} \longrightarrow \mathcal{C}` is *quasi-fully
faithful* when its arity-one component
$`f_1 : \operatorname{Hom}(X, Y) \longrightarrow \operatorname{Hom}(F X, F Y)`, which is a chain map
for the differentials $`m_1`, induces a bijection on the cohomology of every Hom complex. The
cohomology used here is that of the whole graded Hom module, $`\ker m_1 / im m_1`. Since $`m_1`
raises degrees by one and $`f_1` preserves them, this is the direct sum of the cohomology groups in
the individual degrees. Its degree-zero part is the Hom space of $`H^0`, and bijectivity there is
{forward}`TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.homClassMap_bijective`. Taking the direct
sum over all pairs of objects, $`\mathcal{F}` is quasi-fully faithful exactly when the $`A_\infty`
morphism of total algebras of morphisms underlying it is a quasi-isomorphism
({forward}`TauCeti.AInfinityFunctor.isQuasiFullyFaithful_iff_isQuasiIso_toAInfinityHom`). A
*quasi-equivalence* into a cohomologically unital $`A_\infty` category $`\mathcal{C}` is a
quasi-fully faithful functor which is essentially surjective on $`H^0`: every object of
$`\mathcal{C}` is isomorphic in $`H^0(\mathcal{C})` to the image of an object of $`\mathcal{B}`.

Neither unitality of $`\mathcal{B}` nor unitality of $`\mathcal{F}` has to be assumed. Let $`e'` be
cohomological units of $`\mathcal{C}`. Since $`f_1` is surjective on cohomology, each $`e'(F(X))` is
cohomologous to $`f_1(e(X))` for a closed degree-zero endomorphism $`e(X)` of $`X`. Since $`f_1` is
injective on cohomology and multiplicative up to boundaries, $`e(X)` acts as the identity on
cohomology, because its image does. So $`\mathcal{B}` is cohomologically unital
({forward}`TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.cohomologicallyUnital`). Comparing unit
classes in the same way shows that every quasi-fully faithful functor is unital
({forward}`TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.isUnital`). It therefore induces a functor
$`H^0(\mathcal{F})` of homotopy categories. This functor is fully faithful, and it is an equivalence
when $`\mathcal{F}` is a quasi-equivalence. The converse fails: $`H^0(\mathcal{F})` only sees the
degree-zero cohomology of the Hom complexes.

These are the $`A_\infty` counterparts of the quasi-fully faithful DG functors and DG
quasi-equivalences of {module -checked}`TauCeti.CategoryTheory.DG.QuasiEquivalence`.

## Main definitions

* {forward}`TauCeti.AInfinityFunctor.homCohomologyMap`: the map induced by an $`A_\infty` functor on
  the cohomology of a Hom complex.
* {forward}`TauCeti.AInfinityFunctor.IsQuasiFullyFaithful`: an $`A_\infty` functor inducing
  bijections on the cohomology of all Hom complexes.
* {forward}`TauCeti.AInfinityFunctor.IsQuasiEquivalence`: a quasi-fully faithful $`A_\infty` functor
  which is essentially surjective on $`H^0`.

## Main results

* {forward}`TauCeti.AInfinityFunctor.isQuasiFullyFaithful_iff`: the elementwise description by
  cycles and boundaries.
* {forward}`TauCeti.AInfinityFunctor.isQuasiFullyFaithful_iff_isQuasiIso_toAInfinityHom`: quasi-full
  faithfulness is the quasi-isomorphism property of the underlying $`A_\infty` morphism of total
  algebras.
* {forward}`TauCeti.AInfinityFunctor.isQuasiFullyFaithful_ofAInfinityHom_iff`: along a bijective map
  of objects, the functor of a path-compatible $`A_\infty` morphism of total algebras is quasi-fully
  faithful exactly when the morphism is a quasi-isomorphism.
* {forward}`TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.homClassMap_bijective`: a quasi-fully
  faithful functor induces bijections on the Hom classes of closed degree-zero morphisms.
* {forward}`TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.isUnital`: a quasi-fully faithful functor
  is unital.
* {forward}`TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.cohomologicallyUnital`: the source of a
  quasi-fully faithful functor into a cohomologically unital $`A_\infty` category is cohomologically
  unital.
* {forward}`TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.full_mapHomotopyCategory` and
  {forward}`TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.faithful_mapHomotopyCategory`:
  $`H^0(\mathcal{F})` is fully faithful.
* {forward}`TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.isQuasiEquivalence_iff_essSurj`: a
  quasi-fully faithful functor is a quasi-equivalence exactly when $`H^0(\mathcal{F})` is
  essentially surjective.
* {forward}`TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.isQuasiEquivalence_of_surjective`: a
  quasi-fully faithful functor which is surjective on objects is a quasi-equivalence.
* {forward}`TauCeti.AInfinityFunctor.IsQuasiEquivalence.isEquivalence_mapHomotopyCategory`: a
  quasi-equivalence induces an equivalence $`H^0(\mathcal{B}) \simeq H^0(\mathcal{C})`.
* {forward}`TauCeti.AInfinityFunctor.isQuasiFullyFaithful_id`,
  {forward}`TauCeti.AInfinityFunctor.IsQuasiFullyFaithful.comp`,
  {forward}`TauCeti.AInfinityFunctor.isQuasiEquivalence_id` and
  {forward}`TauCeti.AInfinityFunctor.IsQuasiEquivalence.comp`: identities are quasi-fully faithful
  and quasi-equivalences, and both classes are closed under composition.

## References

* B. Keller, _Introduction to A-infinity algebras and modules_, Section 7.
* P. Seidel, _Fukaya categories and Picard-Lefschetz theory_, Chapter I, for cohomologically full
  and faithful functors and quasi-equivalences of cohomologically unital $`A_\infty` categories.
-/

public section

open CategoryTheory

namespace TauCeti

universe u₀ u₁ u₂ v₀ v₁ v₂ w

open GradedLinearQuiver

variable {R : Type w} [CommRing R] {B : Type u₀} {C : Type u₁} {D : Type u₂}
  [GradedLinearQuiver.{u₀, v₀, w} R B] [GradedLinearQuiver.{u₁, v₁, w} R C]
  [GradedLinearQuiver.{u₂, v₂, w} R D]

namespace AInfinityFunctor

variable {𝒜 : AInfinityCategory R B} {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D}
  (ℱ : AInfinityFunctor ℬ 𝒞)

/-! ### The map on Hom cohomology -/

/-- The *map induced by an $`A_\infty` functor on the cohomology of a Hom complex*, in all degrees
at once: the class of a closed morphism $`f` goes to the class of $`f_1(f)`
({forward}`TauCeti.AInfinityFunctor.homCohomologyMap_mk`). -/
noncomputable def homCohomologyMap (X Y : C) :
    (ℬ.homDifferential X Y).homology (ℬ.homDifferential_comp_homDifferential X Y) →ₗ[R]
      (𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y)).homology
        (𝒞.homDifferential_comp_homDifferential (ℱ.obj X) (ℱ.obj Y)) :=
  LinearMap.homologyMap (ℱ.map X Y) _ _ (ℱ.map_comp_homDifferential X Y)

/-- The map on Hom cohomology sends the class of a closed morphism {lean}`f` to the class of
$`f_1(f)`. -/
@[simp]
theorem homCohomologyMap_mk {X Y : C} (f : LinearMap.ker (ℬ.homDifferential X Y)) :
    ℱ.homCohomologyMap X Y (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨ℱ.map X Y f, ℱ.homDifferential_map_eq_zero f.property⟩ :=
  LinearMap.homologyMap_mk _ _ _ _ f

/-! ### Quasi-fully faithful functors -/

/-- An $`A_\infty` functor is *quasi-fully faithful* if its arity-one component $`f_1` induces a
bijection on the cohomology $`\ker m_1 / im m_1` of every Hom module. -/
def IsQuasiFullyFaithful : Prop :=
  ∀ X Y : C, Function.Bijective (ℱ.homCohomologyMap X Y)

/-- An $`A_\infty` functor is quasi-fully faithful exactly when it induces a bijection on the
cohomology of every Hom module. -/
theorem isQuasiFullyFaithful_def :
    ℱ.IsQuasiFullyFaithful ↔ ∀ X Y : C, Function.Bijective (ℱ.homCohomologyMap X Y) :=
  Iff.rfl

/-- *The elementwise description of quasi-full faithfulness.*  An $`A_\infty` functor is quasi-fully
faithful exactly when, on every Hom complex, a closed morphism whose image under $`f_1` is a
boundary is itself a boundary, and every closed morphism between images differs from the image of
a closed morphism by a boundary. -/
theorem isQuasiFullyFaithful_iff : ℱ.IsQuasiFullyFaithful ↔ ∀ X Y : C,
    (∀ f, ℬ.homDifferential X Y f = 0 →
      ℱ.map X Y f ∈ LinearMap.range (𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y)) →
        f ∈ LinearMap.range (ℬ.homDifferential X Y)) ∧
    ∀ g, 𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y) g = 0 → ∃ f, ℬ.homDifferential X Y f = 0 ∧
      g - ℱ.map X Y f ∈ LinearMap.range (𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y)) := by
  refine forall₂_congr fun X Y ↦ ?_
  rw [Function.Bijective, homCohomologyMap, LinearMap.homologyMap_injective_iff,
    LinearMap.homologyMap_surjective_iff]
  simp only [LinearMap.mem_ker]

/-- The identity $`A_\infty` functor is quasi-fully faithful. -/
@[simp]
theorem isQuasiFullyFaithful_id : (AInfinityFunctor.id ℬ).IsQuasiFullyFaithful := by
  refine (isQuasiFullyFaithful_iff _).mpr fun X Y ↦ ⟨fun f _ hf ↦ ?_, fun g hg ↦ ⟨g, hg, ?_⟩⟩
  · rwa [id_map_apply] at hf
  · refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, sub_eq_zero]
    exact (id_map_apply ℬ g).symm

/-! ### Comparison with the $`A_\infty` morphism of total algebras -/

/-- A quasi-isomorphism of total algebras makes an $`A_\infty` functor quasi-fully faithful: this is
the reverse implication of {forward}`isQuasiFullyFaithful_iff_isQuasiIso_toAInfinityHom`. -/
private theorem isQuasiFullyFaithful_of_isQuasiIso_toAInfinityHom :
    ℱ.toAInfinityHom.IsQuasiIso → ℱ.IsQuasiFullyFaithful := by
  rw [isQuasiFullyFaithful_iff, AInfinityHom.isQuasiIso_iff_forall_cycles]
  simp only [AInfinityAlgebra.cycles_def, AInfinityAlgebra.boundaries_def, LinearMap.mem_ker]
  rintro ⟨hsurj, hinj⟩
  refine fun X Y ↦ ⟨fun f hf hf' ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hf'
    obtain ⟨w, hw⟩ := hinj (homInclusion X Y f)
      (by rw [← AInfinityCategory.homInclusion_homDifferential, hf, map_zero])
      ⟨homInclusion (R := R) (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩ k, by
        rw [← AInfinityCategory.homInclusion_homDifferential,
          AInfinityCategory.homDifferential_induced, hk, homInclusion_map]⟩
    exact ⟨homProjection X Y w, by
      rw [← AInfinityCategory.homProjection_differential, hw, homProjection_homInclusion]⟩
  · obtain ⟨x, hx, w, hw⟩ := hsurj (homInclusion (R := R) (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩ g)
      (by rw [← AInfinityCategory.homInclusion_homDifferential,
        AInfinityCategory.homDifferential_induced, hg, map_zero])
    refine ⟨homProjection X Y x, by
      rw [← AInfinityCategory.homProjection_differential, hx, map_zero],
      -homProjection (R := R) (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩ w, ?_⟩
    rw [map_neg, ← AInfinityCategory.homDifferential_induced 𝒞 ℱ.obj ⟨X⟩ ⟨Y⟩,
      ← AInfinityCategory.homProjection_differential, hw, map_sub, homProjection_linearPart,
      homProjection_homInclusion, neg_sub]

/-- *Quasi-full faithfulness is a quasi-isomorphism of total algebras.* An $`A_\infty` functor is
quasi-fully faithful exactly when the $`A_\infty` morphism of total algebras of morphisms underlying
it is a quasi-isomorphism: the cohomology of the total algebras is the direct sum of the cohomology
of the Hom complexes, and the linear part is the direct sum of the maps on Hom complexes. -/
theorem isQuasiFullyFaithful_iff_isQuasiIso_toAInfinityHom :
    ℱ.IsQuasiFullyFaithful ↔ ℱ.toAInfinityHom.IsQuasiIso := by
  refine ⟨fun hℱ ↦ ?_, isQuasiFullyFaithful_of_isQuasiIso_toAInfinityHom ℱ⟩
  rw [isQuasiFullyFaithful_iff] at hℱ
  rw [AInfinityHom.isQuasiIso_iff_forall_cycles]
  simp only [AInfinityAlgebra.cycles_def, AInfinityAlgebra.boundaries_def, LinearMap.mem_ker]
  refine ⟨fun y hy ↦ ?_, fun x hx hx' ↦ ?_⟩
  · -- Lift each component of the cycle `y` separately, and add up the lifts.
    refine totalHom_induction_homProjection (P := fun y ↦ ∃ x,
        ℬ.toAInfinityAlgebra.differential x = 0 ∧ ℱ.toAInfinityHom.linearPart x - y ∈
          LinearMap.range (𝒞.induced ℱ.obj).toAInfinityAlgebra.differential)
      ⟨0, map_zero _, by simp⟩ (fun y y' ⟨x, hx, hxy⟩ ⟨x', hx', hxy'⟩ ↦ ?_) y fun X Y ↦ ?_
    · refine ⟨x + x', by rw [map_add, hx, hx', add_zero], ?_⟩
      rw [map_add, add_sub_add_comm]
      exact add_mem hxy hxy'
    · have hg := congrArg (homProjection (R := R) X Y) hy
      rw [AInfinityCategory.homProjection_differential, map_zero,
        AInfinityCategory.homDifferential_induced] at hg
      obtain ⟨f, hf, k, hk⟩ := (hℱ X.obj Y.obj).2 _ hg
      refine ⟨homInclusion X.obj Y.obj f, by
        rw [← AInfinityCategory.homInclusion_homDifferential, hf, map_zero],
        ⟨homInclusion X Y (-k), ?_⟩⟩
      rw [← AInfinityCategory.homInclusion_homDifferential,
        AInfinityCategory.homDifferential_induced, map_neg, hk, neg_sub, map_sub,
        homInclusion_map]
  · -- Each component of the cycle `x` is a boundary, so `x` is a boundary.
    refine totalHom_induction_homProjection
      (P := (· ∈ LinearMap.range ℬ.toAInfinityAlgebra.differential)) (zero_mem _)
      (fun _ _ ↦ add_mem) x fun X Y ↦ ?_
    obtain ⟨w, hw⟩ := hx'
    have hc := congrArg (homProjection (R := R) X Y) hx
    rw [AInfinityCategory.homProjection_differential, map_zero] at hc
    obtain ⟨k, hk⟩ := (hℱ X Y).1 _ hc
      ⟨homProjection (R := R) (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩ w, by
        rw [← AInfinityCategory.homDifferential_induced 𝒞 ℱ.obj ⟨X⟩ ⟨Y⟩,
          ← AInfinityCategory.homProjection_differential, hw, homProjection_linearPart]⟩
    exact ⟨homInclusion X Y k, by rw [← AInfinityCategory.homInclusion_homDifferential, hk]⟩

/-- Along a bijective map of objects {lean}`F`, the $`A_\infty` functor of an $`A_\infty` morphism
{lean}`f` of total algebras which is path-compatible along {lean}`F` is quasi-fully faithful exactly
when {lean}`f` is a quasi-isomorphism: the inclusion of the total algebra of {lean}`𝒞.induced F` is
then an isomorphism of $`A_\infty` algebras. -/
theorem isQuasiFullyFaithful_ofAInfinityHom_iff {F : C → D}
    (f : AInfinityHom ℬ.toAInfinityAlgebra 𝒞.toAInfinityAlgebra) (hF : Function.Bijective F)
    (hf : IsWordPathCompatible F f.taylor) :
    (ofAInfinityHom f hF.1 hf).IsQuasiFullyFaithful ↔ f.IsQuasiIso := by
  have hs : (𝒞.inducedInclusion hF.1).toAInfinityHom.IsQuasiIso := by
    refine AInfinityHom.IsIso.isQuasiIso ((AInfinityHom.isIso_iff_linearPart_bijective _).2 ?_)
    rw [AInfinityStrictHom.linearPart_toAInfinityHom,
      AInfinityCategory.inducedInclusion_toLinearMap]
    exact ⟨InducedQuiver.totalHomMap_injective hF.1, InducedQuiver.totalHomMap_surjective hF.2⟩
  have e := congrArg AInfinityHom.IsQuasiIso (f.inducedInclusion_comp_liftInduced hF.1 hf)
  rw [isQuasiFullyFaithful_iff_isQuasiIso_toAInfinityHom]
  exact ⟨fun h ↦ e.mp (hs.comp h), fun h ↦ hs.of_postcomp (e.mpr h)⟩

namespace IsQuasiFullyFaithful

variable {ℱ} (hℱ : ℱ.IsQuasiFullyFaithful)
include hℱ

/-- A quasi-fully faithful functor is injective on Hom cohomology: a closed morphism whose image
is a boundary is a boundary. -/
theorem mem_range_of_map_mem_range {X Y : C} {f : homModule (R := R) X Y}
    (hf : ℬ.homDifferential X Y f = 0)
    (h : ℱ.map X Y f ∈ LinearMap.range (𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y))) :
    f ∈ LinearMap.range (ℬ.homDifferential X Y) :=
  ((ℱ.isQuasiFullyFaithful_iff.mp hℱ X Y).1 f hf h)

/-- A quasi-fully faithful functor is surjective on Hom cohomology: every closed morphism between
images differs from the image of a closed morphism by a boundary. -/
theorem exists_sub_map_mem_range {X Y : C} {g : homModule (R := R) (ℱ.obj X) (ℱ.obj Y)}
    (hg : 𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y) g = 0) :
    ∃ f, ℬ.homDifferential X Y f = 0 ∧
      g - ℱ.map X Y f ∈ LinearMap.range (𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y)) :=
  (ℱ.isQuasiFullyFaithful_iff.mp hℱ X Y).2 g hg

/-- *Quasi-fully faithful functors compose.* -/
theorem comp {𝒢 : AInfinityFunctor 𝒜 ℬ} (h𝒢 : 𝒢.IsQuasiFullyFaithful) :
    (ℱ.comp 𝒢).IsQuasiFullyFaithful := by
  refine (isQuasiFullyFaithful_iff _).mpr fun X Y ↦ ⟨fun f hf hf' ↦ ?_, fun g hg ↦ ?_⟩
  · rw [comp_map_apply] at hf'
    exact h𝒢.mem_range_of_map_mem_range hf <|
      hℱ.mem_range_of_map_mem_range (𝒢.homDifferential_map_eq_zero hf) hf'
  · obtain ⟨f', hf', k, hk⟩ := hℱ.exists_sub_map_mem_range hg
    obtain ⟨f, hf, k', hk'⟩ := h𝒢.exists_sub_map_mem_range hf'
    -- `g - g₁(f₁ f) = (g - g₁ f') + g₁(f' - f₁ f)` is the differential of `k + g₁ k'`.
    have h := congrArg₂ (· + ·) hk (congrArg (ℱ.map (𝒢.obj X) (𝒢.obj Y)) hk')
    rw [map_homDifferential, ← map_add, map_sub] at h
    refine ⟨f, hf, k + ℱ.map _ _ k', ?_⟩
    rw [comp_map_apply]
    exact h.trans (sub_add_sub_cancel _ _ _)

/-- A closed degree-zero morphism between images differs from the image of a closed degree-zero
morphism by a boundary. -/
theorem exists_mem_homCyclesZero_sub_map_mem_range {X Y : C}
    {g : homModule (R := R) (ℱ.obj X) (ℱ.obj Y)} (hg : g ∈ 𝒞.homCyclesZero (ℱ.obj X) (ℱ.obj Y)) :
    ∃ f ∈ ℬ.homCyclesZero X Y,
      g - ℱ.map X Y f ∈ LinearMap.range (𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y)) := by
  rw [AInfinityCategory.mem_homCyclesZero] at hg
  obtain ⟨f, hf, h, hh⟩ := hℱ.exists_sub_map_mem_range hg.2
  -- Keep the degree-zero components: `m₁` raises degrees by one and `f₁` preserves them.
  refine ⟨DirectSum.decompose (grading (R := R) X Y).piece f 0,
    ℬ.mem_homCyclesZero.mpr ⟨(DirectSum.decompose (grading (R := R) X Y).piece f 0).property, ?_⟩,
    DirectSum.decompose (grading (R := R) (ℱ.obj X) (ℱ.obj Y)).piece h (-1), ?_⟩
  · simp [ℬ.homDifferential_decompose, hf]
  · rw [𝒞.homDifferential_decompose, neg_add_cancel, hh]
    simp [DirectSum.decompose_of_mem_same _ hg.1, ℱ.map_decompose]

/-- *A quasi-fully faithful functor is bijective on Hom classes* of closed degree-zero
morphisms. -/
theorem homClassMap_bijective (X Y : C) : Function.Bijective (ℱ.homClassMap X Y) := by
  refine ⟨(injective_iff_map_eq_zero (ℱ.homClassMap X Y)).mpr fun a ha ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := ℬ.exists_homClass_eq a
    rw [homClassMap_homClass, AInfinityCategory.homClass_eq_zero_iff] at ha
    obtain ⟨h, hh⟩ := ha
    obtain ⟨k, hk⟩ := hℱ.mem_range_of_map_mem_range (ℬ.mem_homCyclesZero.mp hf).2 ⟨h, hh⟩
    rw [← ℬ.homClass_zero, AInfinityCategory.homClass_eq_iff_sub_mem_range, sub_zero]
    exact ⟨k, hk⟩
  · obtain ⟨g, hg, rfl⟩ := 𝒞.exists_homClass_eq b
    obtain ⟨f, hf, hgf⟩ := hℱ.exists_mem_homCyclesZero_sub_map_mem_range hg
    refine ⟨ℬ.homClass f hf, ?_⟩
    rw [homClassMap_homClass, AInfinityCategory.homClass_eq_iff_sub_mem_range, ← neg_sub]
    exact neg_mem hgf

/-- *A quasi-fully faithful functor is unital*: its arity-one component carries cohomological
units to cohomological units modulo boundaries. -/
theorem isUnital : ℱ.IsUnital := by
  refine ℱ.isUnital_def.mpr fun e e' he he' X ↦ ?_
  obtain ⟨c, hc⟩ := (hℱ.homClassMap_bijective X X).2 (𝒞.homClass (e' (ℱ.obj X))
    (he'.cycle (ℱ.obj X)))
  -- The class of `f₁ (e X)` followed by the unit class `ℱ.homClassMap c` is the image of `e X`
  -- followed by `c`, which is the image of `c`.
  have key := ℱ.homClassMap_homCohomologyComp (ℬ.homClass (e X) (he.cycle X)) c
  rw [he.id_comp, hc, he'.comp_id, homClassMap_homClass] at key
  exact (AInfinityCategory.homClass_eq_iff_sub_mem_range _ _ _).mp key.symm

/-- Let {lean}`e` be a closed endomorphism of {lean}`Y` whose image under $`f_1` is cohomologous to
an endomorphism {lean}`e'` of $`F(Y)`. If composing with {lean}`e'` on the left fixes $`f_1 f` up to
a boundary, for a closed morphism {lean}`f`, then composing with {lean}`e` on the left fixes
{lean}`f` up to a boundary. -/
theorem comp_sub_mem_range_of_map_sub_mem_range_left {X Y : C} {e : homModule (R := R) Y Y}
    {e' : homModule (R := R) (ℱ.obj Y) (ℱ.obj Y)} {f : homModule (R := R) X Y}
    (he : ℬ.homDifferential Y Y e = 0) (hf : ℬ.homDifferential X Y f = 0)
    (hee' : ℱ.map Y Y e - e' ∈ LinearMap.range (𝒞.homDifferential (ℱ.obj Y) (ℱ.obj Y)))
    (he' : 𝒞.comp (ℱ.obj X) (ℱ.obj Y) (ℱ.obj Y) e' (ℱ.map X Y f) - ℱ.map X Y f ∈
      LinearMap.range (𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y))) :
    ℬ.comp X Y Y e f - f ∈ LinearMap.range (ℬ.homDifferential X Y) := by
  -- Up to boundaries, `f₁ (m₂(e, f) - f)` is `m₂(e', f₁ f) - f₁ f`.
  refine hℱ.mem_range_of_map_mem_range ?_ ?_
  · rw [map_sub, ℬ.homDifferential_comp_eq_zero he hf, hf, sub_zero]
  · convert add_mem (add_mem (ℱ.map_comp_sub_comp_mem_range he hf)
      (𝒞.comp_mem_range_homDifferential_of_left hee' (ℱ.homDifferential_map_eq_zero hf))) he'
      using 1
    rw [map_sub, LinearMap.map_sub₂]
    abel

/-- Let {lean}`e` be a closed endomorphism of {lean}`X` whose image under $`f_1` is cohomologous to
an endomorphism {lean}`e'` of $`F(X)`. If composing with {lean}`e'` on the right fixes $`f_1 f` up
to a boundary, for a closed morphism {lean}`f`, then composing with {lean}`e` on the right fixes
{lean}`f` up to a boundary. -/
theorem comp_sub_mem_range_of_map_sub_mem_range_right {X Y : C} {e : homModule (R := R) X X}
    {e' : homModule (R := R) (ℱ.obj X) (ℱ.obj X)} {f : homModule (R := R) X Y}
    (hf : ℬ.homDifferential X Y f = 0) (he : ℬ.homDifferential X X e = 0)
    (hee' : ℱ.map X X e - e' ∈ LinearMap.range (𝒞.homDifferential (ℱ.obj X) (ℱ.obj X)))
    (he' : 𝒞.comp (ℱ.obj X) (ℱ.obj X) (ℱ.obj Y) (ℱ.map X Y f) e' - ℱ.map X Y f ∈
      LinearMap.range (𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y))) :
    ℬ.comp X X Y f e - f ∈ LinearMap.range (ℬ.homDifferential X Y) := by
  -- Up to boundaries, `f₁ (m₂(f, e) - f)` is `m₂(f₁ f, e') - f₁ f`.
  refine hℱ.mem_range_of_map_mem_range ?_ ?_
  · rw [map_sub, ℬ.homDifferential_comp_eq_zero hf he, hf, sub_zero]
  · convert add_mem (add_mem (ℱ.map_comp_sub_comp_mem_range hf he)
      (𝒞.comp_mem_range_homDifferential_of_right (ℱ.homDifferential_map_eq_zero hf) hee')) he'
      using 1
    rw [map_sub, map_sub]
    abel

/-- *Cohomological unitality descends along quasi-fully faithful functors.*  If {lean}`𝒞` is
cohomologically unital, so is {lean}`ℬ`. -/
theorem cohomologicallyUnital (h𝒞 : 𝒞.CohomologicallyUnital) : ℬ.CohomologicallyUnital := by
  obtain ⟨e', he'⟩ := 𝒞.cohomologicallyUnital_iff.mp h𝒞
  choose e he hee using fun X ↦
    hℱ.exists_mem_homCyclesZero_sub_map_mem_range (he'.cycle (ℱ.obj X))
  -- The image of `e X` is cohomologous to the unit `e' (ℱ.obj X)`.
  have hunit : ∀ X, ℱ.map X X (e X) - e' (ℱ.obj X) ∈
      LinearMap.range (𝒞.homDifferential (ℱ.obj X) (ℱ.obj X)) := fun X ↦ by
    rw [← neg_sub]
    exact neg_mem (hee X)
  refine ℬ.cohomologicallyUnital_iff.mpr ⟨e, he, fun X Y f hf ↦ ?_, fun X Y f hf ↦ ?_⟩
  · exact hℱ.comp_sub_mem_range_of_map_sub_mem_range_left (ℬ.mem_homCyclesZero.mp (he Y)).2 hf
      (hunit Y) (he'.left_unit _ _ _ (ℱ.homDifferential_map_eq_zero hf))
  · exact hℱ.comp_sub_mem_range_of_map_sub_mem_range_right hf (ℬ.mem_homCyclesZero.mp (he X)).2
      (hunit X) (he'.right_unit _ _ _ (ℱ.homDifferential_map_eq_zero hf))

variable (hℬ : ℬ.CohomologicallyUnital) (h𝒞 : 𝒞.CohomologicallyUnital)

/-- A quasi-fully faithful $`A_\infty` functor induces a full functor on homotopy categories. -/
theorem full_mapHomotopyCategory : (mapHomotopyCategory hℬ h𝒞 hℱ.isUnital).Full :=
  ⟨fun {X Y} a ↦ by
    obtain ⟨b, hb⟩ := (hℱ.homClassMap_bijective X.obj Y.obj).2 a
    exact ⟨b, by rw [mapHomotopyCategory_map, hb]⟩⟩

/-- A quasi-fully faithful $`A_\infty` functor induces a faithful functor on homotopy categories. -/
theorem faithful_mapHomotopyCategory : (mapHomotopyCategory hℬ h𝒞 hℱ.isUnital).Faithful :=
  ⟨fun {X Y} a b h ↦ (hℱ.homClassMap_bijective X.obj Y.obj).1 <| by
    rwa [mapHomotopyCategory_map, mapHomotopyCategory_map] at h⟩

end IsQuasiFullyFaithful

/-! ### Quasi-equivalences -/

/-- An $`A_\infty` functor into a cohomologically unital $`A_\infty` category is a
*quasi-equivalence* if it is quasi-fully faithful and essentially surjective on $`H^0`: every object
of the target is isomorphic in $`H^0` to the image of an object of the source. -/
def IsQuasiEquivalence (h𝒞 : 𝒞.CohomologicallyUnital) : Prop :=
  ℱ.IsQuasiFullyFaithful ∧ ∀ Y : D, ∃ X : C,
    Nonempty (AInfinityHomotopyCategory.of (h𝒞 := h𝒞) (ℱ.obj X) ≅ .of Y)

variable {ℱ} {h𝒞 : 𝒞.CohomologicallyUnital}

/-- An $`A_\infty` functor is a quasi-equivalence exactly when it is quasi-fully faithful and every
object of the target is isomorphic in $`H^0` to the image of an object of the source. -/
theorem isQuasiEquivalence_iff : ℱ.IsQuasiEquivalence h𝒞 ↔ ℱ.IsQuasiFullyFaithful ∧
    ∀ Y : D, ∃ X : C, Nonempty (AInfinityHomotopyCategory.of (h𝒞 := h𝒞) (ℱ.obj X) ≅ .of Y) :=
  Iff.rfl

/-- A quasi-equivalence is quasi-fully faithful. -/
theorem IsQuasiEquivalence.isQuasiFullyFaithful (hℱ : ℱ.IsQuasiEquivalence h𝒞) :
    ℱ.IsQuasiFullyFaithful :=
  hℱ.1

/-- A quasi-equivalence reaches every object of the target up to isomorphism in $`H^0`. -/
theorem IsQuasiEquivalence.exists_iso (hℱ : ℱ.IsQuasiEquivalence h𝒞) (Y : D) :
    ∃ X : C, Nonempty (AInfinityHomotopyCategory.of (h𝒞 := h𝒞) (ℱ.obj X) ≅ .of Y) :=
  hℱ.2 Y

/-- The source of a quasi-equivalence is cohomologically unital. -/
theorem IsQuasiEquivalence.cohomologicallyUnital (hℱ : ℱ.IsQuasiEquivalence h𝒞) :
    ℬ.CohomologicallyUnital :=
  hℱ.1.cohomologicallyUnital h𝒞

/-- A quasi-fully faithful $`A_\infty` functor is a quasi-equivalence exactly when the functor it
induces on homotopy categories is essentially surjective. -/
theorem IsQuasiFullyFaithful.isQuasiEquivalence_iff_essSurj (hℱ : ℱ.IsQuasiFullyFaithful)
    (hℬ : ℬ.CohomologicallyUnital) :
    ℱ.IsQuasiEquivalence h𝒞 ↔ (mapHomotopyCategory hℬ h𝒞 hℱ.isUnital).EssSurj := by
  rw [isQuasiEquivalence_iff, and_iff_right hℱ]
  refine ⟨fun h ↦ ⟨fun Y ↦ ?_⟩, fun h Y ↦ ?_⟩
  · obtain ⟨X, ⟨i⟩⟩ := h Y.obj
    refine ⟨.of X, ?_⟩
    rw [mapHomotopyCategory_obj]
    exact ⟨i⟩
  · obtain ⟨X, ⟨i⟩⟩ := h.mem_essImage (.of Y)
    rw [mapHomotopyCategory_obj] at i
    exact ⟨X.obj, ⟨i⟩⟩

/-- A quasi-fully faithful $`A_\infty` functor which is surjective on objects is a
quasi-equivalence. -/
theorem IsQuasiFullyFaithful.isQuasiEquivalence_of_surjective (hℱ : ℱ.IsQuasiFullyFaithful)
    (h : Function.Surjective ℱ.obj) : ℱ.IsQuasiEquivalence h𝒞 := by
  refine isQuasiEquivalence_iff.mpr ⟨hℱ, fun Y ↦ ?_⟩
  obtain ⟨X, rfl⟩ := h Y
  exact ⟨X, ⟨Iso.refl _⟩⟩

/-- *A quasi-equivalence of $`A_\infty` categories induces an equivalence of homotopy categories.*
-/
theorem IsQuasiEquivalence.isEquivalence_mapHomotopyCategory (hℱ : ℱ.IsQuasiEquivalence h𝒞)
    (hℬ : ℬ.CohomologicallyUnital) :
    (mapHomotopyCategory hℬ h𝒞 hℱ.isQuasiFullyFaithful.isUnital).IsEquivalence where
  faithful := hℱ.isQuasiFullyFaithful.faithful_mapHomotopyCategory hℬ h𝒞
  full := hℱ.isQuasiFullyFaithful.full_mapHomotopyCategory hℬ h𝒞
  essSurj := (hℱ.isQuasiFullyFaithful.isQuasiEquivalence_iff_essSurj hℬ).mp hℱ

/-- The identity $`A_\infty` functor of a cohomologically unital $`A_\infty` category is a
quasi-equivalence. -/
@[simp]
theorem isQuasiEquivalence_id (hℬ : ℬ.CohomologicallyUnital) :
    (AInfinityFunctor.id ℬ).IsQuasiEquivalence hℬ :=
  isQuasiEquivalence_iff.mpr ⟨isQuasiFullyFaithful_id, fun Y ↦ ⟨Y, ⟨Iso.refl _⟩⟩⟩

/-- *Quasi-equivalences compose.* -/
theorem IsQuasiEquivalence.comp {𝒢 : AInfinityFunctor 𝒜 ℬ} {hℬ : ℬ.CohomologicallyUnital}
    (hℱ : ℱ.IsQuasiEquivalence h𝒞) (h𝒢 : 𝒢.IsQuasiEquivalence hℬ) :
    (ℱ.comp 𝒢).IsQuasiEquivalence h𝒞 := by
  refine isQuasiEquivalence_iff.mpr
    ⟨hℱ.isQuasiFullyFaithful.comp h𝒢.isQuasiFullyFaithful, fun Z ↦ ?_⟩
  obtain ⟨Y, ⟨e⟩⟩ := hℱ.exists_iso Z
  obtain ⟨X, ⟨e'⟩⟩ := h𝒢.exists_iso Y
  -- Transport `𝒢 X ≅ Y` along `H⁰(ℱ)` and compose with `ℱ Y ≅ Z`.
  exact ⟨X, ⟨(mapHomotopyCategory hℬ h𝒞 hℱ.isQuasiFullyFaithful.isUnital).mapIso e' ≪≫ e⟩⟩

end AInfinityFunctor

end TauCeti
