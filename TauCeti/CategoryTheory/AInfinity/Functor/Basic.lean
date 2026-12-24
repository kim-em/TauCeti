/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AInfinity.Induced
public import TauCeti.CategoryTheory.AInfinity.StrictFunctor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A-infinity functors

An $`A_\infty` functor $`\mathcal{F} : \mathcal{B} \longrightarrow \mathcal{C}` between nonunital
$`A_\infty` categories on graded linear quivers $`C` and $`D` consists of a map of objects
$`F : C \to D` and, for every composable string $`X_0, \ldots, X_n` of $`C` with $`n \ge 1`, a
component

$`f_n : \operatorname{Hom}(X_{n-1}, X_n) \otimes \cdots \otimes \operatorname{Hom}(X_0, X_1) \longrightarrow \operatorname{Hom}(F X_0, F X_n)`

of degree $`1 - n`, subject to the $`A_\infty` functor equations on every composable string.

The components are stored as an $`A_\infty` morphism from the total algebra of morphisms of
$`\mathcal{B}` to that of the $`A_\infty` category {name}`TauCeti.AInfinityCategory.induced` of $`𝒞`
along $`F` induced along the map of objects ({name}`TauCeti.AInfinityCategory.induced`), whose
components are path-compatible along {name}`TauCeti.GradedLinearQuiver.InducedQuiver.mk`: they send
a composable string of $`C` to a morphism between the images of its endpoints, and every other
string to zero. The target is the induced category rather than $`\mathcal{C}` itself because a
string which is not composable in $`C` can become composable after applying $`F`, and the operations
of $`\mathcal{C}` need not vanish on it, whereas the operations of the induced category do. On a
string which is not composable every term of the $`A_\infty` morphism equation vanishes, so the
$`A_\infty` morphism equation of the total algebras amounts to the $`A_\infty` functor equations on
composable strings.

The arity-one component gives a degree-preserving linear map {forward}`TauCeti.AInfinityFunctor.map`
of $`ℱ` from $`X` to $`Y` on each Hom module, and it is a chain map for the differentials $`m_1`. In
general it preserves the composition $`m_2` only up to the homotopy given by the arity-two
component. A strict functor is an $`A_\infty` functor whose components above arity one vanish
({forward}`TauCeti.AInfinityStrictFunctor.toAInfinityFunctor`); in particular every $`A_\infty`
category has an identity $`A_\infty` functor.

When the map of objects $`F` is injective, the map of total modules of the induced category into
that of $`\mathcal{C}` is injective and intertwines all operations. So an $`A_\infty` morphism of
total algebras into that of $`\mathcal{C}` itself whose Taylor map is path-compatible along $`F`
factors uniquely through the total algebra of the induced category
{name}`TauCeti.AInfinityCategory.induced` of $`\mathcal{C}` along $`F`
({name}`TauCeti.AInfinityHom.liftInduced`), and is an $`A_\infty` functor
({forward}`TauCeti.AInfinityFunctor.ofAInfinityHom`). This is how $`A_\infty` morphisms built on
total algebras, such as those of homological transfer, become $`A_\infty` functors.

## Main definitions

* {forward}`TauCeti.AInfinityFunctor`: an $`A_\infty` functor between nonunital $`A_\infty`
  categories.
* {forward}`TauCeti.AInfinityFunctor.map`: the map of an $`A_\infty` functor on a Hom module, its
  arity-one component.
* {forward}`TauCeti.AInfinityStrictFunctor.totalHom`: the strict morphism of total algebras of
  morphisms given by a strict functor.
* {forward}`TauCeti.AInfinityStrictFunctor.toAInfinityFunctor`: a strict functor as an $`A_\infty`
  functor.
* {forward}`TauCeti.AInfinityFunctor.id`: the identity $`A_\infty` functor.
* {forward}`TauCeti.AInfinityFunctor.ofAInfinityHom`: the $`A_\infty` functor given by an
  $`A_\infty` morphism of total algebras which is path-compatible along an injective map of objects.

## Main results

* {forward}`TauCeti.AInfinityFunctor.isPathCompatible_component`: every component of an $`A_\infty`
  functor is path-compatible along its map of objects.
* {forward}`TauCeti.AInfinityFunctor.homInclusion_map`: the map on a Hom module is the linear part
  of the $`A_\infty` morphism of total algebras.
* {forward}`TauCeti.AInfinityFunctor.homProjection_linearPart`: each component of the linear part of
  the $`A_\infty` morphism of total algebras is the map on the corresponding Hom module.
* {forward}`TauCeti.AInfinityFunctor.map_mem`: the map on a Hom module preserves degrees.
* {forward}`TauCeti.AInfinityFunctor.map_homDifferential`: the map on a Hom module is a chain map.
* {forward}`TauCeti.AInfinityStrictFunctor.toAInfinityFunctor_map`: the map on Hom modules of a
  strict functor, as an $`A_\infty` functor, is its map as a strict functor.
* {forward}`TauCeti.AInfinityFunctor.homInclusion_map_ofAInfinityHom`: the functor of a
  path-compatible $`A_\infty` morphism acts on Hom modules by the linear part of the morphism.

## References

* B. Keller, _Introduction to A-infinity algebras and modules_, Sections 3.4 and 7.
* V. Lyubashenko, _Category of A-infinity-categories_, Homology, Homotopy and Applications 5
  (2003), for $`A_\infty` functors as morphisms of bar constructions over a map of objects.
-/

public section

namespace TauCeti

open GradedLinearQuiver GradedLinearQuiver.InducedQuiver

universe u₁ u₂ v₁ v₂ w

variable {R : Type w} [CommRing R] {C : Type u₁} {D : Type u₂}
  [GradedLinearQuiver.{u₁, v₁, w} R C] [GradedLinearQuiver.{u₂, v₂, w} R D]

/-- An *$`A_\infty` functor* between nonunital $`A_\infty` categories {lean}`ℬ` on {lean}`C` and
{lean}`𝒞` on {lean}`D`: a map of objects {lean}`obj : C → D` together with an $`A_\infty` morphism
from the total algebra of morphisms of {lean}`ℬ` to that of the induced category
{lean}`𝒞.induced obj`, whose components send a composable string of {lean}`C` to a morphism between
the images of its endpoints and every other string to zero. Its component of arity $`n` on a
composable string $`X_0, \ldots, X_n` is the functor component
$`f_n : \operatorname{Hom}(X_{n-1}, X_n) \otimes \cdots \otimes \operatorname{Hom}(X_0, X_1) \longrightarrow \operatorname{Hom}(\operatorname{obj}(X_0), \operatorname{obj}(X_n))`
of degree $`1 - n`. -/
structure AInfinityFunctor (ℬ : AInfinityCategory R C) (𝒞 : AInfinityCategory R D) where
  /-- The map on objects. -/
  obj : C → D
  /-- The components, as an $`A_\infty` morphism of total algebras of morphisms into the induced
  category. -/
  toAInfinityHom : AInfinityHom ℬ.toAInfinityAlgebra (𝒞.induced obj).toAInfinityAlgebra
  /-- Every component of positive arity sends composable strings to morphisms between the images
  of their endpoints, and other strings to zero.  The component of arity zero vanishes, so it is
  path-compatible automatically ({forward}`TauCeti.AInfinityFunctor.isPathCompatible_component`). -/
  isPathCompatible_component_of_pos (n : ℕ) (hn : 0 < n) :
    IsPathCompatible (InducedQuiver.mk (F := obj)) (toAInfinityHom.component n)

namespace AInfinityHom

variable {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D}
  (f : AInfinityHom ℬ.toAInfinityAlgebra 𝒞.toAInfinityAlgebra)

/-- On words of length {lean}`n`, the Taylor map of an $`A_\infty` morphism of total algebras of
morphisms is its component $`f_n` after the Koszul twists of the suspension. -/
private theorem taylor_compMultilinearMap (n : ℕ) (hn : 0 < n) :
    (f.taylor ∘ₗ ReducedTensorWords.of R _ ⟨n, hn⟩).compMultilinearMap
        (PiTensorProduct.tprod R (s := fun _ : Fin n ↦ TotalHom R C)) =
      (f.component n).compLinearMap fun i ↦ (totalGrading R C).koszulTwist ((n : ℤ) - 1 - i) := by
  refine MultilinearMap.ext fun x ↦ ?_
  rw [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, MultilinearMap.compLinearMap_apply,
    f.component_apply n hn, ℬ.grading_eq]
  simp only [InternalGrading.koszulTwist_koszulTwist]

/-- In positive arity {lean}`n`, the component $`f_n` of an $`A_\infty` morphism of total algebras
of morphisms is its Taylor map on words of length {lean}`n` after the Koszul twists of the
suspension.
-/
private theorem component_eq_compLinearMap (n : ℕ) (hn : 0 < n) :
    f.component n = ((f.taylor ∘ₗ ReducedTensorWords.of R _ ⟨n, hn⟩).compMultilinearMap
        (PiTensorProduct.tprod R (s := fun _ : Fin n ↦ TotalHom R C))).compLinearMap
      fun i ↦ (totalGrading R C).koszulTwist ((n : ℤ) - 1 - i) := by
  refine MultilinearMap.ext fun x ↦ ?_
  rw [f.component_apply n hn, ℬ.grading_eq]
  rfl

/-- *Path compatibility of the components of an $`A_\infty` morphism is path compatibility of its
Taylor map on words.* -/
theorem isWordPathCompatible_taylor_iff {φ : C → D} :
    IsWordPathCompatible φ f.taylor ↔ ∀ n, 0 < n → IsPathCompatible φ (f.component n) := by
  rw [isWordPathCompatible_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n hn ↦ ?_⟩
  · rw [f.component_eq_compLinearMap n hn]
    exact (h n hn).compLinearMap_koszulTwist _
  · rw [f.taylor_compMultilinearMap n hn]
    exact (h n hn).compLinearMap_koszulTwist _

end AInfinityHom

namespace AInfinityFunctor

variable {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D}

/-- $`A_\infty` functors are determined by their object maps and their $`A_\infty` morphisms of
total algebras. The heterogeneous equality accounts for the target, which depends on the object map.
-/
@[ext]
theorem ext {ℱ 𝒢 : AInfinityFunctor ℬ 𝒞} (hobj : ℱ.obj = 𝒢.obj)
    (h : HEq ℱ.toAInfinityHom 𝒢.toAInfinityHom) : ℱ = 𝒢 := by
  cases ℱ
  cases 𝒢
  cases hobj
  cases h
  rfl

variable (ℱ : AInfinityFunctor ℬ 𝒞)

/-- Every component of an $`A_\infty` functor sends composable strings to morphisms between the
images of their endpoints, and other strings to zero. -/
theorem isPathCompatible_component (n : ℕ) :
    IsPathCompatible (InducedQuiver.mk (F := ℱ.obj)) (ℱ.toAInfinityHom.component n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [AInfinityHom.component_zero]
    exact .zero
  · exact ℱ.isPathCompatible_component_of_pos n hn

/-- The Taylor map of an $`A_\infty` functor sends composable words from $`X` to $`Y` to morphisms
from $`\langle X\rangle` to $`\langle Y\rangle` in the induced category, and non-composable words to
zero. -/
theorem isWordPathCompatible_taylor :
    IsWordPathCompatible (InducedQuiver.mk (F := ℱ.obj)) ℱ.toAInfinityHom.taylor :=
  ℱ.toAInfinityHom.isWordPathCompatible_taylor_iff.2 fun n _ ↦ ℱ.isPathCompatible_component n

/-! ### The map on Hom modules -/

/-- The linear part of an $`A_\infty` functor sends a morphism $`X \longrightarrow Y` to a morphism
between the images of {lean}`X` and {lean}`Y`. -/
private theorem linearPart_homInclusion_mem_range (X Y : C) (f : homModule (R := R) X Y) :
    ℱ.toAInfinityHom.linearPart (homInclusion X Y f) ∈
      LinearMap.range (homInclusion (R := R) (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩) := by
  have h := (ℱ.isPathCompatible_component 1).mem_range_homInclusion ![X, Y]
    (Fin.cases (motive := fun i ↦ homModule (R := R) (![X, Y] i.rev.castSucc) (![X, Y] i.rev.succ))
      f fun i ↦ i.elim0)
  rw [AInfinityHom.component_one, MultilinearMap.ofSubsingleton_apply_apply] at h
  -- The single input of the string `![X, Y]` is the morphism `f : X ⟶ Y`, by computation on
  -- `Fin 2`.
  exact h

/-- The *map of an $`A_\infty` functor on the Hom module* $`X \longrightarrow Y`: the component
between the images of {lean}`X` and {lean}`Y` of its linear part, that is, its arity-one component
$`f_1`. -/
noncomputable def map (X Y : C) :
    homModule (R := R) X Y →ₗ[R] homModule (R := R) (ℱ.obj X) (ℱ.obj Y) :=
  homProjection (R := R) (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩ ∘ₗ ℱ.toAInfinityHom.linearPart ∘ₗ
    homInclusion X Y

/-- The map on a Hom module is the component of the linear part between the images of the
objects. -/
theorem map_apply (X Y : C) (f : homModule (R := R) X Y) :
    ℱ.map X Y f = homProjection (R := R) (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩
      (ℱ.toAInfinityHom.linearPart (homInclusion X Y f)) :=
  (rfl)

/-- *The map on a Hom module is the linear part.*  Including the image of a morphism into the
total module of the induced category gives the linear part of the included morphism. -/
@[simp]
theorem homInclusion_map (X Y : C) (f : homModule (R := R) X Y) :
    homInclusion (R := R) (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩ (ℱ.map X Y f) =
      ℱ.toAInfinityHom.linearPart (homInclusion X Y f) :=
  homInclusion_homProjection_of_mem_range (ℱ.linearPart_homInclusion_mem_range X Y f)

/-- The component between $`\mathcal{F} X` and $`\mathcal{F} Y` of the linear part of the
$`A_\infty` morphism of total algebras underlying {lean}`ℱ` is the map of {lean}`ℱ` on the component
between {lean}`X` and {lean}`Y`. -/
theorem homProjection_linearPart (X Y : C) (x : TotalHom R C) :
    homProjection (R := R) (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩
        (ℱ.toAInfinityHom.linearPart x) =
      ℱ.map X Y (homProjection X Y x) := by
  induction x using totalHom_induction with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | homInclusion X' Y' f =>
    rw [← homInclusion_map]
    by_cases h : (X', Y') = (X, Y)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      simp only [homProjection_homInclusion]
    · have h' : ((⟨X'⟩ : InducedQuiver D ℱ.obj), (⟨Y'⟩ : InducedQuiver D ℱ.obj)) ≠ (⟨X⟩, ⟨Y⟩) :=
        fun e ↦ h (by simpa using e)
      rw [homProjection_homInclusion_of_ne h', homProjection_homInclusion_of_ne h, map_zero]

/-- The map of an $`A_\infty` functor on a Hom module preserves degrees. -/
@[grind =>]
theorem map_mem (X Y : C) {p : ℤ} {f : homModule (R := R) X Y}
    (hf : f ∈ (grading (R := R) X Y).piece p) :
    ℱ.map X Y f ∈ (grading (R := R) (ℱ.obj X) (ℱ.obj Y)).piece p := by
  have h := ℱ.toAInfinityHom.linearPart_mem (p := p) (a := homInclusion X Y f)
    (by rwa [ℬ.grading_eq, homInclusion_mem_totalGrading_piece_iff])
  rwa [(𝒞.induced ℱ.obj).grading_eq, ← homInclusion_map,
    homInclusion_mem_totalGrading_piece_iff] at h

/-- The map of an $`A_\infty` functor on a Hom module commutes with taking homogeneous components.
-/
theorem map_decompose (X Y : C) (p : ℤ) (f : homModule (R := R) X Y) :
    ℱ.map X Y (DirectSum.decompose (grading (R := R) X Y).piece f p) =
      (DirectSum.decompose (grading (R := R) (ℱ.obj X) (ℱ.obj Y)).piece (ℱ.map X Y f) p :
        homModule (R := R) (ℱ.obj X) (ℱ.obj Y)) := by
  have h := LinearMap.IsHomogeneous.map_decompose (ℳ := (grading (R := R) X Y).piece)
    (𝓝 := (grading (R := R) (ℱ.obj X) (ℱ.obj Y)).piece) (r := 0)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by simpa using ℱ.map_mem X Y hx) p f
  rwa [add_zero] at h

/-- *The map of an $`A_\infty` functor on a Hom module is a chain map* for the differentials $`m_1`:
this is the arity-one $`A_\infty` functor equation. -/
@[simp]
theorem map_homDifferential (X Y : C) (f : homModule (R := R) X Y) :
    ℱ.map X Y (ℬ.homDifferential X Y f) =
      𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y) (ℱ.map X Y f) := by
  rw [← AInfinityCategory.homDifferential_induced 𝒞 ℱ.obj ⟨X⟩ ⟨Y⟩]
  apply homInclusion_injective (C := InducedQuiver D ℱ.obj) ⟨X⟩ ⟨Y⟩
  rw [homInclusion_map, AInfinityCategory.homInclusion_homDifferential,
    AInfinityCategory.homInclusion_homDifferential, homInclusion_map,
    AInfinityAlgebra.differential_apply, AInfinityAlgebra.differential_apply,
    AInfinityHom.linearPart_m_one]

/-- The map of an $`A_\infty` functor on a Hom module is a chain map, as an equation of linear maps.
-/
theorem map_comp_homDifferential (X Y : C) :
    ℱ.map X Y ∘ₗ ℬ.homDifferential X Y = 𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y) ∘ₗ ℱ.map X Y :=
  LinearMap.ext (ℱ.map_homDifferential X Y)

/-- The map of an $`A_\infty` functor on a Hom module sends closed morphisms to closed morphisms. -/
theorem homDifferential_map_eq_zero {X Y : C} {f : homModule (R := R) X Y}
    (hf : ℬ.homDifferential X Y f = 0) :
    𝒞.homDifferential (ℱ.obj X) (ℱ.obj Y) (ℱ.map X Y f) = 0 := by
  rw [← map_homDifferential, hf, map_zero]

end AInfinityFunctor

/-! ### Strict functors as $`A_\infty` functors -/

namespace AInfinityStrictFunctor

variable {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D}
  (F : AInfinityStrictFunctor ℬ 𝒞)

/-- The underlying linear map of {forward}`TauCeti.AInfinityStrictFunctor.totalHom`: on the hom
module of $`X` and $`Y` it is the map of {lean}`F` followed by the inclusion of the hom module of
$`\langle X\rangle` and $`\langle Y\rangle` in the induced quiver. -/
private noncomputable def totalHomLinearMap :
    TotalHom R C →ₗ[R] TotalHom R (InducedQuiver D F.obj) :=
  letI := Classical.decEq (C × C)
  DirectSum.toModule R _ _ fun p ↦
    homInclusion (R := R) (C := InducedQuiver D F.obj) ⟨p.1⟩ ⟨p.2⟩ ∘ₗ F.map p.1 p.2

private theorem totalHomLinearMap_homInclusion (X Y : C) (f : homModule (R := R) X Y) :
    F.totalHomLinearMap (homInclusion X Y f) =
      homInclusion (R := R) (C := InducedQuiver D F.obj) ⟨X⟩ ⟨Y⟩ (F.map X Y f) := by
  classical
  rw [totalHomLinearMap, homInclusion_eq_lof]
  convert DirectSum.toModule_lof R (M := fun p : C × C ↦ homModule (R := R) p.1 p.2) (X, Y) f

/-- On a composable string, the map of total modules of a strict functor intertwines the
operations of {lean}`ℬ` with those of the induced category. -/
private theorem totalHomLinearMap_m_homInclusion {n : ℕ} (X : Fin (n + 1) → C)
    (x : ∀ i : Fin n, homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    F.totalHomLinearMap (ℬ.m n fun i ↦ homInclusion _ _ (x i)) =
      (𝒞.induced F.obj).m n fun i ↦ F.totalHomLinearMap (homInclusion _ _ (x i)) := by
  simp only [totalHomLinearMap_homInclusion]
  rw [← homInclusion_homProjection_of_mem_range
      ((ℬ.isPathCompatible_m n).mem_range_homInclusion X x)]
  dsimp only [id_eq]
  rw [totalHomLinearMap_homInclusion, F.map_m,
    AInfinityCategory.induced_m_homInclusion 𝒞 F.obj (fun k ↦ ⟨X k⟩)]

/-- The *strict morphism of total algebras of morphisms* given by a strict functor {lean}`F`, from
the total algebra of {lean}`ℬ` to that of the category induced from {lean}`𝒞` along the object map
of {lean}`F`: on the hom module of $`X` and $`Y` it is the map of {lean}`F` on that hom module. -/
noncomputable def totalHom :
    AInfinityStrictHom ℬ.toAInfinityAlgebra (𝒞.induced F.obj).toAInfinityAlgebra where
  toLinearMap := F.totalHomLinearMap
  map_mem' {p} {a} ha := by
    rw [ℬ.grading_eq] at ha
    rw [(𝒞.induced F.obj).grading_eq]
    refine totalGrading_piece_induction (P := fun a ↦ F.totalHomLinearMap a ∈ _) ?_ ?_ ?_ ha
    · simp
    · intro x y hx hy
      simpa using add_mem hx hy
    · intro X Y f hf
      rw [totalHomLinearMap_homInclusion, homInclusion_mem_totalGrading_piece_iff]
      exact F.map_mem X Y hf
  map_m' n := by
    rcases n with _ | n
    · rw [ℬ.m_zero, (𝒞.induced F.obj).m_zero, LinearMap.compMultilinearMap_zero,
        MultilinearMap.zero_compLinearMap]
    refine MultilinearMap.ext fun y ↦ sub_eq_zero.1 <| (Submodule.mem_bot R).1 <|
      multilinearMap_apply_mem
        (f := F.totalHomLinearMap.compMultilinearMap (ℬ.m (n + 1)) -
          ((𝒞.induced F.obj).m (n + 1)).compLinearMap fun _ ↦ F.totalHomLinearMap)
        (fun X x ↦ ?_) (fun s t x i j hij hne ↦ ?_) y
    · rw [Submodule.mem_bot, sub_apply, LinearMap.compMultilinearMap_apply,
        MultilinearMap.compLinearMap_apply, sub_eq_zero]
      exact F.totalHomLinearMap_m_homInclusion X x
    · have hne' : (⟨t j⟩ : InducedQuiver D F.obj) ≠ ⟨s i⟩ := fun e ↦
        hne (congrArg InducedQuiver.obj e)
      simp only [sub_apply, LinearMap.compMultilinearMap_apply,
        MultilinearMap.compLinearMap_apply, totalHomLinearMap_homInclusion,
        (ℬ.isPathCompatible_m (n + 1)).eq_zero_of_ne s t x i j hij hne, map_zero,
        ((𝒞.induced F.obj).isPathCompatible_m (n + 1)).eq_zero_of_ne (fun k ↦ ⟨s k⟩)
          (fun k ↦ ⟨t k⟩) (fun k ↦ F.map _ _ (x k)) i j hij hne', sub_zero]

/-- The strict morphism of total algebras of a strict functor sends a morphism
$`X \longrightarrow Y` to its image under the functor, between $`\langle X\rangle` and
$`\langle Y\rangle` in the induced quiver. -/
@[simp]
theorem totalHom_homInclusion (X Y : C) (f : homModule (R := R) X Y) :
    F.totalHom (homInclusion X Y f) =
      homInclusion (R := R) (C := InducedQuiver D F.obj) ⟨X⟩ ⟨Y⟩ (F.map X Y f) :=
  F.totalHomLinearMap_homInclusion X Y f

/-- A *strict functor as an $`A_\infty` functor*: its $`A_\infty` morphism of total algebras is the
strict morphism {name}`TauCeti.AInfinityStrictFunctor.totalHom`, so its components above arity one
vanish.
-/
-- Expose the object map so the types of the characteristic Hom-map equations reduce.
@[expose]
noncomputable def toAInfinityFunctor : AInfinityFunctor ℬ 𝒞 where
  obj := F.obj
  toAInfinityHom := F.totalHom.toAInfinityHom
  isPathCompatible_component_of_pos n hn := by
    rcases eq_or_ne n 1 with rfl | h₁
    · refine ⟨fun X x ↦ ?_, fun s t x i j hij _ ↦ by omega⟩
      rw [AInfinityHom.component_one, MultilinearMap.ofSubsingleton_apply_apply,
        AInfinityStrictHom.linearPart_toAInfinityHom, AInfinityStrictHom.coe_toLinearMap,
        totalHom_homInclusion]
      -- The endpoints of the single morphism are `X 0` and `X (Fin.last 1)` by computation on
      -- `Fin 2`.
      exact LinearMap.mem_range_self _ _
    · rw [AInfinityStrictHom.component_toAInfinityHom_eq_zero _ h₁]
      exact .zero

@[simp]
theorem toAInfinityFunctor_obj (X : C) : F.toAInfinityFunctor.obj X = F.obj X := (rfl)

@[simp]
theorem toAInfinityFunctor_toAInfinityHom :
    F.toAInfinityFunctor.toAInfinityHom = F.totalHom.toAInfinityHom := (rfl)

/-- The map on Hom modules of a strict functor, regarded as an $`A_\infty` functor, is its map as a
strict functor. -/
@[simp]
theorem toAInfinityFunctor_map (X Y : C) : F.toAInfinityFunctor.map X Y = F.map X Y := by
  ext f
  apply homInclusion_injective (C := InducedQuiver D F.obj) ⟨X⟩ ⟨Y⟩
  -- The linear part of the `A∞` functor is that of the strict morphism of total algebras.
  exact (F.toAInfinityFunctor.homInclusion_map X Y f).trans <|
    (LinearMap.congr_fun F.totalHom.linearPart_toAInfinityHom _).trans
      (F.totalHom_homInclusion X Y f)

end AInfinityStrictFunctor

namespace AInfinityFunctor

/-- The *identity $`A_\infty` functor* of an $`A_\infty` category: the identity strict functor,
whose components above arity one vanish. -/
-- As for strict functors, the object map determines the types of the Hom-map equations.
@[expose]
protected noncomputable def id (𝒞 : AInfinityCategory R C) : AInfinityFunctor 𝒞 𝒞 :=
  (AInfinityStrictFunctor.id 𝒞).toAInfinityFunctor

@[simp]
theorem id_obj (𝒞 : AInfinityCategory R C) (X : C) : (AInfinityFunctor.id 𝒞).obj X = X := (rfl)

/-- The $`A_\infty` morphism of total algebras of the identity $`A_\infty` functor is the strict
morphism of the identity strict functor, so its components above arity one vanish. -/
@[simp]
theorem id_toAInfinityHom (𝒞 : AInfinityCategory R C) :
    (AInfinityFunctor.id 𝒞).toAInfinityHom =
      (AInfinityStrictFunctor.id 𝒞).totalHom.toAInfinityHom := (rfl)

-- Not `@[simp]`: the codomain of `LinearMap.id` here is only definitionally its domain, so
-- rewriting with this leaves terms `LinearMap.id f` that `LinearMap.id_apply` cannot simplify.
-- The pointwise form `TauCeti.AInfinityFunctor.id_map_apply` is the simp lemma instead.
theorem id_map (𝒞 : AInfinityCategory R C) (X Y : C) :
    (AInfinityFunctor.id 𝒞).map X Y = LinearMap.id :=
  (AInfinityStrictFunctor.id 𝒞).toAInfinityFunctor_map X Y

/-- The identity $`A_\infty` functor fixes every morphism. Unlike
{name}`TauCeti.AInfinityFunctor.id_map`, this can be used to rewrite where the codomain of
{name}`LinearMap.id` is only definitionally its domain. -/
@[simp]
theorem id_map_apply (𝒞 : AInfinityCategory R C) {X Y : C} (f : homModule (R := R) X Y) :
    (AInfinityFunctor.id 𝒞).map X Y f = f :=
  LinearMap.congr_fun (id_map 𝒞 X Y) f

/-! ### $`A_\infty` functors from $`A_\infty` morphisms of total algebras -/

section OfAInfinityHom

variable {ℬ : AInfinityCategory R C} {𝒞 : AInfinityCategory R D} {F : C → D}
  (f : AInfinityHom ℬ.toAInfinityAlgebra 𝒞.toAInfinityAlgebra) (hF : Function.Injective F)
  (hf : IsWordPathCompatible F f.taylor)

include hf in
private theorem isWordPathCompatible_taylor_liftInduced :
    IsWordPathCompatible (InducedQuiver.mk (F := F)) (f.liftInduced hF hf).taylor where
  mem_range_of_mem_composableWords {_ _} {_} hw := by
    obtain ⟨g, hg⟩ := hf.mem_range_of_mem_composableWords hw
    exact ⟨g, totalHomMap_injective hF <| (totalHomMap_homInclusion _ _ g).trans
      (hg.trans (LinearMap.congr_fun (f.totalHomMap_comp_taylor_liftInduced hF hf) _).symm)⟩
  eq_zero_of_mem_nonComposableWords hw := totalHomMap_injective hF <| by
    rw [← LinearMap.comp_apply, f.totalHomMap_comp_taylor_liftInduced hF hf,
      hf.eq_zero_of_mem_nonComposableWords hw, map_zero]

/-- *An $`A_\infty` morphism of total algebras which is path-compatible along an injective map of
objects is an $`A_\infty` functor* with object map {lean}`F`, whose $`A_\infty` morphism is the
factorization {name}`TauCeti.AInfinityHom.liftInduced` of {lean}`f` through the total algebra of
{lean}`𝒞.induced F`. -/
-- Expose the object map so the types of the characteristic equations reduce.
@[expose]
noncomputable def ofAInfinityHom : AInfinityFunctor ℬ 𝒞 where
  obj := F
  toAInfinityHom := f.liftInduced hF hf
  -- A tactic block, since an exposed body cannot refer to a private lemma directly.
  isPathCompatible_component_of_pos n hn := by
    exact (AInfinityHom.isWordPathCompatible_taylor_iff _).1
      (isWordPathCompatible_taylor_liftInduced f hF hf) n hn

/-- The object map of the $`A_\infty` functor of a path-compatible $`A_\infty` morphism is the given
map. -/
@[simp]
theorem ofAInfinityHom_obj : (ofAInfinityHom f hF hf).obj = F := (rfl)

/-- The $`A_\infty` morphism of the $`A_\infty` functor of a path-compatible $`A_\infty` morphism
{lean}`f` is the factorization of {lean}`f` through the induced category. -/
@[simp]
theorem ofAInfinityHom_toAInfinityHom :
    (ofAInfinityHom f hF hf).toAInfinityHom = f.liftInduced hF hf := (rfl)

/-- The map of the $`A_\infty` functor of a path-compatible $`A_\infty` morphism {lean}`f` on the
Hom module $`X \longrightarrow Y` is the linear part of {lean}`f`, which sends morphisms
$`X \longrightarrow Y` to morphisms $`F X \longrightarrow F Y`. -/
@[simp]
theorem homInclusion_map_ofAInfinityHom (X Y : C) (g : homModule (R := R) X Y) :
    homInclusion (R := R) ((ofAInfinityHom f hF hf).obj X) ((ofAInfinityHom f hF hf).obj Y)
        ((ofAInfinityHom f hF hf).map X Y g) =
      f.linearPart (homInclusion X Y g) := by
  have h := congrArg (totalHomMap R F) ((ofAInfinityHom f hF hf).homInclusion_map X Y g)
  exact (totalHomMap_homInclusion (F := F) _ _ _).symm.trans <| h.trans <|
    f.totalHomMap_linearPart_liftInduced hF hf _

end OfAInfinityHom

end AInfinityFunctor

end TauCeti
