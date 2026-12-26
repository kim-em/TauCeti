/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels
import scripts.DocRoles

set_option doc.verso true

/-!
# Exactness of sheaves of abelian groups on a basis

A sequence $`F_1 \longrightarrow F_2 \longrightarrow F_3` of sheaves of abelian groups on a
topological space is exact as soon as the sequences of sections
$`F_1(V) \longrightarrow F_2(V) \longrightarrow F_3(V)` are exact for the members $`V` of a basis of
the topology ({forward}`TopCat.Sheaf.exact_of_isBasis`). Exactness of sheaves is exactness on stalks
({name}`TopCat.Sheaf.exact_iff_stalkFunctor_map_exact`), and every stalk is a filtered colimit of
sections over basic open neighbourhoods. The converse fails in general: exactness of sheaves only
says that a section of $`F_2` killed by $`F_2 \longrightarrow F_3` comes from $`F_1` locally. It
does hold when $`F_1 \longrightarrow F_2` is a monomorphism: then the sections of $`F_1` over every
open are exactly the sections of $`F_2` killed by $`F_2 \longrightarrow F_3`
({forward}`TopCat.Sheaf.range_app_eq_ker_app`), and a map $`F \longrightarrow F_2` is killed by
$`F_2 \longrightarrow F_3` exactly when its sections over every open are sections of $`F_1`
({forward}`TopCat.Sheaf.comp_eq_zero_iff_range_le`).

This is how a sheaf defined as the homology of a complex of sheaves is shown to vanish, for
instance a higher direct image computed from an injective resolution: it suffices that the
complexes of sections are exact over a basis, where they compute sheaf cohomology.

In the other direction, an epimorphism of sheaves is only locally surjective on sections: a section
of the target over an open $`Y` lifts near every point, on a member of any set of opens which
contains a basis of the topology of $`Y` ({forward}`TopCat.Sheaf.exists_mem_lift_of_epi`). This
holds for sheaves valued in any concrete category satisfying the hypotheses of Mathlib's
{name}`CategoryTheory.Sheaf.isLocallySurjective_iff_epi'`, such as sets, abelian groups or modules.
Conversely, a map of such sheaves which is surjective on the sections over the members of a basis is
an epimorphism ({forward}`TopCat.Sheaf.epi_of_isBasis`).

For sheaves of modules, a map $`F \longrightarrow G` which is injective over every open, with image
the kernel of $`G \longrightarrow H` over every open, is a kernel of $`G \longrightarrow H`
({forward}`TopCat.Sheaf.isLimitKernelForkOfApp`).

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Exercise II.1.2.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u u' v' w

namespace TopCat.Sheaf

section Abelian

variable {X : TopCat.{u}}
  {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  {B : Set (Opens X)}

/-- A sequence of sheaves of abelian groups is exact when the sequences of its sections over the
members of a basis of the topology are exact: every section of $`F_2` over a basic open killed by
$`F_2 \longrightarrow F_3` comes from a section of $`F_1`. -/
theorem exact_of_isBasis (hB : Opens.IsBasis B)
    (h : ∀ V ∈ B, ∀ s : S.X₂.obj.obj (op V), S.g.hom.app (op V) s = 0 →
      ∃ t : S.X₁.obj.obj (op V), S.f.hom.app (op V) t = s) :
    S.Exact := by
  refine (exact_iff_stalkFunctor_map_exact (C := AddCommGrpCat.{u}) (X := X) S).2 fun x ↦ ?_
  rw [ShortComplex.ab_exact_iff]
  -- `S.map` is taken in `TopCat.Sheaf`, a type synonym of the category of sheaves on the site of
  -- opens; unfold the mapped differentials to the stalk maps of the underlying presheaves
  change ∀ y, (Presheaf.stalkFunctor _ x).map S.g.hom y = 0 →
    ∃ z, (Presheaf.stalkFunctor _ x).map S.f.hom z = y
  intro y hy
  obtain ⟨U, hxU, _, s, rfl⟩ := Presheaf.exists_mem_germ_eq_of_isBasis hB S.X₂.obj x y
  -- the image of `s` in `F₃` has zero germ at `x`, so it vanishes on a basic neighbourhood `W`
  have hgs : Presheaf.germ S.X₃.obj U x hxU (S.g.hom.app (op U) s) =
      Presheaf.germ S.X₃.obj U x hxU 0 := by
    rw [map_zero, ← Presheaf.stalkFunctor_map_germ_apply]
    exact hy
  obtain ⟨W, hxW, hW, hWU, hWU', hWs⟩ := Presheaf.germ_eq_of_isBasis hB _ x hxU hxU hgs
  -- on `W` the restriction of `s` comes from a section of `F₁`
  obtain ⟨t, ht⟩ := h W hW (S.X₂.obj.map (homOfLE hWU).op s) <| by
    rw [← ConcreteCategory.comp_apply, S.g.hom.naturality, ConcreteCategory.comp_apply, hWs,
      map_zero]
  refine ⟨Presheaf.germ S.X₁.obj W x hxW t, ?_⟩
  rw [Presheaf.stalkFunctor_map_germ_apply, ht, Presheaf.germ_res_apply]

/-- In an exact sequence $`F_1 \longrightarrow F_2 \longrightarrow F_3` of sheaves of abelian groups
whose first map is a monomorphism, the sections of $`F_1` are the sections of $`F_2` killed by
$`F_2 \longrightarrow F_3`: over every open {lean}`U`, the image of $`F_1(U) \to F_2(U)` is the
kernel of $`F_2(U) \to F_3(U)`. -/
theorem range_app_eq_ker_app (hS : S.Exact) [Mono S.f] (U : Opens X) :
    (S.f.hom.app (op U)).hom.range = (S.g.hom.app (op U)).hom.ker := by
  ext s
  refine ⟨?_, fun hs ↦ Sheaf.sections_exact_of_left_exact hS inferInstance s hs⟩
  rintro ⟨t, rfl⟩
  rw [AddMonoidHom.mem_ker, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    ← ObjectProperty.FullSubcategory.comp_hom, S.zero]
  -- the zero morphism of sheaves has the zero map of abelian groups as its components
  rfl

/-- In an exact sequence $`F_1 \longrightarrow F_2 \longrightarrow F_3` of sheaves of abelian groups
whose first map is a monomorphism, a map $`F \longrightarrow F_2` is killed by
$`F_2 \longrightarrow F_3` exactly when, over every open, its sections are sections of $`F_1`. This
is the sectionwise way to lift a map through $`F_1`, the kernel of $`F_2 \longrightarrow F_3`. -/
theorem comp_eq_zero_iff_range_le (hS : S.Exact) [Mono S.f]
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (f : F ⟶ S.X₂) :
    f ≫ S.g = 0 ↔
      ∀ U : Opens X, (f.hom.app (op U)).hom.range ≤ (S.f.hom.app (op U)).hom.range := by
  simp_rw [range_app_eq_ker_app hS]
  refine ⟨fun h U _ ⟨x, hx⟩ ↦ hx ▸ congr(($h).hom.app (op U) x), fun h ↦ ?_⟩
  ext ⟨U⟩ x
  exact h U ⟨x, rfl⟩

end Abelian

section ConcreteCategory

variable {X : TopCat.{u}} {B : Set (Opens X)}
  {A : Type u'} [Category.{v'} A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory.{w} A FA]
  [ConcreteCategory.HasFunctorialSurjectiveInjectiveFactorization A]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective A]
  [HasSheafify (Opens.grothendieckTopology X) A]
  [(Opens.grothendieckTopology X).HasSheafCompose (CategoryTheory.forget A)]
  [Balanced (CategoryTheory.Sheaf (Opens.grothendieckTopology X) A)]

/-- Let {lean}`B` be a set of opens containing a basis of the topology of an open {lean}`Y`. Along
an epimorphism of sheaves $`\pi : F \longrightarrow G` valued in a concrete category {lean}`A`
satisfying the hypotheses of {name}`CategoryTheory.Sheaf.isLocallySurjective_iff_epi'` (for instance
sets, abelian groups or modules), a section of {lean}`G` over {lean}`Y` lifts, near every point of
{lean}`Y`, on a member of {lean}`B` contained in {lean}`Y`. -/
theorem exists_mem_lift_of_epi {Y : Opens X}
    (hbasis : ∀ V : Opens X, V ≤ Y → ∀ x ∈ V, ∃ W ∈ B, x ∈ W ∧ W ≤ V)
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) A} (π : F ⟶ G) [Epi π]
    (s : ToType (G.obj.obj (op Y))) (x : X) (hx : x ∈ Y) :
    ∃ V ∈ B, x ∈ V ∧ ∃ h : V ≤ Y, ∃ t : ToType (F.obj.obj (op V)),
      π.hom.app (op V) t = G.obj.map (homOfLE h).op s := by
  have : CategoryTheory.Sheaf.IsLocallySurjective π :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' _ π).2 inferInstance
  obtain ⟨V, f, ⟨t, ht⟩, hxV⟩ :=
    CategoryTheory.Presheaf.imageSieve_mem (Opens.grothendieckTopology X) π.hom s x hx
  obtain ⟨W, hW, hxW, hWV⟩ := hbasis V f.le x hxV
  refine ⟨W, hW, hxW, hWV.trans f.le, F.obj.map (homOfLE hWV).op t, ?_⟩
  rw [← ConcreteCategory.comp_apply, π.hom.naturality, ConcreteCategory.comp_apply, ht,
    ← ConcreteCategory.comp_apply, ← G.obj.map_comp]
  rfl

/-- Conversely to {name}`TopCat.Sheaf.exists_mem_lift_of_epi`, a map $`\pi : F \longrightarrow G` of
sheaves valued in a concrete category {lean}`A` as above (for instance sets, abelian groups or
modules) is an epimorphism as soon as it is surjective on the sections over the members of a basis
{lean}`B` of the topology. -/
theorem epi_of_isBasis (hB : Opens.IsBasis B)
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) A} (π : F ⟶ G)
    (h : ∀ V ∈ B, Function.Surjective (π.hom.app (op V))) : Epi π := by
  have : CategoryTheory.Sheaf.IsLocallySurjective π := ⟨fun {U} s x hx ↦ by
    obtain ⟨V, hV, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.1 hB) hx
    obtain ⟨t, ht⟩ := h V hV (G.obj.map (homOfLE hVU).op s)
    exact ⟨V, homOfLE hVU, ⟨t, ht⟩, hxV⟩⟩
  exact (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' _ π).1 this

end ConcreteCategory

section Modules

variable {X : TopCat.{u}} {R : Type v'} [Ring R] {F G H : TopCat.Sheaf (ModuleCat.{w} R) X}

/-- A map $`f : F \longrightarrow G` of sheaves of modules with $`f \gg g = 0` is a kernel of
$`g : G \longrightarrow H` as soon as, over every open $`U`, the map $`F(U) \to G(U)` is injective
with image the kernel of $`G(U) \to H(U)`. Limits of sheaves are computed sectionwise, where this is
{name}`ModuleCat.isLimitKernelFork`. -/
noncomputable def isLimitKernelForkOfApp (f : F ⟶ G) (g : G ⟶ H) (w : f ≫ g = 0)
    (hex : ∀ U : Opens X, Function.Exact (f.hom.app (op U)) (g.hom.app (op U)))
    (hinj : ∀ U : Opens X, Function.Injective (f.hom.app (op U))) :
    IsLimit (KernelFork.ofι f w) := by
  let T := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{w} R)
  apply isLimitOfReflects T
  apply evaluationJointlyReflectsLimits
  intro U
  -- Select the functor-category zero instance explicitly across the presheaf wrapper.
  letI := Functor.preservesZeroMorphisms_evaluation_obj (C := ModuleCat.{w} R) U
  have : (T ⋙ (evaluation _ (ModuleCat.{w} R)).obj U).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_comp T _
  exact (KernelFork.isLimitMapConeEquiv (KernelFork.ofι f w) (T ⋙ (evaluation _ _).obj U)).symm <|
    ModuleCat.isLimitKernelFork _ _ (hex U.unop) (hinj U.unop)

end Modules

end TopCat.Sheaf
