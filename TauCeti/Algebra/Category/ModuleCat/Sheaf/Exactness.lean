/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.EpiMono
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
import scripts.DocRoles

set_option doc.verso true

/-!
# Forgetting and extending scalars for sheaves of modules

Let $`R` be a sheaf of rings on a site $`(C, J)`. Mathlib's {name}`SheafOfModules.toSheaf` applied
to $`R` sends a sheaf of $`R`-modules to its underlying abelian sheaf, and knows that this functor
preserves and reflects finite limits. This file supplies the missing half: it preserves every shape
of colimits that abelian groups have, in particular finite colimits, hence carries short exact
sequences of sheaves of modules to short exact sequences of abelian sheaves.

For module-valued sheaves, extension of scalars is Mathlib's
{name (full := CategoryTheory.Sheaf.composeAndSheafify)}`Sheaf.composeAndSheafify` applied to
{name}`ModuleCat.extendScalars`. It is a left adjoint by
{name (full := CategoryTheory.Sheaf.adjunction)}`Sheaf.adjunction`, and for a flat coefficient map
it also preserves finite limits, hence is exact. The flatness input is Mathlib's
{name}`ModuleCat.preservesFiniteLimits_extendScalars_of_flat`; inclusion of sheaves, sectionwise
composition and sheafification then preserve the required finite limits.

## Main declarations

* {forward}`TauCeti.SheafOfModules.preservesColimitsOfShape_toSheaf`: {name}`SheafOfModules.toSheaf`
  preserves colimits of any shape that exists in {name}`AddCommGrpCat`;
* {forward}`TauCeti.SheafOfModules.preservesFiniteColimits_toSheaf`: {name}`SheafOfModules.toSheaf`
  preserves finite colimits;
* {forward}`TauCeti.SheafOfModules.shortExact_map_toSheaf`: a short exact sequence of sheaves of
  modules stays short exact after forgetting the module structures.
* {forward}`CategoryTheory.Sheaf.mem_ker_sheafCompose_forget₂_map_iff`: a section of a sheaf of
  $`R`-modules restricts to zero exactly when it does in the underlying abelian sheaf;
* {forward}`CategoryTheory.Sheaf.preservesEpimorphisms_sheafCompose_forget₂_moduleCat` and
  {forward}`CategoryTheory.Sheaf.shortExact_map_sheafCompose_forget₂_moduleCat`: the same statement
  for sheaves with values in {name}`ModuleCat` $`R` over a fixed ring $`R`, whose underlying abelian
  sheaf is obtained by applying {name (full := CategoryTheory.forget₂)}`forget₂` from
  {name}`ModuleCat` $`R` to {name}`AddCommGrpCat` sectionwise.
* {forward}`CategoryTheory.Sheaf.preservesHomology_sheafCompose_forget₂_moduleCat`: forgetting the
  module structures sectionwise preserves homology, so it commutes with the homology of complexes of
  sheaves of $`R`-modules.
* {forward}`CategoryTheory.Sheaf.preservesFiniteColimits_sheafCompose_forget₂_moduleCat`: this
  sectionwise forgetful functor is right exact. With the left exactness given by
  {name}`CategoryTheory.Sheaf.preservesFiniteLimits_sheafCompose` it is exact, so it induces maps on
  $`\operatorname{Ext}` groups.
* {forward}`RingHom.preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat` and
  {forward}`RingHom.shortExact_map_composeAndSheafify_extendScalars_of_flat`: sheafifying
  sectionwise scalar extension preserves finite limits and short exact sequences when the
  coefficient map is flat.

## Implementation notes

The sheafification of presheaves of modules is left adjoint to a fully faithful functor, and
composing it with {name}`SheafOfModules.toSheaf` gives the composite of
{name}`PresheafOfModules.toPresheaf` followed by
{name (full := CategoryTheory.presheafToSheaf)}`presheafToSheaf`, which preserves colimits because
colimits of presheaves of modules are computed sectionwise and
{name (full := CategoryTheory.presheafToSheaf)}`presheafToSheaf` is a left adjoint.
{name (full := CategoryTheory.Adjunction.preservesColimitsOfShape_iff)}`Adjunction.preservesColimitsOfShape_iff`
transfers this to {name}`SheafOfModules.toSheaf`.

For sheaves with values in {name}`ModuleCat` $`R`, forgetting the module structure sectionwise is
{name (full := CategoryTheory.sheafCompose)}`sheafCompose` $`J` applied to
{name (full := CategoryTheory.forget₂)}`forget₂` from {name}`ModuleCat` $`R` to
{name}`AddCommGrpCat`. It preserves the limits that compute kernels and monomorphisms, and it
preserves epimorphisms because a morphism of sheaves is an epimorphism exactly when it is locally
surjective, a condition on underlying sets of sections.

Exactness of {name}`SheafOfModules.toSheaf` is what makes the cohomology of a sheaf of modules,
which is defined through the underlying abelian sheaf, fit into a long exact sequence.
-/

public section

open CategoryTheory Limits

universe w w' v v' u u'

noncomputable section

section SheafOfModules

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

namespace TauCeti

namespace SheafOfModules

open _root_.SheafOfModules

section

variable [HasWeakSheafify J AddCommGrpCat.{v}]

/-- Forgetting the module structures of sheaves of modules preserves colimits of every shape
along which abelian groups have colimits. -/
instance preservesColimitsOfShape_toSheaf (D : Type w) [Category.{w'} D]
    [HasColimitsOfShape D AddCommGrpCat.{v}] :
    PreservesColimitsOfShape D (toSheaf.{v} R) :=
  ((PresheafOfModules.sheafificationAdjunction.{v} (𝟙 R.obj)).preservesColimitsOfShape_iff
    _ D).2 <| preservesColimitsOfShape_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf.{v} (𝟙 R.obj)).symm

/-- Forgetting the module structures of sheaves of modules preserves finite colimits. -/
instance preservesFiniteColimits_toSheaf : PreservesFiniteColimits (toSheaf.{v} R) where
  preservesFiniteColimits _ := inferInstance

end

/-- Forgetting the module structures of a short exact sequence of sheaves of modules leaves a
short exact sequence of abelian sheaves. -/
theorem shortExact_map_toSheaf [HasSheafify J AddCommGrpCat.{v}]
    {S : ShortComplex (_root_.SheafOfModules.{v} R)} (hS : S.ShortExact) :
    (S.map (toSheaf.{v} R)).ShortExact :=
  hS.map_of_exact _

end SheafOfModules

end TauCeti

end SheafOfModules

namespace CategoryTheory.Sheaf

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type v} [Ring R]
  [J.HasSheafCompose (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})]

/-- A section of a sheaf of {lean}`R`-modules lies in the kernel of a restriction map exactly when
it lies in the kernel of the corresponding restriction map of the underlying abelian sheaf. -/
lemma mem_ker_sheafCompose_forget₂_map_iff {U V : C} (i : U ⟶ V)
    (F : Sheaf J (ModuleCat.{v} R)) (s : F.obj.obj (Opposite.op V)) :
    s ∈ (((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).obj F).obj.map
        i.op).hom.ker ↔ s ∈ LinearMap.ker (F.obj.map i.op).hom :=
  -- both say that `s` restricts to zero along `i`
  AddMonoidHom.mem_ker.trans (LinearMap.mem_ker (f := (F.obj.map i.op).hom)).symm

end

variable {C : Type v} [Category.{v} C] {J : GrothendieckTopology C} {R : Type v} [Ring R]

/-- Forgetting the module structures of sheaves of {lean}`R`-modules sectionwise preserves
epimorphisms: both epimorphisms of sheaves of modules and of abelian sheaves are the locally
surjective morphisms. -/
instance preservesEpimorphisms_sheafCompose_forget₂_moduleCat :
    (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).PreservesEpimorphisms where
  preserves g _ := by
    have : IsLocallySurjective g := (isLocallySurjective_iff_epi' (φ := g)).2 inferInstance
    -- the sections and the maps on sections are the same before and after forgetting
    have : IsLocallySurjective
        ((sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).map g) :=
      ⟨fun s ↦ Presheaf.imageSieve_mem J g.hom s⟩
    infer_instance

/-- Forgetting the module structures of a short exact sequence of sheaves of {lean}`R`-modules
sectionwise leaves a short exact sequence of abelian sheaves. -/
theorem shortExact_map_sheafCompose_forget₂_moduleCat
    {S : ShortComplex (Sheaf J (ModuleCat.{v} R))} (hS : S.ShortExact) :
    (S.map (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))).ShortExact :=
  have := hS.mono_f
  have := hS.epi_g
  { exact := hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f inferInstance
    mono_f := inferInstanceAs (Mono ((sheafCompose J _).map S.f))
    epi_g := inferInstanceAs (Epi ((sheafCompose J _).map S.g)) }

/-- Forgetting the module structures of sheaves of {lean}`R`-modules sectionwise preserves homology:
it is additive and preserves kernels and epimorphisms. -/
instance preservesHomology_sheafCompose_forget₂_moduleCat :
    (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Forgetting the module structures of sheaves of {lean}`R`-modules sectionwise preserves finite
colimits, since it preserves homology. -/
instance preservesFiniteColimits_sheafCompose_forget₂_moduleCat :
    PreservesFiniteColimits (sheafCompose J (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end CategoryTheory.Sheaf

namespace RingHom

variable {C : Type u} [Category.{w} C] {J : GrothendieckTopology C}
  {R S : Type v} [CommRing R] [CommRing S]

/-- Extension of scalars on sheaves, formed by sheafifying the sectionwise tensor product,
preserves finite limits when the coefficient ring map is flat. No flatness is needed for
preservation of colimits: this functor is already a left adjoint by {name}`Sheaf.adjunction`. -/
lemma preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat
    (φ : R →+* S) (hφ : φ.Flat) [HasSheafify J (ModuleCat.{v} S)] :
    PreservesFiniteLimits (Sheaf.composeAndSheafify J (ModuleCat.extendScalars φ)) := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  infer_instance

/-- Flat extension of scalars carries short exact sequences of module-valued sheaves to
short exact sequences. Extension is sheafified; sections themselves need not form an exact
sequence on the right. -/
theorem shortExact_map_composeAndSheafify_extendScalars_of_flat
    (φ : R →+* S) (hφ : φ.Flat) [HasSheafify J (ModuleCat.{v} S)]
    {T : ShortComplex (Sheaf J (ModuleCat.{v} R))} (hT : T.ShortExact) :
    (T.map (Sheaf.composeAndSheafify J (ModuleCat.extendScalars φ))).ShortExact := by
  have := φ.preservesFiniteLimits_composeAndSheafify_extendScalars_of_flat (J := J) hφ
  exact hT.map_of_exact _

end RingHom

end

namespace TauCeti.SheafOfModules

/-- Filtered colimits indexed by categories in {lean}`Type` (such as $`\mathbb{N}`) are exact for
sheaves of modules. This is the universe-zero case of the universe-$`u` AB5 property. -/
instance instAB5OfSizeSmall {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) : AB5OfSize.{0, 0} (_root_.SheafOfModules.{u} R) :=
  AB5OfSize_of_univLE.{0, 0, u, u} _

end TauCeti.SheafOfModules
