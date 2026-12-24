/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.IdealFamily.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent
public import TauCeti.CategoryTheory.Elements.TautologicalSection
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit-ideal point loci and Zariski locality for families of ideals

For a functor $`X` from $`C` to $`\operatorname{Type} w`, a functor $`\iota` from $`C` to
{name (full := CommRingCat)}`CommRingCat`, and $`I` an
{name (full := CategoryTheory.IdealFamily)}`IdealFamily` on the composite of
{name (full := CategoryTheory.Functor.Elements.π)}`Functor.Elements.π` for $`X` with $`\iota`, we
define {forward (full := CategoryTheory.IdealFamily.topPoints)}`IdealFamily.topPoints` (the
subfunctor of points where $`I = \top`) and
{forward (full := CategoryTheory.IdealFamily.pullbackSection)}`IdealFamily.pullbackSection` (pulling
$`I` back along a section $`q` of the composite functor $`g \ggg X`), and prove the Zariski-locality
comparison criterion
{forward (full := CategoryTheory.IdealFamily.isZariskiLocallyTop_preimage_topLocus_inf_sup)}`IdealFamily.isZariskiLocallyTop_preimage_topLocus_inf_sup`
(and its specialization
{forward (full := CategoryTheory.IdealFamily.isZariskiLocallyTop_preimage_topLocus_pullbackSection_inf_sup)}`isZariskiLocallyTop_preimage_topLocus_pullbackSection_inf_sup`).

## Provenance

Adapted from the source's topPoints definition and
the source's Zariski-locality comparison lemma
(the source file src/Lib/PadicComparison/Duality/LineIntegration.lean) in the grh-lean project
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
arbitrary categories and universe levels.
-/

public section

open CategoryTheory

universe w w' v u v' u'

namespace CategoryTheory

namespace IdealFamily

section TopPoints

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{w'}} {X : C ⥤ Type w}
  (I : IdealFamily (Functor.Elements.π X ⋙ ι))

/-- For a compatible family {lean}`I` of ideals on {lean}`X.Elements`, the subfunctor of {lean}`X`
of points $`x \in X(c)` at which {lean}`I` is the unit ideal. -/
def topPoints : Subfunctor X where
  obj c := {x : X.obj c | I.ideal (Functor.elementsMk X c x) = ⊤}
  map {a b} f := fun x hx ↦
    I.ideal_eq_top_of_hom (⟨f, rfl⟩ : Functor.elementsMk X a x ⟶ Functor.elementsMk X b (X.map f x))
      hx

/-- A point $`x \in X(c)` lies in {lean}`I.topPoints` iff
{lean}`I.ideal (Functor.elementsMk X c x) = ⊤`. -/
@[simp]
theorem mem_topPoints_iff {c : C} (x : X.obj c) :
    x ∈ I.topPoints.obj c ↔ I.ideal (Functor.elementsMk X c x) = ⊤ :=
  Iff.rfl

/-- On {lean}`X.Elements`, {lean}`I.topLocus` is the preimage of {lean}`I.topPoints` along
$`\operatorname{tautologicalSection}(X)`. -/
theorem topLocus_eq_preimage_tautologicalSection :
    I.topLocus.{w} = (I.topPoints.whiskerLeft (Functor.Elements.π X)).preimage
      (Functor.tautologicalSection X) := by
  ext a p
  exact (I.mem_topLocus_iff p).trans
    (Functor.mem_preimage_tautologicalSection_iff X I.topPoints a p).symm

/-- Pull back a family of ideals {lean}`I` on {lean}`X.Elements` along a section
{lean}`q : (g ⋙ X).sections` to a family of ideals over {lean}`g ⋙ ι`. -/
def pullbackSection {C' : Type u'} [Category.{v'} C'] (g : C' ⥤ C) (q : (g ⋙ X).sections) :
    IdealFamily (g ⋙ ι) where
  ideal c' := I.ideal (Functor.elementsMk X (g.obj c') (q.val c'))
  map_eq f := I.map_eq (⟨g.map f, q.property f⟩ :
    Functor.elementsMk X (g.obj _) (q.val _) ⟶ Functor.elementsMk X (g.obj _) (q.val _))

@[simp]
theorem pullbackSection_ideal {C' : Type u'} [Category.{v'} C'] (g : C' ⥤ C)
    (q : (g ⋙ X).sections) (c' : C') :
    (I.pullbackSection g q).ideal c' = I.ideal (Functor.elementsMk X (g.obj c') (q.val c')) :=
  (rfl)

/-- The unit-ideal locus of {lean}`I.pullbackSection g q` is the preimage of {lean}`I.topPoints`
along the natural transformation {lean}`((g ⋙ X).sectionsEquivHom PUnit.{w + 1}) q`. -/
theorem topLocus_pullbackSection {C' : Type u'} [Category.{v'} C'] (g : C' ⥤ C)
    (q : (g ⋙ X).sections) :
    (I.pullbackSection g q).topLocus.{w} =
      (I.topPoints.whiskerLeft g).preimage (((g ⋙ X).sectionsEquivHom PUnit.{w + 1}) q) := by
  ext c' p
  rw [(I.pullbackSection g q).mem_topLocus_iff p, pullbackSection_ideal,
    Subfunctor.preimage_obj, Set.mem_preimage, Subfunctor.mem_whiskerLeft_obj_iff,
    mem_topPoints_iff]
  -- Unfolds `Functor.sectionsEquivHom` and `TypeCat.ofHom`, under which
  -- `(((g ⋙ X).sectionsEquivHom PUnit.{w + 1}) q).app c' p` is definitionally `q.val c'`.
  rfl

end TopPoints

section ZariskiLocal

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{w'}}

/-- If every maximal ideal {lean}`m` of a ring $`\iota(c)` is the kernel of $`\iota(f)` for some
$`f : c \longrightarrow c'` ({lean}`hmax`), and $`L, L'` (compatible families of ideals on $`\iota`)
agree at every object where {lean}`J : IdealFamily ι` is zero, then inside {lean}`L'.topLocus` the
locus {lean}`L.topLocus ⊔ J.topLocus` is Zariski-locally everything. -/
theorem isZariskiLocallyTop_preimage_topLocus_inf_sup
    (hmax : ∀ (c : C) (m : Ideal (ι.obj c)), m.IsMaximal →
      ∃ (c' : C) (f : c ⟶ c'), RingHom.ker (ι.map f).hom = m)
    {L L' J : IdealFamily ι} (heq : ∀ c : C, J.ideal c = ⊥ → L.ideal c = L'.ideal c) :
    ((L'.topLocus.{w} ⊓ (L.topLocus.{w} ⊔ J.topLocus.{w})).preimage
      L'.topLocus.{w}.ι).IsZariskiLocallyTop ι := by
  rw [Subfunctor.isZariskiLocallyTop_iff]
  intro c y m hm
  obtain ⟨c', f, hf⟩ := hmax c m hm
  have bot_iff (T : IdealFamily ι) : T.ideal c' = ⊥ ↔ T.ideal c ≤ m := by
    rw [← T.map_eq f, ← hf, Ideal.map_eq_bot_iff_le_ker]
  have hnot : ¬L.ideal c ≤ m ∨ ¬J.ideal c ≤ m := not_and_or.mp fun ⟨hL, hJ⟩ ↦ hm.ne_top <|
    eq_top_mono ((bot_iff L').mp ((heq c' ((bot_iff J).mpr hJ)).symm.trans ((bot_iff L).mpr hL)))
      ((L'.mem_topLocus_iff y.val).mp y.property)
  rcases hnot with hL | hJ
  · obtain ⟨a, ha, htop⟩ := L.exists_notMem_eq_top hL
    exact ⟨a, ha, fun d g hg ↦ ⟨Subtype.prop _, Or.inl ((L.mem_topLocus_iff _).mpr (htop d g hg))⟩⟩
  · obtain ⟨a, ha, htop⟩ := J.exists_notMem_eq_top hJ
    exact ⟨a, ha, fun d g hg ↦ ⟨Subtype.prop _, Or.inr ((J.mem_topLocus_iff _).mpr (htop d g hg))⟩⟩

/-- Specialization of {name}`isZariskiLocallyTop_preimage_topLocus_inf_sup` to two sections $`s, s'`
of {lean}`g ⋙ X` that agree wherever {lean}`J.ideal` is $`\bot` at $`c'`. -/
theorem isZariskiLocallyTop_preimage_topLocus_pullbackSection_inf_sup
    {C' : Type u'} [Category.{v'} C'] {g : C' ⥤ C} {X : C ⥤ Type w}
    (I : IdealFamily (Functor.Elements.π X ⋙ ι))
    (hmax : ∀ (c' : C') (m : Ideal ((g ⋙ ι).obj c')), m.IsMaximal →
      ∃ (d' : C') (f : c' ⟶ d'), RingHom.ker ((g ⋙ ι).map f).hom = m)
    {J : IdealFamily (g ⋙ ι)} {s s' : (g ⋙ X).sections}
    (hagree : ∀ c' : C', J.ideal c' = ⊥ → s.val c' = s'.val c') :
    (((I.pullbackSection g s').topLocus.{w} ⊓
      ((I.pullbackSection g s).topLocus.{w} ⊔ J.topLocus.{w})).preimage
      (I.pullbackSection g s').topLocus.{w}.ι).IsZariskiLocallyTop (g ⋙ ι) :=
  isZariskiLocallyTop_preimage_topLocus_inf_sup hmax fun c' hc' ↦ by
    rw [pullbackSection_ideal, pullbackSection_ideal, hagree c' hc']

end ZariskiLocal

end IdealFamily

end CategoryTheory
