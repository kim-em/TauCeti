/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.Algebra.Category.Ring.FilteredColimits
import scripts.DocRoles

set_option doc.verso true

/-!
# Directed unions of subalgebras as colimits of rings

A monotone family $`S` of $`R`-subalgebras of an $`R`-algebra $`A`, indexed by a preorder $`\iota`,
is a diagram in {name}`CommRingCat` whose transition maps are the inclusions. When $`\iota` is
directed and the subalgebras exhaust $`A`, the inclusions $`S i \to A` exhibit $`A` as the colimit
of this diagram: every element of $`A` lies in some $`S(i)`, and the transition maps are injective.
Applying $`\operatorname{Spec}`, $`\operatorname{Spec} A` is then the cofiltered limit of the
$`\operatorname{Spec}(S(i))`.

## Main declarations

* {forward}`TauCeti.CommRingCat.subalgebraDiagram`: the diagram $`i \mapsto S i` with the
  inclusions.
* {forward}`TauCeti.CommRingCat.subalgebraCocone`: the cocone of inclusions $`S i \to A`.
* {forward}`TauCeti.CommRingCat.isColimitSubalgebraCocone`: for directed $`\iota` and
  $`\bigsqcup_i S(i) = \top`, this cocone is a colimit.
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti.CommRingCat

variable {R : Type*} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {ι : Type u}
  [Preorder ι] (S : ι →o Subalgebra R A)

/-- The diagram in {name}`CommRingCat` of a monotone family of subalgebras, whose transition maps
are the inclusions. -/
@[expose]
noncomputable def subalgebraDiagram : ι ⥤ CommRingCat.{u} where
  obj i := .of (S i)
  map h := CommRingCat.ofHom (Subalgebra.inclusion (S.monotone h.le)).toRingHom

/-- The stage of {lean}`subalgebraDiagram S` at {lean}`i` is the subalgebra {lean}`S i`. -/
@[simp]
lemma subalgebraDiagram_obj (i : ι) : (subalgebraDiagram S).obj i = .of (S i) := (rfl)

/-- The transition maps of {lean}`subalgebraDiagram S` are the inclusions of the subalgebras. -/
@[simp]
lemma subalgebraDiagram_map {i j : ι} (h : i ⟶ j) :
    (subalgebraDiagram S).map h =
      CommRingCat.ofHom (Subalgebra.inclusion (S.monotone h.le)).toRingHom := (rfl)

/-- The cocone on {lean}`subalgebraDiagram S` with point {lean}`A`, given by the inclusions
$`S i \to A`. -/
@[expose]
noncomputable def subalgebraCocone : Cocone (subalgebraDiagram S) where
  pt := .of A
  ι.app i := CommRingCat.ofHom (S i).val.toRingHom

/-- The point of {lean}`subalgebraCocone S` is the ambient algebra. -/
@[simp]
lemma subalgebraCocone_pt : (subalgebraCocone S).pt = .of A := (rfl)

/-- The legs of {lean}`subalgebraCocone S` are the inclusions into the ambient algebra. -/
@[simp]
lemma subalgebraCocone_ι_app (i : ι) :
    (subalgebraCocone S).ι.app i = CommRingCat.ofHom (S i).val.toRingHom := (rfl)

/-- An algebra is the colimit in {name}`CommRingCat` of a directed family of subalgebras exhausting
it. -/
noncomputable def isColimitSubalgebraCocone [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (hS : ⨆ i, S i = ⊤) : IsColimit (subalgebraCocone S) := by
  refine isColimitOfReflects (forget _) (Types.FilteredColimit.isColimitOf' _
    ((forget CommRingCat.{u}).mapCocone (subalgebraCocone S)) ?_ ?_)
  · intro (x : A)
    have hx : x ∈ ((⨆ i, S i : Subalgebra R A) : Set A) := by
      rw [hS]
      exact Set.mem_univ x
    rw [Subalgebra.coe_iSup_of_directed S.monotone.directed_le] at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  · intro i x y h
    refine ⟨i, 𝟙 i, ?_⟩
    simp only [CategoryTheory.Functor.map_id, types_id_apply]
    exact Subtype.ext h

end TauCeti.CommRingCat
