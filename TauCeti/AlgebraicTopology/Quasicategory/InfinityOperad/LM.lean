/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Assoc
public import TauCeti.CategoryTheory.CategoryOfOperators.LM
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\infty`-operad of left modules

The nerve of the functor $`\mathrm{LM}^{\otimes} \to \mathrm{Fin}_*` from the category of operators
of the operad {forward_lean (ns := TauCeti.LM.Color)}`LM` of left modules is an $`\infty`-operad
({forward}`TauCeti.LM.infinityOperad`), over which left-tensored quasicategories are fibred. It
satisfies the criterion {name}`SSet.InfinityOperad.of_nerveMap`: inert maps lift to strongly
coCartesian morphisms ({name}`TauCeti.LM.Hom.ofInert`), the objects over $`\langle1\rangle` are the
words of one color, and the morphisms over the inert projections are the projections
{forward_lean (ns := TauCeti.LM.Color)}`LM.ρ`, so the Segal condition is the decomposition
{name}`TauCeti.LM.homLiftEquiv` of a morphism into colored single-output lifts.

Every edge of $`N(\mathrm{LM}^{\otimes})` over an inert map is coCartesian
({forward}`TauCeti.LM.isCoCartesian_of_inert`), as is every edge of $`N(\mathrm{Assoc}^{\otimes})`
over an inert map. So the inclusion $`\mathrm{Assoc}^{\otimes} \to \mathrm{LM}^{\otimes}` of the
algebra color and the functor $`\mathrm{LM}^{\otimes} \to \mathrm{Assoc}^{\otimes}` forgetting
colors give maps of $`\infty`-operads ({forward}`TauCeti.Assoc.toLMOperadHom` and
{forward}`TauCeti.LM.toAssocOperadHom`), whose composite
$`N(\mathrm{Assoc}^{\otimes}) \to N(\mathrm{Assoc}^{\otimes})` is the identity. Restriction along
the first takes a left-tensored quasicategory to the monoidal quasicategory acting on it; base
change along the second makes a monoidal quasicategory left-tensored over itself.

## Main definitions

* {forward}`TauCeti.LM.Color.vertex`: the vertex of $`N(\mathrm{LM}^{\otimes})` given by a color.
* {forward}`TauCeti.Assoc.toLMOperadHom`: the map of $`\infty`-operads
  $`N(\mathrm{Assoc}^{\otimes}) \to N(\mathrm{LM}^{\otimes})`.
* {forward}`TauCeti.LM.toAssocOperadHom`: the map of $`\infty`-operads
  $`N(\mathrm{LM}^{\otimes}) \to N(\mathrm{Assoc}^{\otimes})`.

## Main results

* {forward}`TauCeti.LM.infinityOperad`: the nerve of $`\mathrm{LM}^{\otimes} \to \mathrm{Fin}_*` is
  an $`\infty`-operad.
* {forward}`TauCeti.LM.isCoCartesian_of_inert`: every edge over an inert map is coCartesian.

## References

* J. Lurie, _Higher Algebra_, §2.1.1, Definition 4.2.1.7 and §4.2.1 (the $`\infty`-operad
  {forward_lean (ns := TauCeti.LM.Color)}`LM`).
-/

public section

universe u

open CategoryTheory Functor Simplicial TauCeti

namespace TauCeti

namespace LM

/-- *The $`\infty`-operad of left modules*: the nerve of the functor
$`\mathrm{LM}^{\otimes} \to \mathrm{Fin}_*` from the category of operators of the operad {name}`LM`
is an $`\infty`-operad. Its colors are the algebra color $`a` and the module color $`m`. -/
instance infinityOperad : SSet.InfinityOperad.{u} (nerveMap toFinPointed.{u}) :=
  SSet.InfinityOperad.of_nerveMap _
    (fun {x n} g hg ↦ ⟨⟨n.len, x.pushforwardColor g⟩, Hom.ofInert x g hg,
      isStronglyCocartesian_ofInert x g hg⟩)
    (fun n c hc ↦ by
      -- The objects over `⟨1⟩` are the words of one color.
      choose col hcol using fun i ↦ len_eq_one_iff.1 (congrArg FinPointed.len (hc i))
      obtain rfl := funext hcol
      exact ⟨⟨n.len, col⟩, fun i ↦ ρ (Y := ⟨n.len, col⟩) i, rfl, fun i ↦ by
        simpa using isStronglyCocartesian_of_isInert (ρ (Y := ⟨n.len, col⟩) i)
          (by simpa using FinPointed.isInert_ρ i)⟩)
    (fun {x y c} φ hφ e ↦ by
      have hφ := fun i ↦ (hφ i).toIsHomLift
      -- The morphisms over the inert projections are the projections `LM.ρ`, so the
      -- postcomposition is the decomposition `LM.homLiftEquiv` into colored single-output lifts.
      choose col hcol using fun i ↦ len_eq_one_iff.1
        (congrArg FinPointed.len (IsHomLift.codomain_eq toFinPointed (FinPointed.ρ i) (φ i)))
      obtain rfl := funext hcol
      have hφ' (i : Fin y.len) : (φ i).toAssoc = Assoc.ρ (Y := y.toAssocObj) i :=
        Assoc.Hom.ext_of_isInert
          ((isHomLift_iff.1 (hφ i)).trans (Assoc.ρ_base (Y := y.toAssocObj) i).symm)
          (by rw [isHomLift_iff.1 (hφ i)]; exact FinPointed.isInert_ρ (n := FinPointed.mk y.len) i)
      -- The color of the target of `φ i` is the color of `i`.
      obtain rfl : col = y.color := funext fun i : Fin y.len ↦
        (φ i).color_eq_of_word_eq_singleton (j := 0) (by rw [hφ' i, Assoc.ρ_word])
      obtain rfl : φ = fun i ↦ ρ (Y := y) i := funext fun i : Fin y.len ↦
        hom_ext ((hφ' i).trans (ρ_toAssoc i).symm)
      exact ⟨homLiftEquiv e, homLiftEquiv_apply_val e⟩)

/-- The edge of $`N(\mathrm{LM}^{\otimes})` given by a morphism over an inert map is coCartesian. -/
lemma isCoCartesian_edgeMk_of_isInert {a b : LM.{u}} (φ : a ⟶ b) (hφ : φ.toAssoc.base.IsInert) :
    (nerve.edgeMk φ).IsCoCartesian (nerveMap toFinPointed.{u}) :=
  have := isStronglyCocartesian_of_isInert φ hφ
  nerve.isCoCartesian_edgeMk_of_isStronglyCocartesian toFinPointed φ.toAssoc.base φ

/-- Every edge of $`N(\mathrm{LM}^{\otimes})` over an inert map of finite pointed sets is
coCartesian. -/
lemma isCoCartesian_of_inert {x y : (nerve LM.{u}) _⦋0⦌} (e : SSet.Edge x y)
    (he : FinPointed.inert (e.map (nerveMap toFinPointed.{u})).edge.hom) :
    e.IsCoCartesian (nerveMap toFinPointed.{u}) :=
  nerve.isCoCartesian_of_inert toFinPointed isStronglyCocartesian_of_isInert e he

/-- The vertex of $`N(\mathrm{LM}^{\otimes})` given by the word of length one of color {lean}`c`:
the colors of the $`\infty`-operad {name}`LM` are {lean}`Color.a.vertex` and {lean}`Color.m.vertex`.
-/
abbrev Color.vertex (c : Color) : (nerve LM.{u}) _⦋0⦌ :=
  nerveEquiv.symm ⟨1, fun _ ↦ c⟩

/-- The map of $`\infty`-operads $`N(\mathrm{LM}^{\otimes}) \to N(\mathrm{Assoc}^{\otimes})`
forgetting colors. It sends both colors to the unique color of {name}`Assoc`. -/
def toAssocOperadHom :
    SSet.InfinityOperad.Hom.{u} (nerveMap toFinPointed.{u}) (nerveMap Assoc.toFinPointed.{u}) where
  hom := nerveMap toAssoc
  hom_comp := (nerveMap_comp _ _).symm
  isCoCartesian_map f _ hinert := Assoc.isCoCartesian_of_inert _ (by
    rwa [f.map_map_edge_of_comp_eq (nerveMap_comp toAssoc Assoc.toFinPointed).symm])

@[simp]
lemma toAssocOperadHom_hom : toAssocOperadHom.{u}.hom = nerveMap toAssoc :=
  (rfl)

end LM

namespace Assoc

/-- The map of $`\infty`-operads $`N(\mathrm{Assoc}^{\otimes}) \to N(\mathrm{LM}^{\otimes})`
including {name}`Assoc` as the algebra color. -/
def toLMOperadHom :
    SSet.InfinityOperad.Hom.{u} (nerveMap toFinPointed.{u}) (nerveMap LM.toFinPointed.{u}) where
  hom := nerveMap toLM
  hom_comp := (nerveMap_comp _ _).symm
  isCoCartesian_map f _ hinert := LM.isCoCartesian_of_inert _ (by
    rwa [f.map_map_edge_of_comp_eq (nerveMap_comp toLM LM.toFinPointed).symm])

@[simp]
lemma toLMOperadHom_hom : toLMOperadHom.{u}.hom = nerveMap toLM :=
  (rfl)

/-- Including {name}`Assoc` into {name}`LM` and then forgetting colors is the identity map of
$`\infty`-operads. -/
@[simp]
lemma toLMOperadHom_comp_toAssocOperadHom :
    toLMOperadHom.{u}.comp LM.toAssocOperadHom = .id _ :=
  SSet.InfinityOperad.Hom.ext (by simp [← nerveMap_comp])

end Assoc

end TauCeti
