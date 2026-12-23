/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Marked.Limits
public import Mathlib.CategoryTheory.Limits.Presheaf
import scripts.DocRoles

set_option doc.verso true

/-!
# Mapping simplicial sets of marked simplicial sets

For marked simplicial sets $`X` and $`Y` there are two simplicial sets of maps from $`X` to $`Y`:

* $`\operatorname{Map}^\flat(X, Y)`, whose $`n`-simplices are the morphisms of marked simplicial
  sets $`\Delta[n]^\flat \times X \longrightarrow Y`;
* $`\operatorname{Map}^\sharp(X, Y)`, whose $`n`-simplices are the morphisms of marked simplicial
  sets $`\Delta[n]^\sharp \times X \longrightarrow Y`.

Both have the morphisms $`X \longrightarrow Y` as vertices. An edge of either is a homotopy
$`h : \Delta[1] \times X \longrightarrow Y`. In $`\operatorname{Map}^\flat(X, Y)` it is only
required that both ends of $`h` preserve the marked edges; in $`\operatorname{Map}^\sharp(X, Y)` the
edge $`(a, e)` must be sent to a marked edge for every edge $`a` of $`\Delta[1]` and every marked
edge $`e` of $`X`, so in particular each track $`h(-, x)` of a vertex $`x` is marked. For a
quasicategory $`C` marked at its equivalences, $`\operatorname{Map}^\flat(X, C)` is a quasicategory
and $`\operatorname{Map}^\sharp(X, C)` is its largest Kan complex (HTT Remark 3.1.3.1); for
$`X = K^\flat` the former is the functor quasicategory $`\operatorname{Fun}(K, C)`. These are the
mapping spaces of the marked models of fibrations.

The two are related by the inclusion
$`\operatorname{Map}^\sharp(X, Y) \longrightarrow \operatorname{Map}^\flat(X, Y)` induced by the
identities $`\Delta[n]^\flat \longrightarrow \Delta[n]^\sharp`, which is a bijection on vertices.

## Main definitions

* {forward_lean}`TauCeti.MarkedSSet.mapFlat X`: the functor
  $`Y \mapsto \operatorname{Map}^\flat(X, Y)`.
* {forward_lean}`TauCeti.MarkedSSet.mapSharp X`: the functor
  $`Y \mapsto \operatorname{Map}^\sharp(X, Y)`.
* {forward_lean}`TauCeti.MarkedSSet.mapSharpToMapFlat X`: the inclusion
  $`\operatorname{Map}^\sharp(X, -) \longrightarrow \operatorname{Map}^\flat(X, -)`.

## Main results

* {forward}`TauCeti.MarkedSSet.mapFlat.obj₀Equiv`, {forward}`TauCeti.MarkedSSet.mapSharp.obj₀Equiv`:
  the vertices of both mapping simplicial sets are the morphisms $`X \longrightarrow Y`.
* {forward}`TauCeti.MarkedSSet.mono_mapSharpToMapFlat_app`: $`\operatorname{Map}^\sharp(X, Y)` is a
  simplicial subset of $`\operatorname{Map}^\flat(X, Y)`, with the same vertices
  ({forward}`TauCeti.MarkedSSet.mapFlat.obj₀Equiv_mapSharpToMapFlat`).

## References

* J. Lurie, _Higher Topos Theory_, §3.1.3, in particular Remark 3.1.3.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace TauCeti

namespace MarkedSSet

/-- Every edge of $`\Delta[0]^\flat` is marked. -/
lemma mem_flat_stdSimplex₀_marked (e : Δ[0] _⦋1⦌) : e ∈ (flat.obj Δ[0] : MarkedSSet.{u}).marked :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩

/-- $`\Delta[0]^\flat` is a terminal marked simplicial set. -/
def isTerminalFlatStdSimplex₀ : IsTerminal (flat.obj Δ[0] : MarkedSSet.{u}) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ ⟨SSet.stdSimplex.isTerminalObj₀.from X.toSSet, fun _ _ ↦
      mem_flat_stdSimplex₀_marked _⟩)
    (fun _ _ ↦ hom_ext SSet.stdSimplex.ext₀)

variable (X : MarkedSSet.{u})

/-- The functor $`Y \mapsto \operatorname{Map}^\flat(X, Y)`: the $`n`-simplices of
$`\operatorname{Map}^\flat(X, Y)` are the morphisms of marked simplicial sets
$`\Delta[n]^\flat \times X \longrightarrow Y`. -/
@[expose]
def mapFlat : MarkedSSet.{u} ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{0} (SSet.stdSimplex ⋙ flat ⋙ tensorRight X)

/-- The functor $`Y \mapsto \operatorname{Map}^\sharp(X, Y)`: the $`n`-simplices of
$`\operatorname{Map}^\sharp(X, Y)` are the morphisms of marked simplicial sets
$`\Delta[n]^\sharp \times X \longrightarrow Y`. -/
@[expose]
def mapSharp : MarkedSSet.{u} ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{0} (SSet.stdSimplex ⋙ sharp ⋙ tensorRight X)

variable {X} {Y Y' : MarkedSSet.{u}}

namespace mapFlat

/-- The {lean}`n`-simplices of $`\operatorname{Map}^\flat(X, Y)` are the morphisms
$`\Delta[n]^\flat \times X \longrightarrow Y`. -/
def objEquiv {n : ℕ} : ((mapFlat X).obj Y) _⦋n⦌ ≃ (flat.obj Δ[n] ⊗ X ⟶ Y) :=
  Equiv.ulift

lemma objEquiv_apply {n : ℕ} (φ : ((mapFlat X).obj Y) _⦋n⦌) :
    objEquiv φ = φ.down :=
  (rfl)

lemma objEquiv_symm_apply {n : ℕ} (f : flat.obj Δ[n] ⊗ X ⟶ Y) :
    objEquiv.symm f = ULift.up f :=
  (rfl)

/-- The simplicial operators of $`\operatorname{Map}^\flat(X, Y)` act by precomposition. -/
@[simp]
lemma objEquiv_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (φ : ((mapFlat X).obj Y) _⦋n⦌) :
    objEquiv (((mapFlat X).obj Y).map f.op φ) =
      flat.map (SSet.stdSimplex.map f) ▷ X ≫ objEquiv φ :=
  (rfl)

/-- The functoriality of $`\operatorname{Map}^\flat(X, -)` is by postcomposition. -/
@[simp]
lemma objEquiv_map_app {n : ℕ} (g : Y ⟶ Y') (φ : ((mapFlat X).obj Y) _⦋n⦌) :
    objEquiv (((mapFlat X).map g).app _ φ) = objEquiv φ ≫ g :=
  (rfl)

/-- The vertices of $`\operatorname{Map}^\flat(X, Y)` are the morphisms $`X \longrightarrow Y`. -/
def obj₀Equiv : ((mapFlat X).obj Y) _⦋0⦌ ≃ (X ⟶ Y) :=
  objEquiv.trans ((whiskerRightIso (isTerminalFlatStdSimplex₀.uniqueUpToIso
    isTerminalTensorUnit) X ≪≫ λ_ X).homCongr (Iso.refl Y))

@[simp]
lemma obj₀Equiv_map_app (g : Y ⟶ Y') (φ : ((mapFlat X).obj Y) _⦋0⦌) :
    obj₀Equiv (((mapFlat X).map g).app _ φ) = obj₀Equiv φ ≫ g := by
  simp [obj₀Equiv]

end mapFlat

namespace mapSharp

/-- The {lean}`n`-simplices of $`\operatorname{Map}^\sharp(X, Y)` are the morphisms
$`\Delta[n]^\sharp \times X \longrightarrow Y`. -/
def objEquiv {n : ℕ} : ((mapSharp X).obj Y) _⦋n⦌ ≃ (sharp.obj Δ[n] ⊗ X ⟶ Y) :=
  Equiv.ulift

lemma objEquiv_apply {n : ℕ} (φ : ((mapSharp X).obj Y) _⦋n⦌) :
    objEquiv φ = φ.down :=
  (rfl)

lemma objEquiv_symm_apply {n : ℕ} (f : sharp.obj Δ[n] ⊗ X ⟶ Y) :
    objEquiv.symm f = ULift.up f :=
  (rfl)

/-- The simplicial operators of $`\operatorname{Map}^\sharp(X, Y)` act by precomposition. -/
@[simp]
lemma objEquiv_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (φ : ((mapSharp X).obj Y) _⦋n⦌) :
    objEquiv (((mapSharp X).obj Y).map f.op φ) =
      sharp.map (SSet.stdSimplex.map f) ▷ X ≫ objEquiv φ :=
  (rfl)

/-- The functoriality of $`\operatorname{Map}^\sharp(X, -)` is by postcomposition. -/
@[simp]
lemma objEquiv_map_app {n : ℕ} (g : Y ⟶ Y') (φ : ((mapSharp X).obj Y) _⦋n⦌) :
    objEquiv (((mapSharp X).map g).app _ φ) = objEquiv φ ≫ g :=
  (rfl)

/-- The vertices of $`\operatorname{Map}^\sharp(X, Y)` are the morphisms $`X \longrightarrow Y`. -/
def obj₀Equiv : ((mapSharp X).obj Y) _⦋0⦌ ≃ (X ⟶ Y) :=
  objEquiv.trans ((whiskerRightIso
    ((isTerminalSharpObj SSet.stdSimplex.isTerminalObj₀).uniqueUpToIso isTerminalTensorUnit) X ≪≫
      λ_ X).homCongr (Iso.refl Y))

@[simp]
lemma obj₀Equiv_map_app (g : Y ⟶ Y') (φ : ((mapSharp X).obj Y) _⦋0⦌) :
    obj₀Equiv (((mapSharp X).map g).app _ φ) = obj₀Equiv φ ≫ g := by
  simp [obj₀Equiv]

end mapSharp

variable (X) in
/-- The inclusion $`\operatorname{Map}^\sharp(X, Y) \longrightarrow \operatorname{Map}^\flat(X, Y)`,
precomposing with the identities
$`\Delta[n]^\flat \times X \longrightarrow \Delta[n]^\sharp \times X`. -/
def mapSharpToMapFlat : mapSharp X ⟶ mapFlat X where
  app Y :=
    { app n := ↾fun (φ : ((mapSharp X).obj Y).obj n) ↦
        ULift.up (flatToSharp.app (SSet.stdSimplex.obj n.unop) ▷ X ≫ φ.down)
      naturality _ _ f := by
        ext φ
        exact ULift.ext (hom_ext rfl) }

@[simp]
lemma mapFlat.objEquiv_mapSharpToMapFlat {n : ℕ} (φ : ((mapSharp X).obj Y) _⦋n⦌) :
    mapFlat.objEquiv (((mapSharpToMapFlat X).app Y).app _ φ) =
      flatToSharp.app Δ[n] ▷ X ≫ mapSharp.objEquiv φ :=
  (rfl)

/-- The inclusion $`\operatorname{Map}^\sharp(X, Y) \longrightarrow \operatorname{Map}^\flat(X, Y)`
is the identity on vertices. -/
@[simp]
lemma mapFlat.obj₀Equiv_mapSharpToMapFlat (φ : ((mapSharp X).obj Y) _⦋0⦌) :
    mapFlat.obj₀Equiv (((mapSharpToMapFlat X).app Y).app _ φ) = mapSharp.obj₀Equiv φ := by
  simp only [mapFlat.obj₀Equiv, mapSharp.obj₀Equiv, Equiv.trans_apply, Iso.homCongr_apply,
    mapFlat.objEquiv_mapSharpToMapFlat]
  simp only [Iso.trans_inv, whiskerRightIso_inv, Iso.refl_hom, Category.comp_id, Category.assoc,
    ← comp_whiskerRight_assoc]
  rw [(isTerminalSharpObj SSet.stdSimplex.isTerminalObj₀).hom_ext (_ ≫ flatToSharp.app Δ[0])]

/-- $`\operatorname{Map}^\sharp(X, Y)` is a simplicial subset of $`\operatorname{Map}^\flat(X, Y)`.
-/
instance mono_mapSharpToMapFlat_app : Mono ((mapSharpToMapFlat X).app Y) := by
  have (n : SimplexCategoryᵒᵖ) : Mono (((mapSharpToMapFlat X).app Y).app n) := by
    refine (mono_iff_injective _).2 fun φ ψ h ↦ ULift.ext (hom_ext ?_)
    ext m z
    -- Precomposition with `Δ[n]♭ × X ⟶ Δ[n]♯ × X`, the identity of `Δ[n] × X`, leaves the
    -- components of a morphism unchanged.
    exact congrArg (fun χ ↦ (ULift.down χ).hom.app m z) h
  exact NatTrans.mono_of_mono_app _

end MarkedSSet

end TauCeti
