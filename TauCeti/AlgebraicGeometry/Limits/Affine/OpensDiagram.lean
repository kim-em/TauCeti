/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import scripts.DocRoles

set_option doc.verso true

/-!
# Functions on preimages of finitely many opens in a limit of schemes

Let a functor $`F` from $`I` to {name}`AlgebraicGeometry.Scheme` be a cofiltered diagram with affine
transition morphisms and limit cone $`c`, and let $`A` be a quasi-compact open of a stage $`i_0`.
Mathlib's {name}`AlgebraicGeometry.opensDiagram` is the diagram of the preimages of $`A` in the
stages over $`i_0`, and {name}`AlgebraicGeometry.opensCone` is its limit cone, whose point is the
preimage of $`A` in the limit. Applied to it, Mathlib's
{name}`AlgebraicGeometry.exists_appTop_π_eq_of_isLimit` says that every function on the preimage of
$`A` in the limit comes from some stage, when the stages are quasi-separated, and
{name}`AlgebraicGeometry.exists_appTop_map_eq_zero_of_isLimit` says that a function at a stage which
vanishes on the limit vanishes at some later stage. This file proves both statements for finitely
many opens at once, at one common stage. Applied to the same diagram, Mathlib's
{name}`AlgebraicGeometry.Scheme.exists_isAffine_of_isLimit` says that a quasi-compact open of a
stage whose preimage in the limit is affine has affine preimage at some later stage, and Mathlib's
{name}`AlgebraicGeometry.Scheme.exists_isQuasiAffine_of_isLimit` gives the same for quasi-affine
preimages.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.opensConeResLE`: the limit projection to a stage over $`i_0`,
  restricted to the preimages of $`A`, the map the component at $`j` of the projection of
  {name}`AlgebraicGeometry.opensCone` for $`F`, $`c`, $`i_0` and $`A`.
* {forward}`TauCeti.AlgebraicGeometry.opensDiagramResLE`: a transition map over $`i_0`, restricted
  to the preimages of $`A`, the map the image of $`g` under {name}`AlgebraicGeometry.opensDiagram`
  for $`F`, $`i_0` and $`A`.

## Main results

* {forward}`CategoryTheory.Limits.IsLimit.exists_forall_appTop_resLE_eq`: finitely many functions on
  the preimages in the limit of quasi-compact opens of a stage come from one common stage.
* {forward}`CategoryTheory.Limits.IsLimit.exists_forall_appTop_resLE_eq_and_iSup_basicOpen_eq_top`:
  if moreover the basic opens of finitely many functions on the preimage in the limit of a
  quasi-compact open cover it, then so do those of the functions at the common stage.
* {forward}`CategoryTheory.Limits.IsLimit.exists_forall_appTop_map_resLE_eq_zero`: finitely many
  functions on preimages of quasi-compact opens at a stage which vanish on the limit vanish at one
  common later stage.
* {forward}`CategoryTheory.Limits.IsLimit.exists_forall_appTop_map_resLE_eq_one`: the same for
  functions which are $`1` on the limit.
* {forward}`CategoryTheory.Limits.IsLimit.exists_isAffineOpen_map_preimage`: a quasi-compact open of
  a stage with affine preimage in the limit has affine preimage at some later stage.
* {forward}`CategoryTheory.Limits.IsLimit.exists_isQuasiAffine_map_preimage`: the same with
  quasi-affine in place of affine.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

variable {I : Type u} [Category.{u} I] {F : I ⥤ Scheme.{u}} {c : Cone F} {i₀ : I}

/-! The maps of Mathlib's {name}`AlgebraicGeometry.opensCone` and
{name}`AlgebraicGeometry.opensDiagram`, written with the preimages as their source and target:
{tactic}`rw` does not rewrite inside terms whose types agree only up to unfolding
{name}`opensDiagram`, such as $`\Gamma(\operatorname{opensDiagram}(F, i_0, A)(j), \top)` and
$`\Gamma(F(\operatorname{hom}(j))^{-1}(A), \top)`. -/

/-- The limit projection to the stage {lean}`j` over {lean}`i₀`, restricted to the preimages of the
open {lean}`A` of {lean}`i₀`: the map {lean}`(opensCone F c i₀ A).π.app j`. -/
noncomputable abbrev opensConeResLE (j : Over i₀) (A : (F.obj i₀).Opens) :
    (c.π.app i₀ ⁻¹ᵁ A : Scheme) ⟶ (F.map j.hom ⁻¹ᵁ A : Scheme) :=
  (c.π.app j.left).resLE _ _ (by rw [← Scheme.Hom.comp_preimage, c.w])

/-- The transition map along $`g : j' \longrightarrow j` over {lean}`i₀`, restricted to the
preimages of the open {lean}`A` of {lean}`i₀`: the map {lean}`(opensDiagram F i₀ A).map g`. -/
noncomputable abbrev opensDiagramResLE {j j' : Over i₀} (g : j' ⟶ j) (A : (F.obj i₀).Opens) :
    (F.map j'.hom ⁻¹ᵁ A : Scheme) ⟶ (F.map j.hom ⁻¹ᵁ A : Scheme) :=
  (F.map g.left).resLE _ _ (by rw [← Scheme.Hom.comp_preimage, ← F.map_comp, Over.w g])

/-- Restricting from {lean}`B` to a smaller open {lean}`A` commutes with the restricted transition
maps. -/
lemma appTop_homOfLE_appTop_opensDiagramResLE {A B : (F.obj i₀).Opens} (hAB : A ≤ B)
    {j j' : Over i₀} (g : j' ⟶ j) (x : Γ((F.map j.hom ⁻¹ᵁ B : Scheme), ⊤)) :
    ((F.obj j'.left).homOfLE (Scheme.Hom.preimage_mono _ hAB)).appTop
        ((opensDiagramResLE g B).appTop x) =
      (opensDiagramResLE g A).appTop
        (((F.obj j.left).homOfLE (Scheme.Hom.preimage_mono _ hAB)).appTop x) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, Scheme.Hom.resLE_map, Scheme.Hom.map_resLE]

/-- Restricting from {lean}`B` to a smaller open {lean}`A` commutes with the restricted limit
projections. -/
lemma appTop_opensConeResLE_appTop_homOfLE {A B : (F.obj i₀).Opens} (hAB : A ≤ B) (j : Over i₀)
    (x : Γ((F.map j.hom ⁻¹ᵁ B : Scheme), ⊤)) :
    (opensConeResLE (c := c) j A).appTop
        (((F.obj j.left).homOfLE (Scheme.Hom.preimage_mono _ hAB)).appTop x) =
      (c.pt.homOfLE (Scheme.Hom.preimage_mono _ hAB)).appTop ((opensConeResLE j B).appTop x) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← Scheme.Hom.comp_appTop, Scheme.Hom.resLE_map, Scheme.Hom.map_resLE]

/-- The restricted limit projections are compatible with the restricted transition maps. -/
lemma appTop_opensConeResLE_appTop_opensDiagramResLE {j j' : Over i₀} (g : j' ⟶ j)
    (A : (F.obj i₀).Opens) (x : Γ((F.map j.hom ⁻¹ᵁ A : Scheme), ⊤)) :
    (opensConeResLE (c := c) j' A).appTop ((opensDiagramResLE g A).appTop x) =
      (opensConeResLE j A).appTop x := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
  -- The composite is a composite in the cone `opensCone F c i₀ A`.
  exact congrArg (fun φ ↦ φ.appTop x) ((opensCone F c i₀ A).w g)

end TauCeti.AlgebraicGeometry

namespace CategoryTheory.Limits.IsLimit

open TauCeti.AlgebraicGeometry

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {F : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)] {c : Cone F} {i₀ : I}

omit [IsCofiltered I] in
/-- The preimages of a quasi-compact open of a stage in the later stages are quasi-compact. -/
private lemma compactSpace_opensDiagram_obj {A : (F.obj i₀).Opens}
    (hA : IsCompact (A : Set (F.obj i₀))) (j : Over i₀) :
    CompactSpace ((opensDiagram F i₀ A).obj j) :=
  isCompact_iff_compactSpace.mp (QuasiCompact.isCompact_preimage _ A.isOpen hA)

omit [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)] in
/-- The preimages of an open in quasi-separated stages are quasi-separated. -/
private lemma quasiSeparatedSpace_opensDiagram_obj (A : (F.obj i₀).Opens) (j : Over i₀)
    [QuasiSeparatedSpace (F.obj j.left)] :
    QuasiSeparatedSpace ((opensDiagram F i₀ A).obj j) :=
  (isQuasiSeparated_iff_quasiSeparatedSpace _ (F.map _ ⁻¹ᵁ A).isOpen).mp
    (.of_quasiSeparatedSpace _)

/-- *Finitely many functions on preimages of opens in a limit come from one stage.* For a cofiltered
diagram {lean}`F` of quasi-separated schemes with affine transition morphisms and a limit cone
{lean}`c`, finitely many functions on the preimages in the limit of quasi-compact opens $`A(x)` of a
stage {lean}`i₀` are the pullbacks of functions on the preimages of the $`A(x)` in one common stage
$`j` over {lean}`i₀`, along the restrictions
{name (full := TauCeti.AlgebraicGeometry.opensConeResLE)}`opensConeResLE` to $`A(x)` of the
projection {lean}`c.π.app` at the object $`\operatorname{left}(j)`. -/
theorem exists_forall_appTop_resLE_eq [∀ i, QuasiSeparatedSpace (F.obj i)] (hc : IsLimit c)
    {κ : Type*} [Finite κ] {A : κ → (F.obj i₀).Opens}
    (hA : ∀ x, IsCompact (A x : Set (F.obj i₀))) (v : ∀ x, Γ((c.π.app i₀ ⁻¹ᵁ A x : Scheme), ⊤)) :
    ∃ (j : Over i₀) (y : ∀ x, Γ((F.map j.hom ⁻¹ᵁ A x : Scheme), ⊤)),
      ∀ x, (opensConeResLE j (A x)).appTop (y x) = v x := by
  have key (x : κ) : ∃ (j : Over i₀) (y : Γ((opensDiagram F i₀ (A x)).obj j, ⊤)),
      ((opensCone F c i₀ (A x)).π.app j).appTop y = v x := by
    have := compactSpace_opensDiagram_obj (hA x)
    have := quasiSeparatedSpace_opensDiagram_obj (F := F) (A x)
    obtain ⟨j, y, hy⟩ := exists_appTop_π_eq_of_isLimit _ _ (isLimitOpensCone F c hc i₀ (A x)) (v x)
    exact ⟨j, y, hy.symm⟩
  choose j y hy using key
  obtain ⟨j₁, -, g, -⟩ :=
    IsCofiltered.wideCospan fun x ↦ (Over.homMk (j x).hom : j x ⟶ Over.mk (𝟙 i₀))
  refine ⟨j₁, fun x ↦ ((opensDiagram F i₀ (A x)).map (g x)).appTop (y x), fun x ↦ ?_⟩
  -- The restricted projection is the limit cone of `opensDiagram F i₀ (A x)`.
  change ((opensCone F c i₀ (A x)).π.app j₁).appTop
    (((opensDiagram F i₀ (A x)).map (g x)).appTop (y x)) = v x
  rw [← hy x, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, (opensCone F c i₀ (A x)).w]

/-- *Covering families of functions on a limit come from one stage.* For a cofiltered diagram
{lean}`F` of quasi-separated schemes with affine transition morphisms and a limit cone {lean}`c`,
finitely many functions on the preimage in the limit of a quasi-compact open {lean}`A` of a stage
{lean}`i₀`, whose basic opens cover that preimage, are the pullbacks of functions on the preimage of
{lean}`A` in one stage $`j` over {lean}`i₀` whose basic opens cover the preimage of {lean}`A` there.
-/
theorem exists_forall_appTop_resLE_eq_and_iSup_basicOpen_eq_top
    [∀ i, QuasiSeparatedSpace (F.obj i)] (hc : IsLimit c) {κ : Type*} [Finite κ]
    {A : (F.obj i₀).Opens} (hA : IsCompact (A : Set (F.obj i₀)))
    (v : κ → Γ((c.π.app i₀ ⁻¹ᵁ A : Scheme), ⊤))
    (hv : ⨆ x, (c.π.app i₀ ⁻¹ᵁ A : Scheme).basicOpen (v x) = ⊤) :
    ∃ (j : Over i₀) (y : κ → Γ((F.map j.hom ⁻¹ᵁ A : Scheme), ⊤)),
      (∀ x, (opensConeResLE j A).appTop (y x) = v x) ∧
        ⨆ x, (F.map j.hom ⁻¹ᵁ A : Scheme).basicOpen (y x) = ⊤ := by
  have := compactSpace_opensDiagram_obj (F := F) hA
  obtain ⟨j, y, hy⟩ := hc.exists_forall_appTop_resLE_eq (A := fun _ ↦ A) (fun _ ↦ hA) v
  -- The basic opens of the `y x` cover the preimage of `A` at some later stage. The maps of
  -- `opensCone F c i₀ A` and `opensDiagram F i₀ A` are `opensConeResLE` and `opensDiagramResLE`.
  have h₁ : opensConeResLE (c := c) j A ⁻¹ᵁ
      (⨆ x, (F.map j.hom ⁻¹ᵁ A : Scheme).basicOpen (y x)) = ⊤ := by
    simp only [Scheme.Hom.preimage_iSup, Scheme.preimage_basicOpen_top, hy, hv]
  obtain ⟨k, g, hg⟩ := exists_map_eq_top _ _ (isLimitOpensCone F c hc i₀ A) _ h₁
  have h₂ : opensDiagramResLE g A ⁻¹ᵁ (⨆ x, (F.map j.hom ⁻¹ᵁ A : Scheme).basicOpen (y x)) = ⊤ :=
    hg
  refine ⟨k, fun x ↦ (opensDiagramResLE g A).appTop (y x), fun x ↦ ?_, ?_⟩
  · rw [appTop_opensConeResLE_appTop_opensDiagramResLE, hy]
  · simpa only [Scheme.Hom.preimage_iSup, Scheme.preimage_basicOpen_top] using h₂

/-- *Finitely many functions vanishing on a limit vanish at one stage.* For a cofiltered diagram
{lean}`F` of schemes with affine transition morphisms and a limit cone {lean}`c`, finitely many
functions on the preimages at a stage {lean}`j` over {lean}`i₀` of quasi-compact opens $`A(x)` of
{lean}`i₀`, whose pullbacks to the limit vanish, have vanishing pullbacks to one common later stage
$`K`, along the restrictions
{name (full := TauCeti.AlgebraicGeometry.opensDiagramResLE)}`opensDiagramResLE` to $`A(x)` of the
transition map {lean}`F.map` of $`\operatorname{left}(g)`. -/
theorem exists_forall_appTop_map_resLE_eq_zero (hc : IsLimit c) {κ : Type*} [Finite κ]
    {A : κ → (F.obj i₀).Opens} (hA : ∀ x, IsCompact (A x : Set (F.obj i₀))) {j : Over i₀}
    (z : ∀ x, Γ((F.map j.hom ⁻¹ᵁ A x : Scheme), ⊤))
    (hz : ∀ x, (opensConeResLE (c := c) j (A x)).appTop (z x) = 0) :
    ∃ (K : Over i₀) (g : K ⟶ j), ∀ x, (opensDiagramResLE g (A x)).appTop (z x) = 0 := by
  -- The same functions, as functions on the objects of `opensDiagram F i₀ (A x)`.
  let z' (x : κ) : Γ((opensDiagram F i₀ (A x)).obj j, ⊤) := z x
  have key (x : κ) : ∃ (K : Over i₀) (g : K ⟶ j),
      ((opensDiagram F i₀ (A x)).map g).appTop (z' x) = 0 := by
    have := compactSpace_opensDiagram_obj (hA x) j
    exact exists_appTop_map_eq_zero_of_isLimit _ _ (isLimitOpensCone F c hc i₀ (A x)) (z x) (hz x)
  choose K g hg using key
  obtain ⟨K', g', g'', hg''⟩ := IsCofiltered.wideCospan g
  refine ⟨K', g', fun x ↦ ?_⟩
  rw [← hg'' x]
  -- The restricted transition maps are the maps of `opensDiagram F i₀ (A x)`.
  change ((opensDiagram F i₀ (A x)).map (g'' x ≫ g x)).appTop (z' x) = 0
  rw [Functor.map_comp, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hg x, map_zero]

/-- *Finitely many functions equal to $`1` on a limit are $`1` at one stage.* For a cofiltered
diagram {lean}`F` of schemes with affine transition morphisms and a limit cone {lean}`c`, finitely
many functions on the preimages at a stage {lean}`j` over {lean}`i₀` of quasi-compact opens $`A(x)`
of {lean}`i₀`, whose pullbacks to the limit are $`1`, have pullbacks equal to $`1` at one common
later stage $`K`. -/
theorem exists_forall_appTop_map_resLE_eq_one (hc : IsLimit c) {κ : Type*} [Finite κ]
    {A : κ → (F.obj i₀).Opens} (hA : ∀ x, IsCompact (A x : Set (F.obj i₀))) {j : Over i₀}
    (z : ∀ x, Γ((F.map j.hom ⁻¹ᵁ A x : Scheme), ⊤))
    (hz : ∀ x, (opensConeResLE (c := c) j (A x)).appTop (z x) = 1) :
    ∃ (K : Over i₀) (g : K ⟶ j), ∀ x, (opensDiagramResLE g (A x)).appTop (z x) = 1 := by
  obtain ⟨K, g, hg⟩ := hc.exists_forall_appTop_map_resLE_eq_zero hA (fun x ↦ z x - 1)
    fun x ↦ by rw [map_sub, map_one, hz, sub_self]
  exact ⟨K, g, fun x ↦ by simpa only [map_sub, map_one, sub_eq_zero] using hg x⟩

/-- *Affine preimages in a limit are affine at a finite stage.* For a cofiltered diagram {lean}`F`
of quasi-separated schemes with affine transition morphisms and a limit cone {lean}`c`, a
quasi-compact open {lean}`A` of a stage {lean}`i₀` whose preimage in the limit is affine has affine
preimage in some stage $`F(j)`, along {lean}`F.map` applied to $`f` for some
$`f : j \longrightarrow i_0`. -/
theorem exists_isAffineOpen_map_preimage [∀ i, QuasiSeparatedSpace (F.obj i)] (hc : IsLimit c)
    {A : (F.obj i₀).Opens} (hA : IsCompact (A : Set (F.obj i₀)))
    (hA' : IsAffineOpen (c.π.app i₀ ⁻¹ᵁ A)) :
    ∃ (j : I) (f : j ⟶ i₀), IsAffineOpen (F.map f ⁻¹ᵁ A) := by
  have := compactSpace_opensDiagram_obj (F := F) hA
  have := quasiSeparatedSpace_opensDiagram_obj (F := F) A
  -- The cone point is the open subscheme `c.π.app i₀ ⁻¹ᵁ A`; its affineness is
  -- definitionally `IsAffineOpen` of that open.
  have : IsAffine (opensCone F c i₀ A).pt := hA'
  obtain ⟨j, hj⟩ := Scheme.exists_isAffine_of_isLimit _ _ (isLimitOpensCone F c hc i₀ A)
  -- Likewise, the diagram object at `j` is the open subscheme `F.map j.hom ⁻¹ᵁ A`.
  exact ⟨j.left, j.hom, hj⟩

/-- *Quasi-affine preimages in a limit are quasi-affine at a finite stage.* For a cofiltered diagram
{lean}`F` of quasi-separated schemes with affine transition morphisms and a limit cone {lean}`c`, a
quasi-compact open {lean}`A` of a stage {lean}`i₀` whose preimage in the limit is quasi-affine has
quasi-affine preimage in some stage $`F(j)`, along {lean}`F.map` applied to $`f` for some
$`f : j \longrightarrow i_0`. Stacks, Lemma 32.4.12 (01Z5). -/
theorem exists_isQuasiAffine_map_preimage [∀ i, QuasiSeparatedSpace (F.obj i)] (hc : IsLimit c)
    {A : (F.obj i₀).Opens} (hA : IsCompact (A : Set (F.obj i₀)))
    (hA' : (c.π.app i₀ ⁻¹ᵁ A).toScheme.IsQuasiAffine) :
    ∃ (j : I) (f : j ⟶ i₀), (F.map f ⁻¹ᵁ A).toScheme.IsQuasiAffine := by
  have := compactSpace_opensDiagram_obj (F := F) hA
  have := quasiSeparatedSpace_opensDiagram_obj (F := F) A
  -- The cone point and the diagram objects are the open subschemes `c.π.app i₀ ⁻¹ᵁ A` and
  -- `F.map j.hom ⁻¹ᵁ A`.
  have : (opensCone F c i₀ A).pt.IsQuasiAffine := hA'
  obtain ⟨j, hj⟩ := Scheme.exists_isQuasiAffine_of_isLimit _ _ (isLimitOpensCone F c hc i₀ A)
  exact ⟨j.left, j.hom, hj⟩

end CategoryTheory.Limits.IsLimit
