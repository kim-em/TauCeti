/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sober
import TauCeti.Topology.Sober
import scripts.DocRoles

set_option doc.verso true

/-!
# Generic points of fibres

A point $`x` of a scheme $`X` is a _generic point of its fibre_ under $`f : X \longrightarrow Y`
({forward_lean}`AlgebraicGeometry.Scheme.Hom.IsFiberGenericPoint f x`) when it is the generic point
of an irreducible component of the fibre $`f^{-1}(f x)`, as a subspace of $`X`. The pullback of
algebraic cycles along $`f` is supported on these points, and its local finiteness comes from there
being finitely many of them in each fibre over a Noetherian open. For a morphism over a field $`k`,
of pure relative dimension $`n`, between schemes locally of finite type over $`k`, the closure of
such a point has dimension that of the closure of its image plus $`n`
({name (scope := "TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic")}`TauCeti.AlgebraicGeometry.height_eq_height_add_of_isFiberGenericPoint`).
These are the uses in {module -checked}`TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic` and
{module -checked}`TauCeti.AlgebraicGeometry.AlgebraicCycle.Pullback`.

## Main declarations

* {forward_lean}`AlgebraicGeometry.Scheme.Hom.IsFiberGenericPoint f x`: $`x` is the generic point of
  an irreducible component of its fibre.
* {forward}`AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_iff_asFiber_mem_genericPoints` and
  {forward}`AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_iff_forall_specializes`: the same
  condition read in the scheme-theoretic fibre, and as having no proper generization in the fibre.
* {forward}`AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_of_isPreimmersion` and
  {forward}`AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_comp_iff_of_isOpenImmersion`: behaviour
  under preimmersions and restriction to open subschemes.
* {forward}`AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_of_injective`: if $`f` is injective on
  points, every point is a generic point of its fibre.
* {forward}`AlgebraicGeometry.Scheme.Hom.finite_setOf_mem_and_apply_eq_and_isFiberGenericPoint`: a
  Noetherian open subset contains finitely many generic points of a given fibre.
* {forward}`AlgebraicGeometry.Scheme.Hom.isFiberGenericPoint_comp_iff_of_generalizingMap`: for $`f`
  generalizing (for instance flat), $`x` is a generic point of its fibre under $`f \gg g` exactly
  when $`f(x)` is one under $`g` and $`x` is one under $`f`.
-/

public section

open CategoryTheory Topology TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- A point {lean}`x` of {lean}`X` is a generic point of its fibre under $`f : X \longrightarrow Y`
when it is the generic point of an irreducible component of the fibre $`f^{-1}(f x)`. -/
def IsFiberGenericPoint (f : X ⟶ Y) (x : X) : Prop :=
  (⟨x, rfl⟩ : f ⁻¹' {f x}) ∈ genericPoints (f ⁻¹' {f x})

/-- Unfolding {name}`IsFiberGenericPoint`. -/
lemma isFiberGenericPoint_iff (f : X ⟶ Y) (x : X) :
    IsFiberGenericPoint f x ↔ (⟨x, rfl⟩ : f ⁻¹' {f x}) ∈ genericPoints (f ⁻¹' {f x}) :=
  Iff.rfl

/-- If {lean}`f` is injective on points, every point of {lean}`X` is a generic point of its fibre.
-/
lemma isFiberGenericPoint_of_injective (f : X ⟶ Y) (hf : Function.Injective f) (x : X) :
    IsFiberGenericPoint f x := by
  have : Subsingleton (f ⁻¹' {f x}) :=
    ⟨fun a b ↦ Subtype.ext (hf (a.property.trans b.property.symm))⟩
  have : IrreducibleSpace (f ⁻¹' {f x}) :=
    { isPreirreducible_univ := Set.subsingleton_univ.isPreirreducible
      toNonempty := ⟨⟨x, rfl⟩⟩ }
  rw [isFiberGenericPoint_iff, genericPoints, Set.mem_ofPred_eq,
    irreducibleComponents_eq_singleton, Set.mem_singleton_iff]
  exact Set.eq_univ_of_forall fun b ↦ Subsingleton.elim (⟨x, rfl⟩ : f ⁻¹' {f x}) b ▸
    subset_closure rfl

/-- {lean}`x` is a generic point of its fibre exactly when the corresponding point
{lean}`f.asFiber x` of the scheme-theoretic fibre {lean}`f.fiber (f x)` is the generic point of an
irreducible component. -/
lemma isFiberGenericPoint_iff_asFiber_mem_genericPoints (f : X ⟶ Y) (x : X) :
    IsFiberGenericPoint f x ↔ f.asFiber x ∈ genericPoints (f.fiber (f x)) := by
  have h : f.fiberHomeo (f x) (f.asFiber x) = ⟨x, rfl⟩ := Subtype.ext (f.fiberι_asFiber x)
  rw [← (f.fiberHomeo (f x)).isOpenEmbedding.mem_genericPoints_iff, h]
  exact isFiberGenericPoint_iff f x

/-- {lean}`x` is a generic point of its fibre exactly when it has no proper generization in its
fibre. -/
lemma isFiberGenericPoint_iff_forall_specializes (f : X ⟶ Y) (x : X) :
    IsFiberGenericPoint f x ↔ ∀ z, f z = f x → z ⤳ x → z = x := by
  have : QuasiSober (f ⁻¹' {f x}) := (f.fiberHomeo (f x)).symm.isOpenEmbedding.quasiSober
  rw [isFiberGenericPoint_iff, TauCeti.mem_genericPoints_iff, Subtype.forall]
  refine forall_congr' fun z ↦ forall_congr' fun _ ↦ ?_
  rw [subtype_specializes_iff, Subtype.ext_iff]

/-- Under a preimmersion, every point is a generic point of its fibre. -/
@[simp]
lemma isFiberGenericPoint_of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] (x : X) :
    IsFiberGenericPoint f x :=
  f.isFiberGenericPoint_of_injective f.isEmbedding.injective x

/-- For an open immersion $`j : U \longrightarrow X`, a point {lean}`u` is a generic point of its
fibre under $`j \gg f` exactly when {lean}`j u` is a generic point of its fibre under {lean}`f`: the
generizations of {lean}`j u` lie in the open image of {lean}`j`. -/
@[simp]
lemma isFiberGenericPoint_comp_iff_of_isOpenImmersion {U : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (f : X ⟶ Y) (u : U) :
    IsFiberGenericPoint (j ≫ f) u ↔ IsFiberGenericPoint f (j u) := by
  simp only [isFiberGenericPoint_iff_forall_specializes, Scheme.Hom.comp_apply]
  constructor
  · intro h w hw hwu
    obtain ⟨z, rfl⟩ := hwu.mem_open j.isOpenEmbedding.isOpen_range (Set.mem_range_self u)
    rw [h z hw (j.isOpenEmbedding.isInducing.specializes_iff.mp hwu)]
  · intro h z hz hzu
    exact j.isOpenEmbedding.injective (h (j z) hz (hzu.map j.continuous))

/-- An open subset {lean}`U` of {lean}`X` that is a Noetherian space contains only finitely many
generic points of the fibre of {lean}`f` over a given point. -/
lemma finite_setOf_mem_and_apply_eq_and_isFiberGenericPoint (f : X ⟶ Y) {U : Set X} (hU : IsOpen U)
    [NoetherianSpace U] (y : Y) :
    {x | x ∈ U ∧ f x = y ∧ IsFiberGenericPoint f x}.Finite := by
  let V : Set (f ⁻¹' {y}) := Subtype.val ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_subtypeVal
  -- `V` is the part of the fibre in `U`, a subspace of the Noetherian space `U`.
  have : NoetherianSpace V :=
    ((IsInducing.subtypeVal.comp IsInducing.subtypeVal).codRestrict
      (s := U) fun v ↦ v.property).noetherianSpace
  refine ((genericPoints.finite NoetherianSpace.finite_irreducibleComponents).image
    fun v : V ↦ (v : f ⁻¹' {y}).val).subset ?_
  rintro x ⟨hxU, rfl, hx⟩
  exact ⟨⟨⟨x, rfl⟩, hxU⟩,
    (hV.isOpenEmbedding_subtypeVal.mem_genericPoints_iff (⟨⟨x, rfl⟩, hxU⟩ : V)).mp hx, rfl⟩

/-- If {lean}`x` is a generic point of its fibre under $`f \gg g`, it is one under {lean}`f`: a
generization of {lean}`x` in its {lean}`f`-fibre lies in its $`(f \gg g)`-fibre. -/
lemma IsFiberGenericPoint.of_comp {Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {x : X}
    (hx : IsFiberGenericPoint (f ≫ g) x) : IsFiberGenericPoint f x := by
  rw [isFiberGenericPoint_iff_forall_specializes] at hx ⊢
  intro z hz hzx
  exact hx z (by rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz]) hzx

/-- If {lean}`f x` is a generic point of its fibre under {lean}`g` and {lean}`x` one of its fibre
under {lean}`f`, then {lean}`x` is a generic point of its fibre under $`f \gg g`: a generization
$`z` of {lean}`x` with the same image in {lean}`Z` has $`f(z)` a generization of {lean}`f x` in its
{lean}`g`-fibre, so $`f(z) = f(x)`, and then $`z = x`. -/
lemma IsFiberGenericPoint.comp {Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {x : X}
    (hg : IsFiberGenericPoint g (f x)) (hf : IsFiberGenericPoint f x) :
    IsFiberGenericPoint (f ≫ g) x := by
  rw [isFiberGenericPoint_iff_forall_specializes] at hg hf ⊢
  intro z hz hzx
  simp only [Scheme.Hom.comp_apply] at hz
  exact hf z (hg (f z) hz (hzx.map f.continuous)) hzx

/-- For {lean}`f` generalizing (for instance flat,
{name (scope := "Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen")}`AlgebraicGeometry.Flat.generalizingMap`),
if {lean}`x` is a generic point of its fibre under $`f \gg g`, then {lean}`f x` is a generic point
of its fibre under {lean}`g`: a generization of {lean}`f x` in its {lean}`g`-fibre lifts to a
generization of {lean}`x`, which lies in the $`(f \gg g)`-fibre of {lean}`x`. -/
lemma IsFiberGenericPoint.of_comp_of_generalizingMap {Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : GeneralizingMap f) {x : X} (hx : IsFiberGenericPoint (f ≫ g) x) :
    IsFiberGenericPoint g (f x) := by
  rw [isFiberGenericPoint_iff_forall_specializes] at hx ⊢
  intro w hw hwx
  obtain ⟨z, hzx, rfl⟩ := hf hwx
  rw [hx z (by simpa only [Scheme.Hom.comp_apply] using hw) hzx]

/-- For {lean}`f` generalizing (for instance flat), {lean}`x` is a generic point of its fibre under
$`f \gg g` exactly when {lean}`f x` is a generic point of its fibre under {lean}`g` and {lean}`x` is
one of its fibre under {lean}`f`. -/
lemma isFiberGenericPoint_comp_iff_of_generalizingMap {Z : Scheme.{u}} {f : X ⟶ Y} (g : Y ⟶ Z)
    (hf : GeneralizingMap f) (x : X) :
    IsFiberGenericPoint (f ≫ g) x ↔ IsFiberGenericPoint g (f x) ∧ IsFiberGenericPoint f x :=
  ⟨fun hx ↦ ⟨hx.of_comp_of_generalizingMap hf, hx.of_comp⟩, fun h ↦ h.1.comp h.2⟩

end AlgebraicGeometry.Scheme.Hom
