/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Trivialization
public import TauCeti.Topology.Category.TopCat.Fiber
public import TauCeti.Topology.Category.TopCat.Monoidal
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibre inclusions of trivializations in {name}`TopCat`

For a morphism $`p : E \longrightarrow B` in {name}`TopCat`, a trivialization $`t` of $`p` with
model fibre $`F` and a point $`x` of the base set of $`t`, the morphism $`F \longrightarrow E`
{forward}`Bundle.Trivialization.fiberInclusion` of $`t` and $`hx` is the inclusion
$`f \mapsto t^{-1}(x, f)` of the model fibre as the fibre of $`p` over $`x`: Mathlib's
{name}`Bundle.Trivialization.preimageSingletonHomeomorph` followed by the fibre inclusion
{name}`TopCat.Hom.fiberι`, the first map being the isomorphism
{forward}`Bundle.Trivialization.fiberIso` of $`t` and $`hx` between the fibre of $`p` over $`x` and
$`F`. Its composite with $`p` is the constant map at $`x`.

Over a subset $`S` of the base set of $`t`, the isomorphism $`S \otimes F \cong p^{-1} S`
{forward}`Bundle.Trivialization.preimageIso` of $`t` and $`hS` is the homeomorphism
$`p^{-1} S \simeq S \times F` of $`t` as an isomorphism in {name}`TopCat`. It identifies the
restriction of $`p` over $`S` with the first projection
({forward}`Bundle.Trivialization.preimageIso_hom_comp`), and the fibre inclusion
{name}`TopCat.prodFiberInclusion` of $`S \times F` at $`x` with the fibre inclusion of $`t` over
$`x` ({forward}`Bundle.Trivialization.prodFiberInclusion_comp_preimageIso_hom`).

For the trivial product $`B \times F \to B` itself, {forward}`TauCeti.TopCat.fstFiberHomeomorph`
identifies the fibre of the first projection over $`b` with $`F`, through $`(b, f) \mapsto f`, with
inverse the fibre inclusion {name}`TopCat.prodFiberInclusion`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopCat

universe u

namespace Bundle.Trivialization

variable {E B F : TopCat.{u}} {p : E ⟶ B}

/-- The fibre of {lean}`p` over a point {lean}`x` of the base set of a trivialization {lean}`t` of
{lean}`p` is isomorphic to the model fibre {lean}`F`, through Mathlib's
{name}`Bundle.Trivialization.preimageSingletonHomeomorph`. -/
def fiberIso (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet) : p.fiber x ≅ F :=
  isoOfHomeo (t.preimageSingletonHomeomorph hx)

/-- The fibre isomorphism of a trivialization {lean}`t` sends a point {lean}`y` of the fibre to the
second coordinate of {lean}`t y`. -/
@[simp]
theorem fiberIso_hom_apply (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet)
    (y : p.fiber x) : (t.fiberIso hx).hom y = (t y.val).2 :=
  (rfl)

/-- The inverse of the fibre isomorphism of a trivialization {lean}`t` over {lean}`x` sends
{lean}`f` to the point $`t^{-1}(x, f)` of the fibre. -/
@[simp]
theorem coe_fiberIso_inv_apply (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet)
    (f : F) : ((t.fiberIso hx).inv f).val = t.toOpenPartialHomeomorph.symm (x, f) :=
  (rfl)

/-- The inclusion $`f \mapsto t^{-1}(x, f)` of the model fibre {lean}`F` into {lean}`E` as the fibre
of {lean}`p` over a point {lean}`x` of the base set of a trivialization {lean}`t` of {lean}`p`. -/
def fiberInclusion (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet) : F ⟶ E :=
  (t.fiberIso hx).inv ≫ p.fiberι x

/-- The fibre inclusion of a trivialization is the inverse of its fibre isomorphism followed by
the inclusion of the fibre. -/
theorem fiberInclusion_eq (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet) :
    t.fiberInclusion hx = (t.fiberIso hx).inv ≫ p.fiberι x :=
  (rfl)

@[simp]
theorem fiberInclusion_apply (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet) (f : F) :
    t.fiberInclusion hx f = t.toOpenPartialHomeomorph.symm (x, f) := by
  rw [fiberInclusion, ConcreteCategory.comp_apply, Hom.fiberι_apply]
  exact congrArg Subtype.val (t.preimageSingletonHomeomorph_symm_apply hx f)

/-- The fibre inclusion of a trivialization lies over the constant map at {lean}`x`. -/
@[reassoc (attr := simp)]
theorem fiberInclusion_comp (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet) :
    t.fiberInclusion hx ≫ p = TopCat.const x := by
  rw [fiberInclusion, Category.assoc, Hom.fiberι_comp]
  ext f
  rw [ConcreteCategory.comp_apply, TopCat.const_apply, TopCat.const_apply]

/-- Over a subset {lean}`S` of the base set of a trivialization {lean}`t` of {lean}`p`, the
isomorphism $`S \times F \cong p^{-1} S` in {name}`TopCat` given by the homeomorphism
$`p^{-1} S \simeq S \times F` of {lean}`t`. -/
def preimageIso (t : Bundle.Trivialization F p) {S : Set B} (hS : S ⊆ t.baseSet) :
    of S ⊗ F ≅ of (p ⁻¹' S) :=
  isoOfHomeo (t.preimageHomeomorph hS).symm

/-- The continuous map underlying {lean}`(t.preimageIso hS).hom` is $`y \mapsto t^{-1}(y_1, y_2)`.
This is the form {tactic}`simp` uses: a lemma about {lean}`(t.preimageIso hS).hom` applied to a
point $`y` itself is not found by {tactic}`simp`, because the carrier of {lean}`of S ⊗ F` is not
reducibly $`S \times F`. -/
@[simp]
theorem hom_preimageIso_hom (t : Bundle.Trivialization F p) {S : Set B} (hS : S ⊆ t.baseSet) :
    (t.preimageIso hS).hom.hom =
      ⟨fun y ↦ (t.preimageHomeomorph hS).symm (y.1, y.2),
        (t.preimageHomeomorph hS).symm.continuous⟩ :=
  (rfl)

theorem preimageIso_hom_apply (t : Bundle.Trivialization F p) {S : Set B} (hS : S ⊆ t.baseSet)
    (y : ↑(of S ⊗ F)) :
    (t.preimageIso hS).hom y = (t.preimageHomeomorph hS).symm (y.1, y.2) := (rfl)

@[simp]
theorem preimageIso_inv_apply (t : Bundle.Trivialization F p) {S : Set B} (hS : S ⊆ t.baseSet)
    (y : of (p ⁻¹' S)) :
    (t.preimageIso hS).inv y = t.preimageHomeomorph hS y := (rfl)

/-- The isomorphism $`S \times F \cong p^{-1} S` of a trivialization lies over {lean}`S`: followed
by the restriction of {lean}`p` over {lean}`S`, it is the first projection. -/
@[reassoc (attr := simp)]
theorem preimageIso_hom_comp (t : Bundle.Trivialization F p) {S : Set B} (hS : S ⊆ t.baseSet) :
    (t.preimageIso hS).hom ≫ ofHom (p.hom.restrictPreimage S) = fst (of S) F := by
  ext y
  rw [ConcreteCategory.comp_apply, preimageIso_hom_apply]
  -- The restriction of `p` applies `p` to the point `t⁻¹(y.1, y.2)`, and `fst` sends `y` to `y.1`.
  exact t.proj_symm_apply' (hS y.1.property)

/-- Over a subset {lean}`S` of the base set of a trivialization {lean}`t`, the fibre inclusion
$`f \mapsto (x, f)` of $`S \times F`, followed by the isomorphism $`S \times F \cong p^{-1} S` of
{lean}`t` and the inclusion of $`p^{-1} S` into {lean}`E`, is the fibre inclusion of {lean}`t` over
{lean}`x`. -/
@[reassoc (attr := simp)]
theorem prodFiberInclusion_comp_preimageIso_hom (t : Bundle.Trivialization F p) {S : Set B}
    (hS : S ⊆ t.baseSet) (x : S) :
    prodFiberInclusion (of S) F x ≫ (t.preimageIso hS).hom ≫
        ofHom (ContinuousMap.subtypeVal (p ⁻¹' S)) =
      t.fiberInclusion (hS x.property) := by
  ext f
  simp

end Bundle.Trivialization

namespace TauCeti.TopCat

variable {B F : TopCat.{u}}

/-! ## The fibre of a product projection

The carrier of $`B \otimes F` in {name}`TopCat` is the product $`B \times F` (Mathlib's
{name}`TopCat.prodBinaryFan`), on which {lean}`fst B F` and {lean}`snd B F` are the two coordinate
projections. The proofs below use this by {name}`rfl` and through {name}`Prod.ext` at the types $`B`
and $`F`, as Mathlib's {name}`TopCat.tensor_apply` does.
-/

variable (F) in
/-- The fibre of the projection $`B \times F \to B` over {lean}`b` is {lean}`F`, through
$`(b, f) \mapsto f`, with inverse the slice $`f \mapsto (b, f)`. -/
def fstFiberHomeomorph (b : B) : (fst B F).fiber b ≃ₜ F where
  toFun x := snd B F x.val
  invFun f := ⟨TopCat.prodFiberInclusion B F b f,
    ConcreteCategory.congr_hom (TopCat.prodFiberInclusion_fst B F b) f⟩
  left_inv x := Subtype.ext ((TopCat.prodFiberInclusion_apply B F b _).trans
    (Prod.ext (α := B) (β := F) x.property.symm rfl))
  right_inv f := ConcreteCategory.congr_hom (TopCat.prodFiberInclusion_snd B F b) f
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem fstFiberHomeomorph_apply (b : B) (x : (fst B F).fiber b) :
    fstFiberHomeomorph F b x = snd B F x.val :=
  (rfl)

@[simp]
theorem coe_fstFiberHomeomorph_symm_apply (b : B) (f : F) :
    ((fstFiberHomeomorph F b).symm f).val = TopCat.prodFiberInclusion B F b f :=
  (rfl)

end TauCeti.TopCat
