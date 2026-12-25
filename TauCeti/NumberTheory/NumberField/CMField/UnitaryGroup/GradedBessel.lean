/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.Topology.Algebra.Group.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# The adelic Bessel group of a graded hermitian space

For a hermitian space $`V = (J, x)` with an adelic frame over a CM field $`E`, with group
$`G(s) = G_{\infty}(s) \times G_f`, and a grading $`Y` of $`J` ({name}`Matrix.Grading`), this file
defines the *adelic Bessel group* $`R(\mathbb{A}) \subseteq G(s)`: the $`g` whose rational
coordinates $`x g x^{-1}`, read in $`Y`, lie in {name}`TauCeti.gradedBesselGroup` at the infinite
and at the finite places. Its *rational points* are $`R(E) = \Gamma_V \cap R(\mathbb{A})`.

## Main definitions

* {forward}`TauCeti.FramedHermitianSpace.infiniteGradedCoords`,
  {forward}`TauCeti.FramedHermitianSpace.finiteGradedCoords`: the rational coordinates
  $`x_{\infty} g_{\infty} x_{\infty}^{-1}` and $`x_f g_f x_f^{-1}` of $`g \in G(s)`, read in the
  grading ({name}`Matrix.Grading.unitaryGroupEquiv`).
* {forward}`TauCeti.FramedHermitianSpace.besselGroup`: the adelic Bessel group $`R(\mathbb{A})`.
* {forward}`TauCeti.FramedHermitianSpace.besselRationalPoints`: its rational points $`R(E)`.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.ext_gradedCoords`: an element of $`G(s)` is determined by
  its graded coordinates; those of $`x^{-1} \gamma x` are images of $`\gamma`
  ({forward}`TauCeti.FramedHermitianSpace.coe_infiniteGradedCoords_rationalEmbedding` and
  {forward}`TauCeti.FramedHermitianSpace.coe_finiteGradedCoords_rationalEmbedding`).
* {forward}`TauCeti.FramedHermitianSpace.exists_gradedCoords_eq`: the graded coordinates at the
  infinite and finite places are jointly surjective;
  {forward}`TauCeti.FramedHermitianSpace.ofGradedCoords` is the element with given graded
  coordinates, inverse to them
  ({forward (full := TauCeti.FramedHermitianSpace.ofGradedCoords_gradedCoords)}`ofGradedCoords_gradedCoords`),
  and depends continuously on them.
* {forward}`TauCeti.FramedHermitianSpace.continuous_infiniteGradedCoords`,
  {forward (full := TauCeti.FramedHermitianSpace.continuous_finiteGradedCoords)}`continuous_finiteGradedCoords`:
  the coordinates are continuous;
  {forward (full := TauCeti.FramedHermitianSpace.isClosed_besselGroup)}`isClosed_besselGroup`:
  $`R(\mathbb{A})` is closed in $`G(s)`.
* {forward}`TauCeti.FramedHermitianSpace.rationalEmbedding_mem_besselGroup_iff`,
  {forward}`TauCeti.FramedHermitianSpace.mem_besselRationalPoints_iff`:
  $`x^{-1} \gamma x \in R(\mathbb{A})` exactly when $`\gamma`, read in $`Y`, lies in the Bessel
  group over $`E`; so $`R(E)` is the image of that group.
* {forward}`TauCeti.FramedHermitianSpace.discreteTopology_besselRationalPoints`: $`R(E)` is
  discrete.

## Attribution

The groups follow the source's Bessel group definition and the source's rational Bessel group
definition in the file
[src/Lib/Weil/Periods/Grading.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/Lib/Weil/Periods/Grading.lean)
of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); here
the Bessel group is the preimage of the matrix-level {name}`TauCeti.gradedBesselGroup` rather than a
condition on entries.
-/

public section
noncomputable section

open Matrix NumberField TauCeti
open scoped NumberField.AdeleRing

universe u

namespace TauCeti.FramedHermitianSpace

variable {E : Type u} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- The *graded coordinates at the infinite places*:
$`g \mapsto x_{\infty} g_{\infty} x_{\infty}^{-1}`, an isometry of {name}`J` over $`E_{\infty}`
since the frame pulls {name}`J` back to $`\operatorname{diag}(s)`, read in the grading {lean}`Y`. -/
def infiniteGradedCoords :
    adelicUnitaryGroup E s →*
      unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)) :=
  (Y.map (algebraMap E (InfiniteAdeleRing E))).unitaryGroupEquiv.toMonoidHom.comp
    ((unitaryGroupOf.frameEquiv V.star_mul_gram_mul_fst).symm.toMonoidHom.comp
      (adelicUnitaryGroup.infinitePart E s))

/-- The *graded coordinates at the finite places*: $`g \mapsto x_f g_f x_f^{-1}`, an isometry of
{name}`J` over $`\mathbb{A}_f` since the frame pulls {name}`J` back to $`1_n`, read in the grading
{lean}`Y`. -/
def finiteGradedCoords :
    adelicUnitaryGroup E s →* unitaryGroupOf (gradedGram X m (algebraMap E 𝔸ᶠ[E] N)) :=
  (Y.map (algebraMap E 𝔸ᶠ[E])).unitaryGroupEquiv.toMonoidHom.comp
    ((unitaryGroupOf.frameEquiv V.star_mul_gram_mul_snd).symm.toMonoidHom.comp
      ((MulEquiv.subgroupCongr unitaryGroupOf_one.symm).toMonoidHom.comp
        (adelicUnitaryGroup.finitePart E s)))

/-- The infinite graded coordinates of {lean}`g` are the matrix
$`x_{\infty} g_{\infty} x_{\infty}^{-1}` read in the grading. -/
@[simp]
theorem coe_infiniteGradedCoords (g : adelicUnitaryGroup E s) :
    ((V.infiniteGradedCoords Y g : GL (X ⊕ Fin m) (InfiniteAdeleRing E)) :
        Matrix (X ⊕ Fin m) (X ⊕ Fin m) (InfiniteAdeleRing E)) =
      ((V.frame.1 * (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 * V.frame.1⁻¹ :
        GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)).submatrix
          Y.indexEquiv.symm Y.indexEquiv.symm := by
  simp [infiniteGradedCoords]

/-- The finite graded coordinates of {lean}`g` are the matrix $`x_f g_f x_f^{-1}` read in the
grading. -/
@[simp]
theorem coe_finiteGradedCoords (g : adelicUnitaryGroup E s) :
    ((V.finiteGradedCoords Y g : GL (X ⊕ Fin m) 𝔸ᶠ[E]) : Matrix (X ⊕ Fin m) (X ⊕ Fin m) 𝔸ᶠ[E]) =
      ((V.frame.2 * (g : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 * V.frame.2⁻¹ :
        GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]).submatrix Y.indexEquiv.symm Y.indexEquiv.symm := by
  simp [finiteGradedCoords]

/-- An element of $`G(s)` is determined by its graded coordinates. -/
theorem ext_gradedCoords {a b : adelicUnitaryGroup E s}
    (h₁ : V.infiniteGradedCoords Y a = V.infiniteGradedCoords Y b)
    (h₂ : V.finiteGradedCoords Y a = V.finiteGradedCoords Y b) : a = b := by
  simp only [infiniteGradedCoords, finiteGradedCoords, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
    Function.comp_apply, EmbeddingLike.apply_eq_iff_eq] at h₁ h₂
  exact (adelicUnitaryGroup.prodEquiv E s).injective
    (by simpa only [adelicUnitaryGroup.prodEquiv_apply] using Prod.ext h₁ h₂)

/-- The element of $`G(s)` with given graded coordinates $`(u_1, u_2)`, at the infinite and at the
finite places: $`(x_{\infty}^{-1} u_1 x_{\infty}, x_f^{-1} u_2 x_f)`, with $`u_1` and $`u_2` read
back from the grading. -/
def ofGradedCoords :
    unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)) ×
        unitaryGroupOf (gradedGram X m (algebraMap E 𝔸ᶠ[E] N)) →* adelicUnitaryGroup E s :=
  (adelicUnitaryGroup.prodEquiv E s).symm.toMonoidHom.comp <| MonoidHom.prodMap
    ((unitaryGroupOf.frameEquiv V.star_mul_gram_mul_fst).toMonoidHom.comp
      (Y.map _).unitaryGroupEquiv.symm.toMonoidHom)
    ((MulEquiv.subgroupCongr unitaryGroupOf_one).toMonoidHom.comp <|
      (unitaryGroupOf.frameEquiv V.star_mul_gram_mul_snd).toMonoidHom.comp
        (Y.map _).unitaryGroupEquiv.symm.toMonoidHom)

/-- The infinite graded coordinates of $`\operatorname{ofGradedCoords}(u_1, u_2)` are $`u_1`. -/
@[simp] theorem infiniteGradedCoords_ofGradedCoords
    (u : unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)) ×
      unitaryGroupOf (gradedGram X m (algebraMap E 𝔸ᶠ[E] N))) :
    V.infiniteGradedCoords Y (V.ofGradedCoords Y u) = u.1 := by
  ext : 3; simp [ofGradedCoords, mul_assoc]

/-- The finite graded coordinates of $`\operatorname{ofGradedCoords}(u_1, u_2)` are $`u_2`. -/
@[simp] theorem finiteGradedCoords_ofGradedCoords
    (u : unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)) ×
      unitaryGroupOf (gradedGram X m (algebraMap E 𝔸ᶠ[E] N))) :
    V.finiteGradedCoords Y (V.ofGradedCoords Y u) = u.2 := by
  ext : 3; simp [ofGradedCoords, mul_assoc]

/-- An element of $`G(s)` is the element with its own graded coordinates. -/
@[simp] theorem ofGradedCoords_gradedCoords (g : adelicUnitaryGroup E s) :
    V.ofGradedCoords Y (V.infiniteGradedCoords Y g, V.finiteGradedCoords Y g) = g :=
  V.ext_gradedCoords Y (by simp) (by simp)

/-- The element with given graded coordinates depends continuously on them. -/
theorem continuous_ofGradedCoords : Continuous (V.ofGradedCoords Y) := by
  rw [ofGradedCoords, MonoidHom.coe_comp, MonoidHom.coe_prodMap]
  refine (adelicUnitaryGroup.prodEquiv E s).symm.continuous.comp (.prodMap ?_ ?_) <;>
  refine (MonoidHom.continuous_iff_continuous_val_subgroup _).2 ?_ <;>
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.subgroupCongr_apply, unitaryGroupOf.coe_frameEquiv, Units.val_mul,
    Grading.coe_unitaryGroupEquiv_symm] <;> fun_prop

/-- The graded coordinates at the infinite and at the finite places are jointly surjective. -/
theorem exists_gradedCoords_eq
    (u₁ : unitaryGroupOf (gradedGram X m (algebraMap E (InfiniteAdeleRing E) N)))
    (u₂ : unitaryGroupOf (gradedGram X m (algebraMap E 𝔸ᶠ[E] N))) :
    ∃ g : adelicUnitaryGroup E s, V.infiniteGradedCoords Y g = u₁ ∧
      V.finiteGradedCoords Y g = u₂ :=
  ⟨V.ofGradedCoords Y (u₁, u₂), V.infiniteGradedCoords_ofGradedCoords Y _,
    V.finiteGradedCoords_ofGradedCoords Y _⟩

/-- The infinite graded coordinates of $`x^{-1} \gamma x` are those of {lean}`γ` mapped to the
adeles. -/
theorem coe_infiniteGradedCoords_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    (V.infiniteGradedCoords Y (V.rationalEmbedding γ)).val.val =
      (Y.unitaryGroupEquiv γ).val.val.map (algebraMap E (InfiniteAdeleRing E)) := by
  ext; simp [Grading.coe_unitaryGroupEquiv, mul_assoc]

/-- The finite graded coordinates of $`x^{-1} \gamma x` are those of {lean}`γ` mapped to the adeles.
-/
theorem coe_finiteGradedCoords_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    (V.finiteGradedCoords Y (V.rationalEmbedding γ)).val.val =
      (Y.unitaryGroupEquiv γ).val.val.map (algebraMap E 𝔸ᶠ[E]) := by
  ext; simp [Grading.coe_unitaryGroupEquiv, mul_assoc]

/-- The infinite graded coordinates are continuous. -/
theorem continuous_infiniteGradedCoords : Continuous (V.infiniteGradedCoords Y) := by
  simp only [MonoidHom.continuous_iff_continuous_val_subgroup, coe_infiniteGradedCoords]; fun_prop

/-- The finite graded coordinates are continuous. -/
theorem continuous_finiteGradedCoords : Continuous (V.finiteGradedCoords Y) := by
  simp only [MonoidHom.continuous_iff_continuous_val_subgroup, coe_finiteGradedCoords]; fun_prop

/-- The *adelic Bessel group* $`R(\mathbb{A})` of the grading {lean}`Y`: the $`g \in G(s)` whose
rational coordinates $`x g x^{-1}`, read in the grading, lie in the Bessel group of the graded Gram
matrix at the infinite and at the finite places. -/
def besselGroup : Subgroup (adelicUnitaryGroup E s) :=
  (gradedBesselGroup X m _).comap (V.infiniteGradedCoords Y) ⊓
    (gradedBesselGroup X m _).comap (V.finiteGradedCoords Y)

/-- The adelic Bessel group $`R(\mathbb{A})` is closed in $`G(s)`. -/
theorem isClosed_besselGroup : IsClosed (V.besselGroup Y : Set (adelicUnitaryGroup E s)) :=
  (isClosed_gradedBesselGroup.preimage (V.continuous_infiniteGradedCoords Y)).inter
    (isClosed_gradedBesselGroup.preimage (V.continuous_finiteGradedCoords Y))

/-- The *rational points* $`R(E) = \Gamma_V \cap R(\mathbb{A})` of the adelic Bessel group. -/
def besselRationalPoints : Subgroup (adelicUnitaryGroup E s) :=
  V.rationalPoints ⊓ V.besselGroup Y

/-- $`R(E)` is the intersection of $`\Gamma_V` and $`R(\mathbb{A})`. -/
theorem besselRationalPoints_def :
    V.besselRationalPoints Y = V.rationalPoints ⊓ V.besselGroup Y :=
  -- This is the definition.
  (rfl)

/-- {lean}`g` lies in $`R(\mathbb{A})` exactly when its graded coordinates lie in the Bessel groups
of the graded Gram matrix over the infinite and over the finite adeles. -/
@[simp] theorem mem_besselGroup_iff {g : adelicUnitaryGroup E s} :
    g ∈ V.besselGroup Y ↔ V.infiniteGradedCoords Y g ∈ gradedBesselGroup X m _ ∧
      V.finiteGradedCoords Y g ∈ gradedBesselGroup X m _ :=
  -- `besselGroup` is by definition the intersection of the two preimages.
  Iff.rfl

/-- The rational points of $`R(\mathbb{A})` are rational points of $`G(s)`. -/
theorem besselRationalPoints_le_rationalPoints : V.besselRationalPoints Y ≤ V.rationalPoints :=
  -- `besselRationalPoints` is by definition the intersection.
  inf_le_left

/-- The rational points of $`R(\mathbb{A})` lie in $`R(\mathbb{A})`. -/
theorem besselRationalPoints_le_besselGroup : V.besselRationalPoints Y ≤ V.besselGroup Y :=
  -- `besselRationalPoints` is by definition the intersection.
  inf_le_right

/-- A rational point $`x^{-1} \gamma x` lies in the adelic Bessel group exactly when {lean}`γ`, read
in the grading, lies in the Bessel group of the graded Gram matrix over {lean}`E`. -/
theorem rationalEmbedding_mem_besselGroup_iff (γ : unitaryGroupOf V.gram) :
    V.rationalEmbedding γ ∈ V.besselGroup Y ↔
      Y.unitaryGroupEquiv γ ∈ gradedBesselGroup X m N := by
  -- An entry of `1` over a ring `S` is the image of the entry of `1` over `E`.
  have hone {S : Type u} [CommRing S] [Algebra E S] (i j : X ⊕ Fin m) :
      (1 : Matrix (X ⊕ Fin m) (X ⊕ Fin m) S) i j =
        algebraMap E S ((1 : Matrix (X ⊕ Fin m) (X ⊕ Fin m) E) i j) := by
    rw [← Matrix.map_apply (f := algebraMap E S), Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [mem_besselGroup_iff, mem_gradedBesselGroup_iff,
    coe_infiniteGradedCoords_rationalEmbedding, coe_finiteGradedCoords_rationalEmbedding, map_apply,
    hone (S := InfiniteAdeleRing E), hone (S := 𝔸ᶠ[E]),
    (algebraMap E (InfiniteAdeleRing E)).injective.eq_iff]
  -- The infinite component decides; the finite component is then the image of `1`.
  exact ⟨And.left, fun h ↦ ⟨h, fun i b hb hib ↦ by rw [h i b hb hib]⟩⟩

/-- The rational points of the adelic Bessel group are the images $`x^{-1} \gamma x` of the
isometries $`\gamma` of {name}`J` over {lean}`E` that lie, read in the grading, in the Bessel group
of the graded Gram matrix. -/
theorem mem_besselRationalPoints_iff {g : adelicUnitaryGroup E s} :
    g ∈ V.besselRationalPoints Y ↔
      ∃ γ, Y.unitaryGroupEquiv γ ∈ gradedBesselGroup X m N ∧ V.rationalEmbedding γ = g := by
  rw [besselRationalPoints_def, Subgroup.mem_inf, rationalPoints_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨⟨γ, rfl⟩, h⟩
    exact ⟨γ, (V.rationalEmbedding_mem_besselGroup_iff Y γ).1 h, rfl⟩
  · rintro ⟨γ, h, rfl⟩
    exact ⟨⟨γ, rfl⟩, (V.rationalEmbedding_mem_besselGroup_iff Y γ).2 h⟩

/-- The rational points of the adelic Bessel group form a discrete subgroup of $`G(s)`, as
$`\Gamma_V` does. -/
instance discreteTopology_besselRationalPoints : DiscreteTopology (V.besselRationalPoints Y) :=
  DiscreteTopology.of_subset V.discreteTopology_rationalPoints
    (V.besselRationalPoints_le_rationalPoints Y)

end TauCeti.FramedHermitianSpace
