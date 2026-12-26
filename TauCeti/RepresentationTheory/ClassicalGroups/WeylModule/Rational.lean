/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.ClassicalGroups.Determinant
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Tensor
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant twist of a Weyl module, indexed by a dominant weight

The Weyl modules {name}`TauCeti.weylModuleOfShape` are indexed by Young diagrams, so they only reach
the _polynomial_ representations of $`\operatorname{GL}(n, k)`. A general dominant weight $`\lambda`
is not a Young diagram: its entries may be negative. It is however a Young diagram shifted by an
integer, namely its polynomial part {name}`TauCeti.DominantWeight.detShiftShape` shifted by its last
entry {name}`TauCeti.DominantWeight.detShift`
({name}`TauCeti.DominantWeight.shift_weightOfShape_detShiftShape`), and shifting a weight by
$`m\cdot(1, \ldots, 1)` is tensoring a representation with $`\det^m`. That presentation is unique
once the diagram is required to have at most $`n - 1` rows, which the polynomial part always does
({name}`TauCeti.DominantWeight.colLen_zero_detShiftShape_le_pred` and
{name}`TauCeti.DominantWeight.eq_detShift_and_eq_detShiftShape`); without the row bound the diagram
and the shift can trade a constant against each other.

This file performs that twist.  For $`\lambda : \operatorname{DominantWeight}(n)`,

$`\operatorname{rationalWeylRep}(k, n, \lambda) := \det^{\lambda_n} \otimes \mathbb{S}^{\mu}(k^n)`,
$`\mu` = {name}`TauCeti.DominantWeight.detShiftShape` of $`\lambda`,

realized on the Weyl module of $`\mu` itself rather than on $`k \otimes \mathbb{S}^{\mu}(k^n)`, the
line being absorbed by {name}`Representation.charTwist` (and
{forward}`TauCeti.tprodEquivRationalWeylRep` identifies the two). Over a field of characteristic
zero it is *irreducible for every dominant weight, with no row condition*: the polynomial part of a
weight for $`\operatorname{GL} n` automatically has at most $`n` rows
({name}`TauCeti.DominantWeight.colLen_zero_detShiftShape_le`), which is exactly the hypothesis the
irreducibility of a Weyl module needs, and a determinant twist does not change the lattice of
subrepresentations. So the dominant weights index a family of irreducible rational representations
without a side condition, each of them a twist of the Weyl module of a shape with at most $`n - 1`
rows.

What is _not_ done here is to identify $`\operatorname{rationalWeylRep}(k, n, \lambda)` as the
irreducible representation of highest weight $`\lambda`, nor to show that these exhaust the
irreducible rational representations, nor that distinct weights give non-isomorphic representations:
all three belong to the highest-weight classification, which is not proved here. The construction
and its irreducibility are what that classification will be stated about.

## Main definitions

* {forward}`TauCeti.rationalWeylRep`: the determinant twist
  $`\det^{\lambda_n} \otimes \mathbb{S}^{\mu}(k^n)` of the Weyl module of the polynomial part of
  $`\lambda`, on the carrier of that Weyl module.
* {forward}`TauCeti.rationalWeylFDRep`: the same representation bundled as an object of
  {name}`FDRep`.
* {forward}`TauCeti.tprodEquivRationalWeylRep`: the identification of the literal tensor product
  $`\operatorname{detPowerRep} \otimes \mathbb{S}^{\mu}(k^n)` with
  {forward}`TauCeti.rationalWeylRep`.

## Main results

* {forward}`TauCeti.nonempty_iso_tensorUnit_rationalWeylFDRep_zero`: the rational Weyl module of the
  zero dominant weight is isomorphic to the tensor unit of
  $`\operatorname{FDRep}(k, \operatorname{GL}(n, k))`.
* {forward}`TauCeti.isIrreducible_rationalWeylRep` and {forward}`TauCeti.simple_rationalWeylFDRep`:
  over a field of characteristic zero, *the rational Weyl module of a dominant weight is
  irreducible*, for every dominant weight.
* {forward}`TauCeti.rationalWeylRep_eq_weylRepOfShape_of_detShift_eq_zero`: a weight with vanishing
  last entry is untwisted, so the Weyl modules of shapes with at most $`n - 1` rows occur as the
  untwisted case of the construction.
* {forward}`TauCeti.weightSpace_rationalWeylRep`: the twist translates the weights of the Weyl
  module of the polynomial part by the constant sequence $`\lambda_n`.
* {forward}`TauCeti.char_rationalWeylRep`: over a field of characteristic zero, its character is
  $`\det^{\lambda_n}` times the character of the Weyl module of the polynomial part.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15, where the
  rational representations of $`\operatorname{GL} n` are the determinant twists of the polynomial
  ones.
-/

public section

namespace TauCeti

universe u

open Matrix

section CommRing

variable (k : Type u) [CommRing k] [Algebra ℚ k] (n : ℕ)

/-! ## The twisted Weyl module -/

/-- *The rational Weyl module of a dominant weight* $`\lambda`: the Weyl module of the polynomial
part $`\mu` = {name}`TauCeti.DominantWeight.detShiftShape` of $`\lambda`, with its
$`\operatorname{GL}(n, k)`-action twisted by the linear character $`\det^{\lambda_n}`.

The carrier is that of the Weyl module of $`\mu`; the usual tensor-product form
$`\det^{\lambda_n} \otimes \mathbb{S}^{\mu}(k^n)` is {forward}`TauCeti.tprodEquivRationalWeylRep`.
-/
noncomputable def rationalWeylRep (l : DominantWeight n) :
    Representation k (GL (Fin n) k) (weylModuleOfShape k n l.detShiftShape).toSubmodule :=
  Representation.charTwist
    ((Matrix.GeneralLinearGroup.det : GL (Fin n) k →* kˣ) ^ l.detShift)
    (weylRepOfShape k n l.detShiftShape)

/-- The defining equation of {name}`TauCeti.rationalWeylRep`, as a character twist. The body is not
exposed, so this is how the theory of {name}`Representation.charTwist` is applied to it downstream.
-/
theorem rationalWeylRep_def (l : DominantWeight n) :
    rationalWeylRep k n l =
      Representation.charTwist
        ((Matrix.GeneralLinearGroup.det : GL (Fin n) k →* kˣ) ^ l.detShift)
        (weylRepOfShape k n l.detShiftShape) :=
  (rfl)

@[simp]
theorem rationalWeylRep_apply (l : DominantWeight n) (g : GL (Fin n) k)
    (x : (weylModuleOfShape k n l.detShiftShape).toSubmodule) :
    rationalWeylRep k n l g x =
      (↑(Matrix.GeneralLinearGroup.det g ^ l.detShift) : k) •
        weylRepOfShape k n l.detShiftShape g x :=
  Representation.charTwist_apply_apply _ _ g x

/-- A dominant weight whose last entry vanishes carries no twist: its rational Weyl module is the
Weyl module of its polynomial part.  Since a polynomial part has at most $`n - 1` rows, the Weyl
modules occurring in the case $`\lambda_n = 0` are those of shapes with at most $`n - 1` rows. -/
theorem rationalWeylRep_eq_weylRepOfShape_of_detShift_eq_zero {l : DominantWeight n}
    (hl : l.detShift = 0) :
    rationalWeylRep k n l = weylRepOfShape k n l.detShiftShape := by
  have h : (Matrix.GeneralLinearGroup.det : GL (Fin n) k →* kˣ) ^ l.detShift = 1 := by
    rw [hl]
    exact MonoidHom.ext fun g => by simp
  rw [rationalWeylRep_def, h, Representation.charTwist_one]

/-- *The tensor product of $`\det^{\lambda_n}` with the Weyl module of the polynomial part of
$`\lambda` is the rational Weyl module*, the form in which the determinant twist is usually written.
The equivalence is {name}`TensorProduct.lid`: the tensor product with the line is the twist with the
line absorbed, which is {name}`Representation.tprodEquivCharTwist` at the character
$`\det^{\lambda_n}`. -/
noncomputable def tprodEquivRationalWeylRep (l : DominantWeight n) :
    ((detPowerRep k n l.detShift).tprod (weylRepOfShape k n l.detShiftShape)).Equiv
      (rationalWeylRep k n l) :=
  .mk (_root_.TensorProduct.lid k _) fun g => LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, detPowerRep_def,
        rationalWeylRep_apply]
    exact Representation.lid_ofLinearCharacter_tprod_apply _ _ g x

@[simp]
theorem toLinearMap_tprodEquivRationalWeylRep (l : DominantWeight n) :
    (tprodEquivRationalWeylRep k n l).toLinearMap =
      (_root_.TensorProduct.lid k
        ↥(weylModuleOfShape k n l.detShiftShape).toSubmodule).toLinearMap :=
  (rfl)

@[simp]
theorem tprodEquivRationalWeylRep_tmul (l : DominantWeight n) (x : k)
    (v : (weylModuleOfShape k n l.detShiftShape).toSubmodule) :
    tprodEquivRationalWeylRep k n l (x ⊗ₜ[k] v) = x • v :=
  (rfl)

/-- *The twist translates the weights*: the weight-{lean}`a` space of the rational Weyl module of
$`\lambda` is the weight-$`(a - \lambda_n)` space of the Weyl module of the polynomial part of
$`\lambda`. Both are submodules of the same carrier, no identification intervening. -/
@[simp]
theorem weightSpace_rationalWeylRep (l : DominantWeight n) (a : Fin n → ℤ) :
    weightSpace (W := ↥(weylModuleOfShape k n l.detShiftShape).toSubmodule)
        (rationalWeylRep k n l) a
      = weightSpace (W := ↥(weylModuleOfShape k n l.detShiftShape).toSubmodule)
        (weylRepOfShape k n l.detShiftShape) (a - fun _ ↦ l.detShift) := by
  rw [rationalWeylRep_def, weightSpace_charTwist_detPow]

end CommRing

section Bundled

variable (k : Type u) [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] (n : ℕ)

/-- The rational Weyl module of a dominant weight, bundled as an object of {name}`FDRep`, in
parallel with {name}`TauCeti.weylFDRepOfShape`: the Noetherian hypothesis is all the bundling asks,
a submodule of the tensor power being finitely generated as soon as the base ring is Noetherian. -/
noncomputable abbrev rationalWeylFDRep (l : DominantWeight n) : FDRep k (GL (Fin n) k) :=
  FDRep.of (V := ↥(weylModuleOfShape k n l.detShiftShape).toSubmodule) (rationalWeylRep k n l)

open CategoryTheory MonoidalCategory in
/-- *The tensor unit of $`\operatorname{FDRep}(k, \operatorname{GL}(n, k))` is isomorphic to
{lean}`rationalWeylFDRep k n 0`*: at weight $`0`, the polynomial part is {lean}`(⊥ : YoungDiagram)`
and {name}`TauCeti.DominantWeight.detShift` $`= 0`, giving the $`0`-th tensor power {lean}`k`. -/
theorem nonempty_iso_tensorUnit_rationalWeylFDRep_zero :
    Nonempty (𝟙_ (FDRep k (GL (Fin n) k)) ≅ rationalWeylFDRep k n 0) := by
  set μ : YoungDiagram := (0 : DominantWeight n).detShiftShape
  have : IsEmpty (Fin μ.card) := (by simp [μ] : μ.card = 0) ▸ inferInstanceAs (IsEmpty (Fin 0))
  have hsym : YoungTableau.youngSymmetrizerOver k
      (StandardYoungTableau.rowSuperstandard μ).toTableau = 1 := by
    rw [YoungTableau.youngSymmetrizerOver_eq_sum_of_rowSubgroup_eq_top _ _
      (by ext σ; simp [Subsingleton.elim σ 1]), Fintype.sum_subsingleton _ 1, map_one]
  have htop : (weylModuleOfShape k n μ).toSubmodule = ⊤ := by
    rw [weylModuleOfShape_toSubmodule, hsym, map_one]; exact LinearMap.range_id
  let e := (PiTensorProduct.isEmptyEquiv (R := k) (Fin μ.card)).symm.trans
    (LinearEquiv.ofTop _ htop).symm
  refine ⟨e.toFDRepIso fun g x => Subtype.ext ?_⟩
  rw [FDRep.tensorUnit_ρ, LinearMap.id_apply, FDRep.of_ρ',
    rationalWeylRep_eq_weylRepOfShape_of_detShift_eq_zero k n DominantWeight.detShift_zero,
    weylRepOfShape_apply_coe, Representation.tensorPower_apply,
    TauCeti.PiTensorProduct.map_of_isEmpty, LinearMap.id_apply]

end Bundled

section Field

variable (k : Type u) [Field k] [CharZero k] (n : ℕ)

/-! ## Irreducibility -/

/-- *The rational Weyl module of a dominant weight is irreducible*, for _every_ dominant weight and
with no condition on the number of rows: the polynomial part of a weight for $`\operatorname{GL} n`
has at most {lean}`n` rows, so its Weyl module is irreducible, and twisting by a linear character
preserves irreducibility. -/
instance isIrreducible_rationalWeylRep (l : DominantWeight n) :
    Representation.IsIrreducible (V := ↥(weylModuleOfShape k n l.detShiftShape).toSubmodule)
      (rationalWeylRep k n l) :=
  (Representation.isIrreducible_charTwist_iff _ _).mpr
    ((isIrreducible_weylRepOfShape_iff _).mpr l.colLen_zero_detShiftShape_le)

/-! ## The bundled form and the character -/

/-- The bundled rational Weyl module is a simple object of {lean}`FDRep k (GL (Fin n) k)`, for every
dominant weight. -/
instance simple_rationalWeylFDRep (l : DominantWeight n) :
    CategoryTheory.Simple (rationalWeylFDRep k n l) :=
  (FDRep.simple_iff_isIrreducible _).mpr (isIrreducible_rationalWeylRep k n l)

/-- *The character of the rational Weyl module is $`\det^{\lambda_n}` times the character of the
Weyl module of the polynomial part of $`\lambda`.* -/
@[simp]
theorem char_rationalWeylRep (l : DominantWeight n) (g : GL (Fin n) k) :
    Representation.character (V := ↥(weylModuleOfShape k n l.detShiftShape).toSubmodule)
        (rationalWeylRep k n l) g =
      (↑(Matrix.GeneralLinearGroup.det g ^ l.detShift) : k) *
        Representation.character (V := ↥(weylModuleOfShape k n l.detShiftShape).toSubmodule)
          (weylRepOfShape k n l.detShiftShape) g :=
  Representation.char_charTwist _ _ g

/-- The character of the bundled rational Weyl module, the same identity read in {name}`FDRep`. -/
@[simp]
theorem char_rationalWeylFDRep (l : DominantWeight n) (g : GL (Fin n) k) :
    (rationalWeylFDRep k n l).character g =
      (↑(Matrix.GeneralLinearGroup.det g ^ l.detShift) : k) *
        (weylFDRepOfShape k n l.detShiftShape).character g :=
  char_rationalWeylRep k n l g

end Field

end TauCeti
