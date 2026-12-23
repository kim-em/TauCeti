/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Sum
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The divisor of a finite family of points on an elliptic curve

Let $`E` be an elliptic curve over a scheme $`S` and $`x : A \to E(S)` a finite family of
$`S`-points of $`E`. Each $`x(a)` is a section of the smooth separated curve $`E \longrightarrow S`,
so it cuts out a relative effective Cartier divisor $`[x(a)]` on $`E`. The divisor
$`\sum_{a \in A} [x a]`
({forward (full := TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsDivisor)}`EllipticCurveGeom.pointsDivisor`)
is the product of their ideal sheaves; points occurring several times in the family are counted with
multiplicity.

The divisor $`\sum_a [x a]` is a relative effective Cartier divisor on $`E` over $`S`, hence finite
locally free over $`S` since $`E` is proper. It contains each of the points $`x(a)`, its support is
the union of their images, it does not depend on how the points are indexed, and it commutes with
base change. Particular cases are the divisor $`[P] + [2P] + \cdots + [NP]` of points of exact order
$`N`
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Basic")}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.multiplesDivisor`)
and the divisor $`\sum_{a \in (\mathbb{Z}/N\mathbb{Z})^2} [\varphi(a)]` of Drinfeld bases
({name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.DrinfeldBasis.Basic")}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsDrinfeldBasis`).

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsDivisor` of $`E` and $`x`: the divisor
  $`\sum_a [x a]` of a finite family of $`S`-points of $`E`, as an ideal sheaf on $`E`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsDivisorSection` of $`E` and $`x`: the
  canonical lifts of the $`S`-points $`x(a)` to sections of
  $`V(\operatorname{pointsDivisor}(E, x)) \longrightarrow S`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isRelativeEffectiveCartier_pointsDivisor`:
  $`\sum_a [x a]` is a relative effective Cartier divisor on $`E` over $`S`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.isFinite_pointsDivisor`,
  {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.flat_pointsDivisor` and
  {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.locallyOfFinitePresentation_pointsDivisor`:
  $`\sum_a [x a]` is finite locally free over $`S`.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.coe_support_pointsDivisor`: the support of
  $`\sum_a [x a]` is the union of the images of the sections $`x(a)`; over a field, a point lies on
  $`\sum_a [x a]` exactly when it is one of the $`x(a)`
  ({forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.mem_support_pointsDivisor_iff`).
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsDivisor_comp_equiv`: $`\sum_a [x a]`
  does not depend on the indexing.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsDivisor_pointsPullback`:
  $`\sum_a [x a]` commutes with base change.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.finrank_pointsDivisor`: its rank is the
  number of sections, counted with multiplicity.
* {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.pointsDivisor_const`: the divisor of a
  constant family at a section is cut out by a power of its ideal sheaf. By
  {forward}`TauCeti.AlgebraicGeometry.EllipticCurveGeom.finrank_ker_pow`, the rank of the resulting
  subscheme over the base is the exponent.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 1 (sums of sections of a smooth curve).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllipticCurveGeom

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) {A : Type*} [Fintype A]

/-- The divisor $`\sum_{a \in A} [x a]` of a finite family {lean}`x` of {lean}`S`-points of an
elliptic curve {lean}`E` over {lean}`S`, as an ideal sheaf on {lean}`E`: the product of the ideal
sheaves of the sections $`x(a)`. Points occurring several times in the family are counted with
multiplicity. -/
noncomputable def pointsDivisor (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    E.carrier.IdealSheafData :=
  ∏ a, (x a).left.ker

variable {E}

/-- The divisor $`\sum_a [x a]` is the product of the ideal sheaves of the sections $`x(a)`. -/
theorem pointsDivisor_def (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    E.pointsDivisor x = ∏ a, (x a).left.ker :=
  (rfl)

/-- *$`\sum_a [x a]` is a relative effective Cartier divisor* on {lean}`E` over {lean}`S`, as a sum
of the divisors of sections of the smooth separated curve $`E \longrightarrow S`. -/
theorem isRelativeEffectiveCartier_pointsDivisor (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    (E.pointsDivisor x).IsRelativeEffectiveCartier E.structureMap :=
  isRelativeEffectiveCartier_prod fun a _ ↦
    Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension (f := E.structureMap)
      _ (Over.w (x a))

/-- The divisor $`\sum_a [x a]` is finite over the base. -/
instance isFinite_pointsDivisor (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    IsFinite ((E.pointsDivisor x).subschemeι ≫ E.structureMap) :=
  (isRelativeEffectiveCartier_pointsDivisor x).isFinite

/-- The divisor $`\sum_a [x a]` is flat over the base. -/
instance flat_pointsDivisor (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    Flat ((E.pointsDivisor x).subschemeι ≫ E.structureMap) :=
  (isRelativeEffectiveCartier_pointsDivisor x).flat

/-- The divisor $`\sum_a [x a]` is locally of finite presentation over the base. Together with
finiteness and flatness, this makes it finite locally free. -/
instance locallyOfFinitePresentation_pointsDivisor
    (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    LocallyOfFinitePresentation ((E.pointsDivisor x).subschemeι ≫ E.structureMap) := by
  have : Smooth E.structureMap := SmoothOfRelativeDimension.smooth 1 _
  exact TauCeti.locallyOfFinitePresentation_subschemeι_comp_of_isEffectiveCartier
    (isRelativeEffectiveCartier_pointsDivisor x).isEffectiveCartier

/-- Each of the points $`x(a)` lies on the divisor $`\sum_a [x a]`. -/
theorem pointsDivisor_le_ker (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) (a : A) :
    E.pointsDivisor x ≤ (x a).left.ker :=
  prod_ker_le_ker (fun b ↦ (x b).left) a

section PointsDivisorSection

variable (E)

/-- The canonical lift of {lean}`x a` in a finite family $`x : A \to E(S)` to a section of the
closed subscheme $`V(\operatorname{pointsDivisor}(E, x))`. -/
noncomputable def pointsDivisorSection (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) (a : A) :
    S ⟶ (E.pointsDivisor x).subscheme :=
  prodKerSection (fun b ↦ (x b).left) a

/-- Composing {lean}`E.pointsDivisorSection x a` with the closed immersion into {lean}`E` recovers
{lean}`(x a).left`. -/
@[reassoc (attr := simp)]
theorem pointsDivisorSection_subschemeι (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) (a : A) :
    E.pointsDivisorSection x a ≫ (E.pointsDivisor x).subschemeι = (x a).left :=
  prodKerSection_subschemeι (fun b ↦ (x b).left) a

/-- Each {lean}`E.pointsDivisorSection x a` is a section of
$`V(\operatorname{pointsDivisor}(E, x)) \longrightarrow S`. -/
@[reassoc]
theorem pointsDivisorSection_comp (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) (a : A) :
    E.pointsDivisorSection x a ≫ ((E.pointsDivisor x).subschemeι ≫ E.structureMap) = 𝟙 S :=
  prodKerSection_comp (fun b ↦ left_comp_structureMap (x b)) a

end PointsDivisorSection

/-- The support of the ideal of a section is its image in the elliptic curve. -/
theorem coe_support_ker_left (x : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    SetLike.coe x.left.ker.support = Set.range x.left := by
  have : IsClosedImmersion x.left :=
    x.left.isClosedImmersion_of_comp_eq_id (left_comp_structureMap _)
  rw [Scheme.Hom.support_ker, x.left.isClosedEmbedding.isClosed_range.closure_eq]

/-- The support of the divisor $`\sum_a [x a]` is the union of the images of the sections $`x(a)`.
-/
theorem coe_support_pointsDivisor (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    ((E.pointsDivisor x).support : Set E.carrier) = ⋃ a, Set.range (x a).left := by
  rw [pointsDivisor_def, Scheme.IdealSheafData.coe_support_prod]
  exact Set.iUnion_congr fun a ↦ coe_support_ker_left (x a)

/-- *Over a field, the points of {lean}`E` on $`\sum_a [x a]` are the $`x(a)`.* -/
theorem mem_support_pointsDivisor_iff {K : Type u} [Field K] {E : EllipticCurveGeom (Spec (.of K))}
    (x : A → (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap))
    (y : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap) (p : Spec (.of K)) :
    y.left p ∈ ((E.pointsDivisor x).support : Set E.carrier) ↔ y ∈ Set.range x := by
  rw [coe_support_pointsDivisor]
  simp only [Set.mem_iUnion, Set.mem_range]
  refine exists_congr fun a ↦ ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ ⟨p, congrArg (fun z ↦ z.left p) h⟩⟩
  rw [Subsingleton.elim (α := Spec (.of K)) q p] at hq
  exact Over.OverMorphism.ext <| by
    simpa using (comp_eq_comp_iff_of_section (f := E.structureMap) (s₁ := (x a).left)
      (s₂ := y.left) (by simp) (by simp) (𝟙 _) p).mpr (by simpa using hq)

/-- *The divisor $`\sum_a [x a]` does not depend on the indexing* of the family of points. -/
@[simp]
theorem pointsDivisor_comp_equiv {A' : Type*} [Fintype A']
    (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) (e : A' ≃ A) :
    E.pointsDivisor (x ∘ e) = E.pointsDivisor x :=
  Fintype.prod_equiv e _ _ fun _ ↦ rfl

/-- A sum of section divisors has rank equal to the number of sections, with multiplicity. -/
@[simp]
theorem finrank_pointsDivisor (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) (s : S) :
    ((E.pointsDivisor x).subschemeι ≫ E.structureMap).finrank s = Fintype.card A := by
  have (a : A) : IsClosedImmersion (x a).left :=
    (x a).left.isClosedImmersion_of_comp_eq_id (left_comp_structureMap _)
  have := (isRelativeEffectiveCartier_pointsDivisor x).isFinite
  rw [pointsDivisor_def] at this ⊢
  rw [finrank_prod_subschemeι_comp Finset.univ (fun a ↦ (x a).left.ker)
    (fun a _ ↦ Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension
      (x a).left (left_comp_structureMap _))]
  have hr (a : A) : ((x a).left.ker.subschemeι ≫ E.structureMap).finrank = 1 :=
    Scheme.Hom.finrank_ker_comp_eq_one_of_comp_eq_id (x a).left (left_comp_structureMap _)
  simp [hr]

/-- The divisor of the constant family at {lean}`P` is cut out by the {lean}`Fintype.card A`-th
power of the ideal sheaf of {lean}`P`. -/
@[simp]
theorem pointsDivisor_const (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) :
    E.pointsDivisor (fun _ : A ↦ P) = P.left.ker ^ Fintype.card A := by
  simp only [pointsDivisor_def, Finset.prod_const, Finset.card_univ]

/-- The subscheme cut out by the {lean}`n`-th power of the ideal sheaf of {lean}`P` has rank
{lean}`n` over every point of the base. -/
@[simp]
theorem finrank_ker_pow (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap)
    (n : ℕ) (s : S) :
    ((P.left.ker ^ n).subschemeι ≫ E.structureMap).finrank s = n := by
  have h : ((E.pointsDivisor (fun _ : Fin n ↦ P)).subschemeι ≫ E.structureMap).finrank s =
      Fintype.card (Fin n) :=
    finrank_pointsDivisor (fun _ : Fin n ↦ P) s
  rw [pointsDivisor_const (A := Fin n) P, Fintype.card_fin] at h
  exact h

section BaseChange

variable {S' : Scheme.{u}} {E' : EllipticCurveGeom S'} {g : E'.carrier ⟶ E.carrier}
  {f : S' ⟶ S} (hg : IsPullback g E'.structureMap E.structureMap f)
  (h0 : E'.zero ≫ g = f ≫ E.zero)

/-- *The divisor $`\sum_a [x a]` commutes with base change*: for the base changes $`x'(a)` of the
{lean}`S`-points $`x(a)` of {lean}`E`, the divisor $`\sum_a [x' a]` on {lean}`E'` is the inverse
image along {lean}`g` of the divisor $`\sum_a [x a]` on {lean}`E`. -/
theorem pointsDivisor_pointsPullback (x : A → (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
    E'.pointsDivisor (pointsPullback hg h0 ∘ x) = (E.pointsDivisor x).comap g := by
  simp only [pointsDivisor, Scheme.IdealSheafData.comap_prod, Function.comp_apply,
    ker_pointsPullback_left]

end BaseChange

end EllipticCurveGeom

end TauCeti.AlgebraicGeometry
