/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.TorsionFree
public import TauCeti.AlgebraicGeometry.IntersectionNumber.NumericalClassGroup
import TauCeti.Algebra.Group.TypeTags.Hom
import TauCeti.LinearAlgebra.Dual.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The rational and real numerical spaces $`N^1(X/k)_{\mathbb{Q}}` and $`N^1(X/k)_{\mathbb{R}}`

For a proper morphism $`f : X \longrightarrow S` the rational and real numerical spaces are the base
changes $`N^1(X/S)_{\mathbb{Q}} = \mathbb{Q} \otimes \operatorname{Num}(X/S)` and
$`N^1(X/S)_{\mathbb{R}} = \mathbb{R} \otimes \operatorname{Num}(X/S)` of the relative numerical
group, and likewise $`N^1(X/k)_{\mathbb{Q}}` and $`N^1(X/k)_{\mathbb{R}}` for a proper scheme $`X`
over a field $`k`. Since the numerical groups are torsion-free, hence flat over $`\mathbb{Z}`, the
maps $`\operatorname{Num} \longrightarrow N^1_{\mathbb{Q}} \longrightarrow N^1_{\mathbb{R}}` are
injective.

Over a field, the intersection number $`(\alpha \cdot C)` of a numerical class with an integral
closed curve $`C \subseteq X` extends to an $`A`-linear form on $`A \otimes \operatorname{Num}(X/k)`
for every commutative ring $`A`, compatible with changes of coefficients; for $`A = \mathbb{Q}` and
$`A = \mathbb{R}` these are the $`\mathbb{Q}`-linear form on $`N^1(X/k)_{\mathbb{Q}}` and the
$`\mathbb{R}`-linear form on $`N^1(X/k)_{\mathbb{R}}`, compatible with the inclusion
$`N^1(X/k)_{\mathbb{Q}} \longrightarrow N^1(X/k)_{\mathbb{R}}`.

Since these pairings are nondegenerate, $`N^1(X/S)_{\mathbb{Q}}` is also
$`\operatorname{Pic}(X) \otimes \mathbb{Q}` modulo the kernel of the $`\mathbb{Q}`-linear degree
pairing with curves in fibres, and likewise over a field.

## Main definitions

* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.RatNumericalClasses)}`LineBundleClass.RatNumericalClasses`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.RealNumericalClasses)}`LineBundleClass.RealNumericalClasses`,
  applied to $`k` and $`x`:
  $`N^1(X/k)_{\mathbb{Q}}` and $`N^1(X/k)_{\mathbb{R}}`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.RelRatNumericalClasses)}`LineBundleClass.RelRatNumericalClasses`
  of $`f` and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.RelRealNumericalClasses)}`LineBundleClass.RelRealNumericalClasses`
  of $`f`: $`N^1(X/S)_{\mathbb{Q}}` and $`N^1(X/S)_{\mathbb{R}}`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.toRatNumericalClasses)}`LineBundleClass.toRatNumericalClasses`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ratToRealNumericalClasses)}`LineBundleClass.ratToRealNumericalClasses`,
  and their relative versions: the maps
  $`\operatorname{Num} \longrightarrow N^1_{\mathbb{Q}} \longrightarrow N^1_{\mathbb{R}}`;
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.numericalIntersectionNumberBaseChange)}`LineBundleClass.numericalIntersectionNumberBaseChange`:
  the $`A`-linear extension of the intersection number with a curve to
  $`A \otimes \operatorname{Num}(X/k)`, for any commutative ring $`A`.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.relNumericalIntersectionNumberBaseChange)}`LineBundleClass.relNumericalIntersectionNumberBaseChange`:
  the $`A`-linear extension to $`A \otimes \operatorname{Num}(X/S)` of the relative degree pairing
  {name (full := TauCeti.AlgebraicGeometry.LineBundleClass.relNumericalIntersectionNumberHom)}`LineBundleClass.relNumericalIntersectionNumberHom`
  with an integral curve in a fibre of $`f`, compatible with changes of coefficients.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ratNumericallyTrivialClasses)}`LineBundleClass.ratNumericallyTrivialClasses`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.relRatNumericallyTrivialClasses)}`LineBundleClass.relRatNumericallyTrivialClasses`:
  the kernels in $`\operatorname{Pic}(X) \otimes \mathbb{Q}` of the $`\mathbb{Q}`-linear degree
  pairings
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.picRatIntersectionNumber)}`LineBundleClass.picRatIntersectionNumber`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.picRatRelIntersectionNumber)}`LineBundleClass.picRatRelIntersectionNumber`.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.picQuotientRatNumericallyTrivialEquiv)}`LineBundleClass.picQuotientRatNumericallyTrivialEquiv`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.picQuotientRelRatNumericallyTrivialEquiv)}`LineBundleClass.picQuotientRelRatNumericallyTrivialEquiv`:
  the isomorphisms $`(\operatorname{Pic}(X) \otimes \mathbb{Q})/\equiv \simeq N^1(X/k)_{\mathbb{Q}}`
  and $`(\operatorname{Pic}(X) \otimes \mathbb{Q})/{\equiv_f} \simeq N^1(X/S)_{\mathbb{Q}}`.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.toRatNumericalClasses_injective)}`LineBundleClass.toRatNumericalClasses_injective`,
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ratToRealNumericalClasses_injective)}`LineBundleClass.ratToRealNumericalClasses_injective`
  and their relative versions.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.eq_zero_of_forall_relNumericalIntersectionNumberBaseChange_eq_zero)}`LineBundleClass.eq_zero_of_forall_relNumericalIntersectionNumberBaseChange_eq_zero`:
  the degree pairing of $`N^1(X/S)_{\mathbb{Q}}` with curves in fibres is nondegenerate, and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.eq_zero_of_forall_numericalIntersectionNumberBaseChange_eq_zero)}`LineBundleClass.eq_zero_of_forall_numericalIntersectionNumberBaseChange_eq_zero`
  over a field.
* {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ker_picToRatNumericalClasses)}`LineBundleClass.ker_picToRatNumericalClasses`,
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.ker_picToRelRatNumericalClasses)}`LineBundleClass.ker_picToRelRatNumericalClasses`:
  the kernel of $`\operatorname{Pic}(X) \otimes \mathbb{Q} \longrightarrow N^1_{\mathbb{Q}}` is the
  kernel of the degree pairing.

## References

* B. Bhatt, L. Ma, Z. Patakfalvi, K. Schwede, K. Tucker, J. Waldron and J. Witaszek, *Globally
  $`+`-regular varieties and the minimal model program for threefolds in mixed characteristic*,
  Publ. Math. IHÉS 138 (2023); arXiv:2012.15801v3, Remark 2.22, p. 19.
* C. Hacon and J. Witaszek, *On the relative minimal model program for fourfolds in positive and
  mixed characteristic*, Forum Math. Pi 11 (2023), §1:
  $`N^1(X) = \operatorname{Pic}(X) \otimes \mathbb{Q} / \equiv`, the isomorphisms
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.picQuotientRatNumericallyTrivialEquiv)}`LineBundleClass.picQuotientRatNumericallyTrivialEquiv`
  and
  {forward (full := TauCeti.AlgebraicGeometry.LineBundleClass.picQuotientRelRatNumericallyTrivialEquiv)}`LineBundleClass.picQuotientRelRatNumericallyTrivialEquiv`.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry.LineBundleClass

section Absolute

variable (k : Type u) [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (.of k)) [IsProper x]

/-- The rational numerical space
$`N^1(X/k)_{\mathbb{Q}} = \mathbb{Q} \otimes \operatorname{Num}(X/k)` of a scheme {lean}`X` over a
field {lean}`k`. -/
abbrev RatNumericalClasses :=
  ℚ ⊗[ℤ] Additive (LineBundleClass X ⧸ numericallyTrivialClasses k x)

/-- The real numerical space $`N^1(X/k)_{\mathbb{R}} = \mathbb{R} \otimes \operatorname{Num}(X/k)`
of a scheme {lean}`X` over a field {lean}`k`. -/
abbrev RealNumericalClasses :=
  ℝ ⊗[ℤ] Additive (LineBundleClass X ⧸ numericallyTrivialClasses k x)

/-- The map $`\operatorname{Num}(X/k) \longrightarrow N^1(X/k)_{\mathbb{Q}}`,
$`\alpha \mapsto 1 \otimes \alpha`. -/
def toRatNumericalClasses :
    Additive (LineBundleClass X ⧸ numericallyTrivialClasses k x) →ₗ[ℤ] RatNumericalClasses k x :=
  TensorProduct.mk ℤ ℚ _ 1

/-- The map $`\operatorname{Num}(X/k) \longrightarrow N^1(X/k)_{\mathbb{Q}}` sends {lean}`α` to
$`1 \otimes \alpha`. -/
@[simp]
theorem toRatNumericalClasses_apply
    (α : Additive (LineBundleClass X ⧸ numericallyTrivialClasses k x)) :
    toRatNumericalClasses k x α = (1 : ℚ) ⊗ₜ α :=
  (rfl)

/-- The map $`N^1(X/k)_{\mathbb{Q}} \longrightarrow N^1(X/k)_{\mathbb{R}}`, base change of the
inclusion $`\mathbb{Q} \longrightarrow \mathbb{R}`. -/
def ratToRealNumericalClasses : RatNumericalClasses k x →ₗ[ℚ] RealNumericalClasses k x :=
  AlgebraTensorModule.rTensor ℤ _ (Algebra.linearMap ℚ ℝ)

/-- The map $`N^1(X/k)_{\mathbb{Q}} \longrightarrow N^1(X/k)_{\mathbb{R}}` sends $`q \otimes \alpha`
to $`q \otimes \alpha`. -/
@[simp]
theorem ratToRealNumericalClasses_tmul (q : ℚ)
    (α : Additive (LineBundleClass X ⧸ numericallyTrivialClasses k x)) :
    ratToRealNumericalClasses k x (q ⊗ₜ α) = (q : ℝ) ⊗ₜ α := by
  simp [ratToRealNumericalClasses]

/-- *$`\operatorname{Num}(X/k)` embeds in $`N^1(X/k)_{\mathbb{Q}}`*, since
$`\operatorname{Num}(X/k)` is torsion-free, hence flat over $`\mathbb{Z}`. -/
theorem toRatNumericalClasses_injective : Function.Injective (toRatNumericalClasses k x) :=
  Module.Flat.tensorProduct_mk_injective ℤ _ ℚ

/-- *$`N^1(X/k)_{\mathbb{Q}}` embeds in $`N^1(X/k)_{\mathbb{R}}`*, since $`\operatorname{Num}(X/k)`
is flat over $`\mathbb{Z}`. -/
theorem ratToRealNumericalClasses_injective :
    Function.Injective (ratToRealNumericalClasses k x) := by
  rw [ratToRealNumericalClasses, AlgebraTensorModule.coe_rTensor]
  exact Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap ℚ ℝ).injective

variable {k} {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of k))] {i : C ⟶ X}
  [IsClosedImmersion i] (hi : C ↘ Spec (.of k) = i ≫ x) (hC : topologicalKrullDim C = 1)

/-- The intersection number $`A \otimes \operatorname{Num}(X/k) \longrightarrow A` with an integral
closed curve $`C \subseteq X`, for a commutative ring {lean}`A`: the {lean}`A`-linear base change of
the intersection number on $`\operatorname{Num}(X/k)`. For $`A = \mathbb{Q}` and $`A = \mathbb{R}`
it is the intersection number on $`N^1(X/k)_{\mathbb{Q}}` and $`N^1(X/k)_{\mathbb{R}}`. -/
def numericalIntersectionNumberBaseChange (A : Type*) [CommRing A] :
    A ⊗[ℤ] Additive (LineBundleClass X ⧸ numericallyTrivialClasses k x) →ₗ[A] A :=
  Module.Dual.baseChange A (numericalIntersectionNumberHom k hi hC).toIntLinearMap

/-- The base-changed intersection number of $`a \otimes \alpha` is $`a \cdot (\alpha \cdot C)`. -/
@[simp]
theorem numericalIntersectionNumberBaseChange_tmul {A : Type*} [CommRing A] (a : A)
    (α : Additive (LineBundleClass X ⧸ numericallyTrivialClasses k x)) :
    numericalIntersectionNumberBaseChange x hi hC A (a ⊗ₜ α) =
      a * numericalIntersectionNumber k hi hC α.toMul := by
  simp [numericalIntersectionNumberBaseChange, zsmul_eq_mul, mul_comm]

/-- The base-changed intersection number is compatible with a change of coefficients
$`A \longrightarrow B`. -/
@[simp]
theorem numericalIntersectionNumberBaseChange_rTensor {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (v : A ⊗[ℤ] Additive (LineBundleClass X ⧸ numericallyTrivialClasses k x)) :
    numericalIntersectionNumberBaseChange x hi hC B
        (((Algebra.linearMap A B).restrictScalars ℤ).rTensor _ v) =
      algebraMap A B (numericalIntersectionNumberBaseChange x hi hC A v) :=
  Module.Dual.baseChange_rTensor _ v

/-- The real intersection number of the image of a rational numerical class is its rational
intersection number. -/
@[simp]
theorem numericalIntersectionNumberBaseChange_ratToRealNumericalClasses
    (v : RatNumericalClasses k x) :
    numericalIntersectionNumberBaseChange x hi hC ℝ (ratToRealNumericalClasses k x v) =
      numericalIntersectionNumberBaseChange x hi hC ℚ v := by
  rw [ratToRealNumericalClasses, AlgebraTensorModule.coe_rTensor,
    numericalIntersectionNumberBaseChange_rTensor, eq_ratCast]

variable (k) in
/-- *The degree pairing of $`N^1(X/k)_{\mathbb{Q}}` with curves is nondegenerate*: a rational
numerical class with zero degree on every integral closed curve of {lean}`X` is zero. -/
theorem eq_zero_of_forall_numericalIntersectionNumberBaseChange_eq_zero
    (v : RatNumericalClasses k x)
    (h : ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] (i : C ⟶ X)
      [IsClosedImmersion i] (hi : C ↘ Spec (.of k) = i ≫ x) (hC : topologicalKrullDim C = 1),
        numericalIntersectionNumberBaseChange x hi hC ℚ v = 0) :
    v = 0 := by
  refine TauCeti.Module.Dual.eq_zero_of_forall_baseChange_eq_zero
    (Φ := {φ | ∃ (C : Scheme.{u}) (_ : IsIntegral C) (_ : C.Over (Spec (.of k))) (i : C ⟶ X)
      (_ : IsClosedImmersion i) (hi : C ↘ Spec (.of k) = i ≫ x)
      (hC : topologicalKrullDim C = 1),
        φ = (numericalIntersectionNumberHom k hi hC).toIntLinearMap})
    (fun α hα ↦ Additive.toMul.injective ?_) ?_
  · refine eq_of_forall_numericalIntersectionNumber_eq k x fun C _ _ i _ hi hC ↦ ?_
    simpa using hα _ ⟨C, _, _, i, _, hi, hC, rfl⟩
  · rintro φ ⟨C, _, _, i, _, hi, hC, rfl⟩
    exact h C i hi hC

variable (k) in
/-- The map $`\operatorname{Pic}(X) \otimes \mathbb{Q} \longrightarrow N^1(X/k)_{\mathbb{Q}}`
induced by the class map $`\operatorname{Pic}(X) \longrightarrow \operatorname{Num}(X/k)`. -/
def picToRatNumericalClasses :
    ℚ ⊗[ℤ] Additive (LineBundleClass X) →ₗ[ℚ] RatNumericalClasses k x :=
  LinearMap.baseChange ℚ
    (QuotientGroup.mk' (numericallyTrivialClasses k x)).toAdditive.toIntLinearMap

/-- The map $`\operatorname{Pic}(X) \otimes \mathbb{Q} \longrightarrow N^1(X/k)_{\mathbb{Q}}` sends
$`q \otimes a` to $`q \otimes [a]`. -/
@[simp]
theorem picToRatNumericalClasses_tmul (q : ℚ) (a : Additive (LineBundleClass X)) :
    picToRatNumericalClasses k x (q ⊗ₜ a) =
      q ⊗ₜ Additive.ofMul (a.toMul : LineBundleClass X ⧸ numericallyTrivialClasses k x) :=
  (rfl)

variable (k) in
/-- The map $`\operatorname{Pic}(X) \otimes \mathbb{Q} \longrightarrow N^1(X/k)_{\mathbb{Q}}` is
surjective. -/
theorem picToRatNumericalClasses_surjective :
    Function.Surjective (picToRatNumericalClasses k x) :=
  LinearMap.baseChange_surjective ℚ <|
    MonoidHom.toAdditive_surjective_iff.2 (QuotientGroup.mk'_surjective _)

/-- The intersection number $`\operatorname{Pic}(X) \otimes \mathbb{Q} \longrightarrow \mathbb{Q}`
with an integral closed curve $`C \subseteq X`: the $`\mathbb{Q}`-linear degree pairing of
$`\operatorname{Pic}(X) \otimes \mathbb{Q}` with {lean}`C`. -/
def picRatIntersectionNumber : ℚ ⊗[ℤ] Additive (LineBundleClass X) →ₗ[ℚ] ℚ :=
  numericalIntersectionNumberBaseChange x hi hC ℚ ∘ₗ picToRatNumericalClasses k x

/-- The rational intersection number of a class of $`\operatorname{Pic}(X) \otimes \mathbb{Q}` with
{lean}`C` is the intersection number of its image in $`N^1(X/k)_{\mathbb{Q}}`. -/
theorem picRatIntersectionNumber_apply (v : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    picRatIntersectionNumber x hi hC v =
      numericalIntersectionNumberBaseChange x hi hC ℚ (picToRatNumericalClasses k x v) :=
  (rfl)

/-- The rational intersection number of $`q \otimes a` with {lean}`C` is $`q \cdot (a \cdot C)`. -/
@[simp]
theorem picRatIntersectionNumber_tmul (q : ℚ) (a : Additive (LineBundleClass X)) :
    picRatIntersectionNumber x hi hC (q ⊗ₜ a) = q * intersectionNumber k i a.toMul := by
  simp [picRatIntersectionNumber]

variable (k) in
/-- The subspace of $`\operatorname{Pic}(X) \otimes \mathbb{Q}` of $`\mathbb{Q}`-numerically trivial
classes, those with zero degree on every integral closed curve of {lean}`X`: the kernel of the
$`\mathbb{Q}`-linear degree pairing with curves. -/
def ratNumericallyTrivialClasses : Submodule ℚ (ℚ ⊗[ℤ] Additive (LineBundleClass X)) where
  carrier := {v | ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] (i : C ⟶ X)
      [IsClosedImmersion i] (hi : C ↘ Spec (.of k) = i ≫ x) (hC : topologicalKrullDim C = 1),
        picRatIntersectionNumber x hi hC v = 0}
  add_mem' ha hb C _ _ i _ hi hC := by simp [ha C i hi hC, hb C i hi hC]
  zero_mem' _ _ _ _ _ _ _ := map_zero _
  smul_mem' c v hv C _ _ i _ hi hC := by simp [hv C i hi hC]

/-- A class of $`\operatorname{Pic}(X) \otimes \mathbb{Q}` is $`\mathbb{Q}`-numerically trivial iff
it has zero degree on every integral closed curve of {lean}`X`. -/
@[simp]
theorem mem_ratNumericallyTrivialClasses {v : ℚ ⊗[ℤ] Additive (LineBundleClass X)} :
    v ∈ ratNumericallyTrivialClasses k x ↔
      ∀ (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of k))] (i : C ⟶ X)
        [IsClosedImmersion i] (hi : C ↘ Spec (.of k) = i ≫ x) (hC : topologicalKrullDim C = 1),
          picRatIntersectionNumber x hi hC v = 0 :=
  Iff.rfl

variable (k) in
/-- *The kernel of $`\operatorname{Pic}(X) \otimes \mathbb{Q} \longrightarrow N^1(X/k)_{\mathbb{Q}}`
is the kernel of the degree pairing*: a class of $`\operatorname{Pic}(X) \otimes \mathbb{Q}`
vanishes in $`N^1(X/k)_{\mathbb{Q}}` iff it has zero degree on every integral closed curve. -/
theorem ker_picToRatNumericalClasses :
    LinearMap.ker (picToRatNumericalClasses k x) = ratNumericallyTrivialClasses k x := by
  ext v
  rw [mem_ratNumericallyTrivialClasses]
  refine ⟨fun hv C _ _ i _ hi hC ↦ ?_, fun hv ↦
    eq_zero_of_forall_numericalIntersectionNumberBaseChange_eq_zero k x _ hv⟩
  rw [LinearMap.mem_ker] at hv
  rw [picRatIntersectionNumber_apply, hv, map_zero]

variable (k) in
/-- *$`N^1(X/k)_{\mathbb{Q}}` is $`\operatorname{Pic}(X) \otimes \mathbb{Q}` modulo numerical
equivalence*: the class map induces an isomorphism from $`\operatorname{Pic}(X) \otimes \mathbb{Q}`
modulo the kernel of the $`\mathbb{Q}`-linear degree pairing with curves onto
$`N^1(X/k)_{\mathbb{Q}} = \operatorname{Num}(X/k) \otimes \mathbb{Q}`. -/
def picQuotientRatNumericallyTrivialEquiv :
    ((ℚ ⊗[ℤ] Additive (LineBundleClass X)) ⧸ ratNumericallyTrivialClasses k x) ≃ₗ[ℚ]
      RatNumericalClasses k x :=
  (Submodule.quotEquivOfEq _ _ (ker_picToRatNumericalClasses k x).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (picToRatNumericalClasses_surjective k x))

/-- The isomorphism
$`(\operatorname{Pic}(X) \otimes \mathbb{Q})/\equiv \simeq N^1(X/k)_{\mathbb{Q}}` sends the class of
{lean}`v` to its image under the class map. -/
@[simp]
theorem picQuotientRatNumericallyTrivialEquiv_mk (v : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    picQuotientRatNumericallyTrivialEquiv k x (Submodule.Quotient.mk v) =
      picToRatNumericalClasses k x v := by
  simp [picQuotientRatNumericallyTrivialEquiv, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end Absolute

section Relative

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]

/-- The rational numerical space
$`N^1(X/S)_{\mathbb{Q}} = \mathbb{Q} \otimes \operatorname{Num}(X/S)` of a morphism
$`f : X \longrightarrow S`. -/
abbrev RelRatNumericalClasses :=
  ℚ ⊗[ℤ] Additive (LineBundleClass X ⧸ relNumericallyTrivialClasses f)

/-- The real numerical space $`N^1(X/S)_{\mathbb{R}} = \mathbb{R} \otimes \operatorname{Num}(X/S)`
of a morphism $`f : X \longrightarrow S`. -/
abbrev RelRealNumericalClasses :=
  ℝ ⊗[ℤ] Additive (LineBundleClass X ⧸ relNumericallyTrivialClasses f)

/-- The map $`\operatorname{Num}(X/S) \longrightarrow N^1(X/S)_{\mathbb{Q}}`,
$`\alpha \mapsto 1 \otimes \alpha`. -/
def toRelRatNumericalClasses :
    Additive (LineBundleClass X ⧸ relNumericallyTrivialClasses f) →ₗ[ℤ]
      RelRatNumericalClasses f :=
  TensorProduct.mk ℤ ℚ _ 1

/-- The map $`\operatorname{Num}(X/S) \longrightarrow N^1(X/S)_{\mathbb{Q}}` sends {lean}`α` to
$`1 \otimes \alpha`. -/
@[simp]
theorem toRelRatNumericalClasses_apply
    (α : Additive (LineBundleClass X ⧸ relNumericallyTrivialClasses f)) :
    toRelRatNumericalClasses f α = (1 : ℚ) ⊗ₜ α :=
  (rfl)

/-- The map $`N^1(X/S)_{\mathbb{Q}} \longrightarrow N^1(X/S)_{\mathbb{R}}`, base change of the
inclusion $`\mathbb{Q} \longrightarrow \mathbb{R}`. -/
def ratToRealRelNumericalClasses : RelRatNumericalClasses f →ₗ[ℚ] RelRealNumericalClasses f :=
  AlgebraTensorModule.rTensor ℤ _ (Algebra.linearMap ℚ ℝ)

/-- The map $`N^1(X/S)_{\mathbb{Q}} \longrightarrow N^1(X/S)_{\mathbb{R}}` sends $`q \otimes \alpha`
to $`q \otimes \alpha`. -/
@[simp]
theorem ratToRealRelNumericalClasses_tmul (q : ℚ)
    (α : Additive (LineBundleClass X ⧸ relNumericallyTrivialClasses f)) :
    ratToRealRelNumericalClasses f (q ⊗ₜ α) = (q : ℝ) ⊗ₜ α := by
  simp [ratToRealRelNumericalClasses]

/-- *$`\operatorname{Num}(X/S)` embeds in $`N^1(X/S)_{\mathbb{Q}}`*, since
$`\operatorname{Num}(X/S)` is torsion-free, hence flat over $`\mathbb{Z}`. -/
theorem toRelRatNumericalClasses_injective :
    Function.Injective (toRelRatNumericalClasses f) :=
  Module.Flat.tensorProduct_mk_injective ℤ _ ℚ

/-- *$`N^1(X/S)_{\mathbb{Q}}` embeds in $`N^1(X/S)_{\mathbb{R}}`*, since $`\operatorname{Num}(X/S)`
is flat over $`\mathbb{Z}`. -/
theorem ratToRealRelNumericalClasses_injective :
    Function.Injective (ratToRealRelNumericalClasses f) := by
  rw [ratToRealRelNumericalClasses, AlgebraTensorModule.coe_rTensor]
  exact Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap ℚ ℝ).injective

variable {f} {s : S} {C : Scheme.{u}} [IsIntegral C] [C.Over (Spec (.of (S.residueField s)))]
  {i : C ⟶ f.fiber s} [IsClosedImmersion i]
  (hi : C ↘ Spec (.of (S.residueField s)) = i ≫ f.fiberToSpecResidueField s)
  (hC : topologicalKrullDim C = 1)

/-- The relative intersection number $`A \otimes \operatorname{Num}(X/S) \longrightarrow A` with an
integral curve in a fibre, for a commutative ring {lean}`A`: for $`A = \mathbb{Q}` and
$`A = \mathbb{R}` the degree pairing of $`N^1(X/S)_{\mathbb{Q}}` and $`N^1(X/S)_{\mathbb{R}}` with
curves in fibres. -/
def relNumericalIntersectionNumberBaseChange (A : Type*) [CommRing A] :
    A ⊗[ℤ] Additive (LineBundleClass X ⧸ relNumericallyTrivialClasses f) →ₗ[A] A :=
  Module.Dual.baseChange A (relNumericalIntersectionNumberHom hi hC).toIntLinearMap

/-- The base-changed relative intersection number of $`a \otimes \alpha` is
$`a \cdot (\alpha \cdot C)`. -/
@[simp]
theorem relNumericalIntersectionNumberBaseChange_tmul {A : Type*} [CommRing A] (a : A)
    (α : Additive (LineBundleClass X ⧸ relNumericallyTrivialClasses f)) :
    relNumericalIntersectionNumberBaseChange hi hC A (a ⊗ₜ α) =
      a * relNumericalIntersectionNumberHom hi hC α := by
  simp [relNumericalIntersectionNumberBaseChange, zsmul_eq_mul, mul_comm]

/-- The base-changed relative intersection number is compatible with a change of coefficients
$`A \longrightarrow B`. -/
@[simp]
theorem relNumericalIntersectionNumberBaseChange_rTensor {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (v : A ⊗[ℤ] Additive (LineBundleClass X ⧸ relNumericallyTrivialClasses f)) :
    relNumericalIntersectionNumberBaseChange hi hC B
        (((Algebra.linearMap A B).restrictScalars ℤ).rTensor _ v) =
      algebraMap A B (relNumericalIntersectionNumberBaseChange hi hC A v) :=
  Module.Dual.baseChange_rTensor _ v

/-- The real relative intersection number of the image of a rational relative numerical class is
its rational relative intersection number. -/
@[simp]
theorem relNumericalIntersectionNumberBaseChange_ratToRealRelNumericalClasses
    (v : RelRatNumericalClasses f) :
    relNumericalIntersectionNumberBaseChange hi hC ℝ (ratToRealRelNumericalClasses f v) =
      relNumericalIntersectionNumberBaseChange hi hC ℚ v := by
  rw [ratToRealRelNumericalClasses, AlgebraTensorModule.coe_rTensor,
    relNumericalIntersectionNumberBaseChange_rTensor, eq_ratCast]

variable (f) in
/-- *The degree pairing of $`N^1(X/S)_{\mathbb{Q}}` with curves in fibres is nondegenerate*: a
rational numerical class with zero degree on every integral curve in every fibre of {lean}`f` is
zero. -/
theorem eq_zero_of_forall_relNumericalIntersectionNumberBaseChange_eq_zero
    (v : RelRatNumericalClasses f)
    (h : ∀ (s : S) (C : Scheme.{u}) [IsIntegral C] [C.Over (Spec (.of (S.residueField s)))]
      (i : C ⟶ f.fiber s) [IsClosedImmersion i]
      (hi : C ↘ Spec (.of (S.residueField s)) = i ≫ f.fiberToSpecResidueField s)
      (hC : topologicalKrullDim C = 1), relNumericalIntersectionNumberBaseChange hi hC ℚ v = 0) :
    v = 0 := by
  refine TauCeti.Module.Dual.eq_zero_of_forall_baseChange_eq_zero
    (Φ := {φ | ∃ (s : S) (C : Scheme.{u}) (_ : IsIntegral C)
      (_ : C.Over (Spec (.of (S.residueField s)))) (i : C ⟶ f.fiber s) (_ : IsClosedImmersion i)
      (hi : C ↘ Spec (.of (S.residueField s)) = i ≫ f.fiberToSpecResidueField s)
      (hC : topologicalKrullDim C = 1),
        φ = (relNumericalIntersectionNumberHom hi hC).toIntLinearMap})
    (fun α hα ↦ Additive.toMul.injective ?_) ?_
  · refine numericalFiberRestriction_injective f (funext fun s ↦ ?_)
    refine eq_of_forall_numericalIntersectionNumber_eq _ _ fun C _ _ i _ hi hC ↦ ?_
    simpa using hα _ ⟨s, C, _, _, i, _, hi, hC, rfl⟩
  · rintro φ ⟨s, C, _, _, i, _, hi, hC, rfl⟩
    exact h s C i hi hC

variable (f) in
/-- The map $`\operatorname{Pic}(X) \otimes \mathbb{Q} \longrightarrow N^1(X/S)_{\mathbb{Q}}`
induced by the class map $`\operatorname{Pic}(X) \longrightarrow \operatorname{Num}(X/S)`. -/
def picToRelRatNumericalClasses :
    ℚ ⊗[ℤ] Additive (LineBundleClass X) →ₗ[ℚ] RelRatNumericalClasses f :=
  LinearMap.baseChange ℚ
    (QuotientGroup.mk' (relNumericallyTrivialClasses f)).toAdditive.toIntLinearMap

/-- The map $`\operatorname{Pic}(X) \otimes \mathbb{Q} \longrightarrow N^1(X/S)_{\mathbb{Q}}` sends
$`q \otimes a` to $`q \otimes [a]`. -/
@[simp]
theorem picToRelRatNumericalClasses_tmul (q : ℚ) (a : Additive (LineBundleClass X)) :
    picToRelRatNumericalClasses f (q ⊗ₜ a) =
      q ⊗ₜ Additive.ofMul (a.toMul : LineBundleClass X ⧸ relNumericallyTrivialClasses f) :=
  (rfl)

variable (f) in
/-- The map $`\operatorname{Pic}(X) \otimes \mathbb{Q} \longrightarrow N^1(X/S)_{\mathbb{Q}}` is
surjective. -/
theorem picToRelRatNumericalClasses_surjective :
    Function.Surjective (picToRelRatNumericalClasses f) :=
  LinearMap.baseChange_surjective ℚ <|
    MonoidHom.toAdditive_surjective_iff.2 (QuotientGroup.mk'_surjective _)

/-- The relative intersection number
$`\operatorname{Pic}(X) \otimes \mathbb{Q} \longrightarrow \mathbb{Q}` with an integral curve
{lean}`C` in a fibre of {lean}`f`: the $`\mathbb{Q}`-linear degree pairing of
$`\operatorname{Pic}(X) \otimes \mathbb{Q}` with {lean}`C`. -/
def picRatRelIntersectionNumber : ℚ ⊗[ℤ] Additive (LineBundleClass X) →ₗ[ℚ] ℚ :=
  relNumericalIntersectionNumberBaseChange hi hC ℚ ∘ₗ picToRelRatNumericalClasses f

/-- The rational relative intersection number of a class of
$`\operatorname{Pic}(X) \otimes \mathbb{Q}` with {lean}`C` is the relative intersection number of
its image in $`N^1(X/S)_{\mathbb{Q}}`. -/
theorem picRatRelIntersectionNumber_apply (v : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    picRatRelIntersectionNumber hi hC v =
      relNumericalIntersectionNumberBaseChange hi hC ℚ (picToRelRatNumericalClasses f v) :=
  (rfl)

/-- The rational relative intersection number of $`q \otimes a` with {lean}`C` is {lean}`q` times
the degree on {lean}`C` of the pullback of {lean}`a` to the fibre. -/
@[simp]
theorem picRatRelIntersectionNumber_tmul (q : ℚ) (a : Additive (LineBundleClass X)) :
    picRatRelIntersectionNumber hi hC (q ⊗ₜ a) =
      q * intersectionNumber (S.residueField s) i (pullback (f.fiberι s) a.toMul) := by
  simp [picRatRelIntersectionNumber]

variable (f) in
/-- The subspace of $`\operatorname{Pic}(X) \otimes \mathbb{Q}` of classes that are
$`\mathbb{Q}`-numerically trivial relative to {lean}`f`, those with zero degree on every integral
curve in every fibre: the kernel of the $`\mathbb{Q}`-linear degree pairing with curves in fibres.
-/
def relRatNumericallyTrivialClasses : Submodule ℚ (ℚ ⊗[ℤ] Additive (LineBundleClass X)) where
  carrier := {v | ∀ (s : S) (C : Scheme.{u}) [IsIntegral C]
      [C.Over (Spec (.of (S.residueField s)))] (i : C ⟶ f.fiber s) [IsClosedImmersion i]
      (hi : C ↘ Spec (.of (S.residueField s)) = i ≫ f.fiberToSpecResidueField s)
      (hC : topologicalKrullDim C = 1), picRatRelIntersectionNumber hi hC v = 0}
  add_mem' ha hb s C _ _ i _ hi hC := by simp [ha s C i hi hC, hb s C i hi hC]
  zero_mem' _ _ _ _ _ _ _ _ := map_zero _
  smul_mem' c v hv s C _ _ i _ hi hC := by simp [hv s C i hi hC]

/-- A class of $`\operatorname{Pic}(X) \otimes \mathbb{Q}` is $`\mathbb{Q}`-numerically trivial
relative to {lean}`f` iff it has zero degree on every integral curve in every fibre of {lean}`f`. -/
@[simp]
theorem mem_relRatNumericallyTrivialClasses {v : ℚ ⊗[ℤ] Additive (LineBundleClass X)} :
    v ∈ relRatNumericallyTrivialClasses f ↔
      ∀ (s : S) (C : Scheme.{u}) [IsIntegral C]
        [C.Over (Spec (.of (S.residueField s)))] (i : C ⟶ f.fiber s) [IsClosedImmersion i]
        (hi : C ↘ Spec (.of (S.residueField s)) = i ≫ f.fiberToSpecResidueField s)
        (hC : topologicalKrullDim C = 1), picRatRelIntersectionNumber hi hC v = 0 :=
  Iff.rfl

variable (f) in
/-- *The kernel of $`\operatorname{Pic}(X) \otimes \mathbb{Q} \longrightarrow N^1(X/S)_{\mathbb{Q}}`
is the kernel of the degree pairing*: a class of $`\operatorname{Pic}(X) \otimes \mathbb{Q}`
vanishes in $`N^1(X/S)_{\mathbb{Q}}` iff it has zero degree on every integral curve in every fibre
of {lean}`f`. -/
theorem ker_picToRelRatNumericalClasses :
    LinearMap.ker (picToRelRatNumericalClasses f) = relRatNumericallyTrivialClasses f := by
  ext v
  rw [mem_relRatNumericallyTrivialClasses]
  refine ⟨fun hv s C _ _ i _ hi hC ↦ ?_, fun hv ↦
    eq_zero_of_forall_relNumericalIntersectionNumberBaseChange_eq_zero f _ hv⟩
  rw [LinearMap.mem_ker] at hv
  rw [picRatRelIntersectionNumber_apply, hv, map_zero]

variable (f) in
/-- *$`N^1(X/S)_{\mathbb{Q}}` is $`\operatorname{Pic}(X) \otimes \mathbb{Q}` modulo numerical
equivalence*: the class map induces an isomorphism from $`\operatorname{Pic}(X) \otimes \mathbb{Q}`
modulo the kernel of the $`\mathbb{Q}`-linear degree pairing with curves in fibres onto
$`N^1(X/S)_{\mathbb{Q}} = \operatorname{Num}(X/S) \otimes \mathbb{Q}`. -/
def picQuotientRelRatNumericallyTrivialEquiv :
    ((ℚ ⊗[ℤ] Additive (LineBundleClass X)) ⧸ relRatNumericallyTrivialClasses f) ≃ₗ[ℚ]
      RelRatNumericalClasses f :=
  (Submodule.quotEquivOfEq _ _ (ker_picToRelRatNumericalClasses f).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (picToRelRatNumericalClasses_surjective f))

/-- The isomorphism
$`(\operatorname{Pic}(X) \otimes \mathbb{Q})/{\equiv_f} \simeq N^1(X/S)_{\mathbb{Q}}` sends the
class of {lean}`v` to its image under the class map. -/
@[simp]
theorem picQuotientRelRatNumericallyTrivialEquiv_mk (v : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    picQuotientRelRatNumericallyTrivialEquiv f (Submodule.Quotient.mk v) =
      picToRelRatNumericalClasses f v := by
  simp [picQuotientRelRatNumericallyTrivialEquiv, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end Relative

end TauCeti.AlgebraicGeometry.LineBundleClass
