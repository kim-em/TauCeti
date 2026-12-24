/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.Algebra.Ring.CayleyChart
public import TauCeti.LinearAlgebra.Complex.LinearPart
public import TauCeti.LinearAlgebra.Determinant.Prod

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.BilinearForm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Almost complex structures and compatible symplectic forms

This file records almost complex structures on real modules, symplectic bilinear forms, and the
standard tameness and compatibility predicates between them.

These are the fiberwise definitions used before introducing smooth bundles, almost complex
manifolds, and $`J`-holomorphic maps. The smooth manifold layer should reuse these predicates
on tangent fibers rather than restating the linear algebra.

## Main declarations

* {forward}`TauCeti.AlmostComplexStructure`: a real-linear endomorphism $`J` with $`J^2 = -1`.
* {forward}`TauCeti.AlmostComplexStructure.ofLinearMap`: bundle a real-linear map satisfying
  $`T(T(v)) = -v` for all $`v` as an almost complex structure.
* {forward}`TauCeti.IsComplexLinearMap`: a real-linear map intertwining two almost complex
  structures.
* {forward}`TauCeti.SymplecticForm`: an alternating, nondegenerate real bilinear form.
* {forward}`TauCeti.SymplecticForm.apply_smul_add_smul`: evaluation of a symplectic form on the
  plane spanned by two vectors, {forward}`TauCeti.SymplecticForm.apply_smul_add_smul_det`: its
  coefficient for the images of the coordinate directions under a linear map of
  $`\mathbb{R} \times \mathbb{R}` is the determinant, and
  {forward}`TauCeti.SymplecticForm.exists_apply_eq_one`: existence of a hyperbolic partner for every
  nonzero vector.
* {forward}`TauCeti.SymplecticForm.Tames`: the positivity condition $`0 < \omega(v, J v)` for
  $`v \ne 0`.
* {forward}`TauCeti.SymplecticForm.ofTames`: an alternating form $`B` with $`B(v, J v) > 0` for
  every nonzero $`v` is a symplectic form, which tames $`J`
  ({forward}`TauCeti.SymplecticForm.tames_ofTames`).
* {forward}`TauCeti.SymplecticForm.Compatible`: $`J`-invariance plus positivity of
  $`\omega(\cdot, J \cdot)`.
* {forward}`TauCeti.SymplecticForm.exists_tames_not_compatible`: a tame pair on $`\mathbb{R}^4`
  which is not compatible, so taming is strictly weaker than compatibility.
* {forward}`TauCeti.AlmostComplexStructure.product`: the standard almost complex structure on
  $`V \times V`, sending $`(x, y)` to $`(-y, x)`.
* {forward}`TauCeti.cayleyFormula`: the Cayley coordinate expression $`-(1 + A B)(1 - A B)^{-1}` in
  any ring, and {forward}`TauCeti.AlmostComplexStructure.cayley`: the Cayley transform
  $`-(1 + J_0 J)(1 - J_0 J)^{-1}` of $`J` relative to $`J_0`, which is this expression on
  endomorphisms.
* {forward}`TauCeti.AlmostComplexStructure.bilinForm_apply_left_eq_neg_apply_right` and
  {forward}`TauCeti.AlmostComplexStructure.bilinForm_apply_apply_self_eq_zero`: a bilinear form
  preserved by $`J` satisfies $`g(J v, w) = -g(v, J w)`, and $`g(v, J v) = 0` when it is symmetric.
* {forward}`TauCeti.AlmostComplexStructure.bilinForm_apply_left_symm`: an alternating form $`B`
  preserved by $`J` satisfies $`B(J v, w) = B(J w, v)`.
* {forward}`TauCeti.AlmostComplexStructure.restrict`: the restriction of $`J` to a $`J`-invariant
  subspace.
* {forward}`TauCeti.AlmostComplexStructure.restrictEigenspace`: the restriction of $`J` to an
  eigenspace of an endomorphism commuting with it.
* {forward}`TauCeti.AlmostComplexStructure.ofEigenspace`: the almost complex structure on an
  eigenspace of an endomorphism induced by a commuting endomorphism squaring to $`-1` there.
* {forward}`TauCeti.AlmostComplexStructure.involutive_comp_of_commute`: the composite
  $`\sigma = J K` of commuting almost complex structures is an involution, and on its $`-1`- and
  $`1`-eigenspaces $`K = J` and $`K = -J`
  ({forward}`TauCeti.AlmostComplexStructure.restrictEigenspace_neg_one_eq_of_commute`,
  {forward}`TauCeti.AlmostComplexStructure.restrictEigenspace_one_eq_neg_of_commute`). A map complex
  linear for two pairs of structures intertwines their composites
  ({forward}`TauCeti.IsComplexLinearMap.comp_eq_comp_of_isComplexLinearMap`).
* {forward}`TauCeti.IsComplexLinearMap.restrict`: a complex-linear map preserving a $`J`-invariant
  subspace restricts to a complex-linear map of the restricted structure.
* {forward}`TauCeti.isComplexLinearMap_comp_iff_of_surjective`: along a complex-linear surjection
  $`F`, $`G \circ F` is complex-linear exactly when $`G` is.
* {forward}`TauCeti.IsComplexLinearMap.apply_apply_eq_of_apply_eq`: a complex-linear map acting on
  $`v` by $`a + b i` acts on $`J v` by the same number.
* {forward}`TauCeti.SymplecticForm.sq_add_sq_eq_one_of_apply_eq`: complex-linear symplectic maps
  rotate their complex eigenlines by complex numbers of modulus one.
* {forward}`TauCeti.SymplecticForm.Invariant.apply_add_apply_eq_zero`: invariance of $`\omega` under
  $`J` in the form $`\omega(J v, w) + \omega(v, J w) = 0`, which is linear in $`J`, and
  {forward}`TauCeti.SymplecticForm.Invariant.apply_apply_eq_neg`:
  $`\omega(J v, w) = -\omega(v, J w)`.
* {forward}`TauCeti.AlmostComplexStructure.tangentSpace` of $`J`: the tangent condition
  $`Y J + J Y = 0` for variations $`Y` of $`J`, and
  {forward_lean}`TauCeti.SymplecticForm.compatibleTangentSpace ω J`: the variations that are
  moreover skew-adjoint for $`\omega`. Among variations anticommuting with $`J`, skew-adjointness
  for $`\omega` is self-adjointness for $`\omega(\cdot, J \cdot)`
  ({forward}`TauCeti.SymplecticForm.mem_compatibleTangentSpace_iff_isSelfAdjoint`). The variations
  of $`J` are its complex-antilinear endomorphisms
  ({forward}`TauCeti.AlmostComplexStructure.tangentSpace_eq_complexAntilinearMaps`). The smooth
  characterizations of these spaces as velocities of curves of tame, respectively compatible,
  structures are in {module -checked}`TauCeti.Geometry.Symplectic.Cayley.Tangent`.
* {forward}`TauCeti.AlmostComplexStructure.add_mul_mul_mem_tangentSpace` and
  {forward}`TauCeti.SymplecticForm.Invariant.add_mul_mul_mem_compatibleTangentSpace_of_skew`:
  averaging an endomorphism $`Y` with $`J Y J` gives a variation of $`J`, compatible if $`Y` is
  skew-adjoint for a $`J`-invariant $`\omega`;
  {forward}`TauCeti.AlmostComplexStructure.mul_mul_eq_of_mem_tangentSpace`: variations are fixed by
  this averaging.
* {forward}`TauCeti.AlmostComplexStructure.exists_mem_tangentSpace_apply_eq` and
  {forward}`TauCeti.SymplecticForm.Compatible.exists_mem_compatibleTangentSpace_apply_eq`:
  variations, and for a compatible $`J` compatible variations, reach every vector at every nonzero
  vector. This is the pointwise range statement for variations of the almost complex structure in
  transversality arguments (McDuff--Salamon, _J-holomorphic Curves and Symplectic Topology_, Section
  3.2); the localized version along a map is in
  {module -checked}`TauCeti.Geometry.Symplectic.AlmostComplex.Variation`.

The definitions follow the standard conventions in McDuff--Salamon,
_J-holomorphic Curves and Symplectic Topology_, Section 2.2, specialized here to the
pointwise real-linear setting.
-/

public section

namespace TauCeti

open LinearMap

variable {V W X : Type*}

section CayleyFormula

variable {R : Type*} [Ring R]

/-- The Cayley coordinate $`-(1 + A B)(1 - A B)^{-1}` of {lean}`B` relative to {lean}`A`, in any
ring. The Cayley transform {forward}`TauCeti.AlmostComplexStructure.cayley` is this expression on
linear endomorphisms. -/
noncomputable def cayleyFormula (A B : R) : R :=
  -((1 + A * B) * Ring.inverse (1 - A * B))

/-- The defining formula of the Cayley coordinate expression. -/
lemma cayleyFormula_def (A B : R) :
    cayleyFormula A B = -((1 + A * B) * Ring.inverse (1 - A * B)) := (rfl)

/-- Ring isomorphisms commute with the Cayley coordinate expression. -/
theorem map_cayleyFormula {S F : Type*} [Ring S] [EquivLike F R S] [RingEquivClass F R S]
    (f : F) (A B : R) :
    f (cayleyFormula A B) = cayleyFormula (f A) (f B) := by
  simp only [cayleyFormula_def, map_mul, map_add, map_one, map_neg, map_sub, map_ringInverse]

/-- For square roots {lean}`A`, {lean}`B` of $`-1`, the Cayley coordinate expression
$`-(1 + A B)(1 - A B)^{-1}` is the Cayley coordinate $`(A - B)(A + B)^{-1}` of
{name}`TauCeti.cayleyCoord`, the inverse of the conjugation chart {lean}`TauCeti.cayleyParam A`.
Both vanish when $`A + B`, equivalently $`1 - A B`, is not invertible. -/
theorem cayleyCoord_eq_cayleyFormula {A B : R} (hA : A * A = -1) (hB : B * B = -1) :
    cayleyCoord A B = cayleyFormula A B := by
  by_cases hu : IsUnit (A + B)
  · have hu' := (isUnit_add_iff_isUnit_one_sub_mul hA).1 hu
    rw [cayleyFormula_def, ← neg_mul, Ring.eq_mul_inverse_iff_mul_eq _ _ _ hu']
    -- `1 - A B = -A (A + B)`, and `(A + B)⁻¹ A = B (A + B)⁻¹`.
    have h : 1 - A * B = -A * (A + B) := by
      rw [neg_mul, mul_add, hA]
      noncomm_ring
    rw [h, cayleyCoord_def]
    calc (A - B) * Ring.inverse (A + B) * (-A * (A + B))
        = -((A - B) * (Ring.inverse (A + B) * A) * (A + B)) := by noncomm_ring
      _ = -((A - B) * B * (Ring.inverse (A + B) * (A + B))) := by
          rw [inverse_add_mul_eq_mul_inverse_add_of_mul_self_eq_neg_one hA hB]
          noncomm_ring
      _ = -(1 + A * B) := by
          rw [Ring.inverse_mul_cancel _ hu, mul_one, sub_mul, hB]
          noncomm_ring
  · have hu' : ¬IsUnit (1 - A * B) := fun h ↦ hu ((isUnit_add_iff_isUnit_one_sub_mul hA).2 h)
    simp [cayleyCoord_def, cayleyFormula_def, Ring.inverse_non_unit _ hu,
      Ring.inverse_non_unit _ hu']

end CayleyFormula

/-- A pointwise almost complex structure is a real-linear endomorphism whose square is $`-1`.

This is the fiberwise object underlying an almost complex structure on a real vector bundle or
manifold. Smoothness is deliberately not bundled here: the linear algebra applies separately on each
tangent space. -/
structure AlmostComplexStructure (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The real-linear endomorphism usually denoted $`J`. -/
  toLinearMap : V →ₗ[ℝ] V
  /-- The defining identity $`J \circ J = -1`. -/
  square_neg : toLinearMap.comp toLinearMap = -LinearMap.id

namespace AlmostComplexStructure

variable [AddCommGroup V] [Module ℝ V]

/-- The underlying linear map determines an almost complex structure: the only data is the
endomorphism, the defining identity being a proposition. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : AlmostComplexStructure V → (V →ₗ[ℝ] V)) := by
  rintro ⟨L, hL⟩ ⟨L', hL'⟩ h
  subst h
  rfl

instance : CoeFun (AlmostComplexStructure V) fun _ => V → V :=
  ⟨fun J => J.toLinearMap⟩

section OfLinearMap

variable {F : Type*} [FunLike F V V] [LinearMapClass F ℝ V V]
  (T : F) (hT : ∀ v, T (T v) = -v)

/-- A real-linear endomorphism squaring to negation, viewed as an almost complex structure. -/
def ofLinearMap : AlmostComplexStructure V where
  toLinearMap := T
  square_neg := LinearMap.ext hT

/-- The underlying endomorphism of the induced almost complex structure is the given map. -/
@[simp]
theorem ofLinearMap_toLinearMap : (ofLinearMap T hT).toLinearMap = LinearMap.ofClass T :=
  (rfl)

/-- The induced almost complex structure acts by the given map. For automatic simplification,
{name}`ofLinearMap_toLinearMap` and {name}`LinearMap.coe_ofClass` already reduce this application.
-/
theorem ofLinearMap_apply (v : V) : ofLinearMap T hT v = T v :=
  (rfl)

end OfLinearMap

/-- An almost complex structure preserves addition. -/
@[simp]
lemma apply_add (J : AlmostComplexStructure V) (v w : V) :
    J (v + w) = J v + J w :=
  J.toLinearMap.map_add v w

/-- An almost complex structure preserves subtraction. -/
@[simp]
lemma apply_sub (J : AlmostComplexStructure V) (v w : V) :
    J (v - w) = J v - J w :=
  J.toLinearMap.map_sub v w

/-- An almost complex structure preserves real scalar multiplication. -/
lemma apply_smul (J : AlmostComplexStructure V) (c : ℝ) (v : V) :
    J (c • v) = c • J v :=
  J.toLinearMap.map_smul c v

/-- An almost complex structure sends zero to zero. -/
@[simp]
lemma apply_zero (J : AlmostComplexStructure V) : J 0 = 0 :=
  J.toLinearMap.map_zero

/-- Applying {lean}`J` twice gives $`-v`. -/
@[simp]
lemma apply_apply (J : AlmostComplexStructure V) (v : V) : J (J v) = -v := by
  have h := LinearMap.congr_fun J.square_neg v
  simpa using h

/-- If {lean}`J v = w`, then {lean}`J w = -v`. -/
lemma apply_eq_neg_of_apply_eq (J : AlmostComplexStructure V) {v w : V} (h : J v = w) :
    J w = -v := by
  rw [← h, apply_apply]

/-- In the endomorphism ring, an almost complex structure squares to $`-1`. -/
@[simp]
lemma toLinearMap_mul_self (J : AlmostComplexStructure V) :
    J.toLinearMap * J.toLinearMap = -1 := by
  ext v
  exact J.apply_apply v

/-- $`a + b J` inverts $`a - b J` up to the factor $`a^2 + b^2`: $`(a + b J) (a - b J) = a^2 + b^2`.
-/
lemma smul_add_smul_apply_smul_sub_smul (J : AlmostComplexStructure V) (a b : ℝ) (v : V) :
    a • (a • v - b • J v) + b • J (a • v - b • J v) = (a ^ 2 + b ^ 2) • v := by
  rw [apply_sub, apply_smul, apply_smul, apply_apply]
  module

/-- $`a - b J` is injective when $`a^2 + b^2 \ne 0`: $`a v - b J v = 0` only for $`v = 0`, since
$`(a + b J) (a - b J) = a^2 + b^2`. -/
lemma smul_sub_smul_apply_eq_zero_iff (J : AlmostComplexStructure V) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 ≠ 0) {v : V} : a • v - b • J v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hv := J.smul_add_smul_apply_smul_sub_smul a b v
  rw [h, apply_zero, smul_zero, smul_zero, add_zero] at hv
  exact (smul_eq_zero.1 hv.symm).resolve_left hab

/-- The underlying linear map of an almost complex structure is injective. -/
lemma injective (J : AlmostComplexStructure V) : Function.Injective J := by
  intro v w h
  have h' : J (J v) = J (J w) := congrArg J h
  simpa using h'

/-- An almost complex structure is injective on every subspace. This is the injectivity hypothesis
of the totally real API, such as
{name (scope := "TauCeti.LinearAlgebra.TotallyReal.Normal")}`TauCeti.IsMaximalTotallyReal.normalEquiv`.
-/
theorem injective_domRestrict (J : AlmostComplexStructure V) (L : Submodule ℝ V) :
    Function.Injective (J.toLinearMap.domRestrict L) :=
  J.injective.comp L.subtype_injective

/-- The underlying linear map of an almost complex structure is surjective. -/
lemma surjective (J : AlmostComplexStructure V) : Function.Surjective J := by
  intro v
  exact ⟨-J v, by simp⟩

/-- The linear equivalence attached to an almost complex structure.

Its inverse is $`-J`; this is often the convenient way to move bilinear-form statements across
{lean}`J`. -/
@[expose] def linearEquiv (J : AlmostComplexStructure V) : V ≃ₗ[ℝ] V where
  toLinearMap := J.toLinearMap
  invFun v := -J v
  left_inv v := by simp
  right_inv v := by simp

@[simp]
lemma linearEquiv_apply (J : AlmostComplexStructure V) (v : V) :
    J.linearEquiv v = J v := rfl

@[simp]
lemma linearEquiv_symm_apply (J : AlmostComplexStructure V) (v : V) :
    J.linearEquiv.symm v = -J v := rfl

@[simp]
lemma map_eq_zero_iff (J : AlmostComplexStructure V) {v : V} :
    J v = 0 ↔ v = 0 :=
  J.injective.eq_iff' J.toLinearMap.map_zero

lemma map_ne_zero_iff (J : AlmostComplexStructure V) {v : V} :
    J v ≠ 0 ↔ v ≠ 0 :=
  not_congr J.map_eq_zero_iff

/-- A nonzero vector {lean}`v` and its image {lean}`J v` are linearly independent, since {lean}`J`
has no real eigenvalue. -/
lemma linearIndependent_pair (J : AlmostComplexStructure V) {v : V} (hv : v ≠ 0) :
    LinearIndependent ℝ ![v, J v] := by
  refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
  -- Applying `J` to `s v + t J v = 0` gives `s J v - t v = 0`.
  have hJ : s • J v - t • v = 0 := by
    have h := congrArg J.toLinearMap hst
    rw [map_add, map_smul, map_smul] at h
    simpa [sub_eq_add_neg, add_comm] using h
  have h : (s ^ 2 + t ^ 2) • v = 0 :=
    calc (s ^ 2 + t ^ 2) • v = s • (s • v + t • J v) - t • (s • J v - t • v) := by module
      _ = 0 := by rw [hst, hJ, smul_zero, smul_zero, sub_zero]
  have hst' : s ^ 2 + t ^ 2 = 0 := (smul_eq_zero.1 h).resolve_right hv
  constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]

/-- Two almost complex structures agreeing pointwise are equal. -/
@[ext]
lemma ext {J K : AlmostComplexStructure V} (h : ∀ v, J v = K v) : J = K := by
  cases J
  cases K
  congr 1
  exact LinearMap.ext h

/-- The negation of an almost complex structure is again an almost complex structure. -/
@[expose] def neg (J : AlmostComplexStructure V) : AlmostComplexStructure V where
  toLinearMap := -J.toLinearMap
  square_neg := by
    ext v
    simp

instance : Neg (AlmostComplexStructure V) :=
  ⟨neg⟩

@[simp]
lemma neg_toLinearMap (J : AlmostComplexStructure V) :
    (-J).toLinearMap = -J.toLinearMap := rfl

@[simp]
lemma neg_apply (J : AlmostComplexStructure V) (v : V) :
    (-J) v = -J v := rfl

/-- The standard almost complex structure on $`V \times V`, sending $`(x, y)` to $`(-y, x)`. -/
@[expose] def product (V : Type*) [AddCommGroup V] [Module ℝ V] :
    AlmostComplexStructure (V × V) where
  toLinearMap :=
    { toFun := fun v => (-v.2, v.1)
      map_add' := by intro v w; ext <;> simp [add_comm]
      map_smul' := by intro c v; ext <;> simp }
  square_neg := by
    ext v <;> simp

@[simp]
lemma product_apply (v : V × V) :
    product V v = (-v.2, v.1) := rfl

/-- The *Cayley transform* of {lean}`J` relative to {lean}`J₀`. Writing $`J = J_0 A`, that is
$`A = -J_0 J`, it is $`(A - 1)(A + 1)^{-1} = -(1 + J_0 J)(1 - J_0 J)^{-1}`.

The inverse is {name}`Ring.inverse`, so the value is $`0` when $`1 - J_0 J` is not invertible. For
structures tamed by a form compatible with {lean}`J₀`, the endomorphism $`1 - J_0 J` is invertible
and the transform is a bijection onto the Cayley ball
({name (scope := "TauCeti.Geometry.Symplectic.Cayley.Basic")}`TauCeti.SymplecticForm.Compatible.cayleyEquiv`).
-/
noncomputable def cayley (J₀ J : AlmostComplexStructure V) : Module.End ℝ V :=
  cayleyFormula J₀.toLinearMap J.toLinearMap

/-- The Cayley transform is the Cayley coordinate expression of the underlying endomorphisms. -/
lemma cayley_eq_cayleyFormula (J₀ J : AlmostComplexStructure V) :
    J₀.cayley J = cayleyFormula J₀.toLinearMap J.toLinearMap := (rfl)

/-- The defining formula of the Cayley transform. -/
lemma cayley_def (J₀ J : AlmostComplexStructure V) :
    J₀.cayley J =
      -((1 + J₀.toLinearMap * J.toLinearMap) *
        Ring.inverse (1 - J₀.toLinearMap * J.toLinearMap)) := (rfl)

/-- A complex structure has Cayley transform $`0` relative to itself. -/
@[simp]
lemma cayley_self (J₀ : AlmostComplexStructure V) : J₀.cayley J₀ = 0 := by
  simp [cayley_def]

/-- A bilinear form preserved by {lean}`J` is antisymmetric under moving {lean}`J` across:
$`g(J v, w) = -g(v, J w)`. -/
theorem bilinForm_apply_left_eq_neg_apply_right (J : AlmostComplexStructure V)
    {g : LinearMap.BilinForm ℝ V} (hgJ : ∀ v w, g (J v) (J w) = g v w) (v w : V) :
    g (J v) w = -g v (J w) := by
  have h := hgJ v (J w)
  rw [apply_apply, map_neg] at h
  rw [← h, neg_neg]

/-- An alternating bilinear form preserved by {lean}`J` becomes symmetric after precomposing its
first slot with {lean}`J`: {lean}`B (J v) w = B (J w) v`. -/
theorem bilinForm_apply_left_symm (J : AlmostComplexStructure V) {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsAlt) (hBJ : ∀ v w, B (J v) (J w) = B v w) (v w : V) :
    B (J v) w = B (J w) v := by
  rw [J.bilinForm_apply_left_eq_neg_apply_right hBJ, hB.neg_eq]

/-- A symmetric bilinear form preserved by {lean}`J` pairs every vector {lean}`v` trivially with
{lean}`J v`. -/
theorem bilinForm_apply_apply_self_eq_zero (J : AlmostComplexStructure V)
    {g : LinearMap.BilinForm ℝ V} (hg : g.IsSymm) (hgJ : ∀ v w, g (J v) (J w) = g v w)
    (v : V) : g v (J v) = 0 := by
  have h := J.bilinForm_apply_left_eq_neg_apply_right hgJ v v
  rw [← hg.eq v (J v)] at h
  linarith

/-- The restriction of an almost complex structure to a subspace it preserves. -/
def restrict (J : AlmostComplexStructure V) (L : Submodule ℝ V) (hL : ∀ x ∈ L, J x ∈ L) :
    AlmostComplexStructure L where
  toLinearMap := J.toLinearMap.restrict hL
  square_neg := by
    ext x
    simp [J.apply_apply]

@[simp]
lemma coe_restrict_apply (J : AlmostComplexStructure V) (L : Submodule ℝ V)
    (hL : ∀ x ∈ L, J x ∈ L) (x : L) : (J.restrict L hL x : V) = J x :=
  (rfl)

/-- An almost complex structure {lean}`J` commuting with an endomorphism {lean}`σ` preserves the
eigenspaces of {lean}`σ`; this is its restriction to the {lean}`μ`-eigenspace. -/
def restrictEigenspace (J : AlmostComplexStructure V) {σ : Module.End ℝ V}
    (hσ : ∀ x, σ (J x) = J (σ x)) (μ : ℝ) : AlmostComplexStructure (Module.End.eigenspace σ μ) :=
  J.restrict _ fun x hx ↦ by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hσ, hx, J.apply_smul]

/-- The restriction of {lean}`J` to an eigenspace acts as {lean}`J`. -/
@[simp]
theorem coe_restrictEigenspace_apply (J : AlmostComplexStructure V) {σ : Module.End ℝ V}
    (hσ : ∀ x, σ (J x) = J (σ x)) (μ : ℝ) (x : Module.End.eigenspace σ μ) :
    (J.restrictEigenspace hσ μ x : V) = J x :=
  J.coe_restrict_apply _ _ x

/-- An endomorphism {lean}`K` commuting with an endomorphism {lean}`σ` preserves the eigenspaces of
{lean}`σ`; if {lean}`K` squares to $`-1` on the {lean}`μ`-eigenspace, its restriction there is an
almost complex structure. -/
def ofEigenspace {σ K : Module.End ℝ V} (hσ : ∀ x, σ (K x) = K (σ x)) (μ : ℝ)
    (hK : ∀ x, σ x = μ • x → K (K x) = -x) :
    AlmostComplexStructure (Module.End.eigenspace σ μ) where
  toLinearMap := K.restrict fun x hx ↦ by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hσ, hx, map_smul]
  square_neg := by
    ext x
    simpa using hK x (Module.End.mem_eigenspace_iff.1 x.property)

/-- The almost complex structure induced by {lean}`K` on an eigenspace acts as {lean}`K`. -/
@[simp]
theorem coe_ofEigenspace_apply {σ K : Module.End ℝ V} (hσ : ∀ x, σ (K x) = K (σ x)) (μ : ℝ)
    (hK : ∀ x, σ x = μ • x → K (K x) = -x) (x : Module.End.eigenspace σ μ) :
    (ofEigenspace hσ μ hK x : V) = K x :=
  (rfl)

section Commute

variable {J K : AlmostComplexStructure V} {σ : Module.End ℝ V}

/-- The composite $`\sigma = J K` of commuting almost complex structures commutes with {lean}`J`. -/
theorem apply_apply_comm_left_of_commute (hJK : ∀ x, J (K x) = K (J x))
    (hσ : ∀ x, σ x = J (K x)) (x : V) : σ (J x) = J (σ x) := by
  rw [hσ, hσ, ← hJK]

/-- The composite $`\sigma = J K` of commuting almost complex structures commutes with {lean}`K`. -/
theorem apply_apply_comm_right_of_commute (hJK : ∀ x, J (K x) = K (J x))
    (hσ : ∀ x, σ x = J (K x)) (x : V) : σ (K x) = K (σ x) := by
  rw [hσ, hσ, hJK (K x)]

/-- The composite $`\sigma = J K` of commuting almost complex structures is an involution. -/
theorem involutive_comp_of_commute (hJK : ∀ x, J (K x) = K (J x)) (hσ : ∀ x, σ x = J (K x)) :
    Function.Involutive σ := fun x ↦ by
  rw [hσ, hσ, ← hJK (K x), K.apply_apply, map_neg, map_neg, J.apply_apply, neg_neg]

/-- On the $`-1`-eigenspace of the composite $`\sigma = J K` of commuting almost complex structures,
{lean}`K` is {lean}`J`. -/
theorem restrictEigenspace_neg_one_eq_of_commute (hJK : ∀ x, J (K x) = K (J x))
    (hσ : ∀ x, σ x = J (K x)) :
    K.restrictEigenspace (apply_apply_comm_right_of_commute hJK hσ) (-1) =
      J.restrictEigenspace (apply_apply_comm_left_of_commute hJK hσ) (-1) := by
  ext x
  have hx : J (K x) = -x := by
    rw [← hσ, Module.End.mem_eigenspace_iff.1 x.property, neg_one_smul]
  have h := congrArg J hx
  rw [J.apply_apply, map_neg, neg_inj] at h
  simpa using h

/-- On the $`1`-eigenspace of the composite $`\sigma = J K` of commuting almost complex structures,
{lean}`K` is $`-J`. -/
theorem restrictEigenspace_one_eq_neg_of_commute (hJK : ∀ x, J (K x) = K (J x))
    (hσ : ∀ x, σ x = J (K x)) :
    K.restrictEigenspace (apply_apply_comm_right_of_commute hJK hσ) 1 =
      -J.restrictEigenspace (apply_apply_comm_left_of_commute hJK hσ) 1 := by
  ext x
  have hx : J (K x) = x := by
    rw [← hσ, Module.End.mem_eigenspace_iff.1 x.property, one_smul]
  have h := congrArg J hx
  rw [J.apply_apply, neg_eq_iff_eq_neg] at h
  simpa using h

end Commute

/-- The tangent condition at a complex structure {lean}`J`: the endomorphisms $`Y` with
$`Y J + J Y = 0`. Velocities of families of complex structures through {lean}`J` satisfy it
({name (scope := "TauCeti.Geometry.Symplectic.Cayley.Tangent")}`TauCeti.AlmostComplexStructure.mem_tangentSpace_of_hasFDerivAt`),
and for a tame {lean}`J` it is exactly the set of velocities of curves of tame structures
({name (scope := "TauCeti.Geometry.Symplectic.Cayley.Tangent")}`TauCeti.SymplecticForm.Tames.mem_tangentSpace_iff_exists_hasDerivAt`).
-/
def tangentSpace (J : AlmostComplexStructure V) : Submodule ℝ (Module.End ℝ V) :=
  LinearMap.ker (LinearMap.mulRight ℝ J.toLinearMap + LinearMap.mulLeft ℝ J.toLinearMap)

/-- Membership in the tangent space at {lean}`J` is anticommutation with {lean}`J`. -/
@[simp]
theorem mem_tangentSpace {J : AlmostComplexStructure V} {Y : Module.End ℝ V} :
    Y ∈ J.tangentSpace ↔ Y * J.toLinearMap + J.toLinearMap * Y = 0 := by
  simp [tangentSpace]

/-- Membership in the tangent space at {lean}`J`, pointwise: {lean}`∀ v, Y (J v) = -J (Y v)`. -/
theorem mem_tangentSpace_iff_apply {J : AlmostComplexStructure V} {Y : Module.End ℝ V} :
    Y ∈ J.tangentSpace ↔ ∀ v, Y (J v) = -J (Y v) := by
  rw [mem_tangentSpace, LinearMap.ext_iff]
  refine forall_congr' fun v => ?_
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply]
  exact add_eq_zero_iff_eq_neg

/-- The variations of {lean}`J` are its complex-antilinear endomorphisms. -/
theorem tangentSpace_eq_complexAntilinearMaps (J : AlmostComplexStructure V) :
    J.tangentSpace = complexAntilinearMaps J.toLinearMap J.toLinearMap := by
  ext Y
  rw [mem_tangentSpace_iff_apply, mem_complexAntilinearMaps]
  exact ⟨isComplexAntilinear_of_apply, IsComplexAntilinear.apply⟩

/-- Averaging an endomorphism with its conjugate by {lean}`J` gives a variation of {lean}`J`:
$`Y + J Y J` anticommutes with {lean}`J` for every {lean}`Y`. -/
theorem add_mul_mul_mem_tangentSpace (J : AlmostComplexStructure V) (Y : Module.End ℝ V) :
    Y + J.toLinearMap * Y * J.toLinearMap ∈ J.tangentSpace :=
  mem_tangentSpace_iff_apply.2 fun v => by
    simp only [LinearMap.add_apply, mul_apply_eq_comp, apply_apply, map_neg, map_add]
    abel

/-- Conjugation by {lean}`J` fixes the variations of {lean}`J`: $`J Y J = Y` when {lean}`Y`
anticommutes with {lean}`J`. Hence the average $`(Y + J Y J) / 2` is a projection onto the tangent
space. -/
@[simp]
theorem mul_mul_eq_of_mem_tangentSpace {J : AlmostComplexStructure V} {Y : Module.End ℝ V}
    (hY : Y ∈ J.tangentSpace) : J.toLinearMap * Y * J.toLinearMap = Y := by
  ext v
  simp [mem_tangentSpace_iff_apply.1 hY]

/-- *Variations of complex structures reach every vector.* For a nonzero vector {lean}`ξ` and any
vector {lean}`η`, some endomorphism anticommuting with {lean}`J` sends {lean}`ξ` to {lean}`η`. These
are the variations of tame structures
({name (scope := "TauCeti.Geometry.Symplectic.Cayley.Tangent")}`TauCeti.SymplecticForm.Tames.mem_tangentSpace_iff_exists_hasDerivAt`);
for the compatible ones see
{forward}`SymplecticForm.Compatible.exists_mem_compatibleTangentSpace_apply_eq`. -/
theorem exists_mem_tangentSpace_apply_eq (J : AlmostComplexStructure V) {ξ : V} (hξ : ξ ≠ 0)
    (η : V) : ∃ Y ∈ J.tangentSpace, Y ξ = η := by
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℝ V, g ξ ≠ 0 := by
    by_contra! h
    exact hξ ((Module.forall_dual_apply_eq_zero_iff ℝ ξ).1 h)
  -- The functional `f` below satisfies `f ξ = 1` and `f (J ξ) = 0`, so `Y = f ⊗ η + (f ∘ J) ⊗ J η`
  -- sends `ξ` to `η` and anticommutes with `J`.
  set a := g ξ
  set b := g (J ξ)
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  set f : Module.Dual ℝ V := (a ^ 2 + b ^ 2)⁻¹ • (a • g + b • g ∘ₗ J.toLinearMap)
  have hf : f ξ = 1 := by
    simp only [f, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, smul_eq_mul]
    field_simp
    ring
  have hfJ : f (J ξ) = 0 := by
    simp only [f, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, smul_eq_mul]
    rw [apply_apply, map_neg]
    ring
  refine ⟨f.smulRight η + (f ∘ₗ J.toLinearMap).smulRight (J η),
    mem_tangentSpace_iff_apply.2 fun v => ?_, ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
      apply_apply, map_neg, apply_add, apply_smul]
    module
  · simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
      hf, hfJ, one_smul, zero_smul, add_zero]

end AlmostComplexStructure

/-- If $`J^2 = -1` and {lean}`Y` anticommutes with $`J`, then $`Z = -(1/2) Y J` satisfies
$`Z J - J Z = Y`, so every tangent vector at $`J` is the commutator with $`J` of an explicit
endomorphism. -/
theorem neg_half_smul_mul_mul_sub_mul_eq {R : Type*} [Ring R] [Algebra ℝ R] {Jc Y : R}
    (hJJ : Jc * Jc = -1) (hYJ : Jc * Y = -(Y * Jc)) :
    (-(1 / 2 : ℝ) • (Y * Jc)) * Jc - Jc * (-(1 / 2 : ℝ) • (Y * Jc)) = Y := by
  have hZJ : (-(1 / 2 : ℝ) • (Y * Jc)) * Jc = (1 / 2 : ℝ) • Y := by
    simp [mul_assoc, hJJ]
  have hJZ : Jc * (-(1 / 2 : ℝ) • (Y * Jc)) = -((1 / 2 : ℝ) • Y) := by
    simp only [mul_smul_comm, ← mul_assoc, hYJ]
    simp [mul_assoc, hJJ]
  rw [hZJ, hJZ]
  module

section ComplexLinearMap

variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup W] [Module ℝ W]
variable [AddCommGroup X] [Module ℝ X]

/-- A real-linear map is complex-linear with respect to two fixed pointwise
almost complex structures if it intertwines them. -/
@[expose] def IsComplexLinearMap (J : AlmostComplexStructure V) (J' : AlmostComplexStructure W)
    (F : V →ₗ[ℝ] W) : Prop :=
  F.comp J.toLinearMap = J'.toLinearMap.comp F

/-- The bundled almost-complex predicate is the raw complex-linearity predicate applied to the
underlying endomorphisms. -/
lemma isComplexLinearMap_iff_isComplexLinear (J : AlmostComplexStructure V)
    (J' : AlmostComplexStructure W) (F : V →ₗ[ℝ] W) :
    IsComplexLinearMap J J' F ↔ IsComplexLinear J.toLinearMap J'.toLinearMap F :=
  isComplexLinear_iff.symm

/-- Rewrite complex-linearity of a real-linear map as the pointwise equation
$`F(J(v)) = J'(F(v))`. -/
lemma isComplexLinearMap_iff_apply (J : AlmostComplexStructure V)
    (J' : AlmostComplexStructure W) (F : V →ₗ[ℝ] W) :
    IsComplexLinearMap J J' F ↔ ∀ v, F (J v) = J' (F v) :=
  LinearMap.ext_iff

/-- Complex-linearity for almost complex structures is membership in the submodule of raw-linear
complex-linear maps. -/
lemma isComplexLinearMap_iff_mem_complexLinearMaps (J : AlmostComplexStructure V)
    (J' : AlmostComplexStructure W) (F : V →ₗ[ℝ] W) :
    IsComplexLinearMap J J' F ↔ F ∈ complexLinearMaps J.toLinearMap J'.toLinearMap := by
  rw [isComplexLinearMap_iff_isComplexLinear, mem_complexLinearMaps]

/-- The zero map is complex-linear for any source and target almost complex structures. -/
@[simp]
lemma isComplexLinearMap_zero (J : AlmostComplexStructure V) (J' : AlmostComplexStructure W) :
    IsComplexLinearMap J J' (0 : V →ₗ[ℝ] W) :=
  (isComplexLinearMap_iff_isComplexLinear J J' 0).mpr isComplexLinear_zero

/-- Complex-linear maps are closed under addition. -/
lemma IsComplexLinearMap.add {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W}
    {F G : V →ₗ[ℝ] W} (hF : IsComplexLinearMap J J' F)
    (hG : IsComplexLinearMap J J' G) : IsComplexLinearMap J J' (F + G) := by
  rw [isComplexLinearMap_iff_mem_complexLinearMaps] at hF hG ⊢
  exact (complexLinearMaps J.toLinearMap J'.toLinearMap).add_mem hF hG

/-- Complex-linear maps are closed under negation. -/
lemma IsComplexLinearMap.neg {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W}
    {F : V →ₗ[ℝ] W} (hF : IsComplexLinearMap J J' F) :
    IsComplexLinearMap J J' (-F) :=
  (isComplexLinearMap_iff_isComplexLinear J J' (-F)).mpr
    ((isComplexLinearMap_iff_isComplexLinear J J' F).mp hF).neg

/-- Negating a map preserves and reflects complex-linearity. -/
@[simp]
lemma isComplexLinearMap_neg_iff {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W}
    {F : V →ₗ[ℝ] W} :
    IsComplexLinearMap J J' (-F) ↔ IsComplexLinearMap J J' F :=
  ⟨fun hF => by simpa using hF.neg, fun hF => hF.neg⟩

/-- Complex-linearity is unchanged after negating both the source and target almost complex
structures. -/
lemma IsComplexLinearMap.neg_neg {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure W} {F : V →ₗ[ℝ] W} (hF : IsComplexLinearMap J J' F) :
    IsComplexLinearMap (-J) (-J') F := by
  rw [isComplexLinearMap_iff_isComplexLinear] at hF ⊢
  simpa [AlmostComplexStructure.neg_toLinearMap] using
    (IsComplexLinear.neg_neg (J := J.toLinearMap) (J' := J'.toLinearMap) (F := F) hF)

/-- If a map is complex-linear after negating both structures, then it was complex-linear before
the sign change. -/
lemma IsComplexLinearMap.of_neg_neg {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure W} {F : V →ₗ[ℝ] W}
    (hF : IsComplexLinearMap (-J) (-J') F) : IsComplexLinearMap J J' F := by
  rw [isComplexLinearMap_iff_isComplexLinear] at hF ⊢
  exact IsComplexLinear.of_neg_neg (by simpa [AlmostComplexStructure.neg_toLinearMap] using hF)

/-- Negating both almost complex structures leaves the complex-linearity condition unchanged. -/
@[simp]
lemma isComplexLinearMap_neg_neg_iff {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure W} {F : V →ₗ[ℝ] W} :
    IsComplexLinearMap (-J) (-J') F ↔ IsComplexLinearMap J J' F :=
  ⟨fun hF => hF.of_neg_neg, fun hF => hF.neg_neg⟩

/-- Complex-linear maps are closed under subtraction. -/
lemma IsComplexLinearMap.sub {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W}
    {F G : V →ₗ[ℝ] W} (hF : IsComplexLinearMap J J' F)
    (hG : IsComplexLinearMap J J' G) : IsComplexLinearMap J J' (F - G) := by
  rw [isComplexLinearMap_iff_mem_complexLinearMaps] at hF hG ⊢
  exact (complexLinearMaps J.toLinearMap J'.toLinearMap).sub_mem hF hG

/-- Complex-linear maps are closed under real scalar multiplication. -/
lemma IsComplexLinearMap.smul {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W}
    {F : V →ₗ[ℝ] W} (c : ℝ) (hF : IsComplexLinearMap J J' F) :
    IsComplexLinearMap J J' (c • F) := by
  rw [isComplexLinearMap_iff_mem_complexLinearMaps] at hF ⊢
  exact (complexLinearMaps J.toLinearMap J'.toLinearMap).smul_mem c hF

/-- The identity map is complex-linear with respect to the same almost complex structure. -/
@[simp]
lemma isComplexLinearMap_id (J : AlmostComplexStructure V) :
    IsComplexLinearMap J J (LinearMap.id : V →ₗ[ℝ] V) :=
  (isComplexLinearMap_iff_isComplexLinear J J LinearMap.id).mpr isComplexLinear_id

/-- Complex-linear maps are closed under composition. -/
lemma IsComplexLinearMap.comp {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W}
    {J'' : AlmostComplexStructure X} {F : V →ₗ[ℝ] W} {G : W →ₗ[ℝ] X}
    (hG : IsComplexLinearMap J' J'' G) (hF : IsComplexLinearMap J J' F) :
    IsComplexLinearMap J J'' (G.comp F) :=
  (isComplexLinearMap_iff_isComplexLinear J J'' (G.comp F)).mpr
    (((isComplexLinearMap_iff_isComplexLinear J' J'' G).mp hG).comp
      ((isComplexLinearMap_iff_isComplexLinear J J' F).mp hF))

/-- If $`G \circ F` is complex-linear and {lean}`F` is complex-linear and onto, then {lean}`G` is
complex-linear. -/
lemma IsComplexLinearMap.of_comp_of_surjective {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure W} {J'' : AlmostComplexStructure X} {F : V →ₗ[ℝ] W}
    {G : W →ₗ[ℝ] X} (hG : IsComplexLinearMap J J'' (G.comp F)) (hF : IsComplexLinearMap J J' F)
    (hs : Function.Surjective F) : IsComplexLinearMap J' J'' G := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun w ↦ ?_
  obtain ⟨v, rfl⟩ := hs w
  rw [← (isComplexLinearMap_iff_apply _ _ _).1 hF v]
  exact (isComplexLinearMap_iff_apply _ _ _).1 hG v

/-- Along a complex-linear surjection {lean}`F`, $`G \circ F` is complex-linear exactly when
{lean}`G` is. -/
lemma isComplexLinearMap_comp_iff_of_surjective {J : AlmostComplexStructure V}
    {J' : AlmostComplexStructure W} {J'' : AlmostComplexStructure X} {F : V →ₗ[ℝ] W}
    {G : W →ₗ[ℝ] X} (hF : IsComplexLinearMap J J' F) (hs : Function.Surjective F) :
    IsComplexLinearMap J J'' (G.comp F) ↔ IsComplexLinearMap J' J'' G :=
  ⟨fun hG ↦ hG.of_comp_of_surjective hF hs, fun hG ↦ hG.comp hF⟩

/-- The range of a complex-linear map is invariant under the target structure. -/
theorem IsComplexLinearMap.apply_mem_range
    {j : AlmostComplexStructure V} {J : AlmostComplexStructure W} {f : V →ₗ[ℝ] W}
    (hf : IsComplexLinearMap j J f) {v : W} (hv : v ∈ LinearMap.range f) :
    J v ∈ LinearMap.range f := by
  obtain ⟨u, rfl⟩ := hv
  exact ⟨j u, (isComplexLinearMap_iff_apply _ _ _).1 hf u⟩

/-- The kernel of a complex-linear map is invariant under the source structure: if {lean}`f u = 0`
then $`f(j(u)) = J(f(u)) = 0`. -/
theorem IsComplexLinearMap.apply_apply_eq_zero_of_apply_eq_zero
    {j : AlmostComplexStructure V} {J : AlmostComplexStructure W} {f : V →ₗ[ℝ] W}
    (hf : IsComplexLinearMap j J f) {u : V} (hu : f u = 0) : f (j u) = 0 := by
  rw [(isComplexLinearMap_iff_apply j J f).1 hf u, hu, J.apply_zero]

/-- The kernel of a complex-linear map is invariant under the source structure, in both directions:
{lean}`f (j u) = 0` exactly when {lean}`f u = 0`, since {lean}`f (j u) = J (f u)` and {lean}`J` is
injective. -/
theorem IsComplexLinearMap.apply_apply_eq_zero_iff
    {j : AlmostComplexStructure V} {J : AlmostComplexStructure W} {f : V →ₗ[ℝ] W}
    (hf : IsComplexLinearMap j J f) (u : V) : f (j u) = 0 ↔ f u = 0 := by
  rw [(isComplexLinearMap_iff_apply j J f).1 hf u]
  exact J.map_eq_zero_iff

/-- A complex-linear map preserving a {lean}`J`-invariant submodule restricts to a complex-linear
map of the restricted complex structure. -/
lemma IsComplexLinearMap.restrict {J : AlmostComplexStructure V} {f : V →ₗ[ℝ] V}
    (hfJ : IsComplexLinearMap J J f) {p : Submodule ℝ V} (hJp : ∀ x ∈ p, J x ∈ p)
    (hfp : ∀ x ∈ p, f x ∈ p) :
    IsComplexLinearMap (J.restrict p hJp) (J.restrict p hJp) (f.restrict hfp) :=
  (isComplexLinearMap_iff_apply _ _ _).2 fun x ↦
    Subtype.ext (by simp [(isComplexLinearMap_iff_apply _ _ _).1 hfJ])

/-- An almost complex structure is complex-linear as a map from its module to itself. -/
@[simp]
lemma AlmostComplexStructure.isComplexLinearMap_toLinearMap (J : AlmostComplexStructure V) :
    IsComplexLinearMap J J J.toLinearMap := by
  rw [isComplexLinearMap_iff_apply]
  intro v
  rfl

/-- Precomposing a complex-linear map by the source almost complex structure again gives a
complex-linear map. -/
lemma IsComplexLinearMap.comp_almostComplexStructure_toLinearMap
    {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W} {F : V →ₗ[ℝ] W}
    (hF : IsComplexLinearMap J J' F) :
    IsComplexLinearMap J J' (F.comp J.toLinearMap) :=
  hF.comp J.isComplexLinearMap_toLinearMap

/-- If precomposition by the source almost complex structure is complex-linear, then the original
map was complex-linear. -/
lemma IsComplexLinearMap.of_comp_almostComplexStructure_toLinearMap
    {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W} {F : V →ₗ[ℝ] W}
    (hF : IsComplexLinearMap J J' (F.comp J.toLinearMap)) :
    IsComplexLinearMap J J' F := by
  rw [isComplexLinearMap_iff_apply] at hF ⊢
  intro v
  have hrot : -F v = J' (F (J v)) := by
    calc
      -F v = F (-v) := (map_neg F v).symm
      _ = F (J (J v)) := by rw [J.apply_apply]
      _ = J' (F (J v)) := hF v
  have hneg : -J' (F v) = -F (J v) := by
    calc
      -J' (F v) = J' (-F v) := (map_neg J'.toLinearMap (F v)).symm
      _ = J' (J' (F (J v))) := congrArg J' hrot
      _ = -F (J v) := J'.apply_apply (F (J v))
  exact neg_injective hneg.symm

/-- Precomposition by the source almost complex structure preserves and reflects
complex-linearity. -/
@[simp]
lemma isComplexLinearMap_comp_almostComplexStructure_toLinearMap_iff
    {J : AlmostComplexStructure V} {J' : AlmostComplexStructure W} {F : V →ₗ[ℝ] W} :
    IsComplexLinearMap J J' (F.comp J.toLinearMap) ↔ IsComplexLinearMap J J' F :=
  ⟨fun hF => hF.of_comp_almostComplexStructure_toLinearMap,
    fun hF => hF.comp_almostComplexStructure_toLinearMap⟩

/-- A complex-linear map acting on {lean}`v` by the complex number $`a + b i`, that is
{lean}`f v = a • v + b • J v`, acts on {lean}`J v` by the same number:
{lean}`f (J v) = (-b) • v + a • J v`. -/
lemma IsComplexLinearMap.apply_apply_eq_of_apply_eq {J : AlmostComplexStructure V}
    {f : V →ₗ[ℝ] V} (hf : IsComplexLinearMap J J f) {v : V} {a b : ℝ}
    (h : f v = a • v + b • J v) : f (J v) = (-b) • v + a • J v := by
  rw [(isComplexLinearMap_iff_apply J J f).1 hf v, h, map_add, map_smul, map_smul,
    J.apply_apply, smul_neg, neg_smul, add_comm]

/-- A map {lean}`A` complex linear for the almost complex structures {lean}`J`, {lean}`J'` and for
{lean}`K`, {lean}`K'` intertwines the composites $`\sigma_V = J K` and $`\sigma_W = J' K'`. -/
theorem IsComplexLinearMap.comp_eq_comp_of_isComplexLinearMap {J K : AlmostComplexStructure V}
    {J' K' : AlmostComplexStructure W} {A : V →ₗ[ℝ] W} {σV : Module.End ℝ V}
    {σW : Module.End ℝ W} (hA : IsComplexLinearMap J J' A) (hAK : IsComplexLinearMap K K' A)
    (hσV : ∀ x, σV x = J (K x)) (hσW : ∀ y, σW y = J' (K' y)) : A ∘ₗ σV = σW ∘ₗ A := by
  ext x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hσV, hσW,
    (isComplexLinearMap_iff_apply _ _ _).1 hA, (isComplexLinearMap_iff_apply _ _ _).1 hAK]

end ComplexLinearMap

/-- The ordered pairing {lean}`B (F v) (F (J₀ v))` of an alternating bilinear form {lean}`B` is
unchanged when both arguments are precomposed by a source almost complex structure {lean}`J₀`:
rotating the source by {lean}`J₀` sends the pair {lean}`(v, J₀ v)` to {lean}`(J₀ v, -v)`, and
alternation leaves the pairing unchanged.

Only alternation of {lean}`B` is used, so the statement lives at the {name}`LinearMap.BilinForm`
level; the {forward}`SymplecticForm` corollary is
{forward}`SymplecticForm.symplecticForm_comp_almostComplexStructure`. -/
lemma bilinForm_comp_almostComplexStructure {U V : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V} (hB : B.IsAlt)
    (J₀ : AlmostComplexStructure U) (F : U →ₗ[ℝ] V) (v : U) :
    B ((F.comp J₀.toLinearMap) v) ((F.comp J₀.toLinearMap) (J₀ v)) = B (F v) (F (J₀ v)) := by
  have h1 : (F.comp J₀.toLinearMap) v = F (J₀ v) := rfl
  have h2 : (F.comp J₀.toLinearMap) (J₀ v) = -F v :=
    calc
      (F.comp J₀.toLinearMap) (J₀ v) = F (J₀ (J₀ v)) := rfl
      _ = F (-v) := by rw [J₀.apply_apply]
      _ = -F v := by rw [map_neg]
  rw [h1, h2]
  simpa using hB.neg_eq (F (J₀ v)) (F v)

/-- A symplectic form on a real module is an alternating, nondegenerate bilinear form.

This is the pointwise linear-algebra notion. Closedness of a differential form belongs to the
manifold layer and is not bundled here. -/
structure SymplecticForm (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The underlying real bilinear form. -/
  toBilinForm : LinearMap.BilinForm ℝ V
  /-- Symplectic forms are alternating. -/
  isAlt : toBilinForm.IsAlt
  /-- Symplectic forms are nondegenerate. -/
  nondegenerate : toBilinForm.Nondegenerate

namespace SymplecticForm

variable [AddCommGroup V] [Module ℝ V]

/-- The underlying bilinear form determines a symplectic form: the only data is the form, the
alternating and nondegeneracy conditions being propositions. -/
theorem toBilinForm_injective :
    Function.Injective (toBilinForm : SymplecticForm V → LinearMap.BilinForm ℝ V) := by
  rintro ⟨B, _, _⟩ ⟨B', _, _⟩ h
  subst h
  rfl

instance : CoeFun (SymplecticForm V) fun _ => V → V → ℝ :=
  ⟨fun ω v w => ω.toBilinForm v w⟩

/-- A symplectic form vanishes on the diagonal. -/
@[simp]
lemma self_eq_zero (ω : SymplecticForm V) (v : V) : ω v v = 0 :=
  ω.isAlt.self_eq_zero v

/-- A symplectic form is skew-symmetric in the usual additive form. -/
lemma neg_eq (ω : SymplecticForm V) (v w : V) :
    -ω v w = ω w v :=
  ω.isAlt.neg_eq v w

/-- A symplectic form is linear in its second argument; in particular it commutes with negation
there. -/
lemma apply_neg (ω : SymplecticForm V) (v w : V) : ω v (-w) = -ω v w :=
  map_neg (ω.toBilinForm v) w

/-- Bilinear expansion of {lean}`ω` on the plane spanned by a pair of vectors: only the mixed term
{lean}`ω x y` survives. -/
lemma apply_smul_add_smul (ω : SymplecticForm V) (x y : V) (a b c d : ℝ) :
    ω (a • x + b • y) (c • x + d • y) = (a * d - b * c) * ω x y :=
  ω.isAlt.apply_smul_add_smul x y a b c d

/-- The bilinear expansion {name}`SymplecticForm.apply_smul_add_smul` with coefficients the images
of the coordinate directions under a linear map {lean}`B` of the plane: the coefficient is
$`\det B`. -/
lemma apply_smul_add_smul_det (ω : SymplecticForm V) (B : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) (x y : V) :
    ω ((B (1, 0)).1 • x + (B (1, 0)).2 • y) ((B (0, 1)).1 • x + (B (0, 1)).2 • y) =
      LinearMap.det B * ω x y :=
  ω.isAlt.apply_smul_add_smul_det B x y

/-- A {lean}`J`-complex-linear map {lean}`f` preserving {lean}`ω` which sends a vector {lean}`v`
with $`\omega(v, J v) \ne 0` to {lean}`a • v + b • J v` multiplies {lean}`v` by a complex number
$`a + b i` of modulus one. -/
theorem sq_add_sq_eq_one_of_apply_eq {ω : SymplecticForm V} {J : AlmostComplexStructure V}
    {f : V →ₗ[ℝ] V} (hf : ∀ x y, ω (f x) (f y) = ω x y) (hfJ : IsComplexLinearMap J J f) {v : V}
    (hv : ω v (J v) ≠ 0) {a b : ℝ} (h : f v = a • v + b • J v) : a ^ 2 + b ^ 2 = 1 := by
  have h₁ := hf v (J v)
  rw [h, hfJ.apply_apply_eq_of_apply_eq h, ω.apply_smul_add_smul] at h₁
  have h₂ : (a ^ 2 + b ^ 2 - 1) * ω v (J v) = 0 := by linear_combination h₁
  linear_combination (mul_eq_zero.1 h₂).resolve_right hv

/-- The ordered area density {lean}`ω (F v) (F (J₀ v))` is unchanged when both arguments are
precomposed by a source almost complex structure {lean}`J₀`: rotating the source by {lean}`J₀` sends
the pair {lean}`(v, J₀ v)` to {lean}`(J₀ v, -v)`, which has the same symplectic area. This is the
{name}`SymplecticForm` corollary of {name}`bilinForm_comp_almostComplexStructure`. -/
lemma symplecticForm_comp_almostComplexStructure {U : Type*} [AddCommGroup U] [Module ℝ U]
    (ω : SymplecticForm V) (J₀ : AlmostComplexStructure U) (F : U →ₗ[ℝ] V) (v : U) :
    ω ((F.comp J₀.toLinearMap) v) ((F.comp J₀.toLinearMap) (J₀ v)) = ω (F v) (F (J₀ v)) :=
  bilinForm_comp_almostComplexStructure ω.isAlt J₀ F v

/-- A symplectic form is reflexive as an orthogonality relation. -/
lemma isRefl (ω : SymplecticForm V) : ω.toBilinForm.IsRefl :=
  ω.isAlt.isRefl

/-- Nondegeneracy can be tested on the left variable for a symplectic form. -/
lemma separatingLeft (ω : SymplecticForm V) :
    ω.toBilinForm.SeparatingLeft :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft ω.isRefl).mp ω.nondegenerate

/-- Nondegeneracy can be tested on the right variable for a symplectic form. -/
lemma separatingRight (ω : SymplecticForm V) :
    ω.toBilinForm.SeparatingRight :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingRight ω.isRefl).mp ω.nondegenerate

/-- A vector is determined by its pairings under {lean}`ω`. -/
theorem eq_of_forall_apply_eq (ω : SymplecticForm V) {x y : V} (h : ∀ w, ω x w = ω y w) :
    x = y :=
  LinearMap.ker_eq_bot.1 (LinearMap.separatingLeft_iff_ker_eq_bot.1 ω.separatingLeft)
    (LinearMap.ext h)

/-- Nondegeneracy supplies a *hyperbolic partner*: every nonzero vector {lean}`x` admits a vector
$`y` with $`\omega x y = 1`. -/
lemma exists_apply_eq_one (ω : SymplecticForm V) {x : V} (hx : x ≠ 0) : ∃ y : V, ω x y = 1 := by
  obtain ⟨y, hy⟩ : ∃ y : V, ω x y ≠ 0 := by
    by_contra hcon
    exact hx (ω.separatingLeft x fun y => not_not.1 fun hne => hcon ⟨y, hne⟩)
  exact ⟨(ω x y)⁻¹ • y, by simp [inv_mul_cancel₀ hy]⟩

/-- An additive map that is conformally symplectic with nonzero multiplier {lean}`c`, that is
$`\omega(A u, A w) = c \omega(u, w)`, is injective, since {lean}`ω` is nondegenerate. -/
theorem injective_of_map_eq_mul {F : Type*} [FunLike F V V] [AddMonoidHomClass F V V]
    (ω : SymplecticForm V) {A : F} {c : ℝ} (hc : c ≠ 0)
    (hA : ∀ u w, ω (A u) (A w) = c * ω u w) : Function.Injective A := by
  refine (injective_iff_map_eq_zero A).2 fun u hu ↦ ω.separatingLeft u fun w ↦ ?_
  have h := hA u w
  rw [hu] at h
  have h₀ : ω 0 (A w) = 0 := LinearMap.map_zero₂ _ _
  exact (mul_eq_zero.1 (h.symm.trans h₀)).resolve_left hc

/-- The bilinear form $`\omega(J \cdot, J \cdot)`. -/
@[expose] def pullback (ω : SymplecticForm V) (J : AlmostComplexStructure V) :
    LinearMap.BilinForm ℝ V :=
  ω.toBilinForm.comp J.toLinearMap J.toLinearMap

@[simp]
lemma pullback_apply (ω : SymplecticForm V) (J : AlmostComplexStructure V) (v w : V) :
    ω.pullback J v w = ω (J v) (J w) := rfl

/-- A symplectic form is {lean}`J`-invariant when $`\omega(J v, J w) = \omega(v, w)`. -/
@[expose] def Invariant (ω : SymplecticForm V) (J : AlmostComplexStructure V) : Prop :=
  ω.pullback J = ω.toBilinForm

lemma invariant_iff (ω : SymplecticForm V) (J : AlmostComplexStructure V) :
    ω.Invariant J ↔ ∀ v w, ω (J v) (J w) = ω v w :=
  LinearMap.ext_iff₂

/-- The bilinear form $`g(v, w) = \omega(v, J w)` associated to {lean}`ω` and {lean}`J`. -/
@[expose] def associatedBilinForm (ω : SymplecticForm V) (J : AlmostComplexStructure V) :
    LinearMap.BilinForm ℝ V :=
  LinearMap.BilinForm.compRight ω.toBilinForm J.toLinearMap

@[simp]
lemma associatedBilinForm_apply
    (ω : SymplecticForm V) (J : AlmostComplexStructure V) (v w : V) :
    ω.associatedBilinForm J v w = ω v (J w) := rfl

/-- The associated bilinear form is nondegenerate for every almost complex structure, since
precomposition in the second argument by {lean}`J` is invertible. -/
lemma associatedBilinForm_nondegenerate (ω : SymplecticForm V) (J : AlmostComplexStructure V) :
    (ω.associatedBilinForm J).Nondegenerate := by
  have h : ω.associatedBilinForm J = (LinearEquiv.refl ℝ V).arrowCongr
      (J.linearEquiv.symm.arrowCongr (LinearEquiv.refl ℝ ℝ)) ω.toBilinForm := by
    ext v w
    simp
  rw [h]
  exact LinearMap.Nondegenerate.congr (LinearEquiv.refl ℝ V) J.linearEquiv.symm
    ω.nondegenerate

/-- {lean}`ω` tames {lean}`J` if $`\omega(v, J v)` is positive on every nonzero vector. -/
@[expose] def Tames (ω : SymplecticForm V) (J : AlmostComplexStructure V) : Prop :=
  ∀ v, v ≠ 0 → 0 < ω v (J v)

lemma tames_iff_associated_pos (ω : SymplecticForm V) (J : AlmostComplexStructure V) :
    ω.Tames J ↔ (ω.associatedBilinForm J).toQuadraticMap.PosDef :=
  ⟨fun h v hv => by
      simpa [associatedBilinForm, LinearMap.BilinMap.toQuadraticMap_apply] using h v hv,
    fun h v hv => by
      simpa [associatedBilinForm, LinearMap.BilinMap.toQuadraticMap_apply] using h v hv⟩

section OfTames

variable {B : LinearMap.BilinForm ℝ V} {J : AlmostComplexStructure V}

/-- An alternating bilinear form {lean}`B` with $`B(v, J v) > 0` for every nonzero $`v` is
nondegenerate, hence a symplectic form; it tames {lean}`J`
({forward}`TauCeti.SymplecticForm.tames_ofTames`). -/
def ofTames (B : LinearMap.BilinForm ℝ V) (hB : B.IsAlt) (hJ : ∀ v, v ≠ 0 → 0 < B v (J v)) :
    SymplecticForm V where
  toBilinForm := B
  isAlt := hB
  nondegenerate := hB.isRefl.nondegenerate_iff_separatingLeft.mpr fun v hv ↦ by
    by_contra h
    exact (hJ v h).ne' (hv (J v))

@[simp]
theorem ofTames_toBilinForm (hB : B.IsAlt) (hJ : ∀ v, v ≠ 0 → 0 < B v (J v)) :
    (ofTames B hB hJ).toBilinForm = B :=
  (rfl)

/-- Evaluation of {name}`TauCeti.SymplecticForm.ofTames`. This is not a {tactic}`simp` lemma: the
coercion of a symplectic form to a function unfolds to {name}`toBilinForm`, so
{name}`ofTames_toBilinForm` already simplifies the left-hand side. -/
theorem ofTames_apply (hB : B.IsAlt) (hJ : ∀ v, v ≠ 0 → 0 < B v (J v)) (v w : V) :
    ofTames B hB hJ v w = B v w :=
  (rfl)

theorem tames_ofTames (hB : B.IsAlt) (hJ : ∀ v, v ≠ 0 → 0 < B v (J v)) :
    (ofTames B hB hJ).Tames J := by
  intro v hv
  simpa using hJ v hv

end OfTames

/-- {lean}`ω` is compatible with {lean}`J` if it is {lean}`J`-invariant and
$`\omega(\cdot, J \cdot)` is positive definite. -/
structure Compatible (ω : SymplecticForm V) (J : AlmostComplexStructure V) : Prop where
  /-- The form is invariant under applying {lean}`J` to both variables. -/
  invariant : ω.Invariant J
  /-- The associated quadratic form $`v \mapsto \omega(v, J v)` is positive definite. -/
  positive : (ω.associatedBilinForm J).toQuadraticMap.PosDef

/-- Compatibility is equivalently {lean}`J`-invariance plus tameness. -/
lemma compatible_iff (ω : SymplecticForm V) (J : AlmostComplexStructure V) :
    ω.Compatible J ↔ ω.Invariant J ∧ ω.Tames J :=
  ⟨fun h => ⟨h.invariant, (ω.tames_iff_associated_pos J).mpr h.positive⟩,
    fun h => ⟨h.1, (ω.tames_iff_associated_pos J).mp h.2⟩⟩

/-- Build compatibility from {lean}`J`-invariance and the named tameness predicate. -/
lemma Compatible.of_tames {ω : SymplecticForm V} {J : AlmostComplexStructure V}
    (hinvariant : ω.Invariant J) (htames : ω.Tames J) : ω.Compatible J :=
  (ω.compatible_iff J).mpr ⟨hinvariant, htames⟩

lemma Compatible.tames {ω : SymplecticForm V} {J : AlmostComplexStructure V}
    (h : ω.Compatible J) : ω.Tames J :=
  (ω.tames_iff_associated_pos J).mpr h.positive

/-- *Structures tamed by a common form are nowhere opposite.* If {lean}`ω` tames both {lean}`J₀` and
{lean}`J₁`, no nonzero vector $`v` has $`J_1 v = -J_0 v`, since $`\omega(v, J_0 v)` and
$`\omega(v, J_1 v)` are both positive: the map $`J_0 + J_1` is injective. It is complex linear from
$`(V, J_0)` to $`(V, J_1)`, since $`(J_0 + J_1) J_0 = J_1 J_0 - 1 = J_1 (J_0 + J_1)`. -/
theorem Tames.injective_add {ω : SymplecticForm V} {J₀ J₁ : AlmostComplexStructure V}
    (h₀ : ω.Tames J₀) (h₁ : ω.Tames J₁) :
    Function.Injective (J₀.toLinearMap + J₁.toLinearMap) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  by_contra hv₀
  have h : ω v (J₁ v) = -ω v (J₀ v) := by
    rw [eq_neg_of_add_eq_zero_right hv]
    exact map_neg (ω.toBilinForm v) (J₀ v)
  linarith [h₀ v hv₀, h₁ v hv₀]

lemma Compatible.invariant_apply {ω : SymplecticForm V} {J : AlmostComplexStructure V}
    (h : ω.Compatible J) (v w : V) : ω (J v) (J w) = ω v w :=
  (ω.invariant_iff J).mp h.invariant v w

/-! ### A tame structure which is not compatible -/

section TameNotCompatible

/-- The alternating form on
$`\mathbb{R}^4 = (\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})` which is the
sum of the standard form $`\omega_0 = da \land dc + db \land dd`, compatible with
$`J(x, y) = (-y, x)`, and the anti-invariant form $`\beta = da \land db - dc \land dd`, for the
coordinates $`((a, b), (c, d))`. -/
private def tameNotCompatibleBilinForm : LinearMap.BilinForm ℝ ((ℝ × ℝ) × (ℝ × ℝ)) :=
  LinearMap.mk₂ ℝ
    (fun v w ↦ v.1.1 * w.2.1 - v.2.1 * w.1.1 + v.1.2 * w.2.2 - v.2.2 * w.1.2 +
      (v.1.1 * w.1.2 - v.1.2 * w.1.1) - (v.2.1 * w.2.2 - v.2.2 * w.2.1))
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

private theorem tameNotCompatibleBilinForm_apply (v w : (ℝ × ℝ) × (ℝ × ℝ)) :
    tameNotCompatibleBilinForm v w =
      v.1.1 * w.2.1 - v.2.1 * w.1.1 + v.1.2 * w.2.2 - v.2.2 * w.1.2 +
        (v.1.1 * w.1.2 - v.1.2 * w.1.1) - (v.2.1 * w.2.2 - v.2.2 * w.2.1) :=
  (rfl)

/-- *Tameness does not imply compatibility.* On
$`\mathbb{R}^4 = (\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})` with the
almost complex structure $`J(x, y) = (-y, x)`, the form $`\omega = \omega_0 + \beta`, where
$`\omega_0` is the standard compatible form and $`\beta = da \land db - dc \land dd` satisfies
$`\beta(J \cdot, J \cdot) = -\beta`, has
$`\omega(v, J v) = \omega_0(v, J v) = a^2 + b^2 + c^2 + d^2` for $`v = ((a, b), (c, d))`, so it
tames $`J`; but $`\omega(J v, J w) = \omega_0(v, w) - \beta(v, w)` differs from $`\omega(v, w)` when
$`\beta(v, w) \ne 0`, so it is not compatible with $`J`. -/
theorem exists_tames_not_compatible :
    ∃ (ω : SymplecticForm ((ℝ × ℝ) × (ℝ × ℝ)))
      (J : AlmostComplexStructure ((ℝ × ℝ) × (ℝ × ℝ))), ω.Tames J ∧ ¬ω.Compatible J := by
  have hB : tameNotCompatibleBilinForm.IsAlt := fun v ↦ by
    rw [tameNotCompatibleBilinForm_apply]
    ring
  have hJ : ∀ v, v ≠ 0 → 0 < tameNotCompatibleBilinForm v (AlmostComplexStructure.product _ v) := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hv
    simp only [tameNotCompatibleBilinForm_apply, AlmostComplexStructure.product_apply,
      Prod.fst_neg, Prod.snd_neg]
    have : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 := by
      by_contra! h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact hv rfl
    rcases this with h | h | h | h <;>
      nlinarith [sq_pos_of_ne_zero h, sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
  refine ⟨ofTames _ hB hJ, AlmostComplexStructure.product _, tames_ofTames hB hJ, fun hc ↦ ?_⟩
  have := hc.invariant_apply ((1, 0), (0, 0)) ((0, 1), (0, 0))
  simp only [ofTames_apply, tameNotCompatibleBilinForm_apply,
    AlmostComplexStructure.product_apply] at this
  norm_num at this

end TameNotCompatible

/-- For a complex structure {lean}`J` preserving {lean}`ω`, the endomorphism {lean}`J` itself is
skew-adjoint for {lean}`ω`. This is the form of invariance that is linear in {lean}`J`. -/
theorem Invariant.apply_add_apply_eq_zero {ω : SymplecticForm V} {J : AlmostComplexStructure V}
    (hJ : ω.Invariant J) (v w : V) :
    ω (J v) w + ω v (J w) = 0 := by
  beta_reduce
  rw [J.bilinForm_apply_left_eq_neg_apply_right ((ω.invariant_iff J).mp hJ) v w]
  exact neg_add_cancel _

/-- For a complex structure {lean}`J` preserving {lean}`ω`, moving {lean}`J` across {lean}`ω`
negates it: {lean}`ω (J v) w = -ω v (J w)`. -/
theorem Invariant.apply_apply_eq_neg {ω : SymplecticForm V} {J : AlmostComplexStructure V}
    (hJ : ω.Invariant J) (v w : V) : ω (J v) w = -ω v (J w) :=
  J.bilinForm_apply_left_eq_neg_apply_right ((ω.invariant_iff J).mp hJ) v w

/-- For a {lean}`J`-invariant form, the associated bilinear form is symmetric pointwise. Only
invariance is needed. -/
lemma Invariant.associatedBilinForm_apply_swap
    {ω : SymplecticForm V} {J : AlmostComplexStructure V}
    (hinv : ω.Invariant J) (v w : V) : ω v (J w) = ω w (J v) := by
  calc
    ω v (J w) = -ω (J w) v := by rw [ω.neg_eq]
    _ = ω w (J v) := by simpa using (ω.invariant_iff J).mp hinv w (J v)

/-- For a compatible pair, the associated bilinear form is symmetric pointwise. -/
lemma Compatible.associatedBilinForm_apply_swap
    {ω : SymplecticForm V} {J : AlmostComplexStructure V}
    (h : ω.Compatible J) (v w : V) : ω v (J w) = ω w (J v) :=
  h.invariant.associatedBilinForm_apply_swap v w

/-- For a {lean}`J`-invariant form, the associated bilinear form $`\omega(\cdot, J \cdot)` is
symmetric. Only invariance is needed. -/
lemma Invariant.associatedBilinForm_isSymm
    {ω : SymplecticForm V} {J : AlmostComplexStructure V}
    (hinv : ω.Invariant J) : (ω.associatedBilinForm J).IsSymm :=
  ⟨fun v w => hinv.associatedBilinForm_apply_swap v w⟩

/-- For a compatible pair, the associated bilinear form $`\omega(\cdot, J \cdot)` is symmetric. -/
lemma Compatible.associatedBilinForm_isSymm
    {ω : SymplecticForm V} {J : AlmostComplexStructure V}
    (h : ω.Compatible J) : (ω.associatedBilinForm J).IsSymm :=
  h.invariant.associatedBilinForm_isSymm

/-- Applying the almost complex structure to both entries preserves the diagonal of the
associated bilinear form. -/
lemma associatedBilinForm_apply_apply_self_eq (ω : SymplecticForm V)
    (J : AlmostComplexStructure V) (v : V) :
    ω.associatedBilinForm J (J v) (J v) = ω.associatedBilinForm J v v := by
  calc
    ω.associatedBilinForm J (J v) (J v) = ω (J v) (-v) := by
      rw [associatedBilinForm_apply, AlmostComplexStructure.apply_apply]
    _ = -ω (J v) v := by
      exact map_neg (ω.toBilinForm (J v)) v
    _ = ω v (J v) := by
      rw [← ω.neg_eq v (J v)]
      simp
    _ = ω.associatedBilinForm J v v := by
      rw [associatedBilinForm_apply]

/-- The endomorphism $`a - b J`, multiplication by the complex number $`a - b i`, scales the
diagonal of the associated bilinear form by $`a^2 + b^2`. -/
lemma associatedBilinForm_smul_sub_smul_apply_self (ω : SymplecticForm V)
    (J : AlmostComplexStructure V) (a b : ℝ) (v : V) :
    ω.associatedBilinForm J (a • v - b • J v) (a • v - b • J v) =
      (a ^ 2 + b ^ 2) * ω.associatedBilinForm J v v := by
  have h := ω.neg_eq v (J v)
  simp only [associatedBilinForm_apply, map_sub, map_smul, map_neg,
    AlmostComplexStructure.apply_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    ω.self_eq_zero, smul_eq_mul]
  linear_combination (b ^ 2) * h

lemma Compatible.associated_pos {ω : SymplecticForm V} {J : AlmostComplexStructure V}
    (h : ω.Compatible J) {v : V} (hv : v ≠ 0) : 0 < ω v (J v) :=
  h.tames v hv

section TangentSpace

variable {ω : SymplecticForm V} {J : AlmostComplexStructure V} {Y : Module.End ℝ V}

variable (ω J) in
/-- The tangent condition at an {lean}`ω`-compatible complex structure {lean}`J`: the endomorphisms
that anticommute with {lean}`J` and are skew-adjoint for {lean}`ω`. For a compatible {lean}`J` it is
exactly the set of velocities of curves of compatible structures
({name (scope := "TauCeti.Geometry.Symplectic.Cayley.Tangent")}`TauCeti.SymplecticForm.Compatible.mem_compatibleTangentSpace_iff_exists_hasDerivAt`).
-/
def compatibleTangentSpace : Submodule ℝ (Module.End ℝ V) :=
  J.tangentSpace ⊓ ω.toBilinForm.skewAdjointSubmodule

/-- Membership in the compatible tangent space: {lean}`∀ v, Y (J v) = -J (Y v)` and
{lean}`∀ v w, ω (Y v) w + ω v (Y w) = 0`. -/
@[simp]
theorem mem_compatibleTangentSpace :
    Y ∈ ω.compatibleTangentSpace J ↔
      (∀ v, Y (J v) = -J (Y v)) ∧ ∀ v w, ω (Y v) w + ω v (Y w) = 0 := by
  rw [compatibleTangentSpace, Submodule.mem_inf, AlmostComplexStructure.mem_tangentSpace_iff_apply,
    LinearMap.mem_skewAdjointSubmodule]
  refine and_congr Iff.rfl (forall₂_congr fun v w => ?_)
  -- `IsSkewAdjoint` unfolds to `IsAdjointPair`, which is stated pointwise by definition.
  change ω (Y v) w = ω v (-Y w) ↔ _
  beta_reduce
  rw [map_neg, ← sub_eq_zero, sub_neg_eq_add]

/-- The compatible tangent condition is stronger than the tangent condition. -/
theorem compatibleTangentSpace_le_tangentSpace : ω.compatibleTangentSpace J ≤ J.tangentSpace :=
  inf_le_left

/-- The compatible tangent condition is stronger than {lean}`ω`-skew-adjointness. -/
theorem compatibleTangentSpace_le_skewAdjointSubmodule :
    ω.compatibleTangentSpace J ≤ ω.toBilinForm.skewAdjointSubmodule :=
  inf_le_right

/-- Among endomorphisms anticommuting with {lean}`J`, skew-adjointness for {lean}`ω` is
self-adjointness for the associated form $`g = \omega(\cdot, J \cdot)`. No compatibility of
{lean}`J` is needed. -/
theorem mem_compatibleTangentSpace_iff_isSelfAdjoint (hY : Y ∈ J.tangentSpace) :
    Y ∈ ω.compatibleTangentSpace J ↔ (ω.associatedBilinForm J).IsSelfAdjoint Y := by
  rw [AlmostComplexStructure.mem_tangentSpace_iff_apply] at hY
  rw [mem_compatibleTangentSpace, and_iff_right hY]
  -- `IsSelfAdjoint` unfolds to `IsAdjointPair`, which is stated pointwise by definition.
  change _ ↔ ∀ v w, ω (Y v) (J w) = ω v (J (Y w))
  beta_reduce
  constructor
  · intro h v w
    have := h v (J w)
    beta_reduce at this
    rw [hY, map_neg] at this
    linarith
  · intro h v w
    have := h v (-J w)
    beta_reduce at this
    simp only [map_neg, AlmostComplexStructure.apply_apply, neg_neg, hY] at this
    linarith

/-- For a {lean}`J`-invariant form, the variations in the compatible tangent space are, after
composing with {lean}`J`, the endomorphisms anticommuting with {lean}`J` and self-adjoint for
$`g = \omega(\cdot, J \cdot)`. For a compatible {lean}`J` these are the coordinates of the
compatible Cayley ball. Only invariance is needed. -/
theorem Invariant.mul_mem_tangentSpace_and_isSelfAdjoint (h : ω.Invariant J)
    (hY : Y ∈ ω.compatibleTangentSpace J) :
    J.toLinearMap * Y ∈ J.tangentSpace ∧
      (ω.associatedBilinForm J).IsSelfAdjoint (J.toLinearMap * Y) := by
  rw [mem_compatibleTangentSpace] at hY
  refine ⟨AlmostComplexStructure.mem_tangentSpace_iff_apply.2 fun v => ?_, fun v w => ?_⟩
  · simp [hY.1]
  · have h₁ := (ω.invariant_iff J).mp h (Y v) w
    have h₂ := hY.2 v w
    simp only [associatedBilinForm_apply, mul_apply_eq_comp, AlmostComplexStructure.apply_apply]
    beta_reduce at h₁ h₂ ⊢
    rw [h₁, map_neg]
    linarith

/-- For a {lean}`J`-invariant form, composing a variation in the compatible tangent space with
{lean}`J` gives an endomorphism that is skew-adjoint for {lean}`ω`. This is why the exponential
paths with generator $`J Y` stay {lean}`ω`-compatible. -/
theorem Invariant.isSkewAdjoint_mul_of_mem_compatibleTangentSpace (h : ω.Invariant J)
    (hY : Y ∈ ω.compatibleTangentSpace J) :
    ω.toBilinForm.IsSkewAdjoint (J.toLinearMap * Y) := by
  obtain ⟨hT, hS⟩ := h.mul_mem_tangentSpace_and_isSelfAdjoint hY
  exact (LinearMap.mem_skewAdjointSubmodule _).1
    (Submodule.mem_inf.1 ((mem_compatibleTangentSpace_iff_isSelfAdjoint hT).2 hS)).2

/-- For {lean}`S` self-adjoint for $`g = \omega(\cdot, J \cdot)`, the average $`S + J S J` lies in
the compatible tangent space of {lean}`J` whenever {lean}`ω` is {lean}`J`-invariant. -/
private theorem Invariant.add_mul_mul_mem_compatibleTangentSpace (h : ω.Invariant J)
    {S : Module.End ℝ V} (hS : (ω.associatedBilinForm J).IsSelfAdjoint S) :
    S + J.toLinearMap * S * J.toLinearMap ∈ ω.compatibleTangentSpace J := by
  refine (mem_compatibleTangentSpace_iff_isSelfAdjoint (J.add_mul_mul_mem_tangentSpace S)).2
    fun v w => ?_
  have h₀ := hS v w
  have h₁ := hS (J v) (-J w)
  have h₂ := (ω.invariant_iff J).mp h (S (J v)) w
  have h₃ := (ω.invariant_iff J).mp h v (S (J w))
  simp only [associatedBilinForm_apply, LinearMap.add_apply, mul_apply_eq_comp,
    AlmostComplexStructure.apply_apply, map_neg, map_add] at h₀ h₁ ⊢
  beta_reduce at h₀ h₁ h₂ h₃ ⊢
  linarith

/-- For a {lean}`J`-invariant {lean}`ω`, averaging an {lean}`ω`-skew-adjoint endomorphism {lean}`Y`
with its conjugate by {lean}`J` gives a compatible variation: $`Y + J Y J` lies in the compatible
tangent space of {lean}`J`. -/
theorem Invariant.add_mul_mul_mem_compatibleTangentSpace_of_skew (h : ω.Invariant J)
    (hY : ∀ v w, ω (Y v) w + ω v (Y w) = 0) :
    Y + J.toLinearMap * Y * J.toLinearMap ∈ ω.compatibleTangentSpace J := by
  have hJ := (ω.invariant_iff J).mp h
  refine mem_compatibleTangentSpace.2
    ⟨AlmostComplexStructure.mem_tangentSpace_iff_apply.1 (J.add_mul_mul_mem_tangentSpace Y),
      fun v w => ?_⟩
  have h₁ := J.bilinForm_apply_left_eq_neg_apply_right hJ (Y (J v)) w
  have h₂ := J.bilinForm_apply_left_eq_neg_apply_right hJ v (Y (J w))
  have h₃ := hY v w
  have h₄ := hY (J v) (J w)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, map_add, LinearMap.add_apply]
  beta_reduce at h₁ h₂ h₃ h₄ ⊢
  linarith

/-- *Variations of compatible structures reach every vector.* For an {lean}`ω`-compatible {lean}`J`,
a nonzero vector {lean}`ξ` and any vector {lean}`η`, some variation $`Y` in the compatible tangent
space at {lean}`J` sends {lean}`ξ` to {lean}`η`. -/
theorem Compatible.exists_mem_compatibleTangentSpace_apply_eq (h : ω.Compatible J) {ξ : V}
    (hξ : ξ ≠ 0) (η : V) : ∃ Y ∈ ω.compatibleTangentSpace J, Y ξ = η := by
  set g := ω.associatedBilinForm J
  have ha : g ξ ξ ≠ 0 := (h.tames ξ hξ).ne'
  -- The rank-two `g`-self-adjoint map `v ↦ g(ξ, v) ζ + g(ζ, v) ξ`, averaged with `J`, sends `ξ`
  -- to `η` for this choice of `ζ`.
  set ζ : V := (g ξ ξ)⁻¹ •
    (η - (g η ξ / (2 * g ξ ξ)) • ξ - (g η (J ξ) / (2 * g ξ ξ)) • J ξ)
  set S : Module.End ℝ V := (g ξ).smulRight ζ + (g ζ).smulRight ξ
  have hS : g.IsSelfAdjoint S := fun v w => by
    simp only [S, LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [h.associatedBilinForm_isSymm.eq ζ w, h.associatedBilinForm_isSymm.eq ξ w,
      h.associatedBilinForm_isSymm.eq v ζ, h.associatedBilinForm_isSymm.eq v ξ]
    ring
  refine ⟨S + J.toLinearMap * S * J.toLinearMap,
    h.invariant.add_mul_mul_mem_compatibleTangentSpace hS, ?_⟩
  have hξJ : g ξ (J ξ) = 0 := by simp [g]
  have hJξ : g (J ξ) ξ = 0 := by rw [h.associatedBilinForm_isSymm.eq, hξJ]
  have hJJ : g (J ξ) (J ξ) = g ξ ξ := ω.associatedBilinForm_apply_apply_self_eq J ξ
  have hζξ : g ζ ξ = g η ξ / (2 * g ξ ξ) := by
    simp only [ζ, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hJξ,
      smul_eq_mul]
    field_simp
    ring
  have hζJξ : g ζ (J ξ) = g η (J ξ) / (2 * g ξ ξ) := by
    simp only [ζ, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hξJ, hJJ,
      smul_eq_mul]
    field_simp
    ring
  simp only [S, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smulRight_apply,
    map_smul, hξJ, hζξ, hζJξ, zero_smul, zero_add]
  simp only [ζ]
  match_scalars <;> field_simp <;> ring

end TangentSpace

end SymplecticForm

namespace IsComplexLinearMap

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
variable [AddCommGroup V] [Module ℝ V]
variable {J₀ : AlmostComplexStructure U} {J : AlmostComplexStructure V}
variable {F : U →ₗ[ℝ] V} {ω : SymplecticForm V}

/-- For a complex-linear map from any complex source, the associated-bilinear-form diagonal
of the image of {lean}`J₀ v` equals that of the image of {lean}`v`. -/
lemma associatedBilinForm_apply_apply_self_eq
    (hF : IsComplexLinearMap J₀ J F) (v : U) :
    ω.associatedBilinForm J (F (J₀ v)) (F (J₀ v)) =
      ω.associatedBilinForm J (F v) (F v) := by
  rw [(isComplexLinearMap_iff_apply J₀ J F).mp hF v]
  exact ω.associatedBilinForm_apply_apply_self_eq J (F v)

/-- For a complex-linear map from any complex source, the associated-bilinear-form diagonal
of an image vector is the symplectic area density of the ordered pair {lean}`(F v, F (J₀ v))`. -/
lemma associatedBilinForm_apply_self_eq_symplecticForm
    (hF : IsComplexLinearMap J₀ J F) (v : U) :
    ω.associatedBilinForm J (F v) (F v) = ω (F v) (F (J₀ v)) := by
  rw [SymplecticForm.associatedBilinForm_apply,
    (isComplexLinearMap_iff_apply J₀ J F).mp hF v]

end IsComplexLinearMap

end TauCeti
