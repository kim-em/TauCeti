/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Trace
public import TauCeti.RepresentationTheory.BaseChange

import Mathlib.RingTheory.Flat.TorsionFree
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational Galois descent of Mordell–Weil spaces

Let $`W` be a Weierstrass curve and $`L/K` a field extension. The automorphisms
$`\sigma \in \operatorname{Gal}(L/K)` act on the points of $`W` over $`L` by group automorphisms;
this is the integral representation {name}`WeierstrassCurve.Affine.Point.galoisRepresentation` (in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Basic`), and its scalar
extension {name}`Representation.baseChange` is the action on the rational space
$`\mathbb{Q} \otimes_{\mathbb{Z}} W(L)`. Base change of points $`W(K) \to W(L)` induces a
$`\mathbb{Q}`-linear map
$`\operatorname{baseChangeRat} : \mathbb{Q} \otimes_{\mathbb{Z}} W(K) \to \mathbb{Q} \otimes_{\mathbb{Z}} W(L)`
with image in the invariants.

When $`L/K` is finite Galois of degree $`h = [L : K]`, this map is an isomorphism onto the
invariants:

$`\mathbb{Q} \otimes_{\mathbb{Z}} W(K) \simeq (\mathbb{Q} \otimes_{\mathbb{Z}} W(L))^{\operatorname{Gal}(L/K)}`,

and its inverse is the extension
{forward (full := WeierstrassCurve.Affine.Point.averageRat)}`averageRat` of the normalised average
$`P \mapsto h^{-1} \otimes \operatorname{Tr}_{L/K}(P)` of a Galois orbit. Indeed
{forward (full := WeierstrassCurve.Affine.Point.averageRat)}`averageRat` is a left inverse of
{forward (full := WeierstrassCurve.Affine.Point.baseChangeRat)}`baseChangeRat`, and
{forward (full := WeierstrassCurve.Affine.Point.baseChangeRat)}`baseChangeRat` $`\circ`
{forward (full := WeierstrassCurve.Affine.Point.averageRat)}`averageRat` is the averaging projector
$`x \mapsto h^{-1} \sum_{\sigma} \sigma x` onto the invariants. Abstractly, flat base change of
invariants ({name}`Representation.invariantsBaseChangeEquiv`) already identifies
$`\mathbb{Q} \otimes_{\mathbb{Z}} W(L)^{\operatorname{Gal}(L/K)}` with the invariants of
$`\mathbb{Q} \otimes_{\mathbb{Z}} W(L)`; the point of the construction here is the explicit inverse,
which is how averaged Heegner points are written.

The descent is a statement about rational vector spaces, not about points: a point $`P \in W(L)`
whose conjugates $`\sigma P` differ from $`P` by torsion gives an invariant vector $`1 \otimes P`
even though $`P` need not be the base change of a point over $`K`. The vector it does come from is
the average of $`P`, whose $`h`-th multiple is $`1 \otimes \operatorname{Tr}_{L/K}(P)`.

This is the form in which Heegner points enter the Gross–Zagier formula: a combination of
Galois-conjugate points over a ring class field which is invariant under the Galois group is
read as a vector of $`\mathbb{Q} \otimes_{\mathbb{Z}} E(K)`.

## Main definitions

* {forward}`WeierstrassCurve.Affine.Point.baseChangeRat`: the base change ($`\mathbb{Q}`-linear)
  from $`\mathbb{Q} \otimes_{\mathbb{Z}} W(K)` to $`\mathbb{Q} \otimes_{\mathbb{Z}} W(L)`.
* {forward}`WeierstrassCurve.Affine.Point.averageRat`: the normalised average from
  $`\mathbb{Q} \otimes_{\mathbb{Z}} W(L)` to $`\mathbb{Q} \otimes_{\mathbb{Z}} W(K)`
  ($`\mathbb{Q}`-linear).
* {forward}`WeierstrassCurve.Affine.Point.baseChangeRatEquivInvariants`: the isomorphism of
  $`\mathbb{Q}`-vector spaces between $`\mathbb{Q} \otimes_{\mathbb{Z}} W(K)` and
  $`(\mathbb{Q} \otimes_{\mathbb{Z}} W(L))^{\operatorname{Gal}(L/K)}`, whose inverse is
  {forward (full := WeierstrassCurve.Affine.Point.averageRat)}`averageRat`.

## Main results

* {forward}`WeierstrassCurve.Affine.Point.averageRat_baseChangeRat`: averaging undoes base change.
* {forward}`WeierstrassCurve.Affine.Point.baseChangeRat_averageRat`: base change after averaging is
  Mathlib's averaging projector {name}`Representation.averageMap`.
* {forward}`WeierstrassCurve.Affine.Point.range_baseChangeRat`: the image of base change is the
  subspace of invariants.
* {forward}`WeierstrassCurve.Affine.Point.one_tmul_mem_invariants_iff`: $`1 \otimes P` is invariant
  exactly when the conjugates of $`P` differ from $`P` by torsion.

## References

* L. Cai, J. Shu, Y. Tian, _Explicit Gross–Zagier and Waldspurger formulae_, Algebra Number
  Theory 8 (2014), no. 10, 2523–2572, §1.2.
-/

public section

open scoped TensorProduct WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point

variable {R : Type*} [CommRing R] {W : WeierstrassCurve R} (K L : Type*) [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]

/-- *Base change of rational points*: the $`\mathbb{Q}`-linear map
$`\mathbb{Q} \otimes_{\mathbb{Z}} W(K) \to \mathbb{Q} \otimes_{\mathbb{Z}} W(L)` induced by the
inclusion $`W(K) \to W(L)`. -/
noncomputable def baseChangeRat :
    ℚ ⊗[ℤ] (W⁄K).toAffine.Point →ₗ[ℚ] ℚ ⊗[ℤ] (W⁄L).toAffine.Point :=
  (baseChange (W' := W) K L).toIntLinearMap.baseChange ℚ

/-- Base change of rational points applies base change to the point of a pure tensor. -/
@[simp]
theorem baseChangeRat_tmul (q : ℚ) (P : (W⁄K).toAffine.Point) :
    baseChangeRat K L (q ⊗ₜ P) = q ⊗ₜ[ℤ] baseChange (W' := W) K L P :=
  (rfl)

/-- *Base change commutes with the Galois action*: every $`\sigma \in \operatorname{Gal}(L/K)` fixes
the base change of a vector of $`\mathbb{Q} \otimes_{\mathbb{Z}} W(K)`. -/
@[simp]
theorem baseChange_galoisRepresentation_baseChangeRat (σ : Gal(L/K))
    (x : ℚ ⊗[ℤ] (W⁄K).toAffine.Point) :
    (galoisRepresentation (W := W) K L σ).baseChange ℚ (baseChangeRat K L x) =
      baseChangeRat K L x := by
  induction x using TensorProduct.inductionOn with
  | tmul q P => simp [map_baseChange]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The base change of a vector of $`\mathbb{Q} \otimes_{\mathbb{Z}} W(K)` is invariant under
$`\operatorname{Gal}(L/K)`. -/
theorem baseChangeRat_mem_invariants (x : ℚ ⊗[ℤ] (W⁄K).toAffine.Point) :
    baseChangeRat K L x ∈ ((galoisRepresentation (W := W) K L).baseChange ℚ).invariants :=
  fun σ ↦ by simp

/-- *Base change of rational points is injective*, because $`\mathbb{Q}` is flat over $`\mathbb{Z}`.
-/
theorem baseChangeRat_injective :
    Function.Injective (baseChangeRat (W := W) K L) := by
  rw [baseChangeRat, LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ (map_injective _)

omit [DecidableEq K] in
/-- *Points fixed up to torsion*: the vector $`1 \otimes P` of a point $`P \in W(L)` is invariant
under $`\operatorname{Gal}(L/K)` exactly when every conjugate $`\sigma P` differs from {lean}`P` by
a point of finite order. -/
theorem one_tmul_mem_invariants_iff (P : (W⁄L).toAffine.Point) :
    (1 : ℚ) ⊗ₜ[ℤ] P ∈ ((galoisRepresentation (W := W) K L).baseChange ℚ).invariants ↔
      ∀ σ : Gal(L/K), IsOfFinAddOrder (map σ.toAlgHom P - P) := by
  simp only [Representation.one_tmul_mem_invariants_baseChange_iff, galoisRepresentation_apply]

variable [FiniteDimensional K L] [IsGalois K L]

/-- *The normalised average* on rational points: the $`\mathbb{Q}`-linear extension from
$`\mathbb{Q} \otimes_{\mathbb{Z}} W(L)` to $`\mathbb{Q} \otimes_{\mathbb{Z}} W(K)`
($`\mathbb{Q}`-linear) of the average $`P \mapsto [L : K]^{-1} \otimes \operatorname{Tr}_{L/K}(P)`
of a Galois orbit. -/
noncomputable def averageRat :
    ℚ ⊗[ℤ] (W⁄L).toAffine.Point →ₗ[ℚ] ℚ ⊗[ℤ] (W⁄K).toAffine.Point :=
  (average (W := W) K L).toIntLinearMap.liftBaseChange ℚ

/-- The normalised average of a pure tensor $`q \otimes P` is {lean}`q` times the average of
{lean}`P`. -/
@[simp]
theorem averageRat_tmul (q : ℚ) (P : (W⁄L).toAffine.Point) :
    averageRat K L (q ⊗ₜ P) = q • average K L P :=
  (rfl)

/-- *Conjugate vectors have the same average.* -/
@[simp]
theorem averageRat_baseChange_galoisRepresentation (σ : Gal(L/K))
    (x : ℚ ⊗[ℤ] (W⁄L).toAffine.Point) :
    averageRat K L ((galoisRepresentation (W := W) K L σ).baseChange ℚ x) =
      averageRat K L x := by
  induction x using TensorProduct.inductionOn with
  | tmul q P => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- *Averaging undoes base change*: the average of the base change of a vector of
$`\mathbb{Q} \otimes_{\mathbb{Z}} W(K)` is that vector. -/
@[simp]
theorem averageRat_baseChangeRat (x : ℚ ⊗[ℤ] (W⁄K).toAffine.Point) :
    averageRat K L (baseChangeRat K L x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul q P => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp only [map_add, hx, hy]

/-- *Base change after averaging is the averaging projector*
$`x \mapsto |G|^{-1} \sum_{\sigma} \sigma x` of the Galois representation onto its invariants. -/
theorem baseChangeRat_averageRat [Invertible (Fintype.card Gal(L/K) : ℚ)]
    (x : ℚ ⊗[ℤ] (W⁄L).toAffine.Point) :
    baseChangeRat K L (averageRat K L x) =
      ((galoisRepresentation (W := W) K L).baseChange ℚ).averageMap x := by
  induction x using TensorProduct.inductionOn with
  | tmul q P =>
    have hcard : (Fintype.card Gal(L/K) : ℚ) = Module.finrank K L := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    simp [average_apply, GroupAlgebra.average, TensorProduct.smul_tmul', ← TensorProduct.tmul_sum,
      hcard, invOf_eq_inv, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- *Every invariant vector is the base change of its average.* -/
theorem baseChangeRat_averageRat_of_mem_invariants {x : ℚ ⊗[ℤ] (W⁄L).toAffine.Point}
    (hx : x ∈ ((galoisRepresentation (W := W) K L).baseChange ℚ).invariants) :
    baseChangeRat K L (averageRat K L x) = x := by
  let _ : Invertible (Fintype.card Gal(L/K) : ℚ) := invertibleOfNonzero (by simp)
  rw [baseChangeRat_averageRat, Representation.averageMap_id _ _ hx]

/-- *A point fixed up to torsion descends rationally to its average*: if every conjugate of
$`P \in W(L)` differs from {lean}`P` by a point of finite order, then $`1 \otimes P` is the base
change of the average $`[L : K]^{-1} \otimes \operatorname{Tr}_{L/K}(P)` of its Galois orbit. -/
theorem baseChangeRat_average_of_isOfFinAddOrder {P : (W⁄L).toAffine.Point}
    (hP : ∀ σ : Gal(L/K), IsOfFinAddOrder (map σ.toAlgHom P - P)) :
    baseChangeRat K L (average K L P) = 1 ⊗ₜ P := by
  simpa using baseChangeRat_averageRat_of_mem_invariants K L
    ((one_tmul_mem_invariants_iff K L P).2 hP)

/-- *Rational Galois descent*: over a finite Galois extension $`L/K`, the image of
$`\mathbb{Q} \otimes_{\mathbb{Z}} W(K)` in $`\mathbb{Q} \otimes_{\mathbb{Z}} W(L)` is the subspace
of $`\operatorname{Gal}(L/K)`-invariants. -/
theorem range_baseChangeRat :
    LinearMap.range (baseChangeRat (W := W) K L) =
      ((galoisRepresentation (W := W) K L).baseChange ℚ).invariants :=
  le_antisymm (by rintro _ ⟨x, rfl⟩; exact baseChangeRat_mem_invariants K L x) fun _ hx ↦
    ⟨_, baseChangeRat_averageRat_of_mem_invariants K L hx⟩

/-- *Rational Galois descent of Mordell–Weil spaces*: over a finite Galois extension $`L/K`, base
change is an isomorphism from $`\mathbb{Q} \otimes_{\mathbb{Z}} W(K)` onto the
$`\operatorname{Gal}(L/K)`-invariants of $`\mathbb{Q} \otimes_{\mathbb{Z}} W(L)`, whose inverse is
the normalised average. -/
noncomputable def baseChangeRatEquivInvariants :
    ℚ ⊗[ℤ] (W⁄K).toAffine.Point ≃ₗ[ℚ]
      ((galoisRepresentation (W := W) K L).baseChange ℚ).invariants where
  toLinearMap := (baseChangeRat K L).codRestrict _ (baseChangeRat_mem_invariants K L)
  invFun y := averageRat K L y
  left_inv := averageRat_baseChangeRat K L
  right_inv y := Subtype.ext (baseChangeRat_averageRat_of_mem_invariants K L y.property)

/-- The descent isomorphism is base change. -/
@[simp]
theorem baseChangeRatEquivInvariants_apply (x : ℚ ⊗[ℤ] (W⁄K).toAffine.Point) :
    (baseChangeRatEquivInvariants K L x : ℚ ⊗[ℤ] (W⁄L).toAffine.Point) = baseChangeRat K L x :=
  (rfl)

/-- The inverse of the descent isomorphism is the normalised average. -/
@[simp]
theorem baseChangeRatEquivInvariants_symm_apply
    (y : ((galoisRepresentation (W := W) K L).baseChange ℚ).invariants) :
    (baseChangeRatEquivInvariants K L).symm y = averageRat K L y :=
  (rfl)

end WeierstrassCurve.Affine.Point
