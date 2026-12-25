/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.MvPolynomial
public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.Algebra.Algebra.Pi
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.FreeBaseChange
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.RingTheory.MvPolynomial.DualNumber
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinate scalar extension of quadratic forms

For a commutative ring $`K`, a commutative $`K`-algebra $`L` and a quadratic form $`Q` on
$`\iota \to K` with $`\iota` finite, {forward}`QuadraticForm.extendScalars` applied to $`L` and $`Q`
is the quadratic form on $`\iota \to L` given by the coordinate polynomial of $`Q` with its
coefficients mapped into $`L`: $`x \mapsto \sum_i Q(e_i) x_i^2 + \sum_{i<j} b_Q(e_i, e_j) x_i x_j`,
where $`b_Q` is the polar form (Elman--Karpenko--Merkurjev, §7, before Lemma 7.15).

Mathlib's {name}`QuadraticForm.baseChange` needs $`2` to be invertible, because it is built from the
associated symmetric bilinear form. The coordinate extension needs no such hypothesis, so it is the
scalar extension used for quadratic forms in characteristic two. A form on an arbitrary space with a
finite basis $`b` is extended through its coordinate form {name}`QuadraticMap.basisRepr` of $`Q`
with respect to $`b`; the result does not depend on the basis up to isometry.

The construction extends the Gram matrix of any bilinear form $`B` with $`B(x, x) = Q(x)`. The
extension is characterized by its values on vectors with coordinates in $`K`
({forward}`QuadraticForm.extendScalars_apply_algebraMap_comp`), because an $`L`-quadratic map on
$`\iota \to L` is determined by those values ({forward}`QuadraticMap.ext_algebraMap_comp`); every
other property below is derived from this characterization. Anisotropy is not preserved in general:
the norm form $`x^2 + x y + y^2` of $`\mathbb{F}_4 / \mathbb{F}_2` is anisotropic over
$`\mathbb{F}_2` and isotropic over $`\mathbb{F}_4`.

## Main definitions

* {forward}`QuadraticForm.extendScalars` applied to $`L` and $`Q`: the coordinate scalar extension
  of $`Q` to $`L`.
* {forward}`QuadraticForm.extendScalarsOfBasis` applied to $`L`, $`Q` and $`b`: for a form $`Q` on
  a space $`V` with a finite basis $`b`, the extension of its coordinate form, read on
  $`L \otimes_{K} V`.
* {forward}`QuadraticMap.IsometryEquiv.extendScalars`: the isometry of extensions induced by an
  isometry.

## Main results

* {forward}`QuadraticMap.ext_algebraMap_comp`: when $`\iota` is finite, a quadratic map on
  $`\iota \to L` is determined by its values on vectors obtained by applying {name}`algebraMap` from
  $`K` to $`L` coordinatewise.
* {forward}`QuadraticForm.extendScalars_toQuadraticMap`: the extension of $`x \mapsto B x x` is read
  off the Gram matrix of $`B` mapped into $`L`, for every bilinear form $`B`.
* {forward}`QuadraticForm.extendScalars_apply`,
  {forward}`QuadraticForm.toMvPolynomial_extendScalars`: the coordinate formula for the extension;
  its coordinate polynomial is that of $`Q` with the coefficients mapped into $`L`, and the
  extension evaluates the coordinate polynomial of $`Q`
  ({forward}`QuadraticForm.extendScalars_apply_eq_aeval`).
* {forward}`QuadraticForm.map_extendScalars`: algebra homomorphisms carry values of the extension to
  $`L` to values of the extension to their codomain.
* {forward}`QuadraticForm.extendScalars_apply_algebraMap_comp`,
  {forward}`QuadraticForm.extendScalars_apply_smul_algebraMap_comp`: the extension agrees with $`Q`
  on $`K`-points and scales by $`c^2` along scalars.
* {forward}`QuadraticForm.extendScalars_apply_inl_add_inr`: over the dual numbers, the coefficient
  of $`\varepsilon` is the polar pairing.
* {forward}`QuadraticForm.toMatrix'_polarBilin_extendScalars`: the Gram matrix of the polar form of
  the extension is the image of the Gram matrix of the polar form of $`Q`.
* {forward}`QuadraticForm.extendScalars_self`, {forward}`QuadraticForm.extendScalars_extendScalars`:
  extension to $`K` is the identity, and extensions along a tower $`K \to L \to M` compose.
* {forward}`QuadraticForm.extendScalars_comp`: precomposition with a linear map commutes with
  extension.
* {forward}`QuadraticForm.extendScalars_prod`: the extension of an orthogonal sum is the orthogonal
  sum of the extensions.
* {forward}`QuadraticForm.extendScalars_binaryQuadraticForm`: the extension of $`[a, b]` is
  $`[a, b]`; in particular the hyperbolic plane $`x y` extends to the hyperbolic plane.
* {forward}`QuadraticForm.extendScalars_weightedSumSquares`: the extension of a diagonal form is
  diagonal.
* {forward}`QuadraticMap.IsometryEquiv.toLinearEquiv_extendScalars`: the underlying linear
  equivalence of the induced isometry.
* {forward}`QuadraticMap.IsometryEquiv.extendScalars_refl`,
  {forward}`QuadraticMap.IsometryEquiv.extendScalars_trans`,
  {forward}`QuadraticMap.IsometryEquiv.extendScalars_symm`: functoriality of the induced isometries.
* {forward}`QuadraticMap.Equivalent.extendScalars`: isometric forms have isometric extensions.
* {forward}`QuadraticForm.nondegenerate_polarBilin_extendScalars_iff`: along an injective map of
  domains, in particular over fields, extension preserves and reflects nonsingularity.
* {forward}`QuadraticForm.equivalent_extendScalars_basisRepr`,
  {forward}`QuadraticForm.extendScalarsOfBasis_eq`: independence of the chosen basis, up to isometry
  in coordinates and as an equality on $`L \otimes_{K} V`, where $`a \otimes v` goes to $`a^2 Q(v)`
  ({forward}`QuadraticForm.extendScalarsOfBasis_tmul`).
* {forward}`QuadraticForm.not_anisotropic_extendScalars`: isotropy persists under extension.
* {forward}`QuadraticForm.extendScalars_comp_piScalarRight`,
  {forward}`QuadraticForm.isometryEquivBaseChangeExtendScalars`,
  {forward}`QuadraticForm.extendScalarsOfBasis_eq_baseChange`: with $`2` invertible, the extension
  agrees with Mathlib's {name}`QuadraticForm.baseChange`.

## References

* R. Elman, N. Karpenko, A. Merkurjev, _The Algebraic and Geometric Theory of Quadratic Forms_,
  §7.
-/

public section

noncomputable section

open scoped TensorProduct

open LinearMap (BilinForm)

open QuadraticMap

namespace QuadraticMap

variable {K L N ι : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
variable [AddCancelCommMonoid N] [Module L N] [Finite ι]

/-- When {lean}`ι` is finite, a quadratic map on $`\iota \to L` is determined by its values on the
vectors obtained from $`\iota \to K` by applying {lean}`algebraMap K L` coordinatewise. -/
theorem ext_algebraMap_comp ⦃Q₁ Q₂ : QuadraticMap L (ι → L) N⦄
    (h : ∀ v : ι → K, Q₁ (algebraMap K L ∘ v) = Q₂ (algebraMap K L ∘ v)) : Q₁ = Q₂ :=
  ext_of_span_range_eq_top ((Algebra.linearMap K L).compLeft ι)
    ((IsBaseChange.linearMap K L).finitePow ι).span_range_eq_top h

end QuadraticMap

namespace QuadraticForm

section CommRing

variable {K : Type*} (L : Type*) [CommRing K] [CommRing L] [Algebra K L]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The coordinate scalar extension of a quadratic form {lean}`Q` on $`\iota \to K` to a commutative
{lean}`K`-algebra {lean}`L`: the quadratic form on $`\iota \to L` whose coordinate polynomial is
that of {lean}`Q` with coefficients mapped into {lean}`L`,
$`x \mapsto \sum_i Q(e_i) x_i^2 + \sum_{i<j} b_Q(e_i, e_j) x_i x_j`
({forward}`QuadraticForm.extendScalars_apply`).

It is built from the Gram matrix of a bilinear form $`B` with $`B(x, x) = Q(x)`; the result does not
depend on the choice of $`B` ({forward}`QuadraticForm.extendScalars_toQuadraticMap`). Unlike
{name}`QuadraticForm.baseChange`, it does not need $`2` to be invertible. -/
def extendScalars (Q : QuadraticForm K (ι → K)) : QuadraticForm L (ι → L) :=
  (Matrix.toBilin' ((BilinForm.toMatrix'
    (LinearMap.BilinMap.toQuadraticMap_surjective Q).choose).map (algebraMap K L))).toQuadraticMap

/-- The extension agrees with {lean}`Q` on vectors with coordinates in {lean}`K`. This characterizes
the extension, by {name}`QuadraticMap.ext_algebraMap_comp`. -/
@[simp]
theorem extendScalars_apply_algebraMap_comp (Q : QuadraticForm K (ι → K)) (v : ι → K) :
    extendScalars L Q (algebraMap K L ∘ v) = algebraMap K L (Q v) := by
  rw [extendScalars, LinearMap.BilinMap.toQuadraticMap_apply, ← RingHom.map_toBilin'_apply,
    Matrix.toBilin'_toMatrix', ← LinearMap.BilinMap.toQuadraticMap_apply,
    (LinearMap.BilinMap.toQuadraticMap_surjective Q).choose_spec]

/-- A quadratic form on $`\iota \to L` which agrees with {lean}`Q` on vectors with coordinates in
{lean}`K` is the extension of {lean}`Q`. -/
theorem eq_extendScalars_iff {Q : QuadraticForm K (ι → K)} {Q' : QuadraticForm L (ι → L)} :
    Q' = extendScalars L Q ↔ ∀ v : ι → K, Q' (algebraMap K L ∘ v) = algebraMap K L (Q v) :=
  ⟨fun h v ↦ by rw [h, extendScalars_apply_algebraMap_comp],
    fun h ↦ QuadraticMap.ext_algebraMap_comp fun v ↦ by
      rw [h, extendScalars_apply_algebraMap_comp]⟩

/-- The extension scales by $`c^2` along the scalar multiples of a vector with coordinates in
{lean}`K`: $`(\operatorname{extendScalars}(L, Q))(c \otimes v) = c^2 Q(v)`. -/
theorem extendScalars_apply_smul_algebraMap_comp (Q : QuadraticForm K (ι → K)) (c : L) (v : ι → K) :
    extendScalars L Q (c • (algebraMap K L ∘ v)) = c ^ 2 * algebraMap K L (Q v) := by
  rw [QuadraticMap.map_smul, extendScalars_apply_algebraMap_comp, smul_eq_mul, pow_two]

/-- The extension of $`B(x, x)` is computed by extending the Gram matrix of {lean}`B`, for every
bilinear form {lean}`B`: the definition of {name}`QuadraticForm.extendScalars` does not depend on
the chosen bilinear form. -/
theorem extendScalars_toQuadraticMap (B : BilinForm K (ι → K)) :
    extendScalars L B.toQuadraticMap =
      (Matrix.toBilin' ((BilinForm.toMatrix' B).map (algebraMap K L))).toQuadraticMap := by
  refine ((eq_extendScalars_iff L).2 fun v ↦ ?_).symm
  rw [LinearMap.BilinMap.toQuadraticMap_apply, ← RingHom.map_toBilin'_apply,
    Matrix.toBilin'_toMatrix', LinearMap.BilinMap.toQuadraticMap_apply]

/-- The coordinate formula for the extension:
$`x \mapsto \sum_i Q(e_i) x_i^2 + \sum_{i<j} b_Q(e_i, e_j) x_i x_j`, with the coefficients mapped
into {lean}`L`. -/
theorem extendScalars_apply [LinearOrder ι] (Q : QuadraticForm K (ι → K)) (x : ι → L) :
    extendScalars L Q x =
      ∑ i, algebraMap K L (Q (Pi.single i 1)) * x i ^ 2 +
        ∑ i, ∑ j with i < j,
          algebraMap K L (polar Q (Pi.single i 1) (Pi.single j 1)) * x i * x j := by
  conv_lhs => rw [← QuadraticMap.toQuadraticMap_toBilin Q (Pi.basisFun K ι)]
  rw [extendScalars_toQuadraticMap, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply]
  simp only [Matrix.map_apply, BilinForm.toMatrix'_apply]
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit (j : ι) : x i * algebraMap K L
      (Q.toBilin (Pi.basisFun K ι) (Pi.single i 1) (Pi.single j 1)) * x j =
      (if i = j then algebraMap K L (Q (Pi.single i 1)) * x i ^ 2 else 0) +
        if i < j then algebraMap K L (polar Q (Pi.single i 1) (Pi.single j 1)) * x i * x j
        else 0 := by
    rw [← Pi.basisFun_apply K ι i, ← Pi.basisFun_apply K ι j, QuadraticMap.toBilin_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, h.ne, ite_false, ite_true, zero_add]
      ring
    · simp only [ite_true, lt_irrefl, ite_false, add_zero]
      ring
    · simp [h.ne', h.not_gt]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The polar form of the extension agrees with the polar form of {lean}`Q` on vectors with
coordinates in {lean}`K`. -/
@[simp]
theorem polar_extendScalars_algebraMap_comp (Q : QuadraticForm K (ι → K)) (v w : ι → K) :
    polar (extendScalars L Q) (algebraMap K L ∘ v) (algebraMap K L ∘ w) =
      algebraMap K L (polar Q v w) := by
  have hadd : algebraMap K L ∘ v + algebraMap K L ∘ w = algebraMap K L ∘ (v + w) := by
    ext i
    simp
  simp only [polar, hadd, extendScalars_apply_algebraMap_comp, map_sub]

/-- Over the dual numbers, the coefficient of $`\varepsilon` in $`Q(v + \varepsilon w)` is the polar
pairing of {lean}`v` and {lean}`w`. -/
theorem extendScalars_apply_inl_add_inr (Q : QuadraticForm K (ι → K)) (v w : ι → K) :
    Q.extendScalars (DualNumber K) (fun j ↦ TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j)) =
      TrivSqZeroExt.inl (Q v) + TrivSqZeroExt.inr (polar Q v w) := by
  let f := algebraMap K (DualNumber K)
  let ε : DualNumber K := DualNumber.eps
  have hinr (r : K) : TrivSqZeroExt.inr r = ε * f r := by
    rw [DualNumber.inr_eq_smul_eps, mul_comm, TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.inl_mul_eq_smul]
  have hpoint : (fun j ↦ TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j)) =
      f ∘ v + ε • (f ∘ w) := by
    funext j
    simp only [hinr, f, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
      TrivSqZeroExt.algebraMap_eq_inl, smul_eq_mul]
  rw [hpoint, QuadraticMap.map_add (Q.extendScalars (DualNumber K)),
    extendScalars_apply_algebraMap_comp, extendScalars_apply_smul_algebraMap_comp,
    polar_smul_right, polar_extendScalars_algebraMap_comp]
  simp only [hinr, f, smul_eq_mul, ε, DualNumber.eps_pow_two, zero_mul, add_zero,
    TrivSqZeroExt.algebraMap_eq_inl]

/-- The Gram matrix of the polar form of the extension is the image of the Gram matrix of the
polar form of {lean}`Q`. -/
@[simp]
theorem toMatrix'_polarBilin_extendScalars (Q : QuadraticForm K (ι → K)) :
    BilinForm.toMatrix' (polarBilin (extendScalars L Q)) =
      (BilinForm.toMatrix' (polarBilin Q)).map (algebraMap K L) := by
  ext i j
  rw [Matrix.map_apply, BilinForm.toMatrix'_apply, BilinForm.toMatrix'_apply,
    polarBilin_apply_apply, polarBilin_apply_apply, Pi.single_one_eq_algebraMap_comp K i,
    Pi.single_one_eq_algebraMap_comp K j, polar_extendScalars_algebraMap_comp]

/-- The coordinate polynomial of the extension is the coordinate polynomial of {lean}`Q` with its
coefficients mapped into {lean}`L`. -/
theorem toMvPolynomial_extendScalars (Q : QuadraticForm K (ι → K)) :
    (extendScalars L Q).toMvPolynomial = MvPolynomial.map (algebraMap K L) Q.toMvPolynomial := by
  rw [toMvPolynomial_def, toMvPolynomial_def, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.single_one_eq_algebraMap_comp K i, extendScalars_apply_algebraMap_comp]
    simp
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    induction ij using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk]
      rw [Pi.single_one_eq_algebraMap_comp K i,
        Pi.single_one_eq_algebraMap_comp K j, polar_extendScalars_algebraMap_comp]
      simp

/-- The extension evaluates the coordinate polynomial of {lean}`Q` at points of {lean}`L`. -/
theorem extendScalars_apply_eq_aeval (Q : QuadraticForm K (ι → K)) (x : ι → L) :
    extendScalars L Q x = MvPolynomial.aeval x Q.toMvPolynomial := by
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, ← toMvPolynomial_extendScalars,
    eval_toMvPolynomial]

/-- The partial derivative in coordinate {lean}`i` at {lean}`x` is the polar pairing of {lean}`x`
with the {lean}`i`-th basis vector. -/
@[simp]
theorem _root_.QuadraticMap.eval_pderiv_toMvPolynomial (Q : QuadraticForm K (ι → K))
    (x : ι → K) (i : ι) :
    MvPolynomial.eval x (MvPolynomial.pderiv i Q.toMvPolynomial) =
      Q.polarBilin x (Pi.single i 1) := by
  let e : ι → K := Pi.single i 1
  have h := MvPolynomial.aeval_inl_add_inr Q.toMvPolynomial x e
  rw [← Q.extendScalars_apply_eq_aeval (DualNumber K), Q.extendScalars_apply_inl_add_inr] at h
  simpa [e, Pi.single_apply] using (congrArg TrivSqZeroExt.snd h).symm

/-- An algebra homomorphism {lean}`L →ₐ[K] M` carries values of the extension to {lean}`L` to values
of the extension to {lean}`M`. -/
theorem map_extendScalars {M : Type*} [CommRing M] [Algebra K M] (Q : QuadraticForm K (ι → K))
    (f : L →ₐ[K] M) (x : ι → L) : f (extendScalars L Q x) = extendScalars M Q (f ∘ x) := by
  rw [extendScalars_apply_eq_aeval, extendScalars_apply_eq_aeval, MvPolynomial.comp_aeval_apply]
  rfl

/-- Extending scalars from {lean}`K` to itself does nothing. -/
@[simp]
theorem extendScalars_self (Q : QuadraticForm K (ι → K)) : extendScalars K Q = Q :=
  ((eq_extendScalars_iff K).2 fun v ↦ by simp).symm

/-- Extending scalars along a tower $`K \to L \to M` in two steps is extending them in one step. -/
@[simp]
theorem extendScalars_extendScalars (M : Type*) [CommRing M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] (Q : QuadraticForm K (ι → K)) :
    extendScalars M (extendScalars L Q) = extendScalars M Q := by
  refine (eq_extendScalars_iff M).2 fun v ↦ ?_
  have hcomp : algebraMap K M ∘ v = algebraMap L M ∘ (algebraMap K L ∘ v) := by
    ext i
    simp [← IsScalarTower.algebraMap_apply]
  rw [hcomp, extendScalars_apply_algebraMap_comp, extendScalars_apply_algebraMap_comp,
    ← IsScalarTower.algebraMap_apply]

@[simp]
theorem extendScalars_zero : extendScalars L (0 : QuadraticForm K (ι → K)) = 0 :=
  ((eq_extendScalars_iff L).2 fun v ↦ by simp).symm

@[simp]
theorem extendScalars_add (Q₁ Q₂ : QuadraticForm K (ι → K)) :
    extendScalars L (Q₁ + Q₂) = extendScalars L Q₁ + extendScalars L Q₂ :=
  ((eq_extendScalars_iff L).2 fun v ↦ by simp).symm

@[simp]
theorem extendScalars_smul (c : K) (Q : QuadraticForm K (ι → K)) :
    extendScalars L (c • Q) = algebraMap K L c • extendScalars L Q :=
  ((eq_extendScalars_iff L).2 fun v ↦ by simp [Algebra.smul_def]).symm

/-- The extension of a diagonal form is the diagonal form with the coefficients mapped into
{lean}`L`. -/
@[simp]
theorem extendScalars_weightedSumSquares (w : ι → K) :
    extendScalars L (weightedSumSquares K w) = weightedSumSquares L (algebraMap K L ∘ w) :=
  ((eq_extendScalars_iff L).2 fun v ↦ by simp [weightedSumSquares_apply]).symm

/-- The extension of the binary form $`[a, b] = a x^2 + x y + b y^2` is $`[a, b]` with the
coefficients mapped into {lean}`L`; the mixed term $`x y` survives. In particular the hyperbolic
plane $`x y = [0, 0]` extends to the hyperbolic plane. -/
@[simp]
theorem extendScalars_binaryQuadraticForm (a b : K) :
    extendScalars L (TauCeti.binaryQuadraticForm K a b) =
      TauCeti.binaryQuadraticForm L (algebraMap K L a) (algebraMap K L b) :=
  ((eq_extendScalars_iff L).2 fun v ↦ by simp [TauCeti.binaryQuadraticForm_apply]).symm

/-- Read on $`L \otimes_{K} (\iota \to K)`, the extension sends $`c \otimes v` to $`c^2 Q(v)`. -/
theorem extendScalars_piScalarRight_tmul (Q : QuadraticForm K (ι → K)) (c : L) (v : ι → K) :
    extendScalars L Q (TensorProduct.piScalarRight K L L ι (c ⊗ₜ v)) =
      c ^ 2 * algebraMap K L (Q v) := by
  rw [TensorProduct.piScalarRight_tmul_eq_smul, extendScalars_apply_smul_algebraMap_comp]

/-- Precomposition with a linear map commutes with extension: the extension of $`Q \circ f` is the
extension of {lean}`Q` composed with the base change of {lean}`f`, read in coordinates. -/
theorem extendScalars_comp (Q : QuadraticForm K (κ → K)) (f : (ι → K) →ₗ[K] κ → K) :
    extendScalars L (Q.comp f) = (extendScalars L Q).comp
      ((TensorProduct.piScalarRight K L L κ).toLinearMap ∘ₗ f.baseChange L ∘ₗ
        (TensorProduct.piScalarRight K L L ι).symm.toLinearMap) := by
  refine ((eq_extendScalars_iff L).2 fun v ↦ ?_).symm
  rw [QuadraticMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    TensorProduct.piScalarRight_symm_algebraMap_comp, LinearMap.baseChange_tmul,
    TensorProduct.piScalarRight_one_tmul, extendScalars_apply_algebraMap_comp,
    QuadraticMap.comp_apply]

/-- The extension of an orthogonal sum $`Q_1 \bot Q_2`, written in the coordinates
$`\iota \oplus \kappa`, is the orthogonal sum of the extensions. -/
theorem extendScalars_prod (Q₁ : QuadraticForm K (ι → K)) (Q₂ : QuadraticForm K (κ → K)) :
    extendScalars L
        ((Q₁.prod Q₂).comp (LinearEquiv.sumArrowLequivProdArrow ι κ K K).toLinearMap) =
      ((extendScalars L Q₁).prod (extendScalars L Q₂)).comp
        (LinearEquiv.sumArrowLequivProdArrow ι κ L L).toLinearMap := by
  refine ((eq_extendScalars_iff L).2 fun v ↦ ?_).symm
  simp [LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow, Function.comp_assoc]

/-- An isometry $`Q_1 \cong Q_2` of quadratic forms on coordinate spaces induces an isometry of
their extensions to {lean}`L`. The underlying linear equivalence is the scalar extension
{name}`LinearEquiv.extendScalarsPi` of the given one; it carries
$`\operatorname{algebraMap}(K, L) \circ v` to $`\operatorname{algebraMap}(K, L) \circ e(v)`. -/
def _root_.QuadraticMap.IsometryEquiv.extendScalars {Q₁ : QuadraticForm K (ι → K)}
    {Q₂ : QuadraticForm K (κ → K)} (e : Q₁.IsometryEquiv Q₂) :
    (QuadraticForm.extendScalars L Q₁).IsometryEquiv (QuadraticForm.extendScalars L Q₂) where
  toLinearEquiv := e.toLinearEquiv.extendScalarsPi L
  map_app' x := by
    have h : (QuadraticForm.extendScalars L Q₂).comp
        (e.toLinearEquiv.extendScalarsPi L).toLinearMap = QuadraticForm.extendScalars L Q₁ := by
      refine (eq_extendScalars_iff L).2 fun v ↦ ?_
      rw [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.extendScalarsPi_apply_algebraMap_comp, extendScalars_apply_algebraMap_comp,
        QuadraticMap.IsometryEquiv.coe_toLinearEquiv, e.map_app]
    exact DFunLike.congr_fun h x

/-- The linear equivalence underlying the induced isometry of extensions is the scalar extension
{name}`LinearEquiv.extendScalarsPi` of the linear equivalence underlying the given isometry. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.toLinearEquiv_extendScalars
    {Q₁ : QuadraticForm K (ι → K)} {Q₂ : QuadraticForm K (κ → K)} (e : Q₁.IsometryEquiv Q₂) :
    (e.extendScalars L).toLinearEquiv = e.toLinearEquiv.extendScalarsPi L :=
  (rfl)

/-- The induced isometry of extensions carries a vector with coordinates in {lean}`K` to the image
of that vector. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.extendScalars_apply_algebraMap_comp
    {Q₁ : QuadraticForm K (ι → K)} {Q₂ : QuadraticForm K (κ → K)} (e : Q₁.IsometryEquiv Q₂)
    (v : ι → K) : e.extendScalars L (algebraMap K L ∘ v) = algebraMap K L ∘ e v :=
  e.toLinearEquiv.extendScalarsPi_apply_algebraMap_comp L v

/-- The identity isometry induces the identity isometry of extensions. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.extendScalars_refl (Q : QuadraticForm K (ι → K)) :
    (QuadraticMap.IsometryEquiv.refl Q).extendScalars L =
      QuadraticMap.IsometryEquiv.refl (extendScalars L Q) :=
  DFunLike.ext _ _ fun x ↦ by
    rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
      QuadraticMap.IsometryEquiv.toLinearEquiv_extendScalars]
    exact DFunLike.congr_fun (LinearEquiv.extendScalarsPi_refl (R := K) L) x

/-- A composite of isometries induces the composite of the induced isometries. -/
theorem _root_.QuadraticMap.IsometryEquiv.extendScalars_trans {μ : Type*} [Fintype μ]
    [DecidableEq μ] {Q₁ : QuadraticForm K (ι → K)} {Q₂ : QuadraticForm K (κ → K)}
    {Q₃ : QuadraticForm K (μ → K)} (e : Q₁.IsometryEquiv Q₂) (f : Q₂.IsometryEquiv Q₃) :
    (e.trans f).extendScalars L = (e.extendScalars L).trans (f.extendScalars L) :=
  DFunLike.ext _ _ fun x ↦ by
    rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
      QuadraticMap.IsometryEquiv.toLinearEquiv_extendScalars]
    exact DFunLike.congr_fun (e.toLinearEquiv.extendScalarsPi_trans L f.toLinearEquiv) x

/-- The inverse of an isometry induces the inverse of the induced isometry. -/
theorem _root_.QuadraticMap.IsometryEquiv.extendScalars_symm {Q₁ : QuadraticForm K (ι → K)}
    {Q₂ : QuadraticForm K (κ → K)} (e : Q₁.IsometryEquiv Q₂) :
    e.symm.extendScalars L = (e.extendScalars L).symm :=
  DFunLike.ext _ _ fun x ↦ by
    rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
      QuadraticMap.IsometryEquiv.toLinearEquiv_extendScalars]
    exact DFunLike.congr_fun (e.toLinearEquiv.extendScalarsPi_symm L) x

/-- Isometric forms have isometric extensions. -/
theorem _root_.QuadraticMap.Equivalent.extendScalars {Q₁ : QuadraticForm K (ι → K)}
    {Q₂ : QuadraticForm K (κ → K)} (h : Q₁.Equivalent Q₂) :
    (QuadraticForm.extendScalars L Q₁).Equivalent (QuadraticForm.extendScalars L Q₂) :=
  let ⟨e⟩ := h
  ⟨e.extendScalars L⟩

/-- The extension of a form on a space with a finite basis, computed in the coordinates of a
basis, does not depend on the basis up to isometry. -/
theorem equivalent_extendScalars_basisRepr {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (b : Module.Basis ι K V) (b' : Module.Basis κ K V) :
    (extendScalars L (Q.basisRepr b)).Equivalent (extendScalars L (Q.basisRepr b')) :=
  ⟨((Q.isometryEquivBasisRepr b).symm.trans (Q.isometryEquivBasisRepr b')).extendScalars L⟩

/-- If {lean}`Q` is isotropic over {lean}`K`, then its extension is isotropic over any faithful
{lean}`K`-algebra. -/
theorem not_anisotropic_extendScalars [FaithfulSMul K L] {Q : QuadraticForm K (ι → K)}
    (hQ : ¬ Q.Anisotropic) : ¬ (extendScalars L Q).Anisotropic := by
  intro h
  refine hQ fun v hv ↦ ?_
  have hinj := FaithfulSMul.algebraMap_injective K L
  have : algebraMap K L ∘ v = 0 := h _ (by rw [extendScalars_apply_algebraMap_comp, hv, map_zero])
  ext i
  exact hinj (by simpa using congr_fun this i)

/-- With $`2` invertible, the coordinate extension, read on $`L \otimes_{K} (\iota \to K)`, is
Mathlib's {name}`QuadraticForm.baseChange`. -/
theorem extendScalars_comp_piScalarRight [Invertible (2 : K)] (Q : QuadraticForm K (ι → K)) :
    (extendScalars L Q).comp (TensorProduct.piScalarRight K L L ι).toLinearMap =
      Q.baseChange L :=
  baseChange_ext fun v ↦ by
    rw [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.piScalarRight_one_tmul,
      extendScalars_apply_algebraMap_comp, baseChange_tmul, mul_one,
      Algebra.algebraMap_eq_smul_one]

/-- With $`2` invertible, the coordinate extension is isometric to Mathlib's
{name}`QuadraticForm.baseChange`, through the identification
$`L \otimes_{K} (\iota \to K) \simeq (\iota \to L)`. -/
def isometryEquivBaseChangeExtendScalars [Invertible (2 : K)] (Q : QuadraticForm K (ι → K)) :
    (Q.baseChange L).IsometryEquiv (extendScalars L Q) where
  toLinearEquiv := TensorProduct.piScalarRight K L L ι
  map_app' x := DFunLike.congr_fun (extendScalars_comp_piScalarRight L Q) x

@[simp]
theorem isometryEquivBaseChangeExtendScalars_tmul [Invertible (2 : K)]
    (Q : QuadraticForm K (ι → K)) (c : L) (v : ι → K) :
    isometryEquivBaseChangeExtendScalars L Q (c ⊗ₜ v) = c • (algebraMap K L ∘ v) := by
  rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
  simp only [isometryEquivBaseChangeExtendScalars]
  ext i
  simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Algebra.smul_def, mul_comm]

section Basis

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The scalar extension of a quadratic form {lean}`Q` on a space {lean}`V` with a finite basis
{lean}`b` to $`L \otimes_{K} V`: the coordinate extension of {lean}`Q.basisRepr b`, transported
along the base change of the coordinates of {lean}`b`. It does not depend on {lean}`b`
({forward}`QuadraticForm.extendScalarsOfBasis_eq`). -/
def extendScalarsOfBasis (Q : QuadraticForm K V) (b : Module.Basis ι K V) :
    QuadraticForm L (L ⊗[K] V) :=
  (extendScalars L (Q.basisRepr b)).comp
    ((TensorProduct.piScalarRight K L L ι).toLinearMap ∘ₗ b.equivFun.toLinearMap.baseChange L)

/-- The scalar extension through a basis sends $`c \otimes v` to $`c^2 Q(v)`. -/
@[simp]
theorem extendScalarsOfBasis_tmul (Q : QuadraticForm K V) (b : Module.Basis ι K V) (c : L)
    (v : V) : extendScalarsOfBasis L Q b (c ⊗ₜ v) = c ^ 2 * algebraMap K L (Q v) := by
  rw [extendScalarsOfBasis, QuadraticMap.comp_apply, LinearMap.comp_apply,
    LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    extendScalars_piScalarRight_tmul, ← (Q.isometryEquivBasisRepr b).map_app v]
  rfl

/-- *Independence of the basis.* The scalar extension through a basis does not depend on the basis:
both extensions send $`c \otimes v` to $`c^2 Q(v)`, and quadratic forms on $`L \otimes_{K} V`
agreeing on pure tensors are equal. -/
theorem extendScalarsOfBasis_eq (Q : QuadraticForm K V) (b : Module.Basis ι K V)
    (b' : Module.Basis κ K V) : extendScalarsOfBasis L Q b = extendScalarsOfBasis L Q b' :=
  baseChange_ext fun v ↦ by rw [extendScalarsOfBasis_tmul, extendScalarsOfBasis_tmul]

/-- With $`2` invertible, the scalar extension through a basis is Mathlib's
{name}`QuadraticForm.baseChange`. -/
theorem extendScalarsOfBasis_eq_baseChange [Invertible (2 : K)] (Q : QuadraticForm K V)
    (b : Module.Basis ι K V) : extendScalarsOfBasis L Q b = Q.baseChange L :=
  baseChange_ext fun v ↦ by
    rw [extendScalarsOfBasis_tmul, baseChange_tmul, one_pow, one_mul, mul_one,
      Algebra.algebraMap_eq_smul_one]

end Basis

end CommRing

section Field

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Nondegeneracy in coordinates is preserved and reflected by scalar extension
from a field to a nonzero reduced algebra. -/
@[simp]
theorem nondegenerate_extendScalars_iff (A : Type*) [CommRing A] [Algebra K A]
    [Nontrivial A] [IsReduced A] (Q : QuadraticForm K (ι → K)) :
    (Q.extendScalars A).Nondegenerate ↔ Q.Nondegenerate := by
  let e := TensorProduct.piScalarRight K A A ι
  have he : (Q.extendScalars A).comp e.toLinearMap = Q.freeBaseChange A :=
    eq_freeBaseChange_iff.mpr fun v ↦ by
      rw [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.piScalarRight_one_tmul, extendScalars_apply_algebraMap_comp]
  have hnd := ((Q.extendScalars A).isometryEquivOfCompLinearEquiv e).nondegenerate_iff
  simpa only [he, nondegenerate_freeBaseChange_iff] using hnd

end Field

section IsDomain

variable {K : Type*} (L : Type*) [CommRing K] [IsDomain K] [CommRing L] [IsDomain L]
variable [Algebra K L] [FaithfulSMul K L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extension from a domain to a domain along an injective algebra map preserves and reflects
nonsingularity: the polar form of the extension is nondegenerate exactly when the polar form of
{lean}`Q` is. This covers every extension of fields. -/
theorem nondegenerate_polarBilin_extendScalars_iff {Q : QuadraticForm K (ι → K)} :
    (polarBilin (extendScalars L Q)).Nondegenerate ↔ (polarBilin Q).Nondegenerate := by
  refine BilinForm.nondegenerate_toMatrix'_iff.symm.trans
    (Iff.trans ?_ BilinForm.nondegenerate_toMatrix'_iff)
  rw [Matrix.nondegenerate_iff_det_ne_zero, Matrix.nondegenerate_iff_det_ne_zero,
    toMatrix'_polarBilin_extendScalars, ← (algebraMap K L).mapMatrix_apply,
    ← RingHom.map_det, ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K L)]

end IsDomain

end QuadraticForm
