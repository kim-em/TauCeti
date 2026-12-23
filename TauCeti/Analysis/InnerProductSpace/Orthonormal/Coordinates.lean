/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.Complex.Realification.Index
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthonormal coordinates

This module describes coordinates in an orthonormal basis of an inner product space over
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`: coordinates adapted to a given vector, rotated real
coordinates in a complex inner product space, and complex coordinates in an orthonormal frame of an
even-dimensional real inner product space.

For an orthonormal basis $`b`, the $`i`-th coordinate functional of the underlying basis is the
inner product with $`b(i)`.

In a finite-dimensional inner product space, an orthonormal coordinate system can be chosen so
that the inner product with a given vector is its norm times any prescribed coordinate.

For an orthonormal basis $`b` of a complex inner product space $`E`, indexed by a finite type
$`\iota`, and complex scalars $`\omega j` of modulus one, the real and imaginary parts of the
rotated coordinates $`\overline{\omega(j)}\,\langle b(j), v\rangle` are real coordinates on $`E`:
they form a real linear equivalence $`E \simeq_{\mathbb{R}} (\iota \oplus \iota \to \mathbb{R})`.
Rotating each coordinate so that $`c j \omega j^2` is real diagonalizes the real quadratic form
$`\operatorname{Re}\left(\sum_j c(j)\,\langle b(j), v\rangle^2\right)` in these real coordinates.

## Main definitions

* {forward}`OrthonormalBasis.rotatedRealCoords`: the real and imaginary parts of the rotated
  coordinates $`\overline{\omega(j)}\,\langle b(j), v\rangle`, as a real linear equivalence
  $`E \simeq_{\mathbb{R}} (\iota \oplus \iota \to \mathbb{R})`.
* {forward}`OrthonormalBasis.complexCoords`: for an orthonormal basis $`b` of a real inner product
  space of dimension $`2 \cdot n`, the complex coordinates
  $`\langle b(2 \cdot j), v\rangle + \langle b(2 \cdot j + 1), v\rangle\, i`, as a real linear
  equivalence $`V \simeq_{\mathbb{R}} \mathbb{C}^n`. In dimension four these are
  $`(\langle b_0, v\rangle + \langle b_1, v\rangle\, i, \langle b_2, v\rangle + \langle b_3, v\rangle\, i)`
  ({forward}`OrthonormalBasis.complexCoords_two_apply`). They preserve norms
  ({forward}`OrthonormalBasis.norm_toLp_complexCoords`) and are natural under linear isometries
  ({forward}`OrthonormalBasis.complexCoords_map_apply`).

## Main statements

* {forward}`OrthonormalBasis.toBasis_coord`: the coordinate functional {name}`Module.Basis.coord`
  $`i` of {name}`OrthonormalBasis.toBasis` of $`b` is {name}`innerₛₗ` over 𝕜 applied to $`b(i)`.
* {forward}`OrthonormalBasis.toContinuousLinearMap_toBasis_coord`: as a continuous linear map on a
  finite-dimensional space, {name}`Module.Basis.coord` $`i` of {name}`OrthonormalBasis.toBasis` of
  $`b` is $`\operatorname{innerSL}(\mathbb{k}, b(i))`.
* {forward}`OrthonormalBasis.toLinearMapₛₗ₂_one_eq_innerₛₗ`: the sesquilinear form making
  {name}`OrthonormalBasis.toBasis` of $`b` orthonormal is {name}`innerₛₗ` over 𝕜.
* {forward}`OrthonormalBasis.exists_clm_norm_le_one_and_repr_eq`: each coordinate of a real
  orthonormal basis is a complex-valued continuous real-linear form of norm at most one.
* {forward}`OrthonormalBasis.subsingleton_of_isEmpty`: a space with an orthonormal basis indexed by
  an empty type is trivial.
* {forward}`OrthonormalBasis.repr_apply_of_eigenbasis`: in an orthonormal eigenbasis of a linear map
  $`S`, the coordinates of $`S(x)` are those of $`x` scaled by the eigenvalues.
* {forward}`OrthonormalBasis.linearMap_eq_of_forall_inner_ne_zero_imp_eigenvalues_eq`: linear maps
  agree if pairs from a chosen orthonormal eigenbasis of the first map and a chosen
  eigenbasis of the second with nonzero inner product have equal eigenvalues.
* {forward}`OrthonormalBasis.eq_of_repr_ne_zero_of_apply_eq_smul`: a nonzero coordinate of an
  eigenvector in an orthonormal eigenbasis identifies its eigenvalue.
* {forward}`OrthonormalBasis.norm_sq_smul_eq_inner_smul`: if the coordinates of $`x` and $`y`
  satisfy $`x_i y_j = x_j y_i`, then $`\|x\|^2 y = \langle x, y\rangle x`.
* {forward}`OrthonormalBasis.toBasis_equiv_refl`: for two finite orthonormal bases over the same
  index type, {name (full := Module.Basis.equiv)}`Basis.equiv` along {name}`Equiv.refl` agrees with
  $`\operatorname{repr}_c^{-1} \circ \operatorname{repr}_{d_0}`.
* {forward}`LinearMap.toMatrix_orthonormalBasis_apply`: the entries of the matrix of a linear map in
  orthonormal bases $`(b_j)` and $`(c_i)` are $`\langle c_i, T(b_j)\rangle`.
* {forward}`TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval`: for a vector $`v` and a
  prescribed coordinate $`i`, there is a linear isometry equivalence $`f` with
  $`\langle v, x\rangle = \|v\| \cdot f(x)(i)` for all $`x`.
* {forward}`LinearIsometryEquiv.symm_apply_eq_sum_inner`: the coordinates of $`\varphi^{-1} w` in an
  orthonormal basis $`(o_i)`, for a linear isometric equivalence $`\varphi`, are the inner products
  $`\langle \varphi(o_i), w\rangle`.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

/-- Choose orthonormal coordinates in which the inner product with {lean}`v` is its norm times the
prescribed coordinate {lean}`i`. This also holds for $`v = 0`. For $`v \ne 0`, coordinate {lean}`i`
is therefore the inner product with the unit vector {lean}`(‖v‖⁻¹ : 𝕜) • v`. -/
theorem exists_linearIsometryEquiv_inner_eq_norm_mul_eval {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (v : E) (i : Fin (Module.finrank 𝕜 E)) :
    ∃ f : E ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)),
      ∀ x, ⟪v, x⟫_𝕜 = ‖v‖ * f x i := by
  -- In infinite dimension `finrank = 0`, so there is no coordinate `i`.
  have : FiniteDimensional 𝕜 E := Module.finite_of_finrank_pos (Fin.pos i)
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨(stdOrthonormalBasis 𝕜 E).repr, by simp⟩
  -- Extend the unit vector `‖v‖⁻¹ • v` to an orthonormal basis whose `i`-th vector it is, by
  -- Mathlib's `Orthonormal.exists_orthonormalBasis_extension_of_card_eq`.
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (Fintype.card_fin _).symm (v := fun _ ↦ (‖v‖⁻¹ : 𝕜) • v) (s := {i})
    (orthonormal_subsingleton_iff.mpr fun _ ↦ norm_smul_inv_norm (𝕜 := 𝕜) hv)
  refine ⟨b.repr, fun x ↦ ?_⟩
  rw [b.repr_apply_apply, hb i (Set.mem_singleton i), inner_smul_left, ← mul_assoc]
  simp [hv]

end TauCeti

namespace OrthonormalBasis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- The {lean}`i`-th coordinate functional of an orthonormal basis is the inner product with its
{lean}`i`-th vector. -/
@[simp]
theorem toBasis_coord (b : OrthonormalBasis ι 𝕜 E) (i : ι) :
    b.toBasis.coord i = innerₛₗ 𝕜 (b i) :=
  LinearMap.ext fun v ↦ (b.coe_toBasis_repr_apply v i).trans (b.repr_apply_apply v i)

/-- The coordinate functional of a real orthonormal basis, expressed using the real bilinear
inner product. -/
theorem toBasis_coord_real {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis ι ℝ F) (i : ι) :
    b.toBasis.coord i = innerₗ F (b i) := by
  ext v
  simp only [toBasis_coord, innerₛₗ_apply_apply, innerₗ_apply_apply]

/-- As a continuous linear map on a finite-dimensional inner product space, the {lean}`i`-th
coordinate functional of an orthonormal basis {lean}`b` is {lean}`innerSL 𝕜 (b i)`. -/
theorem toContinuousLinearMap_toBasis_coord [FiniteDimensional 𝕜 E]
    (b : OrthonormalBasis ι 𝕜 E) (i : ι) :
    LinearMap.toContinuousLinearMap (b.toBasis.coord i) = innerSL 𝕜 (b i) := by
  ext v; simp

/-- The sesquilinear form making the underlying basis of an orthonormal basis orthonormal is the
inner product {name}`innerₛₗ` over 𝕜. -/
@[simp]
theorem toLinearMapₛₗ₂_one_eq_innerₛₗ [DecidableEq ι] (b : OrthonormalBasis ι 𝕜 E) :
    Matrix.toLinearMapₛₗ₂ (starRingEnd 𝕜) b.toBasis b.toBasis (1 : Matrix ι ι 𝕜) =
      innerₛₗ 𝕜 := by
  refine LinearMap.ext_basis b.toBasis b.toBasis fun i j ↦ ?_
  rw [Matrix.toLinearMapₛₗ₂_apply_basis, Matrix.one_apply, innerₛₗ_apply_apply, b.coe_toBasis,
    orthonormal_iff_ite.mp b.orthonormal i j]

/-- The {lean}`i`-th coordinate $`y \mapsto b_i(y)` of a real orthonormal basis, as a complex-valued
continuous real-linear form of norm at most one. -/
theorem exists_clm_norm_le_one_and_repr_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (b : OrthonormalBasis ι ℝ F) (i : ι) :
    ∃ A : F →L[ℝ] ℂ, ‖A‖ ≤ 1 ∧ ∀ y, ((b.toBasis.repr y i : ℝ) : ℂ) = A y := by
  refine ⟨Complex.ofRealCLM.comp (innerSL ℝ (b i)), ?_, fun y ↦ by simp [b.repr_apply_apply]⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  simpa [b.orthonormal.1 i] using norm_inner_le_norm (𝕜 := ℝ) (b i) y

/-- The space carrying an orthonormal basis indexed by an empty type is trivial. -/
theorem subsingleton_of_isEmpty [IsEmpty ι] (b : OrthonormalBasis ι 𝕜 E) : Subsingleton E :=
  b.repr.toEquiv.subsingleton

/-- The coordinates of {lean}`S x` in an orthonormal eigenbasis of {lean}`S` are the coordinates of
{lean}`x` scaled by the eigenvalues. -/
theorem repr_apply_of_eigenbasis (b : OrthonormalBasis ι 𝕜 E) (S : E →ₗ[𝕜] E) {μ : ι → 𝕜}
    (hb : ∀ i, S (b i) = μ i • b i) (x : E) (i : ι) :
    b.repr (S x) i = μ i * b.repr x i := by
  classical
  conv_lhs => rw [← b.sum_repr x]
  simp [map_sum, hb, smul_smul, mul_comm, Pi.single_apply]

/-- Two linear maps are equal if pairs from a chosen orthonormal eigenbasis of the first
and a chosen eigenbasis of the second with nonzero inner product have equal eigenvalues.
The second basis need not be orthonormal. -/
theorem linearMap_eq_of_forall_inner_ne_zero_imp_eigenvalues_eq
    (u : OrthonormalBasis ι 𝕜 E) {κ : Type*} (v : Module.Basis κ 𝕜 E)
    {T S : E →ₗ[𝕜] E} {α : ι → 𝕜} {β : κ → 𝕜}
    (hu : ∀ i, T (u i) = α i • u i) (hv : ∀ j, S (v j) = β j • v j)
    (h : ∀ i j, ⟪u i, v j⟫_𝕜 ≠ 0 → α i = β j) : T = S := by
  refine v.ext fun j ↦ ?_
  rw [hv]
  refine u.repr.injective (PiLp.ext fun i ↦ ?_)
  rw [u.repr_apply_of_eigenbasis T hu]
  simp only [OrthonormalBasis.repr_apply_apply, inner_smul_right]
  by_cases hij : ⟪u i, v j⟫_𝕜 = 0
  · simp [hij]
  · rw [h i j hij]

/-- In an orthonormal eigenbasis of {lean}`S`, a nonzero {lean}`i`-th coordinate of a vector
satisfying {lean}`S x = c • x` forces the {lean}`i`-th basis eigenvalue to equal {lean}`c`. -/
theorem eq_of_repr_ne_zero_of_apply_eq_smul (b : OrthonormalBasis ι 𝕜 E) {S : E →ₗ[𝕜] E}
    {μ : ι → 𝕜} (hb : ∀ i, S (b i) = μ i • b i) {x : E} {c : 𝕜}
    (hx : S x = c • x) {i : ι} (hi : b.repr x i ≠ 0) : μ i = c := by
  apply mul_right_cancel₀ hi
  rw [← b.repr_apply_of_eigenbasis S hb x i, hx]
  simp only [OrthonormalBasis.repr_apply_apply, inner_smul_right]

/-- If the coordinates of {lean}`x` and {lean}`y` in an orthonormal basis satisfy
$`x_i y_j = x_j y_i`, then $`\|x\|^2 y = \langle x, y\rangle x`. -/
theorem norm_sq_smul_eq_inner_smul (b : OrthonormalBasis ι 𝕜 E) {x y : E}
    (h : ∀ i j, ⟪b i, x⟫_𝕜 * ⟪b j, y⟫_𝕜 = ⟪b j, x⟫_𝕜 * ⟪b i, y⟫_𝕜) :
    ((‖x‖ : 𝕜) ^ 2) • y = ⟪x, y⟫_𝕜 • x := by
  refine b.repr.injective ?_
  ext j
  simp only [OrthonormalBasis.repr_apply_apply, inner_smul_right]
  rw [← inner_self_eq_norm_sq_to_K, ← b.sum_inner_mul_inner x x, ← b.sum_inner_mul_inner x y]
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h, mul_comm ⟪b j, x⟫_𝕜]

/-- For two orthonormal bases indexed by the same finite type, the algebraic
{name (full := Module.Basis.equiv)}`Basis.equiv` along {lean}`Equiv.refl ι` coincides with
{lean}`d₀.repr.trans c.repr.symm`. -/
theorem toBasis_equiv_refl {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (d₀ : OrthonormalBasis ι 𝕜 E) (c : OrthonormalBasis ι 𝕜 F) :
    d₀.toBasis.equiv c.toBasis (Equiv.refl ι) = (d₀.repr.trans c.repr.symm).toLinearEquiv := by
  classical
  refine LinearEquiv.toLinearMap_injective (d₀.toBasis.ext fun i ↦ ?_)
  rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply]
  simp

end OrthonormalBasis

open Complex ComplexConjugate

namespace OrthonormalBasis

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

/-- The real and imaginary parts of the coordinates $`\overline{\omega(j)}\,\langle b(j), v\rangle`
in an orthonormal basis {lean}`b`, rotated by complex scalars $`\omega j` of modulus one, as a real
linear equivalence. -/
noncomputable def rotatedRealCoords (b : OrthonormalBasis ι ℂ E) (ω : ι → ℂ)
    (hω : ∀ j, ω j * conj (ω j) = 1) : E ≃ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun v := Sum.elim (fun j ↦ (conj (ω j) * ⟪b j, v⟫_ℂ).re) (fun j ↦ (conj (ω j) * ⟪b j, v⟫_ℂ).im)
  invFun u := ∑ j, (ω j * ⟨u (Sum.inl j), u (Sum.inr j)⟩) • b j
  map_add' v w := by ext (j | j) <;> simp [inner_add_right, mul_add]
  map_smul' r v := by
    ext (j | j) <;> simp [← coe_smul, inner_smul_right, mul_left_comm _ (r : ℂ)]
  left_inv v := by
    conv_rhs => rw [← b.sum_repr' v]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Sum.elim_inl, Sum.elim_inr, Complex.eta, ← mul_assoc, hω, one_mul]
  right_inv u := by
    have hk (k : ι) : conj (ω k) * ⟪b k, ∑ j, (ω j * ⟨u (Sum.inl j), u (Sum.inr j)⟩) • b j⟫_ℂ =
        ⟨u (Sum.inl k), u (Sum.inr k)⟩ := by
      rw [b.orthonormal.inner_right_fintype, ← mul_assoc, mul_comm (conj _), hω, one_mul]
    ext (j | j) <;> simp only [hk, Sum.elim_inl, Sum.elim_inr]

/-- The {lean}`Sum.inl j` coordinate of {name}`rotatedRealCoords` is the real part of
$`\overline{\omega(j)}\,\langle b(j), v\rangle`. -/
@[simp]
theorem rotatedRealCoords_apply_inl (b : OrthonormalBasis ι ℂ E) (ω : ι → ℂ)
    (hω : ∀ j, ω j * conj (ω j) = 1) (v : E) (j : ι) :
    b.rotatedRealCoords ω hω v (Sum.inl j) = (conj (ω j) * ⟪b j, v⟫_ℂ).re := by
  rfl

/-- The {lean}`Sum.inr j` coordinate of {name}`rotatedRealCoords` is the imaginary part of
$`\overline{\omega(j)}\,\langle b(j), v\rangle`. -/
@[simp]
theorem rotatedRealCoords_apply_inr (b : OrthonormalBasis ι ℂ E) (ω : ι → ℂ)
    (hω : ∀ j, ω j * conj (ω j) = 1) (v : E) (j : ι) :
    b.rotatedRealCoords ω hω v (Sum.inr j) = (conj (ω j) * ⟪b j, v⟫_ℂ).im := by
  rfl

/-- The inverse of {name}`rotatedRealCoords` sends real coordinates {lean}`u` to the vector whose
rotated coordinate $`\overline{\omega(j)}\,\langle b(j), v\rangle` is
$`u(\operatorname{inl} j) + u(\operatorname{inr} j)\, i`. -/
@[simp]
theorem rotatedRealCoords_symm_apply (b : OrthonormalBasis ι ℂ E) (ω : ι → ℂ)
    (hω : ∀ j, ω j * conj (ω j) = 1) (u : ι ⊕ ι → ℝ) :
    (b.rotatedRealCoords ω hω).symm u = ∑ j, (ω j * ⟨u (Sum.inl j), u (Sum.inr j)⟩) • b j := by
  rfl

end OrthonormalBasis

namespace OrthonormalBasis

open TauCeti (complexRealIndexEquiv)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- *Complex coordinates in a frame.* For an orthonormal basis {lean}`b` of a real inner product
space of dimension $`2 \cdot n`, the complex coordinates
$`\langle b(2 \cdot j), v\rangle + \langle b(2 \cdot j + 1), v\rangle\, i` of a vector $`v`. They
identify {lean}`V` with $`\mathbb{C}^n`, turning the complex structure
$`b(2 \cdot j) \mapsto b(2 \cdot j + 1)` into multiplication by $`i`. They are the frame coordinates
{lean}`b.repr` read through the inverse of the interleaved real coordinates
{lean}`TauCeti.complexEuclideanRealLinearIsometryEquiv n` of $`\mathbb{C}^n`. -/
noncomputable def complexCoords (n : ℕ) (b : OrthonormalBasis (Fin (2 * n)) ℝ V) :
    V ≃ₗ[ℝ] (Fin n → ℂ) :=
  (b.repr.trans (TauCeti.complexEuclideanRealLinearIsometryEquiv n).symm).toLinearEquiv.trans
    (WithLp.linearEquiv 2 ℝ (Fin n → ℂ))

/-- The {lean}`j`-th complex coordinate of {lean}`v` is
$`\langle b(2 \cdot j), v\rangle + \langle b(2 \cdot j + 1), v\rangle\, i`. -/
@[simp]
theorem complexCoords_apply {n : ℕ} (b : OrthonormalBasis (Fin (2 * n)) ℝ V) (v : V)
    (j : Fin n) :
    b.complexCoords n v j =
      inner ℝ (b (complexRealIndexEquiv n (j, 0))) v +
        inner ℝ (b (complexRealIndexEquiv n (j, 1))) v * Complex.I := by
  simp only [complexCoords, LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.trans_apply, WithLp.coe_linearEquiv]
  rw [TauCeti.complexEuclideanRealLinearIsometryEquiv_symm_apply, b.repr_apply_apply,
    b.repr_apply_apply]

/-- The inverse of {name}`complexCoords` sends {lean}`z` to
$`\sum_j \operatorname{re}(z_j)\, b(2 \cdot j) + \operatorname{im}(z_j)\, b(2 \cdot j + 1)`. -/
theorem complexCoords_symm_apply {n : ℕ} (b : OrthonormalBasis (Fin (2 * n)) ℝ V)
    (z : Fin n → ℂ) :
    (b.complexCoords n).symm z =
      ∑ j, ((z j).re • b (complexRealIndexEquiv n (j, 0)) +
        (z j).im • b (complexRealIndexEquiv n (j, 1))) := by
  rw [LinearEquiv.symm_apply_eq]
  ext j : 1
  rw [complexCoords_apply]
  apply Complex.ext <;>
    simp [inner_sum, inner_add_right, real_inner_smul_right, b.inner_eq_ite,
      (complexRealIndexEquiv n).injective.eq_iff]

/-- In dimension four, the complex coordinates are
$`(\langle b_0, v\rangle + \langle b_1, v\rangle\, i, \langle b_2, v\rangle + \langle b_3, v\rangle\, i)`.
-/
@[simp]
theorem complexCoords_two_apply (b : OrthonormalBasis (Fin 4) ℝ V) (v : V) :
    b.complexCoords 2 v =
      ![inner ℝ (b 0) v + inner ℝ (b 1) v * Complex.I,
        inner ℝ (b 2) v + inner ℝ (b 3) v * Complex.I] := by
  ext i : 1
  rw [complexCoords_apply]
  -- After rewriting the indices, `rfl` computes the pairs (0, 1) and (2, 3) in `Fin 4`.
  fin_cases i <;> rw [TauCeti.complexRealIndexEquiv_apply_zero,
    TauCeti.complexRealIndexEquiv_apply_one] <;> rfl

/-- The complex coordinates preserve norms: {lean}`fun v ↦ WithLp.toLp 2 (b.complexCoords n v)` is a
real isometry from {lean}`V` onto {lean}`EuclideanSpace ℂ (Fin n)`. -/
@[simp]
theorem norm_toLp_complexCoords {n : ℕ} (b : OrthonormalBasis (Fin (2 * n)) ℝ V) (v : V) :
    ‖WithLp.toLp 2 (b.complexCoords n v)‖ = ‖v‖ :=
  (b.repr.trans (TauCeti.complexEuclideanRealLinearIsometryEquiv n).symm).norm_map v

/-- In dimension four, the inverse of the complex coordinates sends {lean}`z` to
$`(re z_0) b_0 + (im z_0) b_1 + (re z_1) b_2 + (im z_1) b_3`. -/
@[simp]
theorem complexCoords_two_symm_apply (b : OrthonormalBasis (Fin 4) ℝ V) (z : Fin 2 → ℂ) :
    (b.complexCoords 2).symm z =
      (z 0).re • b 0 + (z 0).im • b 1 + (z 1).re • b 2 + (z 1).im • b 3 := by
  rw [complexCoords_symm_apply, Fin.sum_univ_two, ← add_assoc]
  simp only [TauCeti.complexRealIndexEquiv_apply_zero, TauCeti.complexRealIndexEquiv_apply_one]
  -- At j = 0 and j = 1, `2 * j` and `2 * j + 1` reduce to the four `Fin 4` numerals.
  rfl

/-- The complex coordinates are natural under linear isometries: those of {lean}`f v` in the frame
{lean}`b.map f` are those of {lean}`v` in the frame {lean}`b`. -/
@[simp]
theorem complexCoords_map_apply {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    {n : ℕ} (b : OrthonormalBasis (Fin (2 * n)) ℝ V) (f : V ≃ₗᵢ[ℝ] V') (v : V) :
    (b.map f).complexCoords n (f v) = b.complexCoords n v := by
  ext j
  simp [OrthonormalBasis.map_apply, LinearIsometryEquiv.inner_map_map]

end OrthonormalBasis

namespace LinearMap

/-- The $`(i, j)` entry of the matrix of $`T : V \to W` with respect to orthonormal bases $`(b_j)`
of {lean}`V` and $`(c_i)` of {lean}`W` is $`\langle c_i, T(b_j)\rangle`. -/
theorem toMatrix_orthonormalBasis_apply {𝕜 V W : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] (b : OrthonormalBasis ι 𝕜 V)
    (c : OrthonormalBasis κ 𝕜 W) (T : V →ₗ[𝕜] W) (i : κ) (j : ι) :
    toMatrix b.toBasis c.toBasis T i j = ⟪c i, T (b j)⟫_𝕜 := by
  simp [toMatrix_apply, OrthonormalBasis.repr_apply_apply]

end LinearMap

namespace LinearIsometryEquiv

/-- A vector read back through a linear isometric equivalence {lean}`(φ : V ≃ₗᵢ[𝕜] W)`: the
coordinates of $`\varphi^{-1} w` in an orthonormal basis $`(o_i)` of {lean}`V` are the inner
products $`\langle \varphi(o_i), w\rangle`.
-/
theorem symm_apply_eq_sum_inner {𝕜 V W ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [Fintype ι]
    (φ : V ≃ₗᵢ[𝕜] W) (o : OrthonormalBasis ι 𝕜 V) (w : W) :
    φ.symm w = ∑ i, ⟪φ (o i), w⟫_𝕜 • o i := by
  conv_lhs => rw [← o.sum_repr' (φ.symm w)]
  simp only [inner_map_eq_flip]

end LinearIsometryEquiv
