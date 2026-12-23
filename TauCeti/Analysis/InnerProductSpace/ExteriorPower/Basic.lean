/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Algebra.Lie.ExteriorPower
public import TauCeti.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import TauCeti.LinearAlgebra.BilinearForm.ExteriorSquare
public import TauCeti.LinearAlgebra.ExteriorPower.SesquilinearForm
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.Square
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Norms and linear isometries of exterior powers

The exterior powers $`\bigwedge^n E` of a finite-dimensional real inner product space carry
Mathlib's induced inner product, with
$`\langle v_1 \land \cdots \land v_n, w_1 \land \cdots \land w_n \rangle = \det \langle v_j, w_i \rangle`.
This file identifies that inner product with {name}`LinearMap.sesqExteriorPower` of {name}`innerₗ`
for $`E` in degree $`n` and proves that the map $`\bigwedge^n f` induced by a linear isometry $`f`
preserves it, so that rotations of an oriented space act isometrically on its forms, and that
infinitesimal rotations, the skew-adjoint endomorphisms, act skew-adjointly on forms of every
degree. It also records that the norm of a wedge $`v_1 \land \cdots \land v_n` is the volume of the
parallelepiped spanned by the $`v_i`, bounded by Hadamard's inequality. For a real-linear
$`P : E \to \mathbb{C}`, it names the two-vector $`p_1 \land p_2` of the gradients of
$`\operatorname{Re} P` and $`\operatorname{Im} P`, which represents the two-form
$`\operatorname{Im}(\operatorname{conj}(P(u), P, w))`. Finally, it packages the skew endomorphism
$`u \mapsto u \lrcorner F` of a two-vector $`F`, the operator that represents the two-form
$`\omega(u, w) = \langle F, u \land w \rangle` through the inner product.

## Main definitions

* {forward}`ContinuousLinearMap.gradientWedge` $`P`: the wedge $`p_1 \land p_2` of the vectors
  representing the real and imaginary parts of a complex-valued covector $`P`.
* {forward}`TauCeti.twoVectorContraction` $`F`: the skew endomorphism $`u \mapsto u \lrcorner F` of
  a two-vector, with $`\langle u \lrcorner F, w \rangle = \langle F, u \land w \rangle`.
* $`\operatorname{twoVectorAlternatingSum}(\theta, a, b, c)`: the alternating sum
  $`\theta(a)(b, c) - \theta(b)(a, c) + \theta(c)(a, b)` of a map with values in two-vectors, which
  is $`d\omega(a, b, c)` for $`\theta(v) = \nabla_v \omega` and a torsion-free connection. It is
  linear in $`\theta` and alternating in $`a`, $`b`, $`c`
  ({forward}`TauCeti.twoVectorAlternatingSum_swap₁₂`,
  {forward}`TauCeti.twoVectorAlternatingSum_swap₂₃`).

## Main results

* {forward}`exteriorPower.sesqExteriorPower_innerₗ`:
  $`\operatorname{sesqExteriorPower}_n(\operatorname{inner}_\ell(E)) = \operatorname{inner}_\ell(\bigwedge^n E)`.
* {forward}`exteriorPower.inner_map_map`:
  $`\langle (\bigwedge^n f)(x), (\bigwedge^n f)(y) \rangle = \langle x, y \rangle` for a linear
  isometry $`f`.
* {forward}`exteriorPower.norm_map`, {forward}`exteriorPower.norm_map_linearIsometryEquiv`:
  $`\|(\bigwedge^n f)(x)\| = \|x\|` for a linear isometry $`f`.
* {forward}`LinearMap.norm_exteriorPower_map_comp_le`: submultiplicativity of the operator norms of
  exterior powers, $`\|\bigwedge^n(A B)\| \le \|\bigwedge^n A\| \, \|\bigwedge^n B\|`.
* {forward}`exteriorPower.inner_ιMulti_two`:
  $`\langle a \land b, u \land w \rangle = \langle a, u \rangle \langle b, w \rangle - \langle a, w \rangle \langle b, u \rangle`,
  and {forward}`exteriorPower.orthonormal_ιMulti_two_of_orthonormal`: for an orthonormal triple
  $`e, x, y`, the wedges $`e \land x` and $`e \land y` are orthonormal.
* {forward}`Orthonormal.orthonormal_ιMulti_two_add_one_add_two`: for an orthonormal triple $`v`, the
  wedges $`v 1 \land v 2`, $`v 2 \land v 0`, $`v 0 \land v 1` are orthonormal.
* {forward}`exteriorPower.ext_inner_ιMulti`: elements of $`\bigwedge^n E` with the same inner
  products against all wedges of vectors are equal, and
  {forward}`exteriorPower.linearMap_ext_inner_ιMulti` is the corresponding extensionality principle
  for linear maps between exterior powers; {forward}`exteriorPower.ext_inner_ιMulti_two` and
  {forward}`exteriorPower.linearMap_ext_inner_ιMulti_two` test only against wedges $`u \land w` of
  two vectors.
* {forward}`exteriorPower.inner_lieMap_left`: the derivation action $`D_A` of a skew-adjoint $`A` on
  $`\bigwedge^n E` is skew-adjoint, $`\langle D_A x, y \rangle = -\langle x, D_A y \rangle`.
* {forward}`OrthonormalBasis.sum_norm_sq_ιMulti_two`: contraction of squared wedge norms in a basis.
* {forward}`OrthonormalBasis.inner_toBasis_exteriorPower`: the induced basis of $`\bigwedge^n E` is
  orthonormal.
* {forward}`OrthonormalBasis.ιMulti_two_eq_sum`,
  {forward}`OrthonormalBasis.inner_ιMulti_two_eq_sum`,
  {forward}`OrthonormalBasis.eq_sum_inner_smul_ιMulti_two`,
  {forward}`OrthonormalBasis.norm_sq_eq_sum_sq_inner_ιMulti_two`: the coordinates of two-vectors in
  the basis $`b_i \land b_j` induced by an orthonormal basis $`b` of a four-dimensional space.
* {forward}`OrthonormalBasis.wedgeTwoBasis`: the orthonormal basis $`b_i \land b_j`, $`i < j`, of
  $`\bigwedge^2 E` indexed by {lean}`Fin 6`.
* {forward}`exteriorPower.norm_ιMulti_sq`: $`\|v_1 \land \cdots \land v_n\|^2` is the Gram
  determinant of $`v`.
* {forward}`exteriorPower.norm_ιMulti_le_prod_norm`: Hadamard's inequality
  $`\|v_1 \land \cdots \land v_n\| \le \prod_i \|v_i\|`, and
  {forward}`exteriorPower.norm_ιMulti_two_le`: its case $`\|u \land w\| \le \|u\| \|w\|` of two
  vectors.
* {forward}`exteriorPower.norm_ιMulti_comp_linearIsometry`,
  {forward}`exteriorPower.norm_ιMulti_comp_perm`, {forward}`exteriorPower.norm_ιMulti_update_smul`:
  the volume of a frame is invariant under linear isometries and reorderings, and scales by $`|c|`
  when one vector is multiplied by $`c`.
* {forward}`Orthonormal.norm_ιMulti`: orthonormal frames, the empty frame among them, have volume
  one.
* {forward}`Orthonormal.ιMulti_eq_ιMulti_iff`: two orthonormal frames have the same wedge exactly
  when they differ by a special orthogonal change of frame.
* {forward}`exteriorPower.ιMulti_eq_norm_smul_gramSchmidtNormed`: for every $`n`-frame $`v` with
  normalized Gram-Schmidt frame $`u`,
  $`v_1 \land \cdots \land v_n = \|v_1 \land \cdots \land v_n\| \cdot (u_1 \land \cdots \land u_n)`.
  Its corollary {forward}`exteriorPower.exists_orthonormal_span_eq_and_ιMulti_eq_norm_smul`: every
  linearly independent $`n`-frame admits an orthonormal $`n`-frame with the same span and this wedge
  identity.
* {forward}`ContinuousLinearMap.inner_gradientWedge_ιMulti`: for a real-linear
  $`P : E \to \mathbb{C}`, the two-form $`\operatorname{Im}(\operatorname{conj}(P(u), P, w))` is
  represented by $`p_1 \land p_2`,
  $`\langle p_1 \land p_2, u \land w \rangle = \operatorname{Im}(\operatorname{conj}(P(u)) \, P(w))`,
  and {forward}`ContinuousLinearMap.norm_gradientWedge_le`: $`\|p_1 \land p_2\| \le \|P\|^2`.
* {forward}`TauCeti.inner_twoVectorContraction_apply`: the contraction $`u \lrcorner F` of a
  two-vector $`F \in \bigwedge^2 V` by $`\langle u, \cdot \rangle`
  ({forward}`TauCeti.twoVectorContraction`) represents the two-form of $`F`,
  $`\langle u \lrcorner F, w \rangle = \langle F, u \land w \rangle`: on two-forms, wedging with
  $`u` is adjoint to contracting with $`\langle u, \cdot \rangle`. So $`u \mapsto u \lrcorner F` is
  skew-adjoint ({forward}`TauCeti.inner_twoVectorContraction_apply_left`).
* {forward}`TauCeti.twoVectorContraction_eq_neg_exteriorSquareEquivSkewAdjoint`: in finite
  dimension, up to sign $`F \mapsto (u \mapsto u \lrcorner F)` is the identification
  {name}`LinearMap.BilinForm.exteriorSquareEquivSkewAdjoint` of $`\bigwedge^2 V` with the
  skew-adjoint endomorphisms for the inner product; on any real inner product space
  (finite-dimensional or not), $`F \mapsto (u \mapsto u \lrcorner F)` is injective
  ({forward}`TauCeti.twoVectorContraction_injective`).
-/

public section

namespace exteriorPower

open scoped RealInnerProductSpace

/-! ### Inner products, isometries, and skew-adjoint derivations -/

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

/-- The map of exterior powers induced by a linear isometry preserves the inner product. -/
theorem inner_map_map (f : E →ₗᵢ[ℝ] F) (x y : ⋀[ℝ]^n E) :
    ⟪map n f.toLinearMap x, map n f.toLinearMap y⟫ = ⟪x, y⟫ := by
  -- On wedge products both sides are the Gram determinants of the same inner products.
  have hbil : (innerₗ (⋀[ℝ]^n F)).compl₁₂ (map n f.toLinearMap) (map n f.toLinearMap) =
      innerₗ (⋀[ℝ]^n E) :=
    linearMap_ext (AlternatingMap.ext fun u ↦ linearMap_ext (AlternatingMap.ext fun v ↦ by
      simp [map_apply_ιMulti, inner_ιMulti_ιMulti, Function.comp_def]))
  simpa using LinearMap.congr_fun₂ hbil x y

/-- The map of exterior powers induced by a linear isometry preserves the norm. -/
@[simp]
theorem norm_map (f : E →ₗᵢ[ℝ] F) (x : ⋀[ℝ]^n E) : ‖map n f.toLinearMap x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_real_inner, @norm_eq_sqrt_real_inner, inner_map_map]

/-- The map of exterior powers induced by a linear isometry equivalence preserves the norm. -/
@[simp]
theorem norm_map_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] F) (x : ⋀[ℝ]^n E) :
    ‖map n f.toLinearMap x‖ = ‖x‖ :=
  norm_map f.toLinearIsometry x

/-- The inner product of two wedges of two vectors is their $`2 \times 2` Gram determinant. -/
theorem inner_ιMulti_two (a b u w : E) :
    ⟪ιMulti ℝ 2 ![a, b], ιMulti ℝ 2 ![u, w]⟫ = ⟪a, u⟫ * ⟪b, w⟫ - ⟪a, w⟫ * ⟪b, u⟫ := by
  simp [inner_ιMulti_ιMulti, Matrix.det_fin_two]
  ring

/-- For an orthonormal triple $`e, x, y`, the wedges $`e \land x` and $`e \land y` are orthonormal.
-/
theorem orthonormal_ιMulti_two_of_orthonormal {e x y : E} (h : Orthonormal ℝ ![e, x, y]) :
    Orthonormal ℝ ![ιMulti ℝ 2 ![e, x], ιMulti ℝ 2 ![e, y]] := by
  let v : Fin 3 → E := ![e, x, y]
  have hv : ∀ i j : Fin 3, ⟪v i, v j⟫ = if i = j then 1 else 0 := orthonormal_iff_ite.mp h
  have hv₁ : ∀ i : Fin 3, ‖v i‖ = 1 := h.1
  suffices Orthonormal ℝ ![ιMulti ℝ 2 ![v 0, v 1], ιMulti ℝ 2 ![v 0, v 2]] from this
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    rw [inner_ιMulti_two] <;>
    simp [hv, hv₁]

/-- Elements of $`\bigwedge^n E` are determined by their inner products with wedges of vectors,
since these wedges span $`\bigwedge^n E`. -/
theorem ext_inner_ιMulti {x y : ⋀[ℝ]^n E} (h : ∀ v, ⟪x, ιMulti ℝ n v⟫ = ⟪y, ιMulti ℝ n v⟫) :
    x = y := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have : innerₗ (⋀[ℝ]^n E) (x - y) = 0 := by
    refine LinearMap.ext_on (ιMulti_span ℝ n E) ?_
    rintro _ ⟨v, rfl⟩
    simp [h]
  simpa only [innerₗ_apply_apply, LinearMap.zero_apply] using LinearMap.congr_fun this (x - y)

/-- Two-vectors are determined by their inner products with the wedges $`u \land w` of two vectors:
the form of {name}`ext_inner_ιMulti` whose hypothesis matches the lemmas stated for
{lean}`fun u w : E => ιMulti ℝ 2 ![u, w]`, such as {name}`inner_ιMulti_two`. -/
theorem ext_inner_ιMulti_two {x y : ⋀[ℝ]^2 E}
    (h : ∀ u w, ⟪x, ιMulti ℝ 2 ![u, w]⟫ = ⟪y, ιMulti ℝ 2 ![u, w]⟫) : x = y :=
  ext_inner_ιMulti fun v ↦ by
    rw [← FinVec.etaExpand_eq v]
    exact h (v 0) (v 1)

/-- *Skew-adjoint endomorphisms act skew-adjointly on exterior powers*: if
{lean}`∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫` for all $`u, w`, then the derivation action $`D_A` on
$`\bigwedge^n E`, which applies {lean}`A` to one factor of a wedge at a time, satisfies
$`\langle D_A x, y \rangle = -\langle x, D_A y \rangle`. -/
theorem inner_lieMap_left {A : E →ₗ[ℝ] E}
    (hA : ∀ u w, ⟪A u, w⟫ = -⟪u, A w⟫) (x y : ⋀[ℝ]^n E) :
    ⟪lieMap n A x, y⟫ = -⟪x, lieMap n A y⟫ := by
  -- On wedges, the two sides are sums of Gram determinants with one column, respectively one
  -- row, replaced; by Jacobi's formula both sums are traces against the adjugate.
  have key (v w : Fin n → E) :
      ⟪lieMap n A (ιMulti ℝ n v), ιMulti ℝ n w⟫ =
        -⟪ιMulti ℝ n v, lieMap n A (ιMulti ℝ n w)⟫ := by
    let G : Matrix (Fin n) (Fin n) ℝ := .of fun i j ↦ ⟪v j, w i⟫
    let B : Matrix (Fin n) (Fin n) ℝ := .of fun i j ↦ ⟪v j, A (w i)⟫
    have hcol (j : Fin n) : (Matrix.of fun i c ↦ ⟪Function.update v j (A (v j)) c, w i⟫) =
        G.updateCol j fun i ↦ (-B) i j := by
      ext i c
      rcases eq_or_ne c j with rfl | h
      · simp [G, B, hA]
      · simp [G, B, h]
    have hrow (i : Fin n) : (Matrix.of fun r c ↦ ⟪v c, Function.update w i (A (w i)) r⟫) =
        G.updateRow i (B i) := by
      ext r c
      rcases eq_or_ne r i with rfl | h
      · simp [G, B]
      · simp [G, B, h]
    simp only [lieMap_apply_ιMulti, sum_inner, inner_sum, inner_ιMulti_ιMulti, hcol, hrow,
      Matrix.sum_det_updateCol_eq_trace_adjugate_mul,
      Matrix.sum_det_updateRow_eq_trace_adjugate_mul, Matrix.mul_neg, Matrix.trace_neg]
  have hbil : (innerₗ (⋀[ℝ]^n E)).compl₁₂ (lieMap n A) LinearMap.id =
      -(innerₗ (⋀[ℝ]^n E)).compl₂ (lieMap n A) :=
    linearMap_ext (AlternatingMap.ext fun v ↦ linearMap_ext (AlternatingMap.ext fun w ↦ by
      simpa only [LinearMap.compAlternatingMap_apply, LinearMap.compl₁₂_apply,
        LinearMap.compl₂_apply, LinearMap.neg_apply, LinearMap.id_apply, innerₗ_apply_apply]
        using key v w))
  simpa using LinearMap.congr_fun₂ hbil x y

/-! ### Norms and volumes of frames -/

/-- The squared norm of a wedge of vectors is their Gram determinant. -/
theorem norm_ιMulti_sq (v : Fin n → E) : ‖ιMulti ℝ n v‖ ^ 2 = (Matrix.gram ℝ v).det := by
  rw [← real_inner_self_eq_norm_sq, inner_ιMulti_self]

/-- *Hadamard's inequality* for wedges:
$`\|v_1 \land \cdots \land v_n\| \le \|v_1\| \cdots \|v_n\|`. -/
theorem norm_ιMulti_le_prod_norm (v : Fin n → E) : ‖ιMulti ℝ n v‖ ≤ ∏ i, ‖v i‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_ιMulti_sq, ← Finset.prod_pow]
  simpa using Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) v

/-- *Hadamard's inequality* for two vectors: $`\|u \land w\| \le \|u\| \|w\|`. -/
theorem norm_ιMulti_two_le (u w : E) : ‖ιMulti ℝ 2 ![u, w]‖ ≤ ‖u‖ * ‖w‖ := by
  simpa [Fin.prod_univ_two] using norm_ιMulti_le_prod_norm ![u, w]

/-- The volume of a frame is invariant under linear isometries. -/
@[simp]
theorem norm_ιMulti_comp_linearIsometry (f : E →ₗᵢ[ℝ] F) (v : Fin n → E) :
    ‖ιMulti ℝ n (f ∘ v)‖ = ‖ιMulti ℝ n v‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_ιMulti_sq,
    norm_ιMulti_sq]
  congr 1
  ext i j
  simp [Matrix.gram]

/-- The volume of a frame does not depend on the order of its vectors. -/
@[simp]
theorem norm_ιMulti_comp_perm (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    ‖ιMulti ℝ n (v ∘ σ)‖ = ‖ιMulti ℝ n v‖ := by
  rw [(ιMulti ℝ n).map_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Multiplying one vector of a frame by {lean}`c` multiplies its volume by $`|c|`. -/
theorem norm_ιMulti_update_smul (v : Fin n → E) (i : Fin n) (c : ℝ) :
    ‖ιMulti ℝ n (Function.update v i (c • v i))‖ = |c| * ‖ιMulti ℝ n v‖ := by
  rw [AlternatingMap.map_update_smul, Function.update_eq_self, norm_smul, Real.norm_eq_abs]

/-- On a finite-dimensional real inner product space {lean}`E`, the {lean}`k`-th exterior Gram form
of {lean}`innerₗ E` is {lean}`innerₗ (⋀[ℝ]^k E)`. -/
@[simp]
theorem sesqExteriorPower_innerₗ (k : ℕ) :
    (innerₗ E).sesqExteriorPower k = innerₗ (⋀[ℝ]^k E) := by
  rw [LinearMap.BilinForm.sesqExteriorPower_eq_exteriorPower]
  refine linearMap_ext (AlternatingMap.ext fun u ↦ linearMap_ext (AlternatingMap.ext fun v ↦ ?_))
  simp [LinearMap.BilinForm.bilinForm_ιMulti_ιMulti, inner_ιMulti_ιMulti]

/-- The wedge of a frame is its volume times the wedge of its normalized Gram-Schmidt frame.
For a linearly independent frame the scaling is positive, so Gram-Schmidt preserves its
orientation on the span; for a dependent frame both sides are zero. -/
theorem ιMulti_eq_norm_smul_gramSchmidtNormed (v : Fin n → E) :
    ιMulti ℝ n v = ‖ιMulti ℝ n v‖ • ιMulti ℝ n (InnerProductSpace.gramSchmidtNormed ℝ v) := by
  by_cases h : ¬ LinearIndependent ℝ v
  · have hzero : ιMulti ℝ n v = 0 := by
      by_contra hne
      exact h ((ιMulti_ne_zero_iff v).mp hne)
    rw [hzero, norm_zero, zero_smul]
  have hv : LinearIndependent ℝ v := not_not.mp h
  set W := Submodule.span ℝ (Set.range v)
  let w : Fin n → W := fun i ↦ ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  have hdim : Module.finrank ℝ W = Fintype.card (Fin n) := finrank_span_eq_card hv
  let e : OrthonormalBasis (Fin n) ℝ W := InnerProductSpace.gramSchmidtOrthonormalBasis hdim w
  have hw : LinearIndependent ℝ w := LinearIndependent.of_comp W.subtype hv
  have hu : W.subtype ∘ e = InnerProductSpace.gramSchmidtNormed ℝ v := by
    funext i
    rw [Function.comp_apply, InnerProductSpace.gramSchmidtOrthonormalBasis_apply]
    · exact W.subtypeₗᵢ.map_gramSchmidtNormed w i
    · exact (InnerProductSpace.gramSchmidtNormed_linearIndependent hw).ne_zero i
  have hdet_nonneg : 0 ≤ e.toBasis.det w := by
    rw [InnerProductSpace.gramSchmidtOrthonormalBasis_det_eq_prod_norm]
    exact Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hdet_eq : e.toBasis.det w = ‖ιMulti ℝ n v‖ := by
    have hgram : Matrix.gram ℝ w = Matrix.gram ℝ v := by ext i j; simp [Matrix.gram, w]
    refine (pow_left_inj₀ hdet_nonneg (norm_nonneg _) two_ne_zero).mp ?_
    rw [norm_ιMulti_sq, ← hgram]
    simpa [Real.norm_eq_abs, sq_abs] using (e.det_gram_eq_norm_det_sq w).symm
  have h := congr($(AlternatingMap.eq_basis_det_smulRight e.toBasis
    ((ιMulti ℝ n).compLinearMap W.subtype)) w)
  simpa [w, ← hu, hdet_eq, e.coe_toBasis, Function.comp_def] using h

/-- Every linearly independent {lean}`n`-frame admits a positively oriented orthonormal frame on
the same span. The exterior product scales by the parallelepiped volume. -/
theorem exists_orthonormal_span_eq_and_ιMulti_eq_norm_smul {v : Fin n → E}
    (hv : LinearIndependent ℝ v) :
    ∃ u : Fin n → E, Orthonormal ℝ u ∧
      Submodule.span ℝ (Set.range u) = Submodule.span ℝ (Set.range v) ∧
      ιMulti ℝ n v = ‖ιMulti ℝ n v‖ • ιMulti ℝ n u :=
  ⟨_, InnerProductSpace.gramSchmidtNormed_orthonormal hv,
    (InnerProductSpace.span_gramSchmidtNormed_range (𝕜 := ℝ) v).trans
      (InnerProductSpace.span_gramSchmidt ℝ v),
    ιMulti_eq_norm_smul_gramSchmidtNormed v⟩

end InnerProduct

/-! ### Extensionality of linear maps into an exterior power -/

section LinearMapExt

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

/-- Linear maps $`\bigwedge^n E \to \bigwedge^m F` agree when their values on wedges of vectors have
the same inner products with all wedges of vectors. -/
theorem linearMap_ext_inner_ιMulti {m : ℕ} {f g : ⋀[ℝ]^n E →ₗ[ℝ] ⋀[ℝ]^m F}
    (h : ∀ v w, ⟪f (ιMulti ℝ n v), ιMulti ℝ m w⟫ = ⟪g (ιMulti ℝ n v), ιMulti ℝ m w⟫) :
    f = g :=
  linearMap_ext (AlternatingMap.ext fun v ↦ ext_inner_ιMulti (h v))

/-- Linear maps $`\bigwedge^2 E \to \bigwedge^2 F` agree when their values on wedges $`a \land b`
have the same inner products with all wedges $`u \land w`: the two-vector form of
{name}`linearMap_ext_inner_ιMulti`. -/
theorem linearMap_ext_inner_ιMulti_two {f g : ⋀[ℝ]^2 E →ₗ[ℝ] ⋀[ℝ]^2 F}
    (h : ∀ a b u w, ⟪f (ιMulti ℝ 2 ![a, b]), ιMulti ℝ 2 ![u, w]⟫ =
      ⟪g (ιMulti ℝ 2 ![a, b]), ιMulti ℝ 2 ![u, w]⟫) :
    f = g :=
  linearMap_ext (AlternatingMap.ext fun v ↦ ext_inner_ιMulti_two fun u w ↦ by
    rw [← FinVec.etaExpand_eq v]
    exact h (v 0) (v 1) u w)

end LinearMapExt

end exteriorPower

namespace Orthonormal

open exteriorPower
open scoped RealInnerProductSpace

/-- Two orthonormal frames have the same wedge exactly when one is obtained from the other by a
special orthogonal change of frame, $`v_j = \sum_i A_{j i} e_i` with $`A \in \operatorname{SO}(n)`:
they span the same subspace and induce the same orientation on it. -/
theorem ιMulti_eq_ιMulti_iff {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    {e v : Fin n → E} (he : Orthonormal ℝ e) (hv : Orthonormal ℝ v) :
    ιMulti ℝ n v = ιMulti ℝ n e ↔
      ∃ A ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, v = fun j ↦ ∑ i, A j i • e i := by
  classical
  refine ⟨fun h ↦ ?_, ?_⟩
  swap
  · rintro ⟨A, hA, rfl⟩
    rw [ιMulti_sum_smul, (Matrix.mem_specialOrthogonalGroup_iff.1 hA).2, one_smul]
  -- Every `vⱼ` lies in the span of `e`, since `vⱼ ∧ e₁ ∧ ⋯ ∧ eₙ = vⱼ ∧ v₁ ∧ ⋯ ∧ vₙ = 0`.
  have hmem (j : Fin n) : v j ∈ Submodule.span ℝ (Set.range e) := by
    rw [TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero he.linearIndependent, ← h]
    exact (TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hv.linearIndependent
      (v j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  choose c hc using fun j ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hmem j)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of c
  have hvA : v = fun j ↦ ∑ i, A j i • e i := funext fun j ↦ (hc j).symm
  have hAO : A ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext j k
    have hjk := (orthonormal_iff_ite.1 (hvA ▸ hv)) j k
    simpa [he.inner_sum, Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using hjk
  refine ⟨A, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨hAO, ?_⟩, hvA⟩
  refine smul_left_injective ℝ ((ιMulti_ne_zero_iff e).2 he.linearIndependent) ?_
  simp only [← ιMulti_sum_smul, ← hvA, h, one_smul]

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- For an orthonormal family {lean}`v` indexed by {lean}`Fin 3`, the wedges
$`v (k + 1) \land v (k + 2)` of cyclically consecutive vectors, namely $`v 1 \land v 2`,
$`v 2 \land v 0` and $`v 0 \land v 1`, are orthonormal. -/
theorem orthonormal_ιMulti_two_add_one_add_two {v : Fin 3 → E} (hv : Orthonormal ℝ v) :
    Orthonormal ℝ fun k : Fin 3 ↦ ιMulti ℝ 2 ![v (k + 1), v (k + 2)] := by
  have hv' := orthonormal_iff_ite.mp hv
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_ιMulti_two]
  fin_cases i <;> fin_cases j <;> simp [hv', hv.1]

/-- An orthonormal frame spans a parallelepiped of volume one:
$`\|v_1 \land \cdots \land v_n\| = 1`. -/
@[simp]
theorem norm_ιMulti {v : Fin n → E} (hv : Orthonormal ℝ v) :
    ‖ιMulti ℝ n v‖ = 1 := by
  rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, norm_ιMulti_sq,
    Matrix.gram_eq_one_iff_orthonormal.mpr hv, Matrix.det_one, one_pow]

end FiniteDimensional

end Orthonormal

namespace ContinuousLinearMap

open exteriorPower
open scoped RealInnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two-vector $`p_1 \land p_2` of the gradients of the real and imaginary parts of a
complex-valued covector $`P = p_1 + i p_2`. On a finite-dimensional space it represents the two-form
$`\operatorname{Im}(\operatorname{conj}(P(u), P, w))`
({forward}`ContinuousLinearMap.inner_gradientWedge_ιMulti`). -/
noncomputable def gradientWedge [CompleteSpace E] (P : E →L[ℝ] ℂ) : ⋀[ℝ]^2 E :=
  ιMulti ℝ 2 ![P.reGradient, P.imGradient]

/-- The gradient wedge of a complex-valued covector is the exterior product of its two real
gradients. -/
theorem gradientWedge_def [CompleteSpace E] (P : E →L[ℝ] ℂ) :
    P.gradientWedge = ιMulti ℝ 2 ![P.reGradient, P.imGradient] :=
  (rfl)

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- *The two-form $`\operatorname{Im}(\operatorname{conj}(P(u), P, w))` is represented by the
two-vector $`p_1 \land p_2`* of the gradients of the real and imaginary parts of {lean}`P`. -/
@[simp]
theorem inner_gradientWedge_ιMulti (P : E →L[ℝ] ℂ) (u w : E) :
    ⟪P.gradientWedge, ιMulti ℝ 2 ![u, w]⟫ = (conj (P u) * P w).im := by
  rw [gradientWedge_def, inner_ιMulti_two, inner_reGradient, inner_reGradient, inner_imGradient,
    inner_imGradient, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The two-vector $`p_1 \land p_2` of a complex-valued covector {lean}`P` has norm at most
$`\|P\|^2`. -/
theorem norm_gradientWedge_le (P : E →L[ℝ] ℂ) : ‖P.gradientWedge‖ ≤ ‖P‖ ^ 2 :=
  (norm_ιMulti_two_le _ _).trans <| by
    rw [sq]
    exact mul_le_mul P.norm_reGradient_le P.norm_imGradient_le (norm_nonneg _) (norm_nonneg _)

end FiniteDimensional

end ContinuousLinearMap

namespace LinearMap

open exteriorPower

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- *Submultiplicativity of exterior powers.*
$`\|\bigwedge^n(A B)\| \le \|\bigwedge^n A\| \, \|\bigwedge^n B\|`. -/
theorem norm_exteriorPower_map_comp_le (A : F →ₗ[ℝ] G) (B : E →ₗ[ℝ] F) (n : ℕ) :
    ‖toContinuousLinearMap (map n (A ∘ₗ B))‖ ≤
      ‖toContinuousLinearMap (map n A)‖ * ‖toContinuousLinearMap (map n B)‖ := by
  rw [exteriorPower.map_comp]
  exact (toContinuousLinearMap (map n A)).opNorm_comp_le (toContinuousLinearMap (map n B))

end LinearMap

namespace OrthonormalBasis

open scoped RealInnerProductSpace

section General

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

/-- Contracting the squared norms of $`e_i \land u` in an orthonormal basis gives
$`(\dim E - 1) |u|^2`. This includes dimensions zero and one. -/
theorem sum_norm_sq_ιMulti_two (b : OrthonormalBasis ι ℝ E) (u : E) :
    ∑ i, ‖exteriorPower.ιMulti ℝ 2 ![b i, u]‖ ^ 2 =
      ((Fintype.card ι : ℝ) - 1) * ‖u‖ ^ 2 := by
  have hw (i) : ‖exteriorPower.ιMulti ℝ 2 ![b i, u]‖ ^ 2 =
      ‖u‖ ^ 2 - ⟪b i, u⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_two]
    simp [b.orthonormal.1 i, real_inner_comm, pow_two]
  simp only [hw, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, b.sum_sq_inner_right]
  ring

/-- The basis of $`\bigwedge^n E` induced by an orthonormal basis {lean}`b` of {lean}`E` is
orthonormal. -/
theorem inner_toBasis_exteriorPower [LinearOrder ι] (b : OrthonormalBasis ι ℝ E) (n : ℕ)
    (u v : Set.powersetCard ι n) :
    ⟪b.toBasis.exteriorPower n u, b.toBasis.exteriorPower n v⟫ = if u = v then 1 else 0 := by
  rw [← OrthonormalBasis.toBasis_exteriorPower, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.inner_eq_ite]

end General

/-! ### Two-vectors in an orthonormal frame of a four-dimensional space -/

section FinFour

open exteriorPower

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A wedge of two vectors in the basis $`b_i \land b_j`, $`i < j`, of $`\bigwedge^2 E` induced by
an orthonormal basis {lean}`b` indexed by {lean}`Fin 4`. -/
theorem ιMulti_two_eq_sum (b : OrthonormalBasis (Fin 4) ℝ E) (u w : E) :
    ιMulti ℝ 2 ![u, w] =
      (b.repr u 0 * b.repr w 1 - b.repr u 1 * b.repr w 0) • ιMulti ℝ 2 ![b 0, b 1] +
      (b.repr u 0 * b.repr w 2 - b.repr u 2 * b.repr w 0) • ιMulti ℝ 2 ![b 0, b 2] +
      (b.repr u 0 * b.repr w 3 - b.repr u 3 * b.repr w 0) • ιMulti ℝ 2 ![b 0, b 3] +
      (b.repr u 1 * b.repr w 2 - b.repr u 2 * b.repr w 1) • ιMulti ℝ 2 ![b 1, b 2] +
      (b.repr u 1 * b.repr w 3 - b.repr u 3 * b.repr w 1) • ιMulti ℝ 2 ![b 1, b 3] +
      (b.repr u 2 * b.repr w 3 - b.repr u 3 * b.repr w 2) • ιMulti ℝ 2 ![b 2, b 3] := by
  have := Module.Finite.of_basis b.toBasis
  refine ext_inner_ιMulti_two fun a c ↦ ?_
  simp only [inner_add_left, real_inner_smul_left, inner_ιMulti_two, ← b.repr_apply_apply]
  simp only [b.inner_eq_sum_repr, conj_trivial, Fin.sum_univ_four]
  ring

/-- The six wedges $`b_i \land b_j`, $`i < j`, of an orthonormal basis {lean}`b` indexed by
{lean}`Fin 4`, in lexicographic order. -/
private noncomputable def wedgeTwoFamily (b : OrthonormalBasis (Fin 4) ℝ E) : Fin 6 → ⋀[ℝ]^2 E :=
  ![ιMulti ℝ 2 ![b 0, b 1], ιMulti ℝ 2 ![b 0, b 2], ιMulti ℝ 2 ![b 0, b 3],
    ιMulti ℝ 2 ![b 1, b 2], ιMulti ℝ 2 ![b 1, b 3], ιMulti ℝ 2 ![b 2, b 3]]

/-- The wedges $`b_i \land b_j`, $`i < j`, of an orthonormal basis {lean}`b` indexed by
{lean}`Fin 4` span $`\bigwedge^2 E`. -/
private theorem top_le_span_wedgeTwoFamily (b : OrthonormalBasis (Fin 4) ℝ E) :
    ⊤ ≤ Submodule.span ℝ (Set.range b.wedgeTwoFamily) := by
  rw [← ιMulti_span ℝ 2 E, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, b.ιMulti_two_eq_sum]
  have hmem (i : Fin 6) : b.wedgeTwoFamily i ∈ Submodule.span ℝ (Set.range b.wedgeTwoFamily) :=
    Submodule.subset_span ⟨i, rfl⟩
  exact add_mem (add_mem (add_mem (add_mem (add_mem
    (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1)))
    (Submodule.smul_mem _ _ (hmem 2))) (Submodule.smul_mem _ _ (hmem 3)))
    (Submodule.smul_mem _ _ (hmem 4))) (Submodule.smul_mem _ _ (hmem 5))

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The pairing of a two-vector with a wedge of two vectors, in the coordinates of an orthonormal
basis {lean}`b` indexed by {lean}`Fin 4`. -/
theorem inner_ιMulti_two_eq_sum (b : OrthonormalBasis (Fin 4) ℝ E) (x : ⋀[ℝ]^2 E) (u w : E) :
    ⟪x, ιMulti ℝ 2 ![u, w]⟫ =
      (b.repr u 0 * b.repr w 1 - b.repr u 1 * b.repr w 0) * ⟪x, ιMulti ℝ 2 ![b 0, b 1]⟫ +
        (b.repr u 0 * b.repr w 2 - b.repr u 2 * b.repr w 0) * ⟪x, ιMulti ℝ 2 ![b 0, b 2]⟫ +
        (b.repr u 0 * b.repr w 3 - b.repr u 3 * b.repr w 0) * ⟪x, ιMulti ℝ 2 ![b 0, b 3]⟫ +
        (b.repr u 1 * b.repr w 2 - b.repr u 2 * b.repr w 1) * ⟪x, ιMulti ℝ 2 ![b 1, b 2]⟫ +
        (b.repr u 1 * b.repr w 3 - b.repr u 3 * b.repr w 1) * ⟪x, ιMulti ℝ 2 ![b 1, b 3]⟫ +
        (b.repr u 2 * b.repr w 3 - b.repr u 3 * b.repr w 2) * ⟪x, ιMulti ℝ 2 ![b 2, b 3]⟫ := by
  conv_lhs => rw [b.ιMulti_two_eq_sum u w]
  simp only [inner_add_right, real_inner_smul_right]

/-- A two-vector is the sum of its coordinates times the basis vectors $`b_i \land b_j`, $`i < j`,
of $`\bigwedge^2 E` induced by an orthonormal basis {lean}`b` indexed by {lean}`Fin 4`. -/
theorem eq_sum_inner_smul_ιMulti_two (b : OrthonormalBasis (Fin 4) ℝ E) (x : ⋀[ℝ]^2 E) :
    x = ⟪x, ιMulti ℝ 2 ![b 0, b 1]⟫ • ιMulti ℝ 2 ![b 0, b 1] +
      ⟪x, ιMulti ℝ 2 ![b 0, b 2]⟫ • ιMulti ℝ 2 ![b 0, b 2] +
      ⟪x, ιMulti ℝ 2 ![b 0, b 3]⟫ • ιMulti ℝ 2 ![b 0, b 3] +
      ⟪x, ιMulti ℝ 2 ![b 1, b 2]⟫ • ιMulti ℝ 2 ![b 1, b 2] +
      ⟪x, ιMulti ℝ 2 ![b 1, b 3]⟫ • ιMulti ℝ 2 ![b 1, b 3] +
      ⟪x, ιMulti ℝ 2 ![b 2, b 3]⟫ • ιMulti ℝ 2 ![b 2, b 3] := by
  refine ext_inner_ιMulti_two fun u w ↦ ?_
  rw [b.inner_ιMulti_two_eq_sum x u w]
  simp only [inner_add_left, real_inner_smul_left, inner_ιMulti_two, ← b.repr_apply_apply]
  ring

/-- The wedges $`b_i \land b_j`, $`i < j`, of an orthonormal basis {lean}`b` indexed by
{lean}`Fin 4` are orthonormal. -/
private theorem orthonormal_wedgeTwoFamily (b : OrthonormalBasis (Fin 4) ℝ E) :
    Orthonormal ℝ b.wedgeTwoFamily := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [wedgeTwoFamily, inner_ιMulti_two, b.inner_eq_ite]

/-- The orthonormal basis $`b_i \land b_j`, $`i < j`, of $`\bigwedge^2 E` induced by an orthonormal
basis {lean}`b` indexed by {lean}`Fin 4`, indexed by {lean}`Fin 6` in lexicographic order. -/
noncomputable def wedgeTwoBasis (b : OrthonormalBasis (Fin 4) ℝ E) :
    OrthonormalBasis (Fin 6) ℝ (⋀[ℝ]^2 E) :=
  OrthonormalBasis.mk b.orthonormal_wedgeTwoFamily b.top_le_span_wedgeTwoFamily

/-- The vectors of {lean}`b.wedgeTwoBasis` are the wedges $`b_i \land b_j`, $`i < j`. -/
@[simp]
theorem coe_wedgeTwoBasis (b : OrthonormalBasis (Fin 4) ℝ E) :
    ⇑b.wedgeTwoBasis = ![ιMulti ℝ 2 ![b 0, b 1], ιMulti ℝ 2 ![b 0, b 2], ιMulti ℝ 2 ![b 0, b 3],
      ιMulti ℝ 2 ![b 1, b 2], ιMulti ℝ 2 ![b 1, b 3], ιMulti ℝ 2 ![b 2, b 3]] :=
  OrthonormalBasis.coe_mk _ _

/-- The squared norm of a two-vector is the sum of the squares of its coordinates in the basis
$`b_i \land b_j`, $`i < j`, induced by an orthonormal basis {lean}`b` indexed by {lean}`Fin 4`. -/
theorem norm_sq_eq_sum_sq_inner_ιMulti_two (b : OrthonormalBasis (Fin 4) ℝ E)
    (x : ⋀[ℝ]^2 E) :
    ‖x‖ ^ 2 = ⟪x, ιMulti ℝ 2 ![b 0, b 1]⟫ ^ 2 +
      ⟪x, ιMulti ℝ 2 ![b 0, b 2]⟫ ^ 2 +
      ⟪x, ιMulti ℝ 2 ![b 0, b 3]⟫ ^ 2 +
      ⟪x, ιMulti ℝ 2 ![b 1, b 2]⟫ ^ 2 +
      ⟪x, ιMulti ℝ 2 ![b 1, b 3]⟫ ^ 2 +
      ⟪x, ιMulti ℝ 2 ![b 2, b 3]⟫ ^ 2 := by
  -- Expand the second factor of `⟪x, x⟫` in the basis `bᵢ ∧ bⱼ`.
  have h := congrArg (fun y ↦ ⟪x, y⟫) (b.eq_sum_inner_smul_ιMulti_two x)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [← real_inner_self_eq_norm_sq, h]
  ring

end FiniteDimensional

end FinFour

end OrthonormalBasis

namespace TauCeti

open _root_.exteriorPower
open scoped RealInnerProductSpace

/-! ### Contraction of a two-vector into a skew-adjoint endomorphism -/

section TwoVectorContraction

open CliffordAlgebra

section Seminormed

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The *skew endomorphism of a two-vector* $`F \in \bigwedge^2 V`: the contraction
$`u \mapsto u \lrcorner F` of {lean}`F` by the functional $`\langle u, \cdot \rangle`, read as a
vector of {lean}`V` with {name}`ExteriorAlgebra.ιInv`. On a finite-dimensional space it is the
operator $`A` with $`\langle A u, w \rangle = \omega(u, w)` for the two-form
$`\omega(u, w) = \langle F, u \land w \rangle` that {lean}`F` represents
({forward}`TauCeti.inner_twoVectorContraction_apply`). -/
noncomputable def twoVectorContraction (F : ⋀[ℝ]^2 V) : V →ₗ[ℝ] V where
  toFun u := ExteriorAlgebra.ιInv (contractLeft (innerₗ V u) (F : ExteriorAlgebra ℝ V))
  map_add' u v := by simp
  map_smul' c u := by simp

theorem twoVectorContraction_apply (F : ⋀[ℝ]^2 V) (u : V) :
    twoVectorContraction F u =
      ExteriorAlgebra.ιInv (contractLeft (innerₗ V u) (F : ExteriorAlgebra ℝ V)) :=
  (rfl)

@[simp]
theorem twoVectorContraction_zero : twoVectorContraction (0 : ⋀[ℝ]^2 V) = 0 := by
  ext u
  simp [twoVectorContraction_apply]

@[simp]
theorem twoVectorContraction_add (F G : ⋀[ℝ]^2 V) :
    twoVectorContraction (F + G) = twoVectorContraction F + twoVectorContraction G := by
  ext u
  simp [twoVectorContraction_apply]

@[simp]
theorem twoVectorContraction_smul (c : ℝ) (F : ⋀[ℝ]^2 V) :
    twoVectorContraction (c • F) = c • twoVectorContraction F := by
  ext u
  simp [twoVectorContraction_apply]

@[simp]
theorem twoVectorContraction_neg (F : ⋀[ℝ]^2 V) :
    twoVectorContraction (-F) = -twoVectorContraction F := by
  ext u
  simp [twoVectorContraction_apply]

/-- The contraction $`(F, u) \mapsto u \lrcorner F` as a bilinear map, linear in the two-vector $`F`
as well as in $`u`. -/
noncomputable def twoVectorContractionₗ : ⋀[ℝ]^2 V →ₗ[ℝ] V →ₗ[ℝ] V where
  toFun := twoVectorContraction
  map_add' := twoVectorContraction_add
  map_smul' := twoVectorContraction_smul

@[simp]
theorem twoVectorContractionₗ_apply (F : ⋀[ℝ]^2 V) :
    twoVectorContractionₗ F = twoVectorContraction F :=
  (rfl)

/-- The contraction $`u \lrcorner F`, read back in the exterior algebra, is the contraction of
{lean}`F` by the functional $`\langle u, \cdot \rangle`. -/
@[simp]
theorem ι_twoVectorContraction (F : ⋀[ℝ]^2 V) (u : V) :
    ExteriorAlgebra.ι ℝ (twoVectorContraction F u) =
      contractLeft (innerₗ V u) (F : ExteriorAlgebra ℝ V) :=
  ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one
    (ExteriorAlgebra.contractLeft_mem_exteriorPower (innerₗ V u) (n := 1) F.property)

/-- *The contraction of a simple two-vector*:
$`u \lrcorner (a \land b) = \langle u, a \rangle b - \langle u, b \rangle a`. -/
@[simp]
theorem twoVectorContraction_ιMulti (w : Fin 2 → V) (u : V) :
    twoVectorContraction (ιMulti ℝ 2 w) u = ⟪u, w 0⟫ • w 1 - ⟪u, w 1⟫ • w 0 := by
  apply (ExteriorAlgebra.ι_leftInverse (R := ℝ) (M := V)).injective
  rw [ι_twoVectorContraction, ιMulti_apply_coe, ExteriorAlgebra.contractLeft_ιMulti]
  simp [Fin.sum_univ_two, Fin.removeNth, ExteriorAlgebra.ιMulti_apply, sub_eq_add_neg]

/-- The contraction by a two-vector is orthogonal to its argument,
$`\langle u \lrcorner F, u \rangle = 0`. -/
theorem inner_twoVectorContraction_apply_self (F : ⋀[ℝ]^2 V) (u : V) :
    ⟪twoVectorContraction F u, u⟫ = 0 := by
  -- The contraction `u ⌟ F` is a one-form, the image of the vector `u ⌟ F`, and contracting by
  -- `u` twice gives zero.
  have h0 := contractLeft_contractLeft (innerₗ V u) (F : ExteriorAlgebra ℝ V)
  rw [← ι_twoVectorContraction, contractLeft_ι, ExteriorAlgebra.algebraMap_eq_zero_iff] at h0
  rw [real_inner_comm]
  exact h0

/-- *The contraction by a two-vector is skew-adjoint*:
$`\langle u \lrcorner F, w \rangle = -\langle u, w \lrcorner F \rangle`. -/
theorem inner_twoVectorContraction_apply_left (F : ⋀[ℝ]^2 V) (u w : V) :
    ⟪twoVectorContraction F u, w⟫ = -⟪u, twoVectorContraction F w⟫ := by
  have h := inner_twoVectorContraction_apply_self F (u + w)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_twoVectorContraction_apply_self, inner_twoVectorContraction_apply_self] at h
  rw [real_inner_comm _ u]
  linarith

/-- Contracting a two-vector coming from a subspace $`W \le V` against a vector of {lean}`W` agrees
with contracting inside {lean}`W`. -/
theorem _root_.Submodule.twoVectorContraction_map_subtype (W : Submodule ℝ V)
    (X : ⋀[ℝ]^2 W) (w : W) :
    twoVectorContraction (map 2 W.subtype X) (W.subtype w) =
      W.subtype (twoVectorContraction X w) := by
  have key : LinearMap.applyₗ (R := ℝ) (W.subtype w) ∘ₗ twoVectorContractionₗ ∘ₗ map 2 W.subtype =
      W.subtype ∘ₗ LinearMap.applyₗ (R := ℝ) w ∘ₗ twoVectorContractionₗ := by
    refine linearMap_ext_ιMulti_two fun a b ↦ ?_
    simp [map_apply_ιMulti, Function.comp_def]
  exact LinearMap.congr_fun key X

end Seminormed

section Normed

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section FiniteDimensional

variable [FiniteDimensional ℝ V]

/-- *The contraction represents the two-form of {lean}`F`*:
$`\langle u \lrcorner F, w \rangle = \langle F, u \land w \rangle`. Equivalently, on two-forms,
wedging with {lean}`u` is adjoint to contracting with $`\langle u, \cdot \rangle`. -/
@[simp]
theorem inner_twoVectorContraction_apply (F : ⋀[ℝ]^2 V) (u w : V) :
    ⟪twoVectorContraction F u, w⟫ = ⟪F, ιMulti ℝ 2 ![u, w]⟫ := by
  -- Both sides are linear in `F`, so it suffices to compare them on `p ∧ q`.
  have key : innerₗ (⋀[ℝ]^2 V) (ιMulti ℝ 2 ![u, w]) =
      innerₗ V w ∘ₗ LinearMap.applyₗ (R := ℝ) u ∘ₗ twoVectorContractionₗ :=
    exteriorPower.linearMap_ext_ιMulti_two fun p q ↦ by
      simp [inner_ιMulti_ιMulti, Matrix.det_fin_two, inner_sub_right, real_inner_smul_right]
      ring
  rw [real_inner_comm w, real_inner_comm _ F]
  simpa using (LinearMap.congr_fun key F).symm

/-- The skew endomorphism $`u \mapsto u \lrcorner F` is the negative of the image of {lean}`F` under
the identification {name}`LinearMap.BilinForm.exteriorSquareEquivSkewAdjoint` of $`\bigwedge^2 V`
with the skew-adjoint endomorphisms for the inner product, whose sign is chosen to match the
Clifford bivector action. -/
theorem twoVectorContraction_eq_neg_exteriorSquareEquivSkewAdjoint (F : ⋀[ℝ]^2 V) :
    twoVectorContraction F =
      -(LinearMap.BilinForm.exteriorSquareEquivSkewAdjoint (innerₗ V) bijective_innerₗ
        isSymm_innerₗ F : Module.End ℝ V) := by
  let : LieRing (Module.End ℝ V) := LieRing.ofAssociativeRing
  let : LieAlgebra ℝ (Module.End ℝ V) := LieAlgebra.ofAssociativeAlgebra
  -- Both sides are linear in `F`, so it suffices to compare them on pure wedges.
  have key : (twoVectorContractionₗ : ⋀[ℝ]^2 V →ₗ[ℝ] Module.End ℝ V) =
      -((skewAdjointLieSubalgebra (innerₗ V)).toSubmodule.subtype ∘ₗ
        (LinearMap.BilinForm.exteriorSquareEquivSkewAdjoint (innerₗ V) bijective_innerₗ
          isSymm_innerₗ).toLinearMap) := by
    refine linearMap_ext_ιMulti_two fun a b ↦ ?_
    ext u
    simp [real_inner_comm u]
  exact LinearMap.congr_fun key F

end FiniteDimensional

/-- A two-vector is determined by its skew endomorphism $`u \mapsto u \lrcorner X`. -/
theorem twoVectorContraction_injective :
    Function.Injective (twoVectorContraction : ⋀[ℝ]^2 V → Module.End ℝ V) := by
  refine (injective_iff_map_eq_zero twoVectorContractionₗ).2 fun X hX ↦ ?_
  obtain ⟨W, _, X₀, rfl⟩ := exteriorPower.exists_finite_mem_range_map X
  have hX₀ : twoVectorContraction X₀ = 0 := by
    ext w
    have hX' : twoVectorContraction (map 2 W.subtype X₀) = 0 := hX
    rw [← Submodule.coe_subtype, ← W.twoVectorContraction_map_subtype, hX']
    simp
  have h0 : X₀ = 0 := by
    refine (LinearMap.BilinForm.exteriorSquareEquivSkewAdjoint (innerₗ W) bijective_innerₗ
      isSymm_innerₗ).injective (Subtype.ext ?_)
    rw [← neg_inj, ← twoVectorContraction_eq_neg_exteriorSquareEquivSkewAdjoint, hX₀]
    simp
  simp [h0]

end Normed

end TwoVectorContraction

/-! ### Alternating sum of a two-vector-valued map -/

section TwoVectorAlternatingSum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The *alternating sum* $`\theta(a)(b, c) - \theta(b)(a, c) + \theta(c)(a, b)` of a map {lean}`θ`
from {lean}`V` to two-vectors, each two-vector $`\eta` read as the two-form
$`(u, w) \mapsto \langle \eta, u \land w \rangle`. When $`\theta(v) = \nabla_v \omega` is the
covariant derivative of a two-form $`\omega` for a torsion-free connection, it is the exterior
derivative $`d\omega(a, b, c)`. -/
noncomputable def twoVectorAlternatingSum (θ : V → ⋀[ℝ]^2 V) (a b c : V) : ℝ :=
  ⟪θ a, ιMulti ℝ 2 ![b, c]⟫ - ⟪θ b, ιMulti ℝ 2 ![a, c]⟫ + ⟪θ c, ιMulti ℝ 2 ![a, b]⟫

theorem twoVectorAlternatingSum_def (θ : V → ⋀[ℝ]^2 V) (a b c : V) :
    twoVectorAlternatingSum θ a b c =
      ⟪θ a, ιMulti ℝ 2 ![b, c]⟫ - ⟪θ b, ιMulti ℝ 2 ![a, c]⟫ + ⟪θ c, ιMulti ℝ 2 ![a, b]⟫ :=
  (rfl)

@[simp]
theorem twoVectorAlternatingSum_zero (a b c : V) :
    twoVectorAlternatingSum (0 : V → ⋀[ℝ]^2 V) a b c = 0 := by
  simp [twoVectorAlternatingSum_def]

@[simp]
theorem twoVectorAlternatingSum_add (θ η : V → ⋀[ℝ]^2 V) (a b c : V) :
    twoVectorAlternatingSum (θ + η) a b c =
      twoVectorAlternatingSum θ a b c + twoVectorAlternatingSum η a b c := by
  simp only [twoVectorAlternatingSum_def, Pi.add_apply, inner_add_left]
  ring

@[simp]
theorem twoVectorAlternatingSum_smul (r : ℝ) (θ : V → ⋀[ℝ]^2 V) (a b c : V) :
    twoVectorAlternatingSum (r • θ) a b c = r * twoVectorAlternatingSum θ a b c := by
  simp only [twoVectorAlternatingSum_def, Pi.smul_apply, real_inner_smul_left]
  ring

@[simp]
theorem twoVectorAlternatingSum_neg (θ : V → ⋀[ℝ]^2 V) (a b c : V) :
    twoVectorAlternatingSum (-θ) a b c = -twoVectorAlternatingSum θ a b c := by
  simp only [twoVectorAlternatingSum_def, Pi.neg_apply, inner_neg_left]
  ring

/-- The alternating sum changes sign when its first two arguments are swapped. -/
theorem twoVectorAlternatingSum_swap₁₂ (θ : V → ⋀[ℝ]^2 V) (a b c : V) :
    twoVectorAlternatingSum θ b a c = -twoVectorAlternatingSum θ a b c := by
  rw [twoVectorAlternatingSum_def, twoVectorAlternatingSum_def, ιMulti_two_swap a b,
    inner_neg_right]
  ring

/-- The alternating sum changes sign when its last two arguments are swapped. -/
theorem twoVectorAlternatingSum_swap₂₃ (θ : V → ⋀[ℝ]^2 V) (a b c : V) :
    twoVectorAlternatingSum θ a c b = -twoVectorAlternatingSum θ a b c := by
  rw [twoVectorAlternatingSum_def, twoVectorAlternatingSum_def, ιMulti_two_swap b c,
    inner_neg_right]
  ring

end TwoVectorAlternatingSum

end TauCeti
