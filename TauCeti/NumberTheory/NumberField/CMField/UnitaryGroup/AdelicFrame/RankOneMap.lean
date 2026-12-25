/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Rank-one maps between two hermitian spaces with an adelic frame

Let $`E` be a CM field, $`S = (J_S, x_S)` a hermitian space with an adelic frame of signs $`s` on
$`n` and $`T = (J_T, x_T)` one of signs $`s'` on $`n'`. For $`u \in E^{n'}` and $`v \in E^n` the
*rank-one map* $`x \mapsto u \langle v, x\rangle_S` is the vector $`u (v^* J_S)` of the space of
maps $`\operatorname{Hom}(S, T)` ({name}`TauCeti.FramedHermitianSpace.hom`), with entries
$`u_i (v^* J_S)_j`.

Its coordinates in the frame of $`\operatorname{Hom}(S, T)` are the products of the coordinates of
$`u` and of the conjugates of those of $`v`:
$`(x_\infty^{-1} u)_i \cdot \operatorname{conj}((x_\infty^{-1} v)_j) \cdot s_j` at the infinite
places and $`(x_f^{-1} u)_i \cdot \operatorname{conj}((x_f^{-1} v)_j)` at the finite places. So
rank-one maps of lattice vectors lie in the lattice of $`\operatorname{Hom}(S, T)`, their length is
at most the product of the lengths, and the form of $`\operatorname{Hom}(S, T)` on rank-one maps is
$`h_T(u, u') \cdot h_S(v', v)`; in particular rank-one maps built from pairwise orthogonal vectors
span an isotropic subspace.

## Main definitions

* {forward}`TauCeti.FramedHermitianSpace.rankOneMap`: the rank-one map
  $`x \mapsto u \langle v, x\rangle_S`.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.rankOneMap_smul`: moving $`S` does not change its rank-one
  maps.
* {forward}`TauCeti.FramedHermitianSpace.rationalVectors_hom_rankOneMap_fst`,
  {forward}`TauCeti.FramedHermitianSpace.rationalVectors_hom_rankOneMap_snd`: the frame coordinates
  of a rank-one map.
* {forward}`TauCeti.FramedHermitianSpace.rankOneMap_mem_lattice`: rank-one maps of lattice vectors
  lie in the lattice of $`\operatorname{Hom}(S, T)`.
* {forward}`TauCeti.FramedHermitianSpace.vectorLength_hom_rankOneMap_le`: the length of
  $`u \langle v, \cdot\rangle` is at most the product of the lengths of $`u` and $`v`.
* {forward}`TauCeti.FramedHermitianSpace.gramForm_hom_rankOneMap`: the form of
  $`\operatorname{Hom}(S, T)` on rank-one maps is $`h_T(u, u') \cdot h_S(v', v)`.
* {forward}`TauCeti.FramedHermitianSpace.gramForm_hom_eq_zero_of_mem_span_rankOneMap`: rank-one maps
  $`d_i \langle c_j, \cdot\rangle_S` span an isotropic subspace when the $`d_i` or the $`c_j` are
  pairwise orthogonal.

## Attribution

Adapted from the source's definition of rank-one maps (New.Space.rankOneMaps), the source's lemma on
their coordinate matrix (New.coordMatrix_rankOneMaps), the source's lemma that their columns lie in
the lattice ball (New.col_rankOneMaps_mem_latticeBall) and the source's lemma that they span an
isotropic subspace (New.isotropic_span_rankOneMaps) in
[src/Lib/Weil/DualPair/KernelDecay.lean][KernelDecay] of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). There the rank-one maps are the columns of a Kronecker product
of matrices; here they are the outer products $`u (v^* J_S)` of single columns.

[KernelDecay]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/KernelDecay.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped Kronecker NumberField.AdeleRing ComplexConjugate

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (S : FramedHermitianSpace E s)

/-- The *rank-one map* $`x \mapsto u \langle v, x\rangle_S` from {lean}`S` to $`E^{n'}`, as a vector
of the space of maps $`\operatorname{Hom}(S, T)` on $`n' \times n`: the outer product $`u (v^* J_S)`
({name}`Matrix.vecMulVec`), with entries $`u_i (v^* J_S)_j`. -/
def rankOneMap (u : n' → E) (v : n → E) : n' × n → E :=
  Function.uncurry (vecMulVec u (star v ᵥ* S.gram))

/-- The entry $`(i, j)` of $`u \langle v, \cdot\rangle_S` is $`u_i (v^* J_S)_j`. -/
@[simp]
theorem rankOneMap_apply (u : n' → E) (v : n → E) (p : n' × n) :
    S.rankOneMap u v p = u p.1 * (star v ᵥ* S.gram) p.2 := by
  simp only [rankOneMap, Function.uncurry, vecMulVec_apply]

/-- The rank-one map $`u \langle v, \cdot\rangle_S` is the product vector
$`(i, j) \mapsto u_i (v^* J_S)_j`. -/
theorem rankOneMap_eq (u : n' → E) (v : n → E) :
    S.rankOneMap u v = fun p ↦ u p.1 * (star v ᵥ* S.gram) p.2 :=
  funext (S.rankOneMap_apply u v)

/-- Over an {lean}`E`-algebra {lean}`R` with a compatible star, the image of
$`u \langle v, \cdot\rangle_S` in {lean}`R` is the product vector $`(i, j) \mapsto u_i (v^* J_S)_j`
computed from the images of {lean}`u`, {lean}`v` and $`J_S`. -/
theorem algebraMap_comp_rankOneMap {R : Type*} [CommSemiring R] [StarRing R] [Algebra E R]
    [StarModule E R] (u : n' → E) (v : n → E) :
    algebraMap E R ∘ S.rankOneMap u v = fun p ↦ (algebraMap E R ∘ u) p.1 *
      (star (algebraMap E R ∘ v) ᵥ* S.gram.map (algebraMap E R)) p.2 := by
  have h_star : star (algebraMap E R ∘ v) = algebraMap E R ∘ star v :=
    funext fun j ↦ (algebraMap_star_comm (v j)).symm
  rw [rankOneMap_eq, h_star]
  funext p
  simp only [Function.comp_apply, map_mul, RingHom.map_vecMul]

/-- The rank-one maps of a moved space $`S \cdot g` are those of {lean}`S`, which has the same Gram
matrix. -/
@[simp]
theorem rankOneMap_smul (g : (adelicUnitaryGroup E s)ᵐᵒᵖ) (u : n' → E) (v : n → E) :
    (g • S).rankOneMap u v = S.rankOneMap u v := by
  simp only [rankOneMap_eq, gram_smul]

/-- The rank-one map is additive in its target vector. -/
theorem rankOneMap_add_left (u u' : n' → E) (v : n → E) :
    S.rankOneMap (u + u') v = S.rankOneMap u v + S.rankOneMap u' v := by
  funext p
  simp [add_mul]

/-- The rank-one map is homogeneous in its target vector. -/
theorem rankOneMap_smul_left (a : E) (u : n' → E) (v : n → E) :
    S.rankOneMap (a • u) v = a • S.rankOneMap u v := by
  funext p
  simp [mul_assoc]

/-- The rank-one map is linear in its target vector: the sum of the $`u_j \langle v, \cdot\rangle_S`
is $`(\sum u_j) \langle v, \cdot\rangle_S`. -/
theorem sum_rankOneMap_left {ι : Type*} (t : Finset ι) (u : ι → n' → E) (v : n → E) :
    ∑ j ∈ t, S.rankOneMap (u j) v = S.rankOneMap (∑ j ∈ t, u j) v := by
  funext p
  simp [Finset.sum_mul]

/-- The rank-one map is additive in its source vector. -/
theorem rankOneMap_add_right (u : n' → E) (v v' : n → E) :
    S.rankOneMap u (v + v') = S.rankOneMap u v + S.rankOneMap u v' := by
  funext p
  simp [add_vecMul, mul_add]

/-- The rank-one map is conjugate-homogeneous in its source vector:
$`u \langle a v, \cdot\rangle_S = \operatorname{conj}(a)\, u \langle v, \cdot\rangle_S`. -/
theorem rankOneMap_smul_right (a : E) (u : n' → E) (v : n → E) :
    S.rankOneMap u (a • v) = star a • S.rankOneMap u v := by
  funext p
  simp [star_smul, smul_vecMul, mul_left_comm]

/-- The rank-one map is additive in its source vector over finite sums: the sum of the
$`u \langle v_j, \cdot\rangle_S` is $`u \langle \sum v_j, \cdot\rangle_S`. -/
theorem sum_rankOneMap_right {ι : Type*} (t : Finset ι) (u : n' → E) (v : ι → n → E) :
    ∑ j ∈ t, S.rankOneMap u (v j) = S.rankOneMap u (∑ j ∈ t, v j) := by
  funext p
  simp [star_sum, sum_vecMul, Finset.mul_sum]

variable [Fintype n'] [DecidableEq n'] {s' : n' → ℤˣ} (T : FramedHermitianSpace E s')

omit [DecidableEq n'] in
/-- The matrix $`A \otimes X^T` acts on the image of $`u \langle v, \cdot\rangle_S` factorwise, and
if $`Y^* D = J_S X` then the second factor is $`(Y v)^* D`:
$`(A \otimes X^T)(u (v^* J_S)) = (A u) ((Y v)^* D)`. With $`X = x_S` and $`Y = x_S^{-1}` this is the
frame-coordinate computation for rank-one maps at the infinite places
($`D = \operatorname{diag}(s)`) and at the finite places ($`D = 1`). -/
private theorem kronecker_transpose_mulVec_algebraMap_comp_rankOneMap {R : Type*}
    [CommSemiring R] [StarRing R] [Algebra E R] [StarModule E R] (A : Matrix n' n' R)
    {X Y D : Matrix n n R} (h : star Y * D = S.gram.map (algebraMap E R) * X) (u : n' → E)
    (v : n → E) :
    (A ⊗ₖ Xᵀ) *ᵥ (algebraMap E R ∘ S.rankOneMap u v) =
      fun p ↦ (A *ᵥ (algebraMap E R ∘ u)) p.1 * (star (Y *ᵥ (algebraMap E R ∘ v)) ᵥ* D) p.2 := by
  -- `Xᵀ (v* J)ᵀ = (v* J X)ᵀ = (v* Y* D)ᵀ = ((Y v)* D)ᵀ`.
  rw [algebraMap_comp_rankOneMap, kronecker_mulVec_mul, mulVec_transpose, vecMul_vecMul, ← h,
    ← vecMul_vecMul, star_mulVec, star_eq_conjTranspose]

/-- *Infinite frame coordinates of a rank-one map.* The rational vector of
$`u \langle v, \cdot\rangle_S` in $`\operatorname{Hom}(S, T)` has the coordinates
$`(x_\infty^{-1} u)_i \cdot \operatorname{conj}((x_\infty^{-1} v)_j) \cdot s_j` at the infinite
places. -/
theorem rationalVectors_hom_rankOneMap_fst (u : n' → E) (v : n → E) :
    ((S.hom T).rationalVectors (S.rankOneMap u v)).1 =
      fun p ↦ (T.rationalVectors u).1 p.1 *
        (star ((S.rationalVectors v).1 p.2) * ((s p.2 : ℤ) : InfiniteAdeleRing E)) := by
  -- The inverse frame of `Hom(S, T)` is `x_T⁻¹ ⊗ x_Sᵀ`, and `(x_S⁻¹)* diag(s) = J_S x_S`.
  simp only [rationalVectors_apply, coe_inv_frame_fst_hom,
    S.kronecker_transpose_mulVec_algebraMap_comp_rankOneMap _ S.star_inv_frame_fst_mul_diagonal,
    vecMul_diagonal, Pi.star_apply]

/-- *Finite frame coordinates of a rank-one map.* The rational vector of
$`u \langle v, \cdot\rangle_S` in $`\operatorname{Hom}(S, T)` has the coordinates
$`(x_f^{-1} u)_i \cdot \operatorname{conj}((x_f^{-1} v)_j)` at the finite places. -/
theorem rationalVectors_hom_rankOneMap_snd (u : n' → E) (v : n → E) :
    ((S.hom T).rationalVectors (S.rankOneMap u v)).2 =
      fun p ↦ (T.rationalVectors u).2 p.1 * star ((S.rationalVectors v).2 p.2) := by
  -- As for the infinite coordinates, with `(x_f⁻¹)* = J_S x_f`.
  simp only [rationalVectors_apply, coe_inv_frame_snd_hom,
    S.kronecker_transpose_mulVec_algebraMap_comp_rankOneMap _
      ((Matrix.mul_one _).trans S.star_inv_frame_snd), vecMul_one, Pi.star_apply]

/-- *Rank-one maps of lattice vectors are lattice vectors*: if $`u \in \Lambda_T` and
$`v \in \Lambda_S`, then $`u \langle v, \cdot\rangle_S \in \Lambda_{\operatorname{Hom}(S, T)}`. -/
theorem rankOneMap_mem_lattice {u : n' → E} {v : n → E} (hu : u ∈ T.lattice)
    (hv : v ∈ S.lattice) : S.rankOneMap u v ∈ (S.hom T).lattice := by
  rw [mem_lattice_iff] at hu hv ⊢
  intro p
  have h := S.rationalVectors_hom_rankOneMap_snd T u v
  simp only [rationalVectors_apply] at h
  rw [congrFun h p]
  exact mul_mem (hu p.1) (star_mem_integralAdeles_iff.2 (hv p.2))

/-- The archimedean coordinates of $`u \langle v, \cdot\rangle_S` are the products of those of
{lean}`u` with the conjugates of those of {lean}`v`, up to the sign $`s_j`. -/
theorem archCoords_hom_rankOneMap (u : n' → E) (v : n → E) (p : n' × n) (w : InfinitePlace E) :
    (S.hom T).archCoords (S.rankOneMap u v) (p, w) =
      T.archCoords u (p.1, w) * (conj (S.archCoords v (p.2, w)) * ((s p.2 : ℤ) : ℂ)) := by
  have h := S.rationalVectors_hom_rankOneMap_fst T u v
  simp only [rationalVectors_apply] at h
  rw [archCoords_apply, archCoords_apply, archCoords_apply, congrFun h p, Pi.mul_apply,
    Pi.mul_apply, map_mul, map_mul, InfiniteAdeleRing.extensionEmbedding_star_apply,
    Pi.intCast_apply, map_intCast]

/-- *Length of a rank-one map*: the length of $`u \langle v, \cdot\rangle_S` in
$`\operatorname{Hom}(S, T)` is at most the product of the lengths of {lean}`u` in {lean}`T` and of
{lean}`v` in {lean}`S`. -/
theorem vectorLength_hom_rankOneMap_le (u : n' → E) (v : n → E) :
    (S.hom T).vectorLength (S.rankOneMap u v) ≤ T.vectorLength u * S.vectorLength v := by
  -- At each place the squared length is the product of those of `u` and `v`; the sum over places
  -- of these products is at most the product of the sums.
  refine le_of_sq_le_sq ?_ (mul_nonneg (T.vectorLength_nonneg u) (S.vectorLength_nonneg v))
  have h_sign (j : n) : ‖((s j : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (s j) with h | h <;> simp [h]
  calc (S.hom T).vectorLength (S.rankOneMap u v) ^ 2
    _ = ∑ w : InfinitePlace E, ‖T.archCoordsAt w u‖ ^ 2 * ‖S.archCoordsAt w v‖ ^ 2 := by
      rw [vectorLength_sq_eq_sum_norm_archCoordsAt_sq]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [EuclideanSpace.norm_sq_eq, archCoordsAt_apply, Finset.sum_mul_sum,
        Fintype.sum_prod_type, archCoords_hom_rankOneMap, norm_mul, RCLike.norm_conj, h_sign,
        mul_one, mul_pow]
    _ ≤ ∑ w : InfinitePlace E, ‖T.archCoordsAt w u‖ ^ 2 * S.vectorLength v ^ 2 := by
      gcongr with w
      exact S.norm_archCoordsAt_le_vectorLength w v
    _ = (T.vectorLength u * S.vectorLength v) ^ 2 := by
      rw [mul_pow, T.vectorLength_sq_eq_sum_norm_archCoordsAt_sq, Finset.sum_mul]

/-- *The form on rank-one maps*:
$`h_{\operatorname{Hom}(S, T)}(u \langle v, \cdot\rangle, u' \langle v', \cdot\rangle) = h_T(u, u') \cdot h_S(v', v)`.
-/
theorem gramForm_hom_rankOneMap (u u' : n' → E) (v v' : n → E) :
    (S.hom T).gramForm (S.rankOneMap u v) (S.rankOneMap u' v') =
      T.gramForm u u' * S.gramForm v' v := by
  -- `conj (v* J) J⁻ᵀ (v′* J)ᵀ = v′* J J⁻¹ J* v = v′* J v`, as `J` is hermitian.
  have hJ : S.gram * S.gram⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 S.isUnit_gram)
  have h_right : star (star v ᵥ* S.gram) ⬝ᵥ (S.gram⁻¹ᵀ *ᵥ (star v' ᵥ* S.gram)) =
      star v' ⬝ᵥ (S.gram *ᵥ v) := by
    rw [mulVec_transpose, vecMul_vecMul, hJ, vecMul_one, star_vecMul, star_star,
      S.isHermitian_gram.eq, dotProduct_comm]
  simp only [gramForm_apply, gram_hom]
  rw [S.rankOneMap_eq u' v', kronecker_mulVec_mul, ← h_right]
  simp only [dotProduct, Fintype.sum_prod_type, rankOneMap_apply, Pi.star_apply, star_mul',
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- *Isotropic spans of rank-one maps.* If the $`d_i \in E^{n'}` are pairwise orthogonal for the
form of {lean}`T`, or the $`c_j \in E^n` are pairwise orthogonal for the form of {lean}`S`, then the
rank-one maps $`d_i \langle c_j, \cdot\rangle_S` span an isotropic subspace of
$`\operatorname{Hom}(S, T)`: the form of $`\operatorname{Hom}(S, T)` vanishes on any two vectors
{lean}`γ`, {lean}`η` of the span. -/
theorem gramForm_hom_eq_zero_of_mem_span_rankOneMap {p q : Type*} {d : p → n' → E}
    {c : q → n → E}
    (h : (∀ i i', T.gramForm (d i) (d i') = 0) ∨ ∀ j j', S.gramForm (c j) (c j') = 0)
    {γ η : n' × n → E}
    (hγ : γ ∈ Submodule.span E (Set.range fun ij : p × q ↦ S.rankOneMap (d ij.1) (c ij.2)))
    (hη : η ∈ Submodule.span E (Set.range fun ij : p × q ↦ S.rankOneMap (d ij.1) (c ij.2))) :
    (S.hom T).gramForm γ η = 0 := by
  -- On two generators the form is `h_T(d_i, d_i′) h_S(c_j′, c_j) = 0`; the vectors `x` with
  -- `h(x, ·) = 0` on the generators, and then those with `h(γ, x) = 0`, form subspaces.
  have h_gen (ij ij' : p × q) : (S.hom T).gramForm (S.rankOneMap (d ij.1) (c ij.2))
      (S.rankOneMap (d ij'.1) (c ij'.2)) = 0 := by
    rw [gramForm_hom_rankOneMap]
    rcases h with hd | hc
    · rw [hd, zero_mul]
    · rw [hc, mul_zero]
  have h_left (ij' : p × q) :
      γ ∈ LinearMap.ker ((S.hom T).gramForm.flip (S.rankOneMap (d ij'.1) (c ij'.2))) := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun ij ↦ ?_) hγ
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
    exact h_gen ij ij'
  refine LinearMap.mem_ker.1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun ij' ↦ ?_) hη)
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← LinearMap.flip_apply]
  exact LinearMap.mem_ker.1 (h_left ij')

end TauCeti.FramedHermitianSpace
