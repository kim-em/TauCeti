/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Coevaluation
public import TauCeti.LinearAlgebra.PerfectPairing.TrilinearProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The Casimir of a perfect pairing

Let $`p : M \times N \to R` be a perfect pairing over a commutative semiring $`R`, with $`N` finite
and free. For a finite basis $`e` of $`N` with left dual basis $`e^i` of $`M`, characterised by
$`p (e^i) (e_j) = \delta_{ij}` ({name}`LinearMap.leftDualBasis`), the *Casimir* of $`p` is the
tensor

$`\sum_i e_i \otimes e^i \in N \otimes M`

({forward}`LinearMap.casimir`). It does not depend on the basis
({forward}`LinearMap.casimir_eq_sum_tmul_leftDualBasis`). It is the copairing of $`p`: contracting
its $`N` factor against $`p(x)` gives back $`x`, and contracting its $`M` factor against
$`p (\cdot) y` gives back $`y` ({forward}`LinearMap.lid_rTensor_casimir`,
{forward}`LinearMap.rid_lTensor_casimir`). The first of these identities characterises it
({forward}`LinearMap.eq_casimir_iff`). For the evaluation pairing of a finite-dimensional vector
space with its dual, the Casimir is Mathlib's canonical tensor
$`\operatorname{coevaluation}(K, V, 1)` ({forward}`LinearMap.casimir_id_eq_coevaluation`); a general
perfect pairing transports it along the identification of $`M` with the dual of $`N`.

*The Gram-matrix form.* For a pairing $`g : M \times M \to R` of a module with itself and a finite
basis $`\Delta` of $`M`, write $`g_{ab} = g(\Delta_a)(\Delta_b)` for its Gram matrix and $`g^{ab}`
for the inverse matrix, which exists because $`g` is perfect. The left dual basis is
$`\Delta^a = \sum_b g^{ab} \Delta_b`
({name}`LinearMap.leftDualBasis_apply_eq_sum_inv_toMatrix₂_smul`), so the Casimir is

$`\sum_{(a, b)} g^{ab} \Delta_a \otimes \Delta_b`

({forward}`LinearMap.casimir_eq_sum_sum_inv_toMatrix₂_smul_tmul`), the order of the two factors
being that of the indices of $`g^{ab}`. For the Poincaré pairing $`g(x, y) = \int_X x \smile y` on
the rational cohomology of a closed oriented manifold this is the ordered Casimir which, by the
Künneth theorem and Poincaré duality, represents the class of the diagonal in $`H^*(X \times X)`;
through it the splitting axiom of Gromov–Witten theory contracts the two branches at a node
(Kontsevich–Manin, 2.2.6). Only the algebra of the Casimir is developed here. For the anti-diagonal
pairing of a basis $`1, H, \ldots, H^n` with $`g(H^i, H^j) = 1` exactly when $`i + j = n`, as for
the cohomology of $`\mathbb{C}P^n`, the Casimir is $`\sum_i H^i \otimes H^{n-i}`
({forward}`LinearMap.casimir_eq_sum_tmul_rev`).

*The contraction of the Casimir.* Evaluating $`g` on its own Casimir gives
$`\sum_{(a, b)} g^{ab} g_{ab}`. If exchanging the arguments of $`g` on basis vectors multiplies by a
factor depending on the first index, $`g (\Delta_b) (\Delta_a) = s_a g (\Delta_a) (\Delta_b)`, then
this contraction is $`\sum_a s_a` ({forward}`LinearMap.lift_casimir_eq_sum`). For a graded-symmetric
pairing, with $`\Delta_a` of degree $`d_a`,
$`g (\Delta_b) (\Delta_a) = (-1)^{d_a d_b} g (\Delta_a) (\Delta_b)` and $`g_{ab} = 0` unless
$`d_a + d_b` is even, as for the Poincaré pairing of an even-dimensional manifold, it is the
alternating count $`\sum_a (-1)^{d_a}`, the Euler characteristic
({forward}`LinearMap.lift_casimir_eq_sum_neg_one_pow`). On the two-torus, with basis
$`1, \alpha, \beta, pt` of degrees $`0, 1, 1, 2`, it is $`1 + 1 - 1 - 1 = 0`, while the unsigned
count of basis vectors is $`4`.

*Products from trilinear forms.* The product $`a \star b` defined by a trilinear form $`I` through
$`p` ({name}`LinearMap.trilinearProduct`) is the contraction of the Casimir against
$`I(a, b, \cdot)` ({forward}`LinearMap.trilinearProduct_apply_eq_lid_rTensor_casimir`). For the
Gromov–Witten three-point correlator this is the quantum product
$`a \star b = \sum_j \langle a, b, e_j \rangle e^j`: the product is the three-point correlator with
its third insertion joined to the output by the diagonal.

## Main definitions

* {forward}`LinearMap.casimir`: the Casimir $`\sum_i e_i \otimes e^i \in N \otimes M` of a perfect
  pairing $`p : M \times N \to R`.

## Main results

* {forward}`LinearMap.casimir_eq_sum_tmul_leftDualBasis`: the Casimir in any finite basis.
* {forward}`LinearMap.lid_rTensor_casimir`, {forward}`LinearMap.rid_lTensor_casimir`,
  {forward}`LinearMap.eq_casimir_iff`: the Casimir is the copairing of $`p`, and is characterised by
  this.
* {forward}`LinearMap.equivFinsuppOfBasisLeft_apply_eq_lid_rTensor`: the coordinates of a tensor
  along a basis of $`N` are its contractions against the left dual basis.
* {forward}`LinearMap.casimir_flip`: the Casimir of the flipped pairing is the swapped Casimir.
* {forward}`LinearMap.casimir_id_eq_coevaluation`: for the evaluation pairing it is
  $`\operatorname{coevaluation}(K, V, 1)`.
* {forward}`LinearMap.casimir_eq_sum_sum_inv_toMatrix₂_smul_tmul`: the Gram-matrix form, in bases of
  $`M` and $`N`; for one basis of a module paired with itself this is the ordered Casimir.
* {forward}`LinearMap.lift_casimir_eq_sum`, {forward}`LinearMap.lift_casimir_eq_sum_neg_one_pow`:
  the contraction of a pairing with its Casimir, and the Euler characteristic of a graded-symmetric
  pairing.

## References

* M. Kontsevich and Yu. Manin, *Gromov–Witten classes, quantum cohomology, and enumerative
  geometry*, Comm. Math. Phys. 164 (1994), 525–562, §2.2.6 (the Casimir and the splitting axiom).
-/

public section

open Module TensorProduct

namespace LinearMap

section CommSemiring

variable {ι κ R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair]

/-- The tensor $`\sum_i e_i \otimes e^i` of a finite basis {lean}`e` and its left dual basis does
not depend on {lean}`e`. -/
private theorem sum_tmul_leftDualBasis_eq [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : Basis ι R N) (f : Basis κ R N) :
    ∑ i, e i ⊗ₜ[R] p.leftDualBasis e i = ∑ j, f j ⊗ₜ[R] p.leftDualBasis f j := by
  calc ∑ i, e i ⊗ₜ[R] p.leftDualBasis e i
      = ∑ i, (∑ j, f.repr (e i) j • f j) ⊗ₜ[R] p.leftDualBasis e i := by
        simp only [f.sum_repr]
    _ = ∑ j, f j ⊗ₜ[R] ∑ i, p (p.leftDualBasis f j) (e i) • p.leftDualBasis e i := by
        simp only [sum_tmul, tmul_sum, smul_tmul, apply_leftDualBasis_eq_repr]
        exact Finset.sum_comm
    _ = ∑ j, f j ⊗ₜ[R] p.leftDualBasis f j := by
        simp only [sum_apply_smul_leftDualBasis]

/-- *The coordinates of a tensor along a basis are its contractions with the left dual basis.* The
{lean}`i`-th coordinate in {lean}`M` of $`u \in N \otimes M` along the basis {lean}`e` of {lean}`N`
is the contraction of its {lean}`N` factor against $`p (e^i)`. -/
theorem equivFinsuppOfBasisLeft_apply_eq_lid_rTensor [DecidableEq ι] [Finite ι] (e : Basis ι R N)
    (u : N ⊗[R] M) (i : ι) :
    equivFinsuppOfBasisLeft e u i =
      TensorProduct.lid R M ((p (p.leftDualBasis e i)).rTensor M u) := by
  have : FunLike.evalLinearMap _ _ i ∘ₗ (equivFinsuppOfBasisLeft e).toLinearMap =
      (TensorProduct.lid R M).toLinearMap ∘ₗ (p (p.leftDualBasis e i)).rTensor M :=
    TensorProduct.ext' fun y m ↦ by simp [apply_leftDualBasis_eq_repr]
  exact LinearMap.congr_fun this u

variable [Module.Free R N] [Module.Finite R N]

/-- The *Casimir* of a perfect pairing $`p : M \times N \to R` on a finite free module {lean}`N`:
the tensor $`\sum_i e_i \otimes e^i \in N \otimes M` of a finite basis $`e` of {lean}`N` and its
left dual basis $`e^i` of {lean}`M`, with $`p (e^i) (e_j) = \delta_{ij}`. It does not depend on $`e`
({forward}`LinearMap.casimir_eq_sum_tmul_leftDualBasis`). -/
noncomputable def casimir : N ⊗[R] M :=
  ∑ i, Free.chooseBasis R N i ⊗ₜ[R] p.leftDualBasis (Free.chooseBasis R N) i

/-- *The Casimir in a basis.* For every finite basis {lean}`e` of {lean}`N`, the Casimir of
{lean}`p` is $`\sum_i e_i \otimes e^i`, for the left dual basis $`e^i` of {lean}`e`. -/
theorem casimir_eq_sum_tmul_leftDualBasis [Fintype ι] [DecidableEq ι] (e : Basis ι R N) :
    p.casimir = ∑ i, e i ⊗ₜ[R] p.leftDualBasis e i :=
  sum_tmul_leftDualBasis_eq p _ e

/-- *The Casimir is a copairing*: contracting its {lean}`N` factor against {lean}`p x` gives back
{lean}`x`. -/
@[simp]
theorem lid_rTensor_casimir (x : M) : TensorProduct.lid R M ((p x).rTensor M p.casimir) = x := by
  simp [casimir_eq_sum_tmul_leftDualBasis p (Free.chooseBasis R N),
    sum_apply_smul_leftDualBasis]

/-- *The Casimir is a copairing*: contracting its {lean}`M` factor against $`p (\cdot) y` gives back
{lean}`y`. -/
@[simp]
theorem rid_lTensor_casimir (y : N) :
    TensorProduct.rid R N ((p.flip y).lTensor N p.casimir) = y := by
  simp [casimir_eq_sum_tmul_leftDualBasis p (Free.chooseBasis R N), apply_leftDualBasis_eq_repr,
    Basis.sum_repr]

/-- *The Casimir is the only copairing of {lean}`p`*: a tensor $`t \in N \otimes M` is the Casimir
exactly when contracting its {lean}`N` factor against $`p(x)` gives back $`x` for every $`x`. -/
theorem eq_casimir_iff {t : N ⊗[R] M} :
    t = p.casimir ↔ ∀ x, TensorProduct.lid R M ((p x).rTensor M t) = x := by
  refine ⟨fun h x ↦ h ▸ p.lid_rTensor_casimir x, fun h ↦ ?_⟩
  let e := Free.chooseBasis R N
  refine (equivFinsuppOfBasisLeft e).injective (Finsupp.ext fun i ↦ ?_)
  rw [p.equivFinsuppOfBasisLeft_apply_eq_lid_rTensor,
    p.equivFinsuppOfBasisLeft_apply_eq_lid_rTensor, h, lid_rTensor_casimir]

/-- *The Casimir of the flipped pairing is the swapped Casimir.* -/
theorem casimir_flip [Module.Free R M] [Module.Finite R M] :
    p.flip.casimir = TensorProduct.comm R N M p.casimir := by
  let e := Free.chooseBasis R N
  simp [p.flip.casimir_eq_sum_tmul_leftDualBasis (p.leftDualBasis e),
    p.casimir_eq_sum_tmul_leftDualBasis e]

/-- *The Casimir of an anti-diagonal pairing.* If $`p (f_i) (e_j)` is $`1` when $`i + j = n` and
$`0` otherwise, then the Casimir of {lean}`p` is $`\sum_i e_i \otimes f_{n-i}`. For the basis
$`1, H, \ldots, H^n` of the cohomology of $`\mathbb{C}P^n` and the Poincaré pairing, this is
$`\sum_i H^i \otimes H^{n-i}`. -/
theorem casimir_eq_sum_tmul_rev {n : ℕ} (e : Basis (Fin (n + 1)) R N) {f : Fin (n + 1) → M}
    (h : ∀ i j : Fin (n + 1), p (f i) (e j) = if (i : ℕ) + j = n then 1 else 0) :
    p.casimir = ∑ i, e i ⊗ₜ[R] f i.rev := by
  simp only [p.casimir_eq_sum_tmul_leftDualBasis e, p.coe_leftDualBasis_eq_comp_rev e h,
    Function.comp_apply]

/-- *Products from trilinear forms contract the Casimir.* The product $`a \star b` that a trilinear
form {lean}`I` defines through {lean}`p` is the contraction of the Casimir against
$`I(a, b, \cdot)`. -/
theorem trilinearProduct_apply_eq_lid_rTensor_casimir {V W : Type*} [AddCommMonoid V]
    [Module R V] [AddCommMonoid W] [Module R W] (I : V →ₗ[R] W →ₗ[R] N →ₗ[R] R) (a : V) (b : W) :
    p.trilinearProduct I a b = TensorProduct.lid R M ((I a b).rTensor M p.casimir) := by
  simp [casimir_eq_sum_tmul_leftDualBasis p (Free.chooseBasis R N),
    p.trilinearProduct_apply_eq_sum (Free.chooseBasis R N)]

end CommSemiring

/-- *The Casimir of the evaluation pairing is the coevaluation.* For a finite-dimensional vector
space {lean}`V`, the Casimir of the evaluation pairing $`V^* \times V \to K` is Mathlib's canonical
tensor $`\sum_i b_i \otimes b_i^*`, that is {lean}`coevaluation K V 1`. -/
theorem casimir_id_eq_coevaluation (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    (LinearMap.id : Dual K V →ₗ[K] V →ₗ[K] K).casimir = coevaluation K V 1 := by
  classical
  set b := Basis.ofVectorSpace K V
  have hb : ⇑(LinearMap.id.leftDualBasis b) = fun i ↦ b.coord i :=
    ((LinearMap.id.eq_leftDualBasis_iff b).2 fun i j ↦ by
      simp [Finsupp.single_apply, eq_comm]).symm
  rw [casimir_eq_sum_tmul_leftDualBasis _ b, coevaluation_apply_one, hb]

section CommRing

variable {ι R M N : Type*} [Fintype ι] [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (p : M →ₗ[R] N →ₗ[R] R)
  [p.IsPerfPair]

/-- *The Casimir through the inverse Gram matrix.* For finite bases {lean}`b` of {lean}`M` and
{lean}`e` of {lean}`N` indexed by the same type, with Gram matrix $`G_{ij} = p (b_i) (e_j)`, the
Casimir of {lean}`p` is $`\sum_{i, j} (G^{-1})_{ij} e_i \otimes b_j`. For a pairing $`g` of
{lean}`M` with itself and one basis $`\Delta` of {lean}`M`, with Gram matrix
$`g_{ab} = g(\Delta_a)(\Delta_b)` and inverse matrix $`g^{ab}`, this is the ordered Casimir
$`\sum_{(a, b)} g^{ab} \Delta_a \otimes \Delta_b`. -/
theorem casimir_eq_sum_sum_inv_toMatrix₂_smul_tmul [DecidableEq ι] [Module.Free R N]
    [Module.Finite R N] (b : Basis ι R M) (e : Basis ι R N) :
    p.casimir = ∑ i, ∑ j, (toMatrix₂ b e p)⁻¹ i j • (e i ⊗ₜ[R] b j) := by
  simp only [p.casimir_eq_sum_tmul_leftDualBasis e,
    p.leftDualBasis_apply_eq_sum_inv_toMatrix₂_smul b e, tmul_sum, tmul_smul]

/-- *The contraction of a pairing with its Casimir.* Let {lean}`g` be a perfect pairing of {lean}`M`
with itself and {lean}`Δ` a finite basis of {lean}`M`. If exchanging the arguments of {lean}`g` on
basis vectors multiplies by {lean}`s`, $`g (\Delta_b) (\Delta_a) = s_a g (\Delta_a) (\Delta_b)`,
then evaluating {lean}`g` on its Casimir, $`\sum_{(a, b)} g^{ab} g_{ab}`, gives $`\sum_a s_a`. For a
symmetric pairing it is the rank of {lean}`M`. -/
theorem lift_casimir_eq_sum [Module.Free R M] [Module.Finite R M] (g : M →ₗ[R] M →ₗ[R] R)
    [g.IsPerfPair] (Δ : Basis ι R M) (s : ι → R)
    (h : ∀ a b, g (Δ b) (Δ a) = s a * g (Δ a) (Δ b)) :
    TensorProduct.lift g g.casimir = ∑ a, s a := by
  classical
  set G := toMatrix₂ Δ Δ g
  have hG : G * G⁻¹ = 1 := G.mul_nonsing_inv (Basis.isUnit_det_of_isPerfPair Δ Δ g ‹_›)
  -- In matrix form the contraction is the trace of `G⁻¹ diag(s) G`, since `Gᵀ = diag(s) G`.
  calc TensorProduct.lift g g.casimir = (G⁻¹ * Matrix.diagonal s * G).trace := by
        simp only [g.casimir_eq_sum_sum_inv_toMatrix₂_smul_tmul Δ Δ, map_sum, map_smul, lift.tmul,
          Matrix.trace, Matrix.diag, Matrix.mul_apply (M := G⁻¹ * Matrix.diagonal s),
          Matrix.mul_diagonal, smul_eq_mul]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [G, toMatrix₂_apply, h b a]
        ring
    _ = ∑ a, s a := by
        rw [Matrix.trace_mul_cycle, hG, one_mul, Matrix.trace_diagonal]

/-- *The Casimir contraction of a graded-symmetric pairing is the Euler characteristic.* Let
{lean}`g` be a perfect pairing of {lean}`M` with itself and {lean}`Δ` a finite basis of {lean}`M`,
with $`\Delta_a` of degree $`d_a`. If {lean}`g` is graded symmetric,
$`g (\Delta_b) (\Delta_a) = (-1)^{d_a d_b} g (\Delta_a) (\Delta_b)`, and pairs basis vectors
trivially unless the sum of their degrees is even, as the Poincaré pairing of a closed
even-dimensional manifold does, then evaluating {lean}`g` on its Casimir gives $`\sum_a (-1)^{d_a}`.
-/
theorem lift_casimir_eq_sum_neg_one_pow [Module.Free R M] [Module.Finite R M]
    (g : M →ₗ[R] M →ₗ[R] R) [g.IsPerfPair] (Δ : Basis ι R M) (d : ι → ℕ)
    (hsymm : ∀ a b, g (Δ b) (Δ a) = (-1) ^ (d a * d b) * g (Δ a) (Δ b))
    (heven : ∀ a b, g (Δ a) (Δ b) ≠ 0 → Even (d a + d b)) :
    TensorProduct.lift g g.casimir = ∑ a, (-1) ^ d a :=
  lift_casimir_eq_sum g Δ _ fun a b ↦ by
    rw [hsymm]
    by_cases h0 : g (Δ a) (Δ b) = 0
    · simp [h0]
    · congr 1
      rcases Nat.even_or_odd (d a) with ha | ha
      · rw [ha.neg_one_pow, (ha.mul_right _).neg_one_pow]
      · have hb : Odd (d b) := Nat.not_even_iff_odd.1 fun hb ↦
          Nat.not_even_iff_odd.2 ha ((Nat.even_add.1 (heven a b h0)).2 hb)
        rw [ha.neg_one_pow, (ha.mul hb).neg_one_pow]

end CommRing

end LinearMap
