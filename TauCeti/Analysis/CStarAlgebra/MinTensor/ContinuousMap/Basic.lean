/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.CrossNorm
public import TauCeti.Analysis.CStarAlgebra.MinTensor.Norm
public import TauCeti.Topology.ContinuousMap.Star
import Mathlib.Algebra.Central.TensorProduct
import Mathlib.Topology.PartitionOfUnity
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.CStarAlgebra.MaxTensor.Comparison
import TauCeti.Topology.UrysohnsLemma

set_option doc.verso true

/-!
# $`C(X) \odot B` has a unique C\*-norm

Let $`X` be a compact Hausdorff space and $`B` a unital C\*-algebra. The star homomorphism
{forward}`TauCeti.continuousMapSMulTensorHom`
$`C(X, \mathbb{C}) \otimes_{\mathbb{C}} B \to C(X, B)`,
$`f \otimes b \mapsto (x \mapsto f x \cdot b)`, gives a C\*-norm $`\|\cdot\|_{\infty}` on the
algebraic tensor product. The construction itself only needs $`B` to be a topological star algebra
over $`\mathbb{C}`. This file proves that $`\|\cdot\|_{\infty}` is the only C\*-norm:

* every star homomorphism $`\Psi` from $`C(X, \mathbb{C}) \otimes_{\mathbb{C}} B` into a C\*-algebra
  satisfies $`\|\Psi y\| \le \|y\|_{\infty}`
  ({forward}`NonUnitalStarAlgHom.norm_apply_le_norm_continuousMapSMulTensorHom`);
* every injective one satisfies $`\|y\|_{\infty} \le \|\Psi y\|`
  ({forward}`TauCeti.norm_continuousMapSMulTensorHom_le_norm_apply`).

So the minimal and maximal C\*-norms are both $`\|\cdot\|_{\infty}`
({forward}`TauCeti.minTensorNorm_eq_norm_continuousMapSMulTensorHom`,
{forward}`TauCeti.maxTensorNorm_eq_norm_continuousMapSMulTensorHom`), every C\*-norm on
$`C(X) \odot B` dominates the minimal norm
({forward}`TauCeti.minTensorNorm_le_norm_apply_of_injective`) and agrees with it
({forward}`TauCeti.norm_apply_eq_minTensorNorm_of_injective`), and
{forward}`TauCeti.continuousMapSMulTensorHom` is injective.

*Upper bound.* Write $`y^* y = \sum f_i \otimes b_i` and fix $`\varepsilon > 0`. Near each point
$`x` the $`f_i` vary by less than $`\delta`, so for every $`\varphi` with $`|\varphi| \le 1`
supported near $`x`,
$`\|\Psi(\varphi \otimes 1) \Psi(y^* y)\| \le \|\varphi \otimes (y^* y)(x)\| + \delta \sum \|b_i\| \le \|y^* y\|_{\infty} + \varepsilon`.
Take a finite partition of unity $`h_k` subordinate to such neighbourhoods. The elements
$`\Psi(\varphi \otimes 1)` commute with $`d = \Psi(y^* y)`, so for $`N = 2^j`,
$`d^N = \sum_k (\Psi(h_k^{1 / N} \otimes 1) d)^N` and
$`\|d\|^N \le m (\|y^* y\|_{\infty} + \varepsilon)^N` with $`m` the number of pieces; letting
$`j \to \infty` gives $`\|d\| \le \|y^* y\|_{\infty} + \varepsilon`.

*Lower bound.* At a point $`x`, an Urysohn function $`g` with $`g(x) = 1`, $`0 \le g \le 1`,
supported where the $`f_i` are $`\delta`-close to $`f_i(x)`, has
$`\|\Psi(g \otimes y(x)) - \Psi(g \otimes 1) \Psi(y)\| \le \delta \sum \|b_i\|`, and
$`\|\Psi(g \otimes y(x))\| = \|y(x)\|` because every C\*-norm is a cross norm
({forward}`TauCeti.norm_apply_tmul_of_injective`).

## References

* B. Blackadar, _Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras_,
  II.9.4.4, II.9.5.1–II.9.5.2.
-/

public section

noncomputable section

open TensorProduct

universe u v w

namespace TauCeti

section Construction

variable (X : Type u) [TopologicalSpace X] (B : Type v) [Semiring B] [Algebra ℂ B] [StarRing B]
  [StarModule ℂ B] [TopologicalSpace B] [IsTopologicalSemiring B] [ContinuousStar B]
  [ContinuousSMul ℂ B]

/-- The scalar functions $`C(X, \mathbb{C}) \to C(X, B)`, $`f \mapsto (x \mapsto f x \cdot 1)`. -/
def continuousMapScalarHom : C(X, ℂ) →⋆ₙₐ[ℂ] C(X, B) :=
  (ContinuousMap.compStarAlgHom X (StarAlgHom.ofId ℂ B)
    (continuous_algebraMap ℂ B)).toNonUnitalStarAlgHom

variable {X B} in
@[simp]
theorem continuousMapScalarHom_apply (f : C(X, ℂ)) (x : X) :
    continuousMapScalarHom X B f x = algebraMap ℂ B (f x) :=
  (rfl)

theorem commute_continuousMapScalarHom_constNonUnitalStarAlgHom (f : C(X, ℂ)) (b : B) :
    Commute (continuousMapScalarHom X B f) (ContinuousMap.constNonUnitalStarAlgHom ℂ X B b) := by
  ext x
  simpa using Algebra.commutes (f x) b

/-- The star homomorphism {lean}`C(X, ℂ) ⊗[ℂ] B → C(X, B)`,
$`f \otimes b \mapsto (x \mapsto f x \cdot b)`. Its norm is the unique C\*-norm on
{lean}`C(X, ℂ) ⊗[ℂ] B` ({forward}`TauCeti.norm_apply_eq_minTensorNorm_of_injective`). -/
def continuousMapSMulTensorHom : C(X, ℂ) ⊗[ℂ] B →⋆ₙₐ[ℂ] C(X, B) :=
  Algebra.TensorProduct.liftNonUnitalStarAlgHom (continuousMapScalarHom X B)
    (ContinuousMap.constNonUnitalStarAlgHom ℂ X B)
    (commute_continuousMapScalarHom_constNonUnitalStarAlgHom X B)

variable {X B}

@[simp]
theorem continuousMapSMulTensorHom_tmul_apply (f : C(X, ℂ)) (b : B) (x : X) :
    continuousMapSMulTensorHom X B (f ⊗ₜ b) x = f x • b := by
  simp [continuousMapSMulTensorHom, Algebra.smul_def]

end Construction

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {B : Type v}
  [CStarAlgebra B]

variable {D : Type w}

/-- The points where every {name}`Prod.fst` of $`p`, $`p \in S`, is {lean}`δ`-close to its value at
{lean}`x`. -/
private def nearSet (S : Finset (C(X, ℂ) × B)) (x : X) (δ : ℝ) : Set X :=
  {x' | ∀ p ∈ S, ‖p.1 x' - p.1 x‖ < δ}

omit [CompactSpace X] [T2Space X] [CStarAlgebra B] in
private theorem isOpen_nearSet (S : Finset (C(X, ℂ) × B)) (x : X) (δ : ℝ) :
    IsOpen (nearSet S x δ) := by
  simp only [nearSet, Set.ofPred_forall]
  exact isOpen_biInter_finset fun p _ ↦ isOpen_lt (by fun_prop) continuous_const

omit [CompactSpace X] [T2Space X] [CStarAlgebra B] in
private theorem mem_nearSet_self (S : Finset (C(X, ℂ) × B)) (x : X) {δ : ℝ} (hδ : 0 < δ) :
    x ∈ nearSet S x δ :=
  fun p _ ↦ by simpa using hδ

omit [CompactSpace X] [T2Space X] in
/-- For $`\varepsilon > 0` there is $`\delta > 0` with
$`\delta \sum_{p \in S} \|p_2\| \le \varepsilon`. -/
private theorem exists_pos_mul_sum_le (S : Finset (C(X, ℂ) × B)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ * ∑ p ∈ S, ‖p.2‖ ≤ ε := by
  have hM : 0 ≤ ∑ p ∈ S, ‖p.2‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨ε / (∑ p ∈ S, ‖p.2‖ + 1), div_pos hε (by linarith), ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

omit [T2Space X] in
/-- The local estimate: if $`|\varphi| \le 1` and {lean}`φ` vanishes off {lean}`nearSet S x δ`, then
$`\Psi((\varphi \otimes 1) y)` is within $`\delta \Sigma \|b_i\|` of $`\Psi(\varphi \otimes y(x))`
for $`y = \Sigma f_i \otimes b_i`. -/
private theorem norm_apply_tmul_one_mul_sub_le [NonUnitalCStarAlgebra D]
    (Ψ : C(X, ℂ) ⊗[ℂ] B →⋆ₙₐ[ℂ] D) (S : Finset (C(X, ℂ) × B)) (x : X) {φ : C(X, ℂ)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hφ : ∀ x', ‖φ x'‖ ≤ 1) (hloc : ∀ x', φ x' ≠ 0 → x' ∈ nearSet S x δ) :
    ‖Ψ ((φ ⊗ₜ 1) * ∑ p ∈ S, p.1 ⊗ₜ p.2) -
      Ψ (φ ⊗ₜ continuousMapSMulTensorHom X B (∑ p ∈ S, p.1 ⊗ₜ p.2) x)‖ ≤
      δ * ∑ p ∈ S, ‖p.2‖ := by
  have h : Ψ ((φ ⊗ₜ 1) * ∑ p ∈ S, p.1 ⊗ₜ p.2) -
      Ψ (φ ⊗ₜ continuousMapSMulTensorHom X B (∑ p ∈ S, p.1 ⊗ₜ p.2) x) =
      ∑ p ∈ S, Ψ ((φ * p.1 - p.1 x • φ) ⊗ₜ p.2) := by
    rw [Finset.mul_sum, map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply, tmul_sum,
      map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, continuousMapSMulTensorHom_tmul_apply,
      ← smul_tmul, ← map_sub, ← sub_tmul]
  rw [h, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
  refine (Ψ.norm_apply_tmul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine (ContinuousMap.norm_le _ hδ).2 fun x' ↦ ?_
  have : (φ * p.1 - p.1 x • φ) x' = φ x' * (p.1 x' - p.1 x) := by
    simp only [sub_apply, mul_apply, smul_apply,
      smul_eq_mul]
    ring
  rw [this, norm_mul]
  by_cases h0 : φ x' = 0
  · simp [h0, hδ]
  · exact (mul_le_mul_of_nonneg_left (hloc x' h0 p hp).le (norm_nonneg _)).trans
      (mul_le_of_le_one_left hδ (hφ x'))

omit [T2Space X] in
/-- The local bound of the upper estimate:
$`\|\Psi(\varphi \otimes 1) \Psi(y)\| \le \|y\|_{\infty} + \delta \Sigma \|b_i\|` when
$`|\varphi| \le 1` and {lean}`φ` vanishes off {lean}`nearSet S x δ`. -/
private theorem norm_apply_tmul_one_mul_le [NonUnitalCStarAlgebra D]
    (Ψ : C(X, ℂ) ⊗[ℂ] B →⋆ₙₐ[ℂ] D) (S : Finset (C(X, ℂ) × B)) (x : X) {φ : C(X, ℂ)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hφ : ∀ x', ‖φ x'‖ ≤ 1) (hloc : ∀ x', φ x' ≠ 0 → x' ∈ nearSet S x δ) :
    ‖Ψ (φ ⊗ₜ 1) * Ψ (∑ p ∈ S, p.1 ⊗ₜ p.2)‖ ≤
      ‖continuousMapSMulTensorHom X B (∑ p ∈ S, p.1 ⊗ₜ p.2)‖ + δ * ∑ p ∈ S, ‖p.2‖ := by
  set T := continuousMapSMulTensorHom X B
  rw [← map_mul]
  set u := Ψ ((φ ⊗ₜ 1) * ∑ p ∈ S, p.1 ⊗ₜ p.2)
  set v := Ψ (φ ⊗ₜ T (∑ p ∈ S, p.1 ⊗ₜ p.2) x)
  have hφn : ‖φ‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 hφ
  refine (norm_le_norm_add_norm_sub' u v).trans
    (add_le_add ?_ (norm_apply_tmul_one_mul_sub_le Ψ S x hδ hφ hloc))
  refine (Ψ.norm_apply_tmul_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hφn).trans (ContinuousMap.norm_coe_le_norm _ _)

/-- The {lean}`N`-th root $`x \mapsto \rho(x)^{1 / N}` of a function $`0 \le \rho \le 1`, as a
complex function. -/
private def rootFun (ρ : C(X, ℝ)) (N : ℕ) : C(X, ℂ) :=
  ContinuousMap.realToRCLike ℂ ⟨fun x ↦ ρ x ^ ((N : ℝ)⁻¹),
    ρ.continuous.rpow_const fun _ ↦ Or.inr (by positivity)⟩

omit [CompactSpace X] [T2Space X] in
private theorem rootFun_apply (ρ : C(X, ℝ)) (N : ℕ) (x : X) :
    rootFun ρ N x = ((ρ x ^ ((N : ℝ)⁻¹) : ℝ) : ℂ) :=
  rfl

omit [CompactSpace X] [T2Space X] in
private theorem norm_rootFun_apply_le {ρ : C(X, ℝ)} (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∀ x, ρ x ≤ 1)
    (N : ℕ) (x : X) : ‖rootFun ρ N x‖ ≤ 1 := by
  rw [rootFun_apply, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (h0 x) _)]
  exact Real.rpow_le_one (h0 x) (h1 x) (by positivity)

omit [CompactSpace X] [T2Space X] in
private theorem rootFun_apply_eq_zero {ρ : C(X, ℝ)} {N : ℕ} (hN : N ≠ 0) {x : X} (h : ρ x = 0) :
    rootFun ρ N x = 0 := by
  rw [rootFun_apply, h, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hN)),
    Complex.ofReal_zero]

omit [T2Space X] in
/-- The power decomposition: for a partition of unity {lean}`ρ` and $`N \ne 0`,
$`\Psi(z)^N = \Sigma_i (\Psi(\rho_i^{1 / N} \otimes 1) \Psi(z))^N`. -/
private theorem apply_pow_eq_sum {E : Type*} [CStarAlgebra E] (Ψ : C(X, ℂ) ⊗[ℂ] B →⋆ₙₐ[ℂ] E)
    {ι : Type*} [Fintype ι] (ρ : PartitionOfUnity ι X) (z : C(X, ℂ) ⊗[ℂ] B) {N : ℕ}
    (hN : N ≠ 0) :
    Ψ z ^ N = ∑ i, (Ψ (rootFun (ρ i) N ⊗ₜ 1) * Ψ z) ^ N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  have hsum : ∑ i, ContinuousMap.realToRCLike ℂ (ρ i) = 1 := by
    have h : ∑ i, ρ i = 1 := by
      ext x'
      rw [FunLike.coe_sum, Finset.sum_apply, ← finsum_eq_sum_of_fintype,
        ρ.sum_eq_one (Set.mem_univ x'), one_apply]
    rw [← map_one (ContinuousMap.realToRCLikeStarAlgHom X ℂ), ← h, map_sum]
    simp only [ContinuousMap.realToRCLikeStarAlgHom_apply]
  have h1 : Ψ z ^ (n + 1) = Ψ (1 ⊗ₜ 1) * Ψ z ^ (n + 1) := by
    rw [pow_succ', ← mul_assoc, ← map_mul, ← Algebra.TensorProduct.one_def, one_mul]
  rw [h1, ← hsum, sum_tmul, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hroot : ContinuousMap.realToRCLike ℂ (ρ i) ⊗ₜ[ℂ] (1 : B) =
      (rootFun (ρ i) (n + 1) ⊗ₜ[ℂ] (1 : B)) ^ (n + 1) := by
    rw [Algebra.TensorProduct.tmul_pow, one_pow]
    congr 1
    ext x'
    simpa [rootFun_apply, ← Complex.ofReal_pow] using
      (Real.rpow_inv_natCast_pow (ρ.nonneg i x') hN).symm
  have hc : Commute (rootFun (ρ i) (n + 1) ⊗ₜ[ℂ] (1 : B)) z :=
    (Subalgebra.mem_center_iff.1 (Algebra.TensorProduct.includeLeft_map_center_le ℂ C(X, ℂ) B
      ⟨rootFun (ρ i) (n + 1), by simp [Subalgebra.center_eq_top], rfl⟩) z).symm
  rw [hroot, map_pow_succ Ψ _ n, (hc.map Ψ).mul_pow]

/-- The upper estimate for elements with self-adjoint image. -/
private theorem norm_apply_le_of_isSelfAdjoint [CStarAlgebra D] (Ψ : C(X, ℂ) ⊗[ℂ] B →⋆ₙₐ[ℂ] D)
    (z : C(X, ℂ) ⊗[ℂ] B) (hz : IsSelfAdjoint (Ψ z)) :
    ‖Ψ z‖ ≤ ‖continuousMapSMulTensorHom X B z‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  obtain ⟨δ, hδ, hδM⟩ := exists_pos_mul_sum_le S hε
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ nearSet S x δ)
    (isOpen_nearSet S · δ) (fun x _ ↦ Set.mem_iUnion.2 ⟨x, mem_nearSet_self S x hδ⟩)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : t ↦ nearSet S i δ) (fun i ↦ isOpen_nearSet S i δ) fun x' _ ↦ by
      obtain ⟨i, hi, hx'⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x'))
      exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hx'⟩
  set R := ‖continuousMapSMulTensorHom X B (∑ p ∈ S, p.1 ⊗ₜ p.2)‖ + ε
  have hR0 : 0 < R := by positivity
  refine le_of_forall_pow_two_pow_le (m := t.card) hR0 fun j ↦ ?_
  have hN0 : 2 ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
  have hk : ∀ i : t, ‖Ψ (rootFun (ρ i) (2 ^ j) ⊗ₜ 1) * Ψ (∑ p ∈ S, p.1 ⊗ₜ p.2)‖ ≤ R := by
    intro i
    refine (norm_apply_tmul_one_mul_le Ψ S i hδ.le
      (norm_rootFun_apply_le (ρ.nonneg i) (ρ.le_one i) _) fun x' hx' ↦ hρ i
        (subset_tsupport _ fun h0 ↦ hx' (rootFun_apply_eq_zero hN0 h0))).trans ?_
    linarith
  calc ‖Ψ (∑ p ∈ S, p.1 ⊗ₜ p.2)‖ ^ 2 ^ j = ‖Ψ (∑ p ∈ S, p.1 ⊗ₜ p.2) ^ 2 ^ j‖ :=
        (hz.norm_pow_two_pow j).symm
    _ ≤ ∑ i : t, ‖(Ψ (rootFun (ρ i) (2 ^ j) ⊗ₜ 1) * Ψ (∑ p ∈ S, p.1 ⊗ₜ p.2)) ^ 2 ^ j‖ := by
        rw [apply_pow_eq_sum Ψ ρ _ hN0]; exact norm_sum_le _ _
    _ ≤ ∑ _i : t, R ^ 2 ^ j := Finset.sum_le_sum fun i _ ↦
        (norm_pow_le' _ (Nat.pos_of_ne_zero hN0)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hk i) _)
    _ = (t.card : ℝ) * R ^ 2 ^ j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-- *Upper bound.* Every star homomorphism from {lean}`C(X, ℂ) ⊗[ℂ] B` into a C\*-algebra is bounded
by the supremum norm of {name}`TauCeti.continuousMapSMulTensorHom`. -/
theorem _root_.NonUnitalStarAlgHom.norm_apply_le_norm_continuousMapSMulTensorHom
    [NonUnitalCStarAlgebra D]
    (Ψ : C(X, ℂ) ⊗[ℂ] B →⋆ₙₐ[ℂ] D) (y : C(X, ℂ) ⊗[ℂ] B) :
    ‖Ψ y‖ ≤ ‖continuousMapSMulTensorHom X B y‖ := by
  set Ψ' := (Unitization.inrNonUnitalStarAlgHom ℂ D).comp Ψ
  have hΨ' : ∀ z, ‖Ψ' z‖ = ‖Ψ z‖ := fun z ↦ Unitization.norm_inr (𝕜 := ℂ) (Ψ z)
  have h := norm_apply_le_of_isSelfAdjoint Ψ' (star y * y)
    (by rw [map_mul, map_star]; exact IsSelfAdjoint.star_mul_self _)
  rw [map_mul, map_star, CStarRing.norm_star_mul_self, map_mul, map_star,
    CStarRing.norm_star_mul_self, hΨ'] at h
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 h

/-- *Lower bound.* Every injective star homomorphism from {lean}`C(X, ℂ) ⊗[ℂ] B` into a C\*-algebra
dominates the supremum norm of {name}`TauCeti.continuousMapSMulTensorHom`. -/
theorem norm_continuousMapSMulTensorHom_le_norm_apply [NonUnitalCStarAlgebra D]
    {Ψ : C(X, ℂ) ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (hΨ : Function.Injective Ψ) (y : C(X, ℂ) ⊗[ℂ] B) :
    ‖continuousMapSMulTensorHom X B y‖ ≤ ‖Ψ y‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset y
  obtain ⟨δ, hδ, hδM⟩ := exists_pos_mul_sum_le S hε
  obtain ⟨g, hg1, hgx, hloc⟩ := exists_bump_of_isOpen (𝕜 := ℂ) (isOpen_nearSet S x δ)
    (mem_nearSet_self S x hδ)
  have hgn : ‖g‖ = 1 := le_antisymm ((ContinuousMap.norm_le _ zero_le_one).2 hg1)
    (by simpa [hgx] using g.norm_coe_le_norm x)
  have h1 := norm_apply_tmul_one_mul_sub_le Ψ S x hδ.le hg1 hloc
  have hu : ‖Ψ ((g ⊗ₜ 1) * ∑ p ∈ S, p.1 ⊗ₜ p.2)‖ ≤ ‖Ψ (∑ p ∈ S, p.1 ⊗ₜ p.2)‖ := by
    rw [map_mul]
    exact (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hgn ▸ Ψ.norm_apply_tmul_one_le g))
  set T := continuousMapSMulTensorHom X B
  set u := Ψ ((g ⊗ₜ 1) * ∑ p ∈ S, p.1 ⊗ₜ p.2)
  set v := Ψ (g ⊗ₜ T (∑ p ∈ S, p.1 ⊗ₜ p.2) x)
  calc ‖T (∑ p ∈ S, p.1 ⊗ₜ p.2) x‖ = ‖v‖ := by
        rw [norm_apply_tmul_of_injective hΨ, hgn, one_mul]
    _ ≤ ‖u‖ + ‖v - u‖ := norm_le_norm_add_norm_sub' v u
    _ ≤ ‖Ψ (∑ p ∈ S, p.1 ⊗ₜ p.2)‖ + ε := add_le_add hu (by rw [norm_sub_rev]; linarith)

variable (X B)

/-- The maximal norm on $`C(X, \mathbb{C}) \otimes_{\mathbb{C}} B` is at most the supremum norm. -/
theorem maxTensorNorm_le_norm_continuousMapSMulTensorHom (y : C(X, ℂ) ⊗[ℂ] B) :
    maxTensorNorm C(X, ℂ) B y ≤ ‖continuousMapSMulTensorHom X B y‖ :=
  maxTensorNorm_le_of_forall fun p ↦ p.tensorHom.norm_apply_le_norm_continuousMapSMulTensorHom y

/-- The supremum norm on $`C(X, \mathbb{C}) \otimes_{\mathbb{C}} B` is at most the minimal norm. -/
theorem norm_continuousMapSMulTensorHom_le_minTensorNorm (y : C(X, ℂ) ⊗[ℂ] B) :
    ‖continuousMapSMulTensorHom X B y‖ ≤ minTensorNorm C(X, ℂ) B y := by
  obtain ⟨p, hp, -⟩ :=
    RepresentationPair.exists_tensorHom_spatial_injective_and_norm_tensorHom_spatial_tmul
      C(X, ℂ) B
  refine (norm_continuousMapSMulTensorHom_le_norm_apply hp y).trans ?_
  rw [CommutingRepresentationPair.tensorHom_spatial]
  exact norm_spatialTensorHom_le_minTensorNorm _ _ y

/-- *The minimal norm on $`C(X) \odot B` is the supremum norm* $`\|y\|_{\infty}` of $`C(X, B)`. -/
theorem minTensorNorm_eq_norm_continuousMapSMulTensorHom (y : C(X, ℂ) ⊗[ℂ] B) :
    minTensorNorm C(X, ℂ) B y = ‖continuousMapSMulTensorHom X B y‖ :=
  le_antisymm ((minTensorNorm_le_maxTensorNorm y).trans
    (maxTensorNorm_le_norm_continuousMapSMulTensorHom X B y))
    (norm_continuousMapSMulTensorHom_le_minTensorNorm X B y)

/-- *The maximal norm on $`C(X) \odot B` is the supremum norm* $`\|y\|_{\infty}` of $`C(X, B)`. -/
theorem maxTensorNorm_eq_norm_continuousMapSMulTensorHom (y : C(X, ℂ) ⊗[ℂ] B) :
    maxTensorNorm C(X, ℂ) B y = ‖continuousMapSMulTensorHom X B y‖ :=
  le_antisymm (maxTensorNorm_le_norm_continuousMapSMulTensorHom X B y)
    ((norm_continuousMapSMulTensorHom_le_minTensorNorm X B y).trans
      (minTensorNorm_le_maxTensorNorm y))

/-- The minimal and maximal norms on $`C(X) \odot B` agree. -/
theorem minTensorNorm_eq_maxTensorNorm_of_continuousMap (y : C(X, ℂ) ⊗[ℂ] B) :
    minTensorNorm C(X, ℂ) B y = maxTensorNorm C(X, ℂ) B y := by
  rw [minTensorNorm_eq_norm_continuousMapSMulTensorHom,
    maxTensorNorm_eq_norm_continuousMapSMulTensorHom]

/-- $`f \otimes b \mapsto (x \mapsto f x \cdot b)` is injective on
$`C(X, \mathbb{C}) \otimes_{\mathbb{C}} B`. -/
theorem continuousMapSMulTensorHom_injective :
    Function.Injective (continuousMapSMulTensorHom X B) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  rw [← minTensorNorm_eq_zero_iff, minTensorNorm_eq_norm_continuousMapSMulTensorHom, hy, norm_zero]

variable {X B}

/-- *Every C\*-norm on $`C(X) \odot B` dominates the minimal norm.* -/
theorem minTensorNorm_le_norm_apply_of_injective [NonUnitalCStarAlgebra D]
    {Ψ : C(X, ℂ) ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (hΨ : Function.Injective Ψ) (y : C(X, ℂ) ⊗[ℂ] B) :
    minTensorNorm C(X, ℂ) B y ≤ ‖Ψ y‖ := by
  rw [minTensorNorm_eq_norm_continuousMapSMulTensorHom]
  exact norm_continuousMapSMulTensorHom_le_norm_apply hΨ y

/-- *$`C(X) \odot B` has a unique C\*-norm*: every injective star homomorphism from
$`C(X, \mathbb{C}) \otimes_{\mathbb{C}} B` into a C\*-algebra is isometric for the minimal norm. -/
theorem norm_apply_eq_minTensorNorm_of_injective [NonUnitalCStarAlgebra D]
    {Ψ : C(X, ℂ) ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (hΨ : Function.Injective Ψ) (y : C(X, ℂ) ⊗[ℂ] B) :
    ‖Ψ y‖ = minTensorNorm C(X, ℂ) B y := by
  rw [minTensorNorm_eq_norm_continuousMapSMulTensorHom]
  exact le_antisymm (Ψ.norm_apply_le_norm_continuousMapSMulTensorHom y)
    (norm_continuousMapSMulTensorHom_le_norm_apply hΨ y)

end TauCeti
