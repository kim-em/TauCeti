/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
-- Private: the Clifford multiplication and ordered-product formulas, and the expansion of a
-- complex-valued covector in an orthonormal basis, are used only inside proofs.
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Conjugation
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthonormal bases in the Clifford algebra of minus the squared norm

Let $`V` be a real inner product space and $`Q` a quadratic form on $`V` with $`Q(v) = -\|v\|^2`,
the sign convention under which the Clifford relation reads
$`c(v) c(w) + c(w) c(v) = -2 \langle v, w \rangle`. Then orthogonality for $`Q` is orthogonality for
the inner product, so an orthonormal basis $`e` of $`V` is an orthogonal basis for $`Q` with
$`Q (e_i) = -1`. The general orthogonal-basis results of
{module}`TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis` therefore apply to $`e`, and the
Clifford basis vector $`e_s` indexed by a finite set $`s` of indices squares to the sign
$`(-1)^{\binom{|s| + 1}{2}}`.

## Main results

* {forward}`QuadraticMap.isOrtho_iff_inner_eq_zero`: orthogonality for $`Q` is orthogonality for the
  inner product.
* {forward}`OrthonormalBasis.isOrthoᵢ_associated`: an orthonormal basis is orthogonal for the polar
  form of $`Q`.
* {forward}`OrthonormalBasis.isOrtho_apply`, {forward}`OrthonormalBasis.pairwise_isOrtho_map`:
  distinct orthonormal basis vectors are pairwise orthogonal for $`Q`.
* {forward}`OrthonormalBasis.map_apply_mul_map_apply`: $`Q (b_i) Q (b_j) = 1` for orthonormal basis
  vectors.
* {forward}`OrthonormalBasis.prod_map_map_eq_neg_one_pow`: $`Q` takes the value $`-1` on orthonormal
  basis vectors.
* {forward}`OrthonormalBasis.map_ι_apply_map_ι_apply`,
  {forward}`OrthonormalBasis.map_ι_apply_map_ι_apply_comm`: in a Clifford module, $`c(b_i)^2 = -1`,
  and $`c(b_i)` and $`c(b_j)` anticommute for $`i \ne j`.
* {forward}`OrthonormalBasis.map_ι_eq_sum`, {forward}`OrthonormalBasis.map_ι_apply_eq_sum`:
  $`c(v) = \sum_i \langle b_i, v \rangle c(b_i)`, in any real algebra receiving the Clifford algebra
  and applied in a Clifford module.
* {forward}`OrthonormalBasis.sum_smul_map_ι_apply_eq_add`: for a complex-valued covector $`L` whose
  real and imaginary parts are represented by $`g_1` and $`p`,
  $`\sum_i L(b_i) c(b_i) \psi = c(g_1) \psi + i c(p) \psi`.
* {forward}`QuadraticMap.polar_eq_neg_two_inner`: the polar form of $`Q` is
  $`-2 \langle u, v \rangle`.
* {forward}`CliffordAlgebra.ι_mul_ι_add_swap_eq_neg_two_inner`, and in the even subalgebra
  {forward}`CliffordAlgebra.even_ι_bilin_add_swap_eq_neg_two_inner`: the polarized Clifford relation
  $`c(u) c(v) + c(v) c(u) = -2 \langle u, v \rangle`.
* {forward}`LinearMap.apply_apply_add_swap_eq_neg_two_inner`: the same polarized relation for a
  linear map $`c : W \to \operatorname{End} U` satisfying the Clifford relation
  $`c(v)^2 = -\langle v, v \rangle`, and
  {forward}`ContinuousLinearMap.apply_apply_add_swap_eq_neg_two_inner` for a continuous bilinear
  map.
* {forward}`CliffordAlgebra.sum_sum_smul_ι_mul_ι_of_symm`: for a symmetric family of scalars
  $`m_{ij}`, $`\sum_{ij} m_{ij} c(e_i) c(e_j) = -\sum_i m_{ii}`.
* {forward}`TauCeti.two_nsmul_sum_sum_apply_apply_eq`: for additive maps $`\gamma_i` satisfying the
  Clifford relations $`\gamma_i \gamma_j + \gamma_j \gamma_i = -2 \delta_{ij}`, the contraction
  $`\sum_{ij} \gamma_i \gamma_j B(i, j)` of a doubly indexed family splits into its trace and its
  antisymmetrization.
* {forward}`CliffordAlgebra.basis_mul_self_of_orthonormal`:
  $`e_s e_s = (-1)^{\binom{|s| + 1}{2}}`.
* {forward}`CliffordAlgebra.norm_sum_ι_apply_le_sqrt_card_mul_sqrt`: on a Hermitian Clifford module,
  $`\|\sum_k c(e_k) y_k\| \le \sqrt{n} \sqrt{\sum_k \|y_k\|^2}` for an orthonormal basis with $`n`
  elements.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §1.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

/-- *Clifford contraction of a doubly indexed family.* Let $`\gamma_i` be additive maps satisfying
the Clifford relations $`\gamma_i \gamma_j + \gamma_j \gamma_i = -2 \delta_{ij}`, such as Clifford
multiplication by the vectors of an orthonormal basis. Then for every family $`B(i, j)`,

$`2 \sum_i \sum_j \gamma_i \gamma_j B(i, j) = -2 \sum_i B(i, i) + \sum_i \sum_j \gamma_i \gamma_j (B(i, j) - B(j, i))`.

For $`B(i, j) = \nabla^2 \sigma(e_i, e_j)` the first term is twice the rough Laplacian and the
second is a curvature term. -/
theorem two_nsmul_sum_sum_apply_apply_eq {ι V G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [FunLike G V V] [AddMonoidHomClass G V V] (γ : ι → G)
    (hγ : ∀ i j s, γ i (γ j s) + γ j (γ i s) = if i = j then -(2 • s) else 0)
    (B : ι → ι → V) :
    2 • ∑ i, ∑ j, γ i (γ j (B i j)) =
      -(2 • ∑ i, B i i) + ∑ i, ∑ j, γ i (γ j (B i j - B j i)) := by
  -- Exchanging the indices and applying the Clifford relation gives
  -- `∑ᵢ ∑ⱼ γᵢ γⱼ B j i + ∑ᵢ ∑ⱼ γᵢ γⱼ B i j = -2 ∑ᵢ B i i`.
  have hswap : ∑ i, ∑ j, γ i (γ j (B j i)) + ∑ i, ∑ j, γ i (γ j (B i j)) = -(2 • ∑ i, B i i) := by
    rw [Finset.sum_comm (f := fun i j ↦ γ i (γ j (B j i))), ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, hγ, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_neg_distrib, Finset.smul_sum]
  simp only [map_sub, Finset.sum_sub_distrib, eq_sub_of_add_eq hswap]
  abel

end TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Q : QuadraticForm ℝ V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2)
include hQ

/-- For $`Q(v) = -\|v\|^2`, orthogonality for {lean}`Q` is orthogonality for the inner product. -/
theorem QuadraticMap.isOrtho_iff_inner_eq_zero {x y : V} : Q.IsOrtho x y ↔ ⟪x, y⟫ = 0 := by
  rw [QuadraticMap.isOrtho_def, hQ, hQ, hQ, norm_add_sq_real]
  constructor <;> intro h <;> linarith

namespace OrthonormalBasis

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)

/-- For $`Q(v) = -\|v\|^2`, an orthonormal basis is orthogonal for the polar form of {lean}`Q`. -/
theorem isOrthoᵢ_associated : (QuadraticMap.associated Q).IsOrthoᵢ b.toBasis :=
  fun _ _ hij ↦ QuadraticMap.associated_isOrtho.2
    ((QuadraticMap.isOrtho_iff_inner_eq_zero hQ).2 (by simpa using b.orthonormal.2 hij))

/-- For $`Q(v) = -\|v\|^2`, distinct orthonormal basis vectors are orthogonal for {lean}`Q`. -/
theorem isOrtho_apply {i j : ι} (hij : i ≠ j) : Q.IsOrtho (b i) (b j) :=
  (QuadraticMap.isOrtho_iff_inner_eq_zero hQ).2 (b.orthonormal.2 hij)

/-- For $`Q(v) = -\|v\|^2`, the members of a list of distinct orthonormal basis vectors are pairwise
orthogonal for {lean}`Q`. -/
theorem pairwise_isOrtho_map {l : List ι} (hl : l.Nodup) : (l.map b).Pairwise Q.IsOrtho :=
  List.pairwise_map.mpr <| hl.imp (b.isOrtho_apply hQ)

/-- For $`Q(v) = -\|v\|^2`, the product of the values of {lean}`Q` at two orthonormal basis vectors
is one. -/
theorem map_apply_mul_map_apply (i j : ι) : Q (b i) * Q (b j) = 1 := by
  simp [hQ, b.orthonormal.1 i, b.orthonormal.1 j]

/-- For $`Q(v) = -\|v\|^2`, {lean}`Q` takes the value $`-1` at every member of a list of orthonormal
basis vectors. -/
theorem prod_map_map_eq_neg_one_pow (l : List ι) : ((l.map b).map Q).prod = (-1) ^ l.length := by
  refine (List.prod_eq_pow_length _ (-1) fun x hx ↦ ?_).trans (by simp)
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hx
  obtain ⟨i, -, rfl⟩ := hx
  simp [hQ, b.orthonormal.1 i]

omit hQ in
/-- Clifford multiplication expanded in an orthonormal basis, in any real algebra receiving the
Clifford algebra: $`\rho(c(v)) = \sum_i \langle b_i, v \rangle \rho(c(b_i))`. -/
theorem map_ι_eq_sum {A : Type*} [Semiring A] [Algebra ℝ A] (ρ : CliffordAlgebra Q →ₐ[ℝ] A)
    (v : V) : ρ (CliffordAlgebra.ι Q v) = ∑ i, ⟪b i, v⟫ • ρ (CliffordAlgebra.ι Q (b i)) := by
  conv_lhs => rw [← b.sum_repr' v]
  simp only [map_sum, map_smul]

omit hQ in
/-- Clifford multiplication expanded in an orthonormal basis, applied to a vector of a Clifford
module over any scalars {lean}`S` compatible with the real scalars:
$`c(v) \psi = \sum_i \langle b_i, v \rangle c(b_i) \psi` ({name}`OrthonormalBasis.map_ι_eq_sum`
evaluated at {lean}`ψ`). -/
theorem map_ι_apply_eq_sum {S W : Type*} [Semiring S] [SMul ℝ S] [AddCommGroup W] [Module S W]
    [Module ℝ W] [SMulCommClass S ℝ W] [IsScalarTower ℝ S W]
    (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End S W) (v : V) (ψ : W) :
    ρ (CliffordAlgebra.ι Q v) ψ = ∑ i, ⟪b i, v⟫ • ρ (CliffordAlgebra.ι Q (b i)) ψ := by
  rw [b.map_ι_eq_sum ρ v, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]

omit hQ in
/-- Clifford multiplication by a complex-valued covector, expanded in an orthonormal basis: if
{lean}`g₁` and {lean}`p` represent the real and imaginary parts of $`L : V \to \mathbb{C}`, then
$`\sum_i L(b_i) c(b_i) \psi = c(g_1) \psi + i c(p) \psi`. In particular the sum does not depend on
the basis. -/
theorem sum_smul_map_ι_apply_eq_add {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W]
    [IsScalarTower ℝ ℂ W] (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W) {L : V → ℂ} {g₁ p : V}
    (h₁ : ∀ v, ⟪g₁, v⟫ = (L v).re) (h₂ : ∀ v, ⟪p, v⟫ = (L v).im) (ψ : W) :
    ∑ i, L (b i) • ρ (CliffordAlgebra.ι Q (b i)) ψ =
      ρ (CliffordAlgebra.ι Q g₁) ψ + Complex.I • ρ (CliffordAlgebra.ι Q p) ψ :=
  b.sum_smul_apply_eq_add
    { toFun w := ρ (CliffordAlgebra.ι Q w) ψ
      map_add' w w' := by simp
      map_smul' r w := by simp } h₁ h₂

section Module

variable {K W : Type*} [Semiring K] [AddCommGroup W] [Module K W] [Algebra ℝ (Module.End K W)]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End K W)

/-- For $`Q(v) = -\|v\|^2`, Clifford multiplication by an orthonormal basis vector squares to $`-1`:
$`c(b_i) (c(b_i) \psi) = -\psi`. -/
theorem map_ι_apply_map_ι_apply (i : ι) (ψ : W) :
    ρ (CliffordAlgebra.ι Q (b i)) (ρ (CliffordAlgebra.ι Q (b i)) ψ) = -ψ := by
  rw [← mul_apply_eq_comp, ← map_mul, CliffordAlgebra.ι_sq_scalar, hQ, b.orthonormal.1 i]
  simp

/-- For $`Q(v) = -\|v\|^2`, Clifford multiplications by distinct orthonormal basis vectors
anticommute: $`c(b_i) (c(b_j) \psi) = -c(b_j) (c(b_i) \psi)` for $`i \ne j`. -/
theorem map_ι_apply_map_ι_apply_comm {i j : ι} (hij : i ≠ j) (ψ : W) :
    ρ (CliffordAlgebra.ι Q (b i)) (ρ (CliffordAlgebra.ι Q (b j)) ψ) =
      -ρ (CliffordAlgebra.ι Q (b j)) (ρ (CliffordAlgebra.ι Q (b i)) ψ) := by
  simpa [mul_apply_eq_comp] using
    congrArg (fun x ↦ ρ x ψ) (CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (b.isOrtho_apply hQ hij))

end Module

/-- Clifford multiplication by two orthonormal frame vectors preserves nonvanishing. -/
theorem map_ι_apply_map_ι_apply_ne_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W) (i j : ι) {ψ : W} (hψ : ψ ≠ 0) :
    ρ (CliffordAlgebra.ι Q (b i)) (ρ (CliffordAlgebra.ι Q (b j)) ψ) ≠ 0 := by
  have hinj (k : ι) := CliffordAlgebra.map_ι_injective ρ (v := b k)
    (by simp [hQ, b.orthonormal.1 k])
  exact fun heq ↦ hψ <| ((hinj i).comp (hinj j)) (by simpa using heq)

end OrthonormalBasis

namespace CliffordAlgebra

/-- For $`Q(v) = -\|v\|^2`, the polar form of {lean}`Q` is $`-2 \langle u, v \rangle`. -/
theorem _root_.QuadraticMap.polar_eq_neg_two_inner (u v : V) :
    QuadraticMap.polar Q u v = -2 * ⟪u, v⟫ := by
  simp only [QuadraticMap.polar, hQ, norm_add_sq_real]
  ring

/-- *The polarized Clifford relation*: for $`Q(v) = -\|v\|^2`,
$`c(u) c(v) + c(v) c(u) = -2 \langle u, v \rangle`. -/
theorem ι_mul_ι_add_swap_eq_neg_two_inner (u v : V) :
    ι Q u * ι Q v + ι Q v * ι Q u = algebraMap ℝ (CliffordAlgebra Q) (-2 * ⟪u, v⟫) := by
  rw [ι_mul_ι_add_swap, QuadraticMap.polar_eq_neg_two_inner hQ]

/-- *The Clifford contraction of a symmetric matrix*: for $`Q(v) = -\|v\|^2`, an orthonormal basis
$`(e_i)` and a symmetric family of scalars $`m_{ij}`, the contraction
$`\sum_{ij} m_{ij} c(e_i) c(e_j)` is the scalar $`-\sum_i m_{ii}`: the antisymmetric parts of the
products $`c(e_i) c(e_j)` cancel in pairs. -/
theorem sum_sum_smul_ι_mul_ι_of_symm {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ V)
    {m : I → I → ℝ} (hm : ∀ i j, m i j = m j i) :
    ∑ i, ∑ j, m i j • (ι Q (b i) * ι Q (b j)) = algebraMap ℝ (CliffordAlgebra Q) (-∑ i, m i i) := by
  classical
  have h2 : (2 : ℝ) • ∑ i, ∑ j, m i j • (ι Q (b i) * ι Q (b j)) =
      (2 : ℝ) • algebraMap ℝ (CliffordAlgebra Q) (-∑ i, m i i) := by
    calc (2 : ℝ) • ∑ i, ∑ j, m i j • (ι Q (b i) * ι Q (b j))
        = ∑ i, ∑ j, m i j • (ι Q (b i) * ι Q (b j)) +
            ∑ i, ∑ j, m i j • (ι Q (b j) * ι Q (b i)) := by
          rw [two_smul]
          congr 1
          rw [Finset.sum_comm]
          simp_rw [hm]
      _ = ∑ i, ∑ j, m i j • algebraMap ℝ (CliffordAlgebra Q) (-2 * ⟪b i, b j⟫) := by
          simp_rw [← Finset.sum_add_distrib, ← smul_add, ι_mul_ι_add_swap_eq_neg_two_inner hQ]
      _ = (2 : ℝ) • algebraMap ℝ (CliffordAlgebra Q) (-∑ i, m i i) := by
          simp_rw [b.inner_eq_ite, Algebra.smul_def, ← map_mul, ← map_sum]
          congr 1
          simp [Finset.mul_sum, mul_comm]
  exact smul_right_injective _ two_ne_zero h2

/-- For $`Q(v) = -\|v\|^2`, the even Clifford relation is
$`c(u) c(v) + c(v) c(u) = -2 \langle u, v \rangle`. -/
theorem even_ι_bilin_add_swap_eq_neg_two_inner (u v : V) :
    (even.ι Q).bilin u v + (even.ι Q).bilin v u = algebraMap ℝ (even Q) (-2 * ⟪u, v⟫) := by
  rw [even_ι_bilin_add_swap, QuadraticMap.polar_eq_neg_two_inner hQ]

/-- *The square of a Clifford basis vector of an orthonormal basis*: for $`Q(v) = -\|v\|^2`, the
ordered product $`e_s` of the generators indexed by {lean}`s` satisfies
$`e_s e_s = (-1)^{\binom{|s| + 1}{2}}`. Reordering contributes $`(-1)^{\binom{|s|}{2}}` and
each generator squares to $`-1`. -/
theorem basis_mul_self_of_orthonormal {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : OrthonormalBasis ι ℝ V) (s : Finset ι) :
    basis Q b.toBasis s * basis Q b.toBasis s = (-1) ^ (s.card + 1).choose 2 := by
  rw [basis_eq_prod_map_sort (b.isOrthoᵢ_associated hQ), OrthonormalBasis.coe_toBasis,
    prod_map_ι_sq_scalar (b.pairwise_isOrtho_map hQ (s.sort_nodup _)),
    b.prod_map_map_eq_neg_one_pow hQ, ← pow_add]
  simp [Nat.choose_succ_succ', add_comm]

/-- *A Clifford sum over an orthonormal basis is at most $`\sqrt{n}` times the $`\mathcal{l}^2` norm
of its entries*: on a Hermitian Clifford module with skew-adjoint generators and $`Q(v) = -\|v\|^2`,
for an orthonormal basis $`(e_k)` with $`n` elements,
$`\|\sum_k c(e_k) y_k\| \le \sqrt{n} \sqrt{\sum_k \|y_k\|^2}`, since each $`c(e_k)` is an isometry.
For $`y_k = \nabla_{e_k} \beta` this bounds a Dirac operator by the covariant derivative. -/
theorem norm_sum_ι_apply_le_sqrt_card_mul_sqrt {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ V) (y : κ → W) :
    ‖∑ k, ρ (ι Q (e k)) (y k)‖ ≤ √(Fintype.card κ) * √(∑ k, ‖y k‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_map_ι_apply hQ hρ, e.orthonormal.1, one_mul]
  -- Cauchy–Schwarz over the elements of the basis.
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le (by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k ↦ ‖y k‖))

end CliffordAlgebra

omit hQ in
/-- *The polarized Clifford relation.* If a linear map $`c : W \to \operatorname{End} U` from a real
inner product space satisfies the Clifford relation $`c(v)^2 = -\langle v, v \rangle`, then
$`c(u) c(v) + c(v) c(u) = -2 \langle u, v \rangle`. -/
theorem LinearMap.apply_apply_add_swap_eq_neg_two_inner {W U : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [AddCommGroup U] [Module ℝ U]
    (c : W →ₗ[ℝ] Module.End ℝ U) (hc : ∀ (v : W) (s : U), c v (c v s) = -⟪v, v⟫ • s)
    (u v : W) (s : U) :
    c u (c v s) + c v (c u s) = -(2 * ⟪u, v⟫) • s := by
  have h := hc (u + v) s
  simp only [map_add, LinearMap.add_apply, hc, inner_add_left, inner_add_right,
    real_inner_comm u v] at h
  linear_combination (norm := module) h

omit hQ in
/-- *The polarized Clifford relation* for a continuous bilinear map. If
{lean}`c : W →L[ℝ] U →L[ℝ] U` satisfies the Clifford relation $`c(v)^2 = -\langle v, v \rangle`,
then $`c(u) c(v) + c(v) c(u) = -2 \langle u, v \rangle`. -/
theorem ContinuousLinearMap.apply_apply_add_swap_eq_neg_two_inner {W U : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [AddCommGroup U] [Module ℝ U]
    [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousConstSMul ℝ U]
    (c : W →L[ℝ] U →L[ℝ] U) (hc : ∀ (v : W) (s : U), c v (c v s) = -⟪v, v⟫ • s)
    (u v : W) (s : U) :
    c u (c v s) + c v (c u s) = -(2 * ⟪u, v⟫) • s := by
  simpa using LinearMap.apply_apply_add_swap_eq_neg_two_inner
    ((ContinuousLinearMap.coeLM ℝ).comp c.toLinearMap) (by simpa using hc) u v s
