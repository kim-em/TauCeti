/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.HermitianDilation
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.Basic
import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.LinearAlgebra.Eigenspace.Trace
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The graded index of the graded tensor sum

Let $`S = \operatorname{diagonalPMap}_b(\lambda)` and $`T = \operatorname{diagonalPMap}_c(\mu)` be
self-adjoint operators on Hilbert spaces $`E` and $`F`, diagonal in Hilbert bases $`b` and $`c` with
real eigenvalues, and let $`\Gamma` and $`\Gamma'` be gradings of $`E` and $`F` (self-adjoint
involutions) anticommuting with $`S` and $`T`, in the sense that $`\Gamma` only connects $`b(i)` to
basis vectors $`b(k)` with $`\lambda(k) = -\lambda(i)`, and similarly for $`\Gamma'`. The graded
tensor sum $`D = S \otimes 1 + \Gamma \otimes T` ({name}`HilbertBasis.gradedTensorSum`) is then odd
for the total grading $`\Gamma \otimes \Gamma'` of $`E \mathbin{\hat{\otimes}} F`: if $`D u = w`
then $`D ((\Gamma \otimes \Gamma') u) = -(\Gamma \otimes \Gamma') w`
({forward}`HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum`). So $`D` exchanges the even and
odd parts of $`E \mathbin{\hat{\otimes}} F`, and the even and odd parts of $`\ker D` are the kernels
of its even-to-odd block $`D^+` and of its odd-to-even block, the adjoint of $`D^+`. This file
counts these parts directly; the operator $`D^+` and its index are in
{module -checked}`TauCeti.Analysis.InnerProductSpace.TensorProduct.GradedTensorSum.EvenToOdd`.

This file proves that the _graded dimension_ $`\dim (\ker D)_+ - \dim (\ker D)_-` of the kernel is
multiplicative:

$`\dim (\ker D)_+ - \dim (\ker D)_- = (\dim (\ker S)_+ - \dim (\ker S)_-) \cdot (\dim (\ker T)_+ - \dim (\ker T)_-)`

when $`\ker S` and $`\ker T` are finite-dimensional
({forward}`HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub`). The graded dimension of a
finite-dimensional space invariant under an involution is the trace of the involution on it
({name}`Module.End.trace_restrict_eq_finrank_inf_eigenspace_one_sub_finrank_inf_eigenspace_neg_one`),
the supertrace of the identity. The kernel of $`D` is the span of the $`b i \otimes c j` with
$`\lambda(i) = 0` and $`\mu j = 0` ({name}`HilbertBasis.ker_gradedTensorSum_eq_ker_diagonalPMap`),
so the trace of $`\Gamma \otimes \Gamma'` on it is
$`\sum \langle b(i), \Gamma(b(i)) \rangle \langle c(j), \Gamma'(c(j)) \rangle`, the product of the
traces of $`\Gamma` on $`\ker S` and of $`\Gamma'` on $`\ker T`
({name}`HilbertBasis.trace_restrict_ker_diagonalPMap`).

For the Hermitian dilations $`S = \begin{pmatrix} 0 & A^\dagger \\ A & 0 \end{pmatrix}` and
$`T = \begin{pmatrix} 0 & B^\dagger \\ B & 0 \end{pmatrix}` of closed densely defined operators
$`A : V_0 \to V_1` and $`B : W_0 \to W_1`, graded by $`\Gamma = 1 \oplus -1`, the even and odd parts
of $`\ker S = \ker A \times \ker A^\dagger` are $`\ker A` and $`\ker A^\dagger`
({name}`LinearPMap.finrank_ker_hermitianDilation_inf_eigenspace_one`). Every Hilbert basis of
eigenvectors of $`S` satisfies the hypothesis on $`\Gamma`, since $`S` is odd for $`\Gamma`
({name}`LinearPMap.withLpProdMap_id_neg_mem_graph_hermitianDilation`). This gives the product
formula of Atiyah and Singer at the level of kernels
({forward}`HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub_of_hermitianDilation`):

$`\dim (\ker D)_+ - \dim (\ker D)_- = (\dim \ker A - \dim \ker A^\dagger) \cdot (\dim \ker B - \dim \ker B^\dagger)`,

where the right-hand side is $`\operatorname{index}(A) \cdot \operatorname{index}(B)` when $`A` and
$`B` have closed range, since then $`\ker A^\dagger = (\operatorname{range} A)^\perp` is the
cokernel of $`A` ({name}`LinearPMap.orthogonal_range_eq_ker_adjoint`).

## Main results

* {forward}`HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum`: $`D` anticommutes with
  $`\Gamma \otimes \Gamma'`; {forward}`HilbertBasis.mapLCompletion_mem_ker_gradedTensorSum`: so
  $`\Gamma \otimes \Gamma'` preserves $`\ker D`.
* {forward}`HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub`: the graded dimension of
  $`\ker D` is the product of those of $`\ker S` and $`\ker T`.
* {forward}`HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation`: the graded
  tensor sum $`D_A \otimes 1 + \Gamma \otimes D_B` of two Hermitian dilations anticommutes with the
  total grading.
* {forward}`HilbertBasis.finrank_ker_gradedTensorSum_inf_eigenspace_sub_of_hermitianDilation`: for
  Hermitian dilations it is
  $`(\dim \ker A - \dim \ker A^\dagger) \cdot (\dim \ker B - \dim \ker B^\dagger)`.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §9,
  pp. 526–530, for the graded product $`D_P \otimes 1 + \Gamma \otimes D_Q` and the kernel and
  cokernel of its even-to-odd block.
-/

public section

noncomputable section

open UniformSpace TensorProduct LinearPMap Module
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {b : HilbertBasis ι 𝕜 E} {c : HilbertBasis κ 𝕜 F} {lam : ι → ℝ} {mu : κ → ℝ}
  {Γ : E →L[𝕜] E} {Γ' : F →L[𝕜] F}

/-! ### The total grading -/

/-- If {lean}`Γ` and {lean}`Γ'` only connect basis vectors with opposite eigenvalues, then so does
$`\Gamma \otimes \Gamma'` in the product basis, in each factor. -/
private theorem eq_neg_of_inner_tensorProduct_mapLCompletion_ne_zero
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) {p q : ι × κ}
    (h : ⟪b.tensorProduct c p, mapLCompletion Γ Γ' (b.tensorProduct c q)⟫_𝕜 ≠ 0) :
    lam p.1 = -lam q.1 ∧ mu p.2 = -mu q.2 := by
  rw [inner_tensorProduct_mapLCompletion_tensorProduct] at h
  exact ⟨hΓb _ _ (left_ne_zero_of_mul h), hΓ'c _ _ (right_ne_zero_of_mul h)⟩

/-- *The graded tensor sum is odd.* If {lean}`Γ` and {lean}`Γ'` only connect basis vectors with
opposite eigenvalues, as gradings anticommuting with $`S` and $`T` do, then
$`D = S \otimes 1 + \Gamma \otimes T` anticommutes with the total grading $`\Gamma \otimes \Gamma'`:
if $`D u = w` then $`D ((\Gamma \otimes \Gamma') u) = -(\Gamma \otimes \Gamma') w`. -/
theorem mapLCompletion_mem_graph_gradedTensorSum
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) {u w : Completion (E ⊗[𝕜] F)}
    (h : (u, w) ∈ (b.gradedTensorSum c lam mu Γ).graph) :
    (mapLCompletion Γ Γ' u, -mapLCompletion Γ Γ' w) ∈ (b.gradedTensorSum c lam mu Γ).graph := by
  have hu : u ∈ (b.gradedTensorSum c lam mu Γ).domain := mem_domain_of_mem_graph h
  -- `w = a + (Γ ⊗ 1) β` with `a = (S ⊗ 1) u` and `β = (1 ⊗ T) u`.
  have ha := LinearPMap.mem_graph _
    (⟨u, mem_diagonalPMap_fst_domain_of_mem_gradedTensorSum_domain hu⟩ :
      ((b.tensorProduct c).diagonalPMap fun p ↦ (lam p.1 : 𝕜)).domain)
  have hβ := LinearPMap.mem_graph _
    (⟨u, mem_diagonalPMap_snd_domain_of_mem_gradedTensorSum_domain hu⟩ :
      ((b.tensorProduct c).diagonalPMap fun p ↦ (mu p.2 : 𝕜)).domain)
  have hw : w = _ :=
    ((LinearPMap.image_iff hu).2 h).trans (b.gradedTensorSum_apply c lam mu Γ ⟨u, hu⟩)
  -- `Γ ⊗ Γ'` anticommutes with `S ⊗ 1` and with `1 ⊗ T`, and commutes with `Γ ⊗ 1`.
  have hGa := (b.tensorProduct c).map_neg_mem_graph_diagonalPMap (mapLCompletion Γ Γ')
    (fun _ _ hpq ↦ by
      rw [(eq_neg_of_inner_tensorProduct_mapLCompletion_ne_zero hΓb hΓ'c hpq).1,
        RCLike.ofReal_neg]) ha
  have hGβ := (b.tensorProduct c).map_neg_mem_graph_diagonalPMap (mapLCompletion Γ Γ')
    (fun _ _ hpq ↦ by
      rw [(eq_neg_of_inner_tensorProduct_mapLCompletion_ne_zero hΓb hΓ'c hpq).2,
        RCLike.ofReal_neg]) hβ
  -- `Γ ⊗ Γ'` commutes with `Γ ⊗ 1`: both products are `Γ² ⊗ Γ'`.
  have hcomm : mapLCompletion Γ Γ' ∘L Γ.rTensorCompletion F =
      Γ.rTensorCompletion F ∘L mapLCompletion Γ Γ' := by
    rw [ContinuousLinearMap.rTensorCompletion_eq_mapLCompletion, ← mapLCompletion_comp,
      ← mapLCompletion_comp, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp]
  convert b.mem_graph_gradedTensorSum c lam mu Γ hGa hGβ using 2
  rw [hw, _root_.map_add, ← ContinuousLinearMap.comp_apply, hcomm,
    ContinuousLinearMap.comp_apply, _root_.map_neg, neg_add]

/-- *The total grading preserves the kernel* of the graded tensor sum
$`D = S \otimes 1 + \Gamma \otimes T`, which splits into its even and odd parts. -/
theorem mapLCompletion_mem_ker_gradedTensorSum
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j) {u : Completion (E ⊗[𝕜] F)}
    (hu : u ∈ (b.gradedTensorSum c lam mu Γ).ker) :
    mapLCompletion Γ Γ' u ∈ (b.gradedTensorSum c lam mu Γ).ker := by
  rw [LinearPMap.mem_ker_iff_mem_graph] at hu ⊢
  simpa using mapLCompletion_mem_graph_gradedTensorSum hΓb hΓ'c hu

/-! ### The graded dimension of the kernel -/

variable [CompleteSpace E]

/-- *The graded dimension of the kernel of the graded tensor sum is multiplicative.* Let {lean}`Γ`
and {lean}`Γ'` be involutions of {lean}`E` and {lean}`F`, {lean}`Γ` self-adjoint, each only
connecting basis vectors with opposite eigenvalues, and let $`\ker S` and $`\ker T` be
finite-dimensional. Then the kernel of $`D = S \otimes 1 + \Gamma \otimes T` splits into the
$`\pm1`-eigenspaces of $`\Gamma \otimes \Gamma'`, and

$`\dim (\ker D)_+ - \dim (\ker D)_- = (\dim (\ker S)_+ - \dim (\ker S)_-) \cdot (\dim (\ker T)_+ - \dim (\ker T)_-)`,

where $`(\cdot)_+` and $`(\cdot)_-` are the $`\pm1`-eigenspaces of the respective gradings. -/
theorem finrank_ker_gradedTensorSum_inf_eigenspace_sub (hΓ : IsSelfAdjoint Γ) (hΓ2 : Γ * Γ = 1)
    (hΓb : ∀ i k, ⟪b k, Γ (b i)⟫_𝕜 ≠ 0 → lam k = -lam i) (hΓ'2 : Γ' * Γ' = 1)
    (hΓ'c : ∀ j l, ⟪c l, Γ' (c j)⟫_𝕜 ≠ 0 → mu l = -mu j)
    [FiniteDimensional 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker]
    [FiniteDimensional 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker] :
    (finrank 𝕜 ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
        End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) 1) : ℤ) -
        finrank 𝕜 ↥((b.gradedTensorSum c lam mu Γ).ker ⊓
          End.eigenspace (mapLCompletion Γ Γ' : End 𝕜 (Completion (E ⊗[𝕜] F))) (-1)) =
      ((finrank 𝕜 ↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓
          End.eigenspace (Γ : End 𝕜 E) 1) : ℤ) -
          finrank 𝕜 ↥((b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker ⊓
            End.eigenspace (Γ : End 𝕜 E) (-1))) *
        ((finrank 𝕜 ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓
          End.eigenspace (Γ' : End 𝕜 F) 1) : ℤ) -
          finrank 𝕜 ↥((c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker ⊓
            End.eigenspace (Γ' : End 𝕜 F) (-1))) := by
  set d := b.tensorProduct c
  set G := mapLCompletion Γ Γ'
  -- The finite sets of indices of the zero eigenvalues of `S`, `T` and `D² = S² ⊗ 1 + 1 ⊗ T²`.
  set s := (b.finite_setOf_eq_zero_of_finiteDimensional_ker fun i ↦ (lam i : 𝕜)).toFinset
  set t := (c.finite_setOf_eq_zero_of_finiteDimensional_ker fun j ↦ (mu j : 𝕜)).toFinset
  have hs (i : ι) : i ∈ s ↔ (lam i : 𝕜) = 0 := by simp [s]
  have ht (j : κ) : j ∈ t ↔ (mu j : 𝕜) = 0 := by simp [t]
  have hst (p : ι × κ) :
      p ∈ s ×ˢ t ↔ ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜) = 0 := by
    rw [Finset.mem_product, hs, ht]
    norm_cast
    simp [add_eq_zero_iff_of_nonneg (sq_nonneg (lam p.1)) (sq_nonneg (mu p.2))]
  have hker := ker_gradedTensorSum_eq_ker_diagonalPMap hΓ hΓ2 hΓb (c := c) (mu := mu)
  have hD (u) (hu : u ∈ (d.diagonalPMap fun p ↦
      ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜)).ker) :
      G u ∈ (d.diagonalPMap fun p ↦ ((lam p.1 ^ 2 : ℝ) : 𝕜) + ((mu p.2 ^ 2 : ℝ) : 𝕜)).ker := by
    rw [← hker] at hu ⊢
    exact mapLCompletion_mem_ker_gradedTensorSum hΓb hΓ'c hu
  have := d.finiteDimensional_ker_diagonalPMap_of_finite _
    ((s ×ˢ t).finite_toSet.subset fun p hp ↦ (hst p).2 hp)
  have hGG : G * G = 1 := mapLCompletion_mul_self_eq_one hΓ2 hΓ'2
  -- Both sides are traces of the gradings on the kernels.
  apply Int.cast_injective (α := 𝕜)
  push_cast
  rw [hker,
    ← End.trace_restrict_eq_finrank_inf_eigenspace_one_sub_finrank_inf_eigenspace_neg_one
      two_ne_zero (ContinuousLinearMap.involutive_of_mul_self_eq_one hGG) hD,
    ← End.trace_restrict_eq_finrank_inf_eigenspace_one_sub_finrank_inf_eigenspace_neg_one
      two_ne_zero (ContinuousLinearMap.involutive_of_mul_self_eq_one hΓ2) fun _ ↦
        apply_mem_ker_diagonalPMap_of_eq_neg Γ fun i k h ↦ by rw [hΓb k i h, RCLike.ofReal_neg],
    ← End.trace_restrict_eq_finrank_inf_eigenspace_one_sub_finrank_inf_eigenspace_neg_one
      two_ne_zero (ContinuousLinearMap.involutive_of_mul_self_eq_one hΓ'2) fun _ ↦
        apply_mem_ker_diagonalPMap_of_eq_neg Γ' fun j l h ↦ by rw [hΓ'c l j h, RCLike.ofReal_neg],
    trace_restrict_ker_diagonalPMap hst, trace_restrict_ker_diagonalPMap hs,
    trace_restrict_ker_diagonalPMap ht, Finset.sum_mul_sum, Finset.sum_product]
  -- The diagonal coefficients of `Γ ⊗ Γ'` are the products of those of `Γ` and `Γ'`.
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    inner_tensorProduct_mapLCompletion_tensorProduct b c b c Γ Γ' (i, j) (i, j)

/-! ### Hermitian dilations -/

section HermitianDilation

variable {V₀ V₁ W₀ W₁ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace 𝕜 V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]
  {A : V₀ →ₗ.[𝕜] V₁} {B : W₀ →ₗ.[𝕜] W₁}

omit [CompleteSpace V₁] [CompleteSpace W₁] in
/-- *The graded tensor sum of two Hermitian dilations is odd.* For closed densely defined {lean}`A`
and {lean}`B` with Hilbert bases {lean}`b` and {lean}`c` of eigenvectors of their Hermitian
dilations, $`D = D_A \otimes 1 + \Gamma \otimes D_B` anticommutes with the total grading
$`\Gamma \otimes \Gamma` for $`\Gamma = 1 \oplus -1`: if $`D u = w` then
$`D ((\Gamma \otimes \Gamma) u) = -(\Gamma \otimes \Gamma) w`. This is
{name}`HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum` for Hermitian dilations. -/
theorem mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation
    (hAd : Dense (A.domain : Set V₀)) (hBd : Dense (B.domain : Set W₀))
    {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))} {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))}
    (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
      A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hc : ∀ j, ∃ hj : c j ∈ B.hermitianDilation.domain,
      B.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    {u w : Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁))}
    (h : (u, w) ∈ (b.gradedTensorSum c lam mu
      ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).graph) :
    (mapLCompletion ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
        ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) u,
      -mapLCompletion ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
        ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) w) ∈
      (b.gradedTensorSum c lam mu
        ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).graph :=
  mapLCompletion_mem_graph_gradedTensorSum (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc) h

/-- *The product formula for the graded tensor sum of two Hermitian dilations.* Let {lean}`A` and
{lean}`B` be closed densely defined operators whose Hermitian dilations
$`D_A = \begin{pmatrix} 0 & A^\dagger \\ A & 0 \end{pmatrix}` and $`D_B` have finite-dimensional
kernels and Hilbert bases {lean}`b` and {lean}`c` of eigenvectors with real eigenvalues $`\lambda`
and $`\mu`. Grade $`V_0 \oplus V_1` and $`W_0 \oplus W_1` by $`\Gamma = 1 \oplus -1`. Then the
kernel of the graded tensor sum $`D = D_A \otimes 1 + \Gamma \otimes D_B` satisfies

$`\dim (\ker D)_+ - \dim (\ker D)_- = (\dim \ker A - \dim \ker A^\dagger) \cdot (\dim \ker B - \dim \ker B^\dagger)`,

for the $`\pm1`-eigenspaces of the total grading $`\Gamma \otimes \Gamma`. When {lean}`A` and
{lean}`B` have closed range the right-hand side is the product of their indices. -/
theorem finrank_ker_gradedTensorSum_inf_eigenspace_sub_of_hermitianDilation
    (hA : A.IsClosed) (hAd : Dense (A.domain : Set V₀)) (hB : B.IsClosed)
    (hBd : Dense (B.domain : Set W₀)) {b : HilbertBasis ι 𝕜 (WithLp 2 (V₀ × V₁))}
    {c : HilbertBasis κ 𝕜 (WithLp 2 (W₀ × W₁))}
    (hb : ∀ i, ∃ hi : b i ∈ A.hermitianDilation.domain,
      A.hermitianDilation ⟨b i, hi⟩ = (lam i : 𝕜) • b i)
    (hc : ∀ j, ∃ hj : c j ∈ B.hermitianDilation.domain,
      B.hermitianDilation ⟨c j, hj⟩ = (mu j : 𝕜) • c j)
    [FiniteDimensional 𝕜 A.hermitianDilation.ker] [FiniteDimensional 𝕜 B.hermitianDilation.ker] :
    (finrank 𝕜 ↥((b.gradedTensorSum c lam mu
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) 1) : ℤ) -
        finrank 𝕜 ↥((b.gradedTensorSum c lam mu
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))).ker ⊓
        End.eigenspace (mapLCompletion
          ((ContinuousLinearMap.id 𝕜 V₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 V₁))
          ((ContinuousLinearMap.id 𝕜 W₀).withLpProdMap 2 (-ContinuousLinearMap.id 𝕜 W₁)) :
            End 𝕜 (Completion (WithLp 2 (V₀ × V₁) ⊗[𝕜] WithLp 2 (W₀ × W₁)))) (-1)) =
      ((finrank 𝕜 A.ker : ℤ) - finrank 𝕜 A†.ker) * ((finrank 𝕜 B.ker : ℤ) - finrank 𝕜 B†.ker) := by
  -- The dilations are the diagonal operators of their eigenvalues.
  have hSA := (isSelfAdjoint_hermitianDilation hA hAd).eq_diagonalPMap hb
  have hSB := (isSelfAdjoint_hermitianDilation hB hBd).eq_diagonalPMap hc
  have : FiniteDimensional 𝕜 (b.diagonalPMap fun i ↦ (lam i : 𝕜)).ker := hSA ▸ inferInstance
  have : FiniteDimensional 𝕜 (c.diagonalPMap fun j ↦ (mu j : 𝕜)).ker := hSB ▸ inferInstance
  rw [finrank_ker_gradedTensorSum_inf_eigenspace_sub
    ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hAd hb)
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (eq_neg_of_inner_withLpProdMap_id_neg_ne_zero hBd hc), ← hSA,
    ← hSB, finrank_ker_hermitianDilation_inf_eigenspace_one,
    finrank_ker_hermitianDilation_inf_eigenspace_neg_one,
    finrank_ker_hermitianDilation_inf_eigenspace_one,
    finrank_ker_hermitianDilation_inf_eigenspace_neg_one]

end HermitianDilation

end HilbertBasis
