/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.DiagonalBoundary
public import TauCeti.Analysis.Complex.UnitDisc.RotatingLine.Fredholm
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.Pi
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.Pi.Map
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cauchy–Riemann operator with a diagonal boundary condition in higher rank

Let $`D` be the open unit disc, $`0 < \alpha < 1`, $`\iota` a finite index type and
$`k : \iota \to \mathbb{Z}`. On the closed subspace $`X_k` of
$`C^{1,\alpha}(D, \iota \to \mathbb{C})` of the maps whose continuous extension to the closed disc
takes boundary values in the diagonal totally real subspaces
$`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}` ({name}`TauCeti.rotatingLinePiSubspace`), consider the
Cauchy–Riemann operator

$`\partial/\partial(\operatorname{conj}(z)) : X_k \to C^{0,\alpha}(D, \iota \to \mathbb{C})`
({forward}`TauCeti.rotatingLinePiConjWirtingerDerivL`).

This is the Hölder realization of the Cauchy–Riemann operator on the trivial bundle
$`D \times \mathbb{C}^{\iota}` with the boundary loop $`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}`
({name}`TauCeti.diagonalBoundaryLoop`), the direct sum of the rotating real lines of Maslov indices
$`k_i`, of Maslov index $`\mu = \sum_i k_i` ({name}`TauCeti.maslovIndex_diagonalBoundaryLoop`).

The operator acts coordinatewise. The coordinates identify $`X_k` with the product of the rank-one
subspaces $`X_{k i}` ({name}`TauCeti.rotatingLinePiSubspaceEquiv`) and
$`C^{0,\alpha}(D, \iota \to \mathbb{C})` with the product of the spaces $`C^{0,\alpha}(D)`
({name}`TauCeti.HolderSpace.piEquivL`), and through these isomorphisms the operator is the product
of the rank-one operators {name}`TauCeti.rotatingLineConjWirtingerDerivL` at the indices $`k_i`
({forward}`TauCeti.piEquivL_comp_rotatingLinePiConjWirtingerDerivL`). Hence:

* *Fredholm property and index.* The operator is Fredholm exactly when each rank-one operator is
  ({forward}`TauCeti.isFredholm_rotatingLinePiConjWirtingerDerivL_iff`), and then its index is the
  sum of their indices ({forward}`TauCeti.index_rotatingLinePiConjWirtingerDerivL_eq_sum`). These
  hold for every $`k`.
* *The kernel.* For $`0 < \alpha \le 1` and every $`k`, the values on the closed disc identify the
  kernel with the space {forward_lean}`TauCeti.unitDiscCauchyRiemannKernelPi k` of maps holomorphic
  on the open disc, continuous on its closure and satisfying the diagonal boundary condition
  ({forward}`TauCeti.rotatingLinePiConjWirtingerDerivKerEquiv`), of real dimension
  $`\sum_i \operatorname{toNat}(k_i + 1)`
  ({forward}`TauCeti.finrank_ker_rotatingLinePiConjWirtingerDerivL`).
* *The Riemann–Roch formula on the disc.* When every $`k i \ge -1` the operator is onto
  ({forward}`TauCeti.rotatingLinePiConjWirtingerDerivL_surjective`). For every $`k` it is Fredholm
  ({forward}`TauCeti.isFredholm_rotatingLinePiConjWirtingerDerivL`) of index
  $`n + \sum_i k_i = n \chi(D) + \mu`, for $`n` the cardinality of $`\iota`
  ({forward}`TauCeti.index_rotatingLinePiConjWirtingerDerivL`; with the Maslov index of the boundary
  loop, {forward}`TauCeti.index_rotatingLinePiConjWirtingerDerivL_eq_card_add_maslovIndex`). For
  $`k = 0` this is the index $`n` of the disc with boundary condition
  $`(\mathbb{C}^n, \mathbb{R}^n)`, and for the normalization $`k = 3` the index $`4 n`.

## Main declarations

* {forward}`TauCeti.rotatingLinePiConjWirtingerDerivL`: the operator
  $`\partial/\partial(\operatorname{conj}(z)) : X_k \to C^{0,\alpha}`.
* {forward}`TauCeti.piEquivL_comp_rotatingLinePiConjWirtingerDerivL`: it is the product of the
  rank-one operators.
* {forward}`TauCeti.isFredholm_rotatingLinePiConjWirtingerDerivL_iff`,
  {forward}`TauCeti.index_rotatingLinePiConjWirtingerDerivL_eq_sum`: the Fredholm property and the
  index in terms of the rank-one operators.
* {forward}`TauCeti.rotatingLinePiConjWirtingerDerivKerEquiv`,
  {forward}`TauCeti.finrank_ker_rotatingLinePiConjWirtingerDerivL`: the kernel and its dimension.
* {forward}`TauCeti.rotatingLinePiConjWirtingerDerivL_surjective`,
  {forward}`TauCeti.isFredholm_rotatingLinePiConjWirtingerDerivL`,
  {forward}`TauCeti.index_rotatingLinePiConjWirtingerDerivL`: surjectivity when every $`k i \ge -1`,
  and the Fredholm property and the index $`n + \sum_i k_i` for every $`k`.
* {forward}`TauCeti.index_rotatingLinePiConjWirtingerDerivL_eq_card_add_maslovIndex`: the index is
  $`n + \mu` for $`\mu` the Maslov index of the boundary loop.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS Colloquium
  Publications *52*, 2012, Appendix C (Theorem C.1.10, the Riemann–Roch theorem for discs, reduced
  in its proof to the diagonal boundary conditions $`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}` and
  to rank one, Theorem C.4.1).
-/

public section

noncomputable section

namespace TauCeti

open Complex Metric Module Set CkHolderSpaceOn
open scoped NNReal

variable {ι : Type*} [Fintype ι] {k : ι → ℤ} {α : ℝ≥0}

/-! ### The operator -/

variable (k α) in
/-- The Cauchy–Riemann operator $`u \mapsto \partial u/\partial(\operatorname{conj}(z))` on the
closed subspace $`X_k` of $`C^{1,\alpha}(D, \iota \to \mathbb{C})` of the maps with boundary values
in $`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}`, with values in
$`C^{0,\alpha}(D, \iota \to \mathbb{C})`, for the open unit disc $`D`. -/
def rotatingLinePiConjWirtingerDerivL :
    rotatingLinePiSubspace k α →L[ℝ] HolderSpace α (unitBallOpens ℂ) (ι → ℂ) :=
  conjWirtingerDerivL α (unitBallOpens ℂ) (ι → ℂ) ∘L (rotatingLinePiSubspace k α).subtypeL

/-- The operator {name}`TauCeti.rotatingLinePiConjWirtingerDerivL` is the Cauchy–Riemann operator of
$`C^{1,\alpha}(D, \iota \to \mathbb{C})` on the elements of $`X_k`. -/
@[simp]
theorem rotatingLinePiConjWirtingerDerivL_apply (u : rotatingLinePiSubspace k α) :
    rotatingLinePiConjWirtingerDerivL k α u = conjWirtingerDerivL α (unitBallOpens ℂ) (ι → ℂ) u :=
  (rfl)

/-- *The operator acts coordinatewise.* The {lean}`i`-th coordinate of
$`\partial u/\partial(\operatorname{conj}(z))` is the Cauchy–Riemann derivative of the {lean}`i`-th
coordinate of {lean}`u`. -/
theorem rotatingLineConjWirtingerDerivL_rotatingLinePiSubspaceEquiv_apply [DecidableEq ι]
    (u : rotatingLinePiSubspace k α) (i : ι) :
    rotatingLineConjWirtingerDerivL (k i) α (rotatingLinePiSubspaceEquiv k α u i) =
      HolderSpace.compLeftL (.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i)
        (rotatingLinePiConjWirtingerDerivL k α u) := by
  rw [rotatingLineConjWirtingerDerivL_apply, rotatingLinePiConjWirtingerDerivL_apply,
    coe_rotatingLinePiSubspaceEquiv_apply, ← ContinuousLinearMap.restrictScalars_proj (A := ℂ)]
  exact conjWirtingerDerivL_compLeftL (.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i) u.val

/-- *The operator is the product of the rank-one operators.* Through the coordinate isomorphisms
{name}`TauCeti.rotatingLinePiSubspaceEquiv` of $`X_k` and {name}`TauCeti.HolderSpace.piEquivL` of
$`C^{0,\alpha}(D, \iota \to \mathbb{C})`, the Cauchy–Riemann operator on $`X_k` is the product of
the Cauchy–Riemann operators on the rank-one subspaces $`X_{k i}`. -/
theorem piEquivL_comp_rotatingLinePiConjWirtingerDerivL [DecidableEq ι] :
    (HolderSpace.piEquivL α (unitBallOpens ℂ) ℂ ι :
        HolderSpace α (unitBallOpens ℂ) (ι → ℂ) →L[ℝ] _) ∘L rotatingLinePiConjWirtingerDerivL k α =
      ContinuousLinearMap.piMap (fun i ↦ rotatingLineConjWirtingerDerivL (k i) α) ∘L
        (rotatingLinePiSubspaceEquiv k α : rotatingLinePiSubspace k α →L[ℝ] _) :=
  ContinuousLinearMap.ext fun u ↦ funext fun i ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      HolderSpace.piEquivL_apply, ContinuousLinearMap.coe_piMap', Pi.map_apply]
    exact (rotatingLineConjWirtingerDerivL_rotatingLinePiSubspaceEquiv_apply u i).symm

/-! ### Fredholm property and index in terms of the rank-one operators -/

/-- *The Fredholm property in terms of rank one.* The Cauchy–Riemann operator on $`X_k` is
Fredholm exactly when, for every coordinate $`i`, the Cauchy–Riemann operator on the rank-one
subspace $`X_{k i}` is Fredholm. -/
theorem isFredholm_rotatingLinePiConjWirtingerDerivL_iff :
    (rotatingLinePiConjWirtingerDerivL k α).IsFredholm ↔
      ∀ i, (rotatingLineConjWirtingerDerivL (k i) α).IsFredholm := by
  classical
  rw [ContinuousLinearMap.isFredholm_iff_of_comp_eq _ _
    piEquivL_comp_rotatingLinePiConjWirtingerDerivL, ContinuousLinearMap.isFredholm_piMap_iff]

/-- *The index is additive over the coordinates.* If the Cauchy–Riemann operator on each
rank-one subspace $`X_{k i}` is Fredholm, the index of the Cauchy–Riemann operator on $`X_k` is the
sum of their indices. -/
theorem index_rotatingLinePiConjWirtingerDerivL_eq_sum
    (h : ∀ i, (rotatingLineConjWirtingerDerivL (k i) α).IsFredholm) :
    (rotatingLinePiConjWirtingerDerivL k α).index =
      ∑ i, (rotatingLineConjWirtingerDerivL (k i) α).index := by
  classical
  have := fun i ↦ (h i).finite_ker
  have := fun i ↦ (h i).finite_coker
  rw [← ContinuousLinearMap.index_equiv_comp _ (HolderSpace.piEquivL α (unitBallOpens ℂ) ℂ ι),
    piEquivL_comp_rotatingLinePiConjWirtingerDerivL, ContinuousLinearMap.index_comp_equiv,
    ContinuousLinearMap.index_piMap]

/-! ### The kernel -/

variable (k α) in
/-- *The kernel is the space of holomorphic solutions.* For $`0 < \alpha \le 1`, the values on the
closed unit disc identify the kernel of the Cauchy–Riemann operator on $`X_k` with the space
{lean}`TauCeti.unitDiscCauchyRiemannKernelPi k` of maps $`D \to \iota \to \mathbb{C}` holomorphic on
the open disc, continuous on its closure, with boundary values in
$`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}`. -/
def rotatingLinePiConjWirtingerDerivKerEquiv (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (rotatingLinePiConjWirtingerDerivL k α).ker ≃ₗ[ℝ] unitDiscCauchyRiemannKernelPi k :=
  haveI := Classical.decEq ι
  LinearMap.kerEquivOfComp (rotatingLinePiSubspaceEquiv k α).toLinearEquiv
      (HolderSpace.piEquivL α (unitBallOpens ℂ) ℂ ι).toLinearEquiv
      (g := LinearMap.piMap fun i ↦ (rotatingLineConjWirtingerDerivL (k i) α).toLinearMap)
      (LinearMap.ext fun u ↦ DFunLike.congr_fun
        (piEquivL_comp_rotatingLinePiConjWirtingerDerivL (k := k) (α := α)) u) ≪≫ₗ
    LinearMap.kerPiMapEquiv _ ≪≫ₗ
    LinearEquiv.piCongrRight (fun i ↦ rotatingLineConjWirtingerDerivKerEquiv (k i) α hα0 hα1) ≪≫ₗ
      (unitDiscCauchyRiemannKernelPiEquiv k).symm

/-- The isomorphism {name}`TauCeti.rotatingLinePiConjWirtingerDerivKerEquiv` sends an element of the
kernel to the values of its continuous extension on the closed disc. -/
@[simp]
theorem rotatingLinePiConjWirtingerDerivKerEquiv_apply (hα0 : 0 < α) (hα1 : α ≤ 1)
    (u : (rotatingLinePiConjWirtingerDerivL k α).ker) (z : closedBall (0 : ℂ) 1) :
    (rotatingLinePiConjWirtingerDerivKerEquiv k α hα0 hα1 u : closedBall (0 : ℂ) 1 → ι → ℂ) z =
      ((u : rotatingLinePiSubspace k α) :
        CkHolderSpaceOn 1 α (unitBallOpens ℂ) (ι → ℂ)).closureExtend z := by
  funext i
  simp only [rotatingLinePiConjWirtingerDerivKerEquiv, LinearEquiv.trans_apply,
    unitDiscCauchyRiemannKernelPiEquiv_symm_apply, LinearEquiv.piCongrRight_apply,
    rotatingLineConjWirtingerDerivKerEquiv_apply, LinearMap.coe_kerPiMapEquiv_apply,
    LinearMap.coe_kerEquivOfComp_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    coe_rotatingLinePiSubspaceEquiv_apply]
  exact closureExtend_compLeftL (convex_unitBallOpens ℂ) (.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) i)
    u.val.val (mem_closure_unitBallOpens.2 (mem_closedBall_zero_iff.1 z.property))

/-- *The dimension of the kernel.* For $`0 < \alpha \le 1`, the kernel of the Cauchy–Riemann
operator on $`X_k` has real dimension {lean}`∑ i, (k i + 1).toNat`. -/
theorem finrank_ker_rotatingLinePiConjWirtingerDerivL (hα0 : 0 < α) (hα1 : α ≤ 1) :
    finrank ℝ (rotatingLinePiConjWirtingerDerivL k α).ker = ∑ i, (k i + 1).toNat :=
  (rotatingLinePiConjWirtingerDerivKerEquiv k α hα0 hα1).finrank_eq.trans
    (finrank_unitDiscCauchyRiemannKernelPi k)

/-! ### The Riemann–Roch formula on the disc -/

/-- *Surjectivity for Maslov indices at least $`-1`.* If $`k i \ge -1` for every $`i` and
$`0 < \alpha < 1`, every {lean}`α`-Hölder forcing $`f : D \to \iota \to \mathbb{C}` is
$`\partial u/\partial(\operatorname{conj}(z))` for some
$`u \in C^{1,\alpha}(D, \iota \to \mathbb{C})` with boundary values in
$`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}`. -/
theorem rotatingLinePiConjWirtingerDerivL_surjective (hk : ∀ i, -1 ≤ k i) (hα0 : 0 < α)
    (hα1 : α < 1) : Function.Surjective (rotatingLinePiConjWirtingerDerivL k α) := by
  classical
  set Ψ := HolderSpace.piEquivL α (unitBallOpens ℂ) ℂ ι
  -- After the coordinate isomorphisms, the operator is a product of surjective operators.
  have h : Function.Surjective
      ((Ψ : HolderSpace α (unitBallOpens ℂ) (ι → ℂ) →L[ℝ] ι → HolderSpace α (unitBallOpens ℂ) ℂ) ∘L
        rotatingLinePiConjWirtingerDerivL k α) := by
    rw [piEquivL_comp_rotatingLinePiConjWirtingerDerivL]
    exact (Function.Surjective.piMap fun i ↦
      rotatingLineConjWirtingerDerivL_surjective (hk i) hα0 hα1).comp
        (rotatingLinePiSubspaceEquiv k α).surjective
  intro f
  obtain ⟨u, hu⟩ := h (Ψ f)
  exact ⟨u, Ψ.injective hu⟩

/-- *The Cauchy–Riemann operator with a diagonal boundary condition is Fredholm.* For every
$`k : \iota \to \mathbb{Z}` and $`0 < \alpha < 1`, the operator
$`\partial/\partial(\operatorname{conj}(z)) : X_k \to C^{0,\alpha}(D, \iota \to \mathbb{C})` is a
Fredholm operator. -/
theorem isFredholm_rotatingLinePiConjWirtingerDerivL (hα0 : 0 < α) (hα1 : α < 1) :
    (rotatingLinePiConjWirtingerDerivL k α).IsFredholm :=
  isFredholm_rotatingLinePiConjWirtingerDerivL_iff.2 fun _ ↦
    isFredholm_rotatingLineConjWirtingerDerivL hα0 hα1

/-- *The Riemann–Roch formula on the disc for a diagonal boundary condition.* For every
$`k : \iota \to \mathbb{Z}` and $`0 < \alpha < 1`, the Fredholm index of
$`\partial/\partial(\operatorname{conj}(z)) : X_k \to C^{0,\alpha}(D, \iota \to \mathbb{C})` is
$`n + \sum_i k_i = n \chi(D) + \mu`, for the rank $`n` of $`\mathbb{C}^{\iota}`, the Euler
characteristic $`\chi(D) = 1` and the Maslov index $`\mu = \sum_i k_i` of the boundary loop
$`\bigoplus_i e^{i k_i \theta/2} \mathbb{R}`. -/
theorem index_rotatingLinePiConjWirtingerDerivL (hα0 : 0 < α) (hα1 : α < 1) :
    (rotatingLinePiConjWirtingerDerivL k α).index = Fintype.card ι + ∑ i, k i := by
  rw [index_rotatingLinePiConjWirtingerDerivL_eq_sum fun _ ↦
      isFredholm_rotatingLineConjWirtingerDerivL hα0 hα1,
    Finset.sum_congr rfl fun i _ ↦ index_rotatingLineConjWirtingerDerivL (k := k i) hα0 hα1]
  simp [Finset.sum_add_distrib, add_comm]

/-- *The Riemann–Roch formula on the disc for diagonal boundary conditions.* For $`0 < \alpha < 1`
the Fredholm index of $`\partial/\partial(\operatorname{conj}(z))` on $`X_k` is $`n \chi(D) + \mu`,
for $`n` the cardinality of {lean}`ι` and $`\mu` the Maslov index of the boundary loop
$`\theta \mapsto \bigoplus_i e^{i k_i \theta/2} \mathbb{R}` ({name}`TauCeti.diagonalBoundaryLoop`).
-/
theorem index_rotatingLinePiConjWirtingerDerivL_eq_card_add_maslovIndex (hα0 : 0 < α)
    (hα1 : α < 1) :
    (rotatingLinePiConjWirtingerDerivL k α).index =
      Fintype.card ι + (diagonalBoundaryLoop k).maslovIndex := by
  rw [maslovIndex_diagonalBoundaryLoop]
  exact index_rotatingLinePiConjWirtingerDerivL hα0 hα1

end TauCeti
