/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DiffContOnCl
public import TauCeti.Analysis.Complex.UnitDisc.AdjointBoundary
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The disc problem with a diagonal boundary condition in higher rank

Fix a finite index type $`\iota` and integers $`k : \iota \to \mathbb{Z}`. This file treats the
Cauchy–Riemann operator $`\partial/\partial(\operatorname{conj}(z))` on the closed unit disc for
maps to $`\iota \to \mathbb{C}`, with the _diagonal_ totally real boundary condition

$`u(e^{i\theta}) \in \bigoplus_i e^{i k_i \theta/2} \mathbb{R}`,

stated coordinatewise without square roots as $`u(w)_i = w^{k_i} \cdot \operatorname{conj}(u(w)_i)`
for $`\|w\| = 1`. The boundary loop {forward}`TauCeti.diagonalBoundaryLoop` of $`k` is the product
of the rotating lines of {module}`TauCeti.Analysis.Complex.UnitDisc.RotatingLine.Boundary`, the
$`k_i`-fold half-turns of the real line, parametrized by $`\theta = 2\pi t`. At $`e^{2\pi i t}` it
consists exactly of the vectors allowed by the boundary condition
({forward}`TauCeti.mem_diagonalBoundaryLoop_iff`), and the direct-sum axiom
{name}`TauCeti.TotallyRealLoop.maslovIndex_pi` gives its Maslov index as $`\mu = \sum_i k_i`
({forward}`TauCeti.maslovIndex_diagonalBoundaryLoop`).

The problem decouples: a map solves it exactly when each coordinate solves the rank one problem for
the index $`k_i`. So the kernel {forward_lean}`TauCeti.unitDiscCauchyRiemannKernelPi k` is the
product of the rank one kernels ({forward}`TauCeti.unitDiscCauchyRiemannKernelPiEquiv`), and the
same holds for the adjoint kernel {forward_lean}`TauCeti.unitDiscAdjointKernelPi k`
({forward}`TauCeti.unitDiscAdjointKernelPiEquiv`). The dimension counts of the rank one problem then
give

$`\dim \ker - \dim (\text{adjoint} \ker) = \sum_i (k_i + 1) = n + \sum_i k_i = n \chi(D) + \mu`

for $`n` the cardinality of $`\iota` and $`\mu = \sum_i k_i`
({forward}`TauCeti.finrank_unitDiscCauchyRiemannKernelPi_sub_finrank_unitDiscAdjointKernelPi`), the
Riemann–Roch index formula on the disc once the adjoint kernel is identified with the cokernel.

Two examples illustrate these formulas. For $`k = 0`, the disc with boundary condition
$`(\mathbb{C}^n, \mathbb{R}^n)`, the kernel is the real constants $`\mathbb{R}^n`
({forward}`TauCeti.mem_unitDiscCauchyRiemannKernelPi_zero_iff`), of real dimension $`n`
({forward}`TauCeti.finrank_unitDiscCauchyRiemannKernelPi_zero`), and the adjoint kernel vanishes.
For $`(\mathbb{C}^2, \mathbb{R} \oplus e^{i\theta}\mathbb{R})` the kernel has dimension
$`1 + 3 = 4 = 2 + \mu` with $`\mu = 0 + 2`
({forward}`TauCeti.finrank_unitDiscCauchyRiemannKernelPi_zero_two`).

## Main definitions

* {forward_lean}`TauCeti.unitDiscCauchyRiemannKernelPi k`: the real subspace of maps from the closed
  unit disc to $`\iota \to \mathbb{C}` whose $`i`-th coordinate lies in
  the kernel {name}`TauCeti.unitDiscCauchyRiemannKernel` of the index $`k(i)`.
* {forward_lean}`TauCeti.unitDiscAdjointKernelPi k`: the same for the adjoint kernels
  {name}`TauCeti.unitDiscAdjointKernel` of the index $`k(i)`.
* {forward_lean}`TauCeti.unitDiscCauchyRiemannKernelPiEquiv k`,
  {forward_lean}`TauCeti.unitDiscAdjointKernelPiEquiv k`: the real-linear isomorphisms with the
  products of the rank one kernels.
* {forward}`TauCeti.diagonalBoundaryLoop` of $`k`: the boundary loop
  $`\theta \mapsto \bigoplus_i e^{i k_i \theta/2} \mathbb{R}`.

## Main results

* {forward}`TauCeti.mem_unitDiscCauchyRiemannKernelPi_iff_exists`,
  {forward}`TauCeti.mem_unitDiscAdjointKernelPi_iff_exists`: membership as restrictions of maps
  $`\mathbb{C} \to \iota \to \mathbb{C}` holomorphic on the open disc, continuous on its closure,
  and satisfying the diagonal boundary condition.
* {forward}`TauCeti.finrank_unitDiscCauchyRiemannKernelPi`,
  {forward}`TauCeti.finrank_unitDiscAdjointKernelPi`: the dimensions $`\sum_i \max(k_i + 1, 0)` and
  $`\sum_i \max(-k_i - 1, 0)`.
* {forward}`TauCeti.finrank_unitDiscCauchyRiemannKernelPi_sub_finrank_unitDiscAdjointKernelPi`: the
  dimension identity $`n + \sum_i k_i`, that is $`n + \mu` for $`\mu` the Maslov index of the
  boundary loop.
* {forward}`TauCeti.unitDiscAdjointKernelPi_eq_bot`: the adjoint kernel vanishes when every
  $`k i \ge -1`.
* {forward}`TauCeti.mem_unitDiscCauchyRiemannKernelPi_zero_iff`,
  {forward}`TauCeti.finrank_unitDiscCauchyRiemannKernelPi_zero`: for $`k = 0` the kernel is the real
  constants, of dimension $`n`.
* {forward}`TauCeti.mem_diagonalBoundaryLoop_iff`: the diagonal boundary loop at $`e^{2\pi i t}` is
  the boundary condition $`v_i = (e^{2\pi i t})^{k_i} \cdot \operatorname{conj}(v_i)`,
  coordinatewise.
* {forward}`TauCeti.maslovIndex_diagonalBoundaryLoop`: the boundary loop has Maslov index
  $`\sum_i k_i`.
* {forward}`TauCeti.finrank_unitDiscCauchyRiemannKernelPi_zero_two`: for
  $`(\mathbb{C}^2, \mathbb{R} \oplus e^{i\theta}\mathbb{R})` the kernel has dimension $`2 + \mu`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix C (the Riemann–Roch theorem, Theorem C.1.10, and
  its proof by splitting a boundary condition into rotating lines; the Maslov index is
  Appendix C.3).
-/

public section

namespace TauCeti

open Complex Metric Module Set
open scoped ComplexConjugate

variable {ι : Type*}

/-! ### The kernel -/

/-- The kernel of the Cauchy–Riemann operator $`\partial/\partial(\operatorname{conj}(z))` on the
closed unit disc for maps to $`\iota \to \mathbb{C}` with the diagonal boundary condition
$`u(e^{i\theta}) \in \bigoplus_i e^{i k_i \theta/2} \mathbb{R}`: the maps $`g` from the closed disc
to $`\iota \to \mathbb{C}` whose $`i`-th coordinate lies in
{name}`TauCeti.unitDiscCauchyRiemannKernel` of the index $`k(i)`. Equivalently, $`g` is the
restriction of a map holomorphic on the open disc and continuous on its closure with
$`u(w)_i = w^{k_i} \cdot \operatorname{conj}(u(w)_i)` for $`\|w\| = 1`
({forward}`TauCeti.mem_unitDiscCauchyRiemannKernelPi_iff_exists`). -/
def unitDiscCauchyRiemannKernelPi (k : ι → ℤ) :
    Submodule ℝ (closedBall (0 : ℂ) 1 → ι → ℂ) where
  carrier := {g | ∀ i, (fun z => g z i) ∈ unitDiscCauchyRiemannKernel (k i)}
  add_mem' hf hg i := add_mem (hf i) (hg i)
  zero_mem' _ := zero_mem _
  smul_mem' c _ hg i := Submodule.smul_mem _ c (hg i)

variable {k : ι → ℤ} {g : closedBall (0 : ℂ) 1 → ι → ℂ}

/-- A map lies in the diagonal kernel exactly when each coordinate lies in the rank one kernel. -/
@[simp]
theorem mem_unitDiscCauchyRiemannKernelPi_iff :
    g ∈ unitDiscCauchyRiemannKernelPi k ↔
      ∀ i, (fun z => g z i) ∈ unitDiscCauchyRiemannKernel (k i) :=
  Iff.rfl

/-- Membership in the diagonal kernel, unfolded: {lean}`g` is the restriction of a map holomorphic
on the open disc and continuous on its closure, satisfying
$`u(w)_i = w^{k_i} \cdot \operatorname{conj}(u(w)_i)` on the unit circle for every $`i`. -/
theorem mem_unitDiscCauchyRiemannKernelPi_iff_exists [Fintype ι] :
    g ∈ unitDiscCauchyRiemannKernelPi k ↔ ∃ u : ℂ → ι → ℂ, DiffContOnCl ℂ u (ball 0 1) ∧
      (∀ w ∈ sphere (0 : ℂ) 1, ∀ i, u w i = w ^ k i * conj (u w i)) ∧
      (closedBall 0 1).domRestrict u = g := by
  simp only [mem_unitDiscCauchyRiemannKernelPi_iff, mem_unitDiscCauchyRiemannKernel_iff]
  exact forall_exists_diffContOnCl_iff (fun i w c => c = w ^ k i * conj c) g

/-- *The diagonal kernel splits.* The real-linear isomorphism from the diagonal kernel to the
product of the rank one kernels, taking a map to its coordinates. -/
def unitDiscCauchyRiemannKernelPiEquiv (k : ι → ℤ) :
    unitDiscCauchyRiemannKernelPi k ≃ₗ[ℝ] Π i, unitDiscCauchyRiemannKernel (k i) where
  toFun g i := ⟨fun z => (g : closedBall (0 : ℂ) 1 → ι → ℂ) z i,
    mem_unitDiscCauchyRiemannKernelPi_iff.mp g.property i⟩
  invFun f := ⟨fun z i => (f i : closedBall (0 : ℂ) 1 → ℂ) z,
    mem_unitDiscCauchyRiemannKernelPi_iff.mpr fun i => (f i).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem unitDiscCauchyRiemannKernelPiEquiv_apply (g : unitDiscCauchyRiemannKernelPi k) (i : ι)
    (z : closedBall (0 : ℂ) 1) :
    (unitDiscCauchyRiemannKernelPiEquiv k g i : closedBall (0 : ℂ) 1 → ℂ) z =
      (g : closedBall (0 : ℂ) 1 → ι → ℂ) z i := by
  rfl

@[simp]
theorem unitDiscCauchyRiemannKernelPiEquiv_symm_apply
    (f : Π i, unitDiscCauchyRiemannKernel (k i)) (z : closedBall (0 : ℂ) 1) (i : ι) :
    ((unitDiscCauchyRiemannKernelPiEquiv k).symm f : closedBall (0 : ℂ) 1 → ι → ℂ) z i =
      (f i : closedBall (0 : ℂ) 1 → ℂ) z := by
  rfl

/-- The diagonal kernel is a finite-dimensional real vector space. -/
instance finiteDimensional_unitDiscCauchyRiemannKernelPi [Finite ι] (k : ι → ℤ) :
    FiniteDimensional ℝ (unitDiscCauchyRiemannKernelPi k) :=
  (unitDiscCauchyRiemannKernelPiEquiv k).symm.finiteDimensional

/-- The diagonal kernel has real dimension {lean}`∑ i, max (k i + 1) 0`. -/
theorem finrank_unitDiscCauchyRiemannKernelPi [Fintype ι] (k : ι → ℤ) :
    finrank ℝ (unitDiscCauchyRiemannKernelPi k) = ∑ i, (k i + 1).toNat := by
  rw [(unitDiscCauchyRiemannKernelPiEquiv k).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => finrank_unitDiscCauchyRiemannKernel (k i)

/-- *The disc with boundary condition $`(\mathbb{C}^n, \mathbb{R}^n)`.* For real boundary values in
every coordinate, the solutions are exactly the real constants $`\mathbb{R}^n`. -/
theorem mem_unitDiscCauchyRiemannKernelPi_zero_iff :
    g ∈ unitDiscCauchyRiemannKernelPi (0 : ι → ℤ) ↔ ∃ r : ι → ℝ, g = fun _ i => (r i : ℂ) := by
  simp only [mem_unitDiscCauchyRiemannKernelPi_iff, Pi.zero_apply,
    mem_unitDiscCauchyRiemannKernel_zero_iff]
  refine ⟨fun h => ?_, ?_⟩
  · choose r hr using h
    exact ⟨r, funext fun z => funext fun i => congrFun (hr i) z⟩
  · rintro ⟨r, rfl⟩ i
    exact ⟨r i, rfl⟩

/-- The disc with boundary condition $`(\mathbb{C}^n, \mathbb{R}^n)` has kernel of real dimension
$`n`. -/
theorem finrank_unitDiscCauchyRiemannKernelPi_zero [Fintype ι] :
    finrank ℝ (unitDiscCauchyRiemannKernelPi (0 : ι → ℤ)) = Fintype.card ι := by
  simp [finrank_unitDiscCauchyRiemannKernelPi]

/-! ### The adjoint kernel -/

/-- The kernel of the adjoint problem for the diagonal boundary condition
$`u(e^{i\theta}) \in \bigoplus_i e^{i k_i \theta/2} \mathbb{R}`: the maps $`g` from the closed disc
to $`\iota \to \mathbb{C}` whose $`i`-th coordinate lies in the rank one adjoint kernel
{name}`TauCeti.unitDiscAdjointKernel` of the index $`k(i)`. -/
def unitDiscAdjointKernelPi (k : ι → ℤ) : Submodule ℝ (closedBall (0 : ℂ) 1 → ι → ℂ) where
  carrier := {g | ∀ i, (fun z => g z i) ∈ unitDiscAdjointKernel (k i)}
  add_mem' hf hg i := add_mem (hf i) (hg i)
  zero_mem' _ := zero_mem _
  smul_mem' c _ hg i := Submodule.smul_mem _ c (hg i)

/-- A map lies in the diagonal adjoint kernel exactly when each coordinate lies in the rank one
adjoint kernel. -/
@[simp]
theorem mem_unitDiscAdjointKernelPi_iff :
    g ∈ unitDiscAdjointKernelPi k ↔ ∀ i, (fun z => g z i) ∈ unitDiscAdjointKernel (k i) :=
  Iff.rfl

/-- Membership in the diagonal adjoint kernel, unfolded: {lean}`g` is the restriction of a map
holomorphic on the open disc and continuous on its closure that satisfies the adjoint boundary
condition of {name}`TauCeti.mem_unitDiscAdjointKernel_iff` in every coordinate. -/
theorem mem_unitDiscAdjointKernelPi_iff_exists [Fintype ι] :
    g ∈ unitDiscAdjointKernelPi k ↔ ∃ u : ℂ → ι → ℂ, DiffContOnCl ℂ u (ball 0 1) ∧
      (∀ w ∈ sphere (0 : ℂ) 1, ∀ i,
        -I * conj w * conj (u w i) = w ^ k i * conj (-I * conj w * conj (u w i))) ∧
      (closedBall 0 1).domRestrict u = g := by
  simp only [mem_unitDiscAdjointKernelPi_iff, mem_unitDiscAdjointKernel_iff]
  exact forall_exists_diffContOnCl_iff
    (fun i w c => -I * conj w * conj c = w ^ k i * conj (-I * conj w * conj c)) g

/-- *The diagonal adjoint kernel splits.* The real-linear isomorphism from the diagonal adjoint
kernel to the product of the rank one adjoint kernels, taking a map to its coordinates. -/
def unitDiscAdjointKernelPiEquiv (k : ι → ℤ) :
    unitDiscAdjointKernelPi k ≃ₗ[ℝ] Π i, unitDiscAdjointKernel (k i) where
  toFun g i := ⟨fun z => (g : closedBall (0 : ℂ) 1 → ι → ℂ) z i,
    mem_unitDiscAdjointKernelPi_iff.mp g.property i⟩
  invFun f := ⟨fun z i => (f i : closedBall (0 : ℂ) 1 → ℂ) z,
    mem_unitDiscAdjointKernelPi_iff.mpr fun i => (f i).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem unitDiscAdjointKernelPiEquiv_apply (g : unitDiscAdjointKernelPi k) (i : ι)
    (z : closedBall (0 : ℂ) 1) :
    (unitDiscAdjointKernelPiEquiv k g i : closedBall (0 : ℂ) 1 → ℂ) z =
      (g : closedBall (0 : ℂ) 1 → ι → ℂ) z i := by
  rfl

@[simp]
theorem unitDiscAdjointKernelPiEquiv_symm_apply (f : Π i, unitDiscAdjointKernel (k i))
    (z : closedBall (0 : ℂ) 1) (i : ι) :
    ((unitDiscAdjointKernelPiEquiv k).symm f : closedBall (0 : ℂ) 1 → ι → ℂ) z i =
      (f i : closedBall (0 : ℂ) 1 → ℂ) z := by
  rfl

/-- The diagonal adjoint kernel is a finite-dimensional real vector space. -/
instance finiteDimensional_unitDiscAdjointKernelPi [Finite ι] (k : ι → ℤ) :
    FiniteDimensional ℝ (unitDiscAdjointKernelPi k) :=
  (unitDiscAdjointKernelPiEquiv k).symm.finiteDimensional

/-- The diagonal adjoint kernel has real dimension {lean}`∑ i, max (-k i - 1) 0`. -/
theorem finrank_unitDiscAdjointKernelPi [Fintype ι] (k : ι → ℤ) :
    finrank ℝ (unitDiscAdjointKernelPi k) = ∑ i, (-k i - 1).toNat := by
  rw [(unitDiscAdjointKernelPiEquiv k).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => finrank_unitDiscAdjointKernel (k i)

/-- If every index $`k_i` is at least $`-1`, the diagonal adjoint problem has only the zero
solution. -/
theorem unitDiscAdjointKernelPi_eq_bot (hk : ∀ i, -1 ≤ k i) : unitDiscAdjointKernelPi k = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun g hg => funext fun z => funext fun i => by
    have hgi := hg i
    rw [unitDiscAdjointKernel_eq_bot (hk i), Submodule.mem_bot] at hgi
    exact congrFun hgi z

/-! ### The index -/

/-- *Kernel minus adjoint kernel for the diagonal boundary condition.* The dimension of the kernel
minus the dimension of the adjoint kernel is $`n + \sum_i k_i`, for $`n` the cardinality of
{lean}`ι`. This is $`n \chi(D) + \mu`, with {lean}`∑ i, k i` the Maslov index $`\mu` of the diagonal
boundary loop ({forward}`TauCeti.maslovIndex_diagonalBoundaryLoop`). Under the duality identifying
the adjoint kernel with the cokernel (not formalized here), this is the Fredholm index of the
Cauchy–Riemann operator. -/
theorem finrank_unitDiscCauchyRiemannKernelPi_sub_finrank_unitDiscAdjointKernelPi [Fintype ι]
    (k : ι → ℤ) :
    (finrank ℝ (unitDiscCauchyRiemannKernelPi k) : ℤ) - finrank ℝ (unitDiscAdjointKernelPi k) =
      Fintype.card ι + ∑ i, k i := by
  rw [finrank_unitDiscCauchyRiemannKernelPi, finrank_unitDiscAdjointKernelPi, Nat.cast_sum,
    Nat.cast_sum, ← Finset.sum_sub_distrib, Fintype.card_eq_sum_ones, Nat.cast_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; omega

/-! ### The boundary loop and its Maslov index -/

/-- The *diagonal boundary loop* $`\theta \mapsto \bigoplus_i e^{i k_i \theta/2} \mathbb{R}` of
maximal totally real subspaces of $`\iota \to \mathbb{C}`, parametrized by $`\theta = 2\pi t` for
$`t \in [0, 1]`: the product of the $`k_i`-fold half-turns of the real line. At $`e^{2\pi i t}` it
consists of the boundary values allowed by the diagonal boundary condition
({forward}`TauCeti.mem_diagonalBoundaryLoop_iff`). -/
noncomputable def diagonalBoundaryLoop [Fintype ι] (k : ι → ℤ) : TotallyRealLoop (ι → ℂ) :=
  TotallyRealLoop.pi fun i => TotallyRealLoop.rotationZPow isMaximalTotallyReal_span_one (k i)

/-- At the point $`e^{2\pi i t}` of the unit circle, the diagonal boundary loop consists of the
vectors {lean}`v` with $`v_i = (e^{2\pi i t})^{k_i} \cdot \operatorname{conj}(v_i)` for every $`i`:
the boundary condition defining {lean}`TauCeti.unitDiscCauchyRiemannKernelPi k`. -/
theorem mem_diagonalBoundaryLoop_iff [Fintype ι] (k : ι → ℤ) (t : unitInterval) {v : ι → ℂ} :
    v ∈ diagonalBoundaryLoop k t ↔
      ∀ i, v i = exp (2 * Real.pi * t * Complex.I) ^ k i * conj (v i) := by
  simp only [diagonalBoundaryLoop, TotallyRealLoop.pi_apply, Submodule.mem_pi, Set.mem_univ,
    forall_const, TotallyRealLoop.mem_rotationZPow_span_one_iff]

/-- The diagonal boundary loop has Maslov index {lean}`∑ i, k i`, by the direct-sum axiom
{name}`TauCeti.TotallyRealLoop.maslovIndex_pi`. -/
@[simp]
theorem maslovIndex_diagonalBoundaryLoop [Fintype ι] (k : ι → ℤ) :
    (diagonalBoundaryLoop k).maslovIndex = ∑ i, k i := by
  simp [diagonalBoundaryLoop, TotallyRealLoop.maslovIndex_rotationZPow]

/-- *The disc with boundary condition $`(\mathbb{C}^2, \mathbb{R} \oplus e^{i\theta}\mathbb{R})`.*
The kernel has real dimension $`1 + 3 = 4`, which is $`2 + \mu` for the Maslov index $`\mu = 0 + 2`
of the boundary loop, the direct sum of the constant real line and the full turn of the real line.
-/
theorem finrank_unitDiscCauchyRiemannKernelPi_zero_two :
    (finrank ℝ (unitDiscCauchyRiemannKernelPi ![0, 2]) : ℤ) =
      2 + (diagonalBoundaryLoop ![0, 2]).maslovIndex := by
  have h := finrank_unitDiscCauchyRiemannKernelPi_sub_finrank_unitDiscAdjointKernelPi ![0, 2]
  rw [unitDiscAdjointKernelPi_eq_bot fun i => by fin_cases i <;> decide, finrank_bot,
    Nat.cast_zero, sub_zero] at h
  rw [h, maslovIndex_diagonalBoundaryLoop]
  simp

end TauCeti
