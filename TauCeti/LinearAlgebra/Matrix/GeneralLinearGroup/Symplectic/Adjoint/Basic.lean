/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Symplectic.Killing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Cartan
public import TauCeti.LinearAlgebra.Matrix.SkewAdjoint
public import TauCeti.LinearAlgebra.SymplecticGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjoint action of the symplectic group and its compact part

The symplectic group $`\operatorname{Sp}(2n, R)`, which is {name}`TauCeti.GLSymplectic` of $`l` and
$`R` acts on its Lie algebra $`\operatorname{sp}(l, R)`, which is {name}`LieAlgebra.Symplectic.sp`
of $`l` and $`R` by conjugation, $`\operatorname{Ad}(A) X = A X A^{-1}`
({forward}`TauCeti.GLSymplectic.adjointAction`). This file computes the kernel of this action and,
over an ordered field, the elements whose adjoint action is orthogonal for the Cartan metric.

A matrix commuting with every element of $`\operatorname{sp}(l, R)` is scalar
({name}`Matrix.mem_range_scalar_of_commute_sp`), over every commutative ring. So the kernel of
$`\operatorname{Ad}` is the scalar symplectic matrices, $`c \cdot 1` with $`c^2 = 1`
({forward}`TauCeti.GLSymplectic.mem_ker_adjointAction_iff`), which over a ring without zero divisors
is the central subgroup $`\{\pm 1\}`.

The Cartan involution $`\theta X = -X^T` of $`\operatorname{sp}(l, R)` is intertwined by
$`\operatorname{Ad}` with the group Cartan involution $`\theta A = (A^T)^{-1}`
({forward}`TauCeti.GLSymplectic.adjointAction_cartanInvolution_apply`). Since the Killing form
$`\kappa` is invariant under the Lie automorphism $`\operatorname{Ad}(A)`, the form
$`\kappa(X, \theta Y)` pulled back by $`\operatorname{Ad}(A)` becomes
$`\kappa(X, \theta(\operatorname{Ad}(A^T A) Y))`, where $`A^T A = (\theta A)^{-1} A`
({forward}`TauCeti.GLSymplectic.killingForm_adjointAction_cartanInvolution_adjointAction`). By
cyclicity of the trace, the adjoint of $`\operatorname{Ad}(A)` for the Cartan metric
$`-\kappa(X, \theta Y)`, which is $`(2n + 2) \operatorname{trace}(X Y^T)`, is
$`\operatorname{Ad}(A^T)` ({forward}`TauCeti.GLSymplectic.isAdjointPair_adjointAction`).

Over an ordered field the _Cartan metric_ $`-\kappa(X, \theta Y)` is positive definite
({name}`LieAlgebra.Symplectic.killingForm_cartanInvolution_self_neg`), so $`\operatorname{Ad}(A)` is
orthogonal for it exactly when $`\operatorname{Ad}(A^T A) = 1`. Then $`A^T A = c \cdot 1` with
$`c^2 = 1`, and $`c \ge 0` because the diagonal entries of $`A^T A` are sums of squares, so
$`A^T A = 1`. Hence $`\operatorname{Ad}(A)` is orthogonal for the Cartan metric exactly when $`A` is
an orthogonal matrix
({forward}`TauCeti.GLSymplectic.forall_killingForm_adjointAction_cartanInvolution_adjointAction_eq_iff`).

Over $`\mathbb{R}`, the orthogonal symplectic matrices form the realified unitary group $`U(n)`
({name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Unitary")}`TauCeti.GLSymplectic.inf_unitarySubgroup`),
a maximal compact subgroup of $`\operatorname{Sp}(2n, \mathbb{R})`
({name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.MaximalCompact")}`TauCeti.GLSymplectic.maximal_isCompact_unitarySubgroup`).
So the elements of $`\operatorname{Ad}(\operatorname{Sp}(2n, \mathbb{R}))` that are orthogonal for
the Cartan metric are exactly those of $`\operatorname{Ad}(U(n))`
({forward}`TauCeti.GLSymplectic.adjointAction_mem_map_GLOrthogonal_subgroupOf_iff`). Over every
commutative ring the kernel $`\{c \cdot 1 \mid c^2 = 1\}` of $`\operatorname{Ad}` consists of
orthogonal matrices, so
$`\operatorname{Ad}^{-1}(\operatorname{Ad}(\operatorname{Sp} \cap O)) = \operatorname{Sp} \cap O`
({forward}`TauCeti.GLSymplectic.comap_map_adjointAction_GLOrthogonal_subgroupOf`); over
$`\mathbb{R}` this is $`\operatorname{Ad}^{-1}(\operatorname{Ad}(U(n))) = U(n)`.

## Main definitions

* {forward}`TauCeti.GLSymplectic.adjointAction`: the adjoint action
  $`\operatorname{Ad}(A) X = A X A^{-1}` of the symplectic group on its Lie algebra.

## Main results

* {forward}`TauCeti.GLSymplectic.mem_ker_adjointAction_iff`: the kernel of $`\operatorname{Ad}`
  consists of the scalar matrices $`c \cdot 1` with $`c^2 = 1`;
  {forward}`TauCeti.GLSymplectic.mem_ker_adjointAction_iff_eq_one_or_eq_neg_one`: over a ring
  without zero divisors it is $`\{\pm 1\}`.
* {forward}`TauCeti.GLSymplectic.comap_map_adjointAction_GLOrthogonal_subgroupOf`:
  $`\operatorname{Ad}^{-1}(\operatorname{Ad}(\operatorname{Sp}(2n, R) \cap O(2n))) = \operatorname{Sp}(2n, R) \cap O(2n)`.
* {forward}`TauCeti.GLSymplectic.adjointAction_cartanInvolution_apply`:
  $`\operatorname{Ad}(\theta A)(\theta X) = \theta(\operatorname{Ad}(A) X)`.
* {forward}`TauCeti.GLSymplectic.mul_transpose_eq_adjointAction_J_mul`:
  $`A A^T = \operatorname{Ad}(A)(J) J^T` for the standard alternating matrix $`J \in sp l R`.
* {forward}`TauCeti.GLSymplectic.isAdjointPair_adjointAction`: over a field, the adjoint of
  $`\operatorname{Ad}(A)` for the Cartan metric $`-\kappa(X, \theta Y)` is
  $`\operatorname{Ad}(A^T)`, where $`A^T = (\theta A)^{-1}`.
* {forward}`TauCeti.GLSymplectic.killingForm_adjointAction_cartanInvolution_adjointAction`: the
  pulled-back form
  $`\kappa(\operatorname{Ad}(A) X, \theta(\operatorname{Ad}(A) Y)) = \kappa(X, \theta(\operatorname{Ad}(A^T A) Y))`.
* {forward}`TauCeti.GLSymplectic.forall_killingForm_adjointAction_cartanInvolution_adjointAction_eq_iff`:
  $`\operatorname{Ad}(A)` is orthogonal for the Cartan metric exactly when $`A` is orthogonal.
* {forward}`TauCeti.GLSymplectic.adjointAction_mem_map_GLOrthogonal_subgroupOf_iff`: the elements of
  $`\operatorname{Ad}(\operatorname{Sp}(2n, K))` orthogonal for the Cartan metric are the adjoint
  actions of the orthogonal symplectic matrices.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter VI, Sections 1 and 2 (the Cartan metric and the compact subgroup
  $`K` of the adjoint group).
* B. C. Hall, _Lie Groups, Lie Algebras, and Representations_, second edition, Graduate Texts in
  Mathematics 222, Springer, 2015, Sections 1.2 and 3.7.
-/

public section

open Matrix LieAlgebra.Symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l : Type*} [Fintype l] [DecidableEq l]

namespace TauCeti.GLSymplectic

section CommRing

variable {R : Type*} [CommRing R]

/-- The conjugation $`X \mapsto A X A^{-1}` of {lean}`sp l R` by a symplectic matrix, as a Lie
automorphism: Mathlib's {name}`skewAdjointMatricesLieSubalgebraEquiv` for $`P = A^{-1}`, using
$`(A^{-1})^T J A^{-1} = J`. Here {lean}`sp l R` is by definition
{lean}`skewAdjointMatricesLieSubalgebra (J l R)`. -/
private def adjointAux (A : GLSymplectic l R) : sp l R ≃ₗ⁅R⁆ sp l R :=
  (skewAdjointMatricesLieSubalgebraEquiv (J l R)
    (((A⁻¹ : GLSymplectic l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)
    (Units.invertible _)).trans
    (LieEquiv.ofEq _ _ (by rw [mem_iff'.mp (A⁻¹).property, sp]))

/-- The matrix of {lean}`adjointAux A X` is $`A X A^{-1}`. -/
private theorem coe_adjointAux_apply (A : GLSymplectic l R) (X : sp l R) :
    (adjointAux A X : Matrix (l ⊕ l) (l ⊕ l) R) =
      ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * X *
        ((A⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) := by
  -- By definition, `adjointAux A X` is `(A⁻¹)⁻¹ X A⁻¹` as a matrix.
  refine (skewAdjointMatricesLieSubalgebraEquiv_apply (J l R) _ (Units.invertible _) X).trans ?_
  simp [coe_units_inv]

variable (l R) in
/-- *The adjoint action* $`\operatorname{Ad}(A) X = A X A^{-1}` of the symplectic group on its Lie
algebra {lean}`sp l R`. Each $`\operatorname{Ad}(A)` is a Lie automorphism
({forward}`TauCeti.GLSymplectic.adjointAction_lie`). -/
def adjointAction : GLSymplectic l R →* (sp l R ≃ₗ[R] sp l R) where
  toFun A := (adjointAux A).toLinearEquiv
  map_one' := by ext X : 2; simp [coe_adjointAux_apply]
  map_mul' A B := by
    ext X : 2
    simp [coe_adjointAux_apply, Matrix.mul_assoc]

/-- The matrix of $`\operatorname{Ad}(A) X` is $`A X A^{-1}`. -/
@[simp]
theorem coe_adjointAction_apply (A : GLSymplectic l R) (X : sp l R) :
    (adjointAction l R A X : Matrix (l ⊕ l) (l ⊕ l) R) =
      ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * X *
        ((A⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) :=
  coe_adjointAux_apply A X

/-- Each $`\operatorname{Ad}(A)` preserves the Lie bracket. -/
@[simp]
theorem adjointAction_lie (A : GLSymplectic l R) (X Y : sp l R) :
    adjointAction l R A ⁅X, Y⁆ = ⁅adjointAction l R A X, adjointAction l R A Y⁆ :=
  (adjointAux A).map_lie X Y

/-- $`\operatorname{Ad}` intertwines the Cartan involutions of the group and of the Lie algebra:
$`\theta(\operatorname{Ad}(A) X) = \operatorname{Ad}(\theta A)(\theta X)`, where
$`\theta A = (A^T)^{-1}` and $`\theta X = -X^T`. -/
theorem adjointAction_cartanInvolution_apply (A : GLSymplectic l R) (X : sp l R) :
    adjointAction l R (GLSymplectic.cartanInvolution A)
        (LieAlgebra.Symplectic.cartanInvolution l R X) =
      LieAlgebra.Symplectic.cartanInvolution l R (adjointAction l R A X) := by
  ext1
  simp only [coe_adjointAction_apply, LieAlgebra.Symplectic.coe_cartanInvolution,
    coe_cartanInvolution_inv]
  simp only [coe_cartanInvolution, Matrix.GeneralLinearGroup.coe_inverseTranspose, transpose_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- $`A A^T = \operatorname{Ad}(A)(J) J^T` for a symplectic matrix {lean}`A`, where $`J \in sp l R`
is the standard alternating matrix: $`A J A^{-1} J^T = A J (-J A^T J)(-J) = A A^T`. -/
theorem mul_transpose_eq_adjointAction_J_mul (A : GLSymplectic l R) :
    ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * ((A : GL (l ⊕ l) R) : Matrix _ _ R)ᵀ =
      (adjointAction l R A ⟨J l R, J_mem_sp⟩ : Matrix (l ⊕ l) (l ⊕ l) R) * (J l R)ᵀ := by
  rw [coe_adjointAction_apply, coe_units_inv,
    SymplecticGroup.inv_eq_symplectic_inv _ (mem_iff_mem_symplecticGroup.mp A.property)]
  simp [J_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (J l R) (J l R), J_squared]

/-- *The kernel of the adjoint action* consists of the scalar matrices $`c \cdot 1` with
$`c^2 = 1`. -/
theorem mem_ker_adjointAction_iff (A : GLSymplectic l R) :
    A ∈ (adjointAction l R).ker ↔
      ∃ c : R, ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) = scalar (l ⊕ l) c ∧
        c ^ 2 = 1 := by
  constructor
  · intro hA
    obtain ⟨c, hc⟩ :=
      Matrix.mem_range_scalar_of_commute_sp ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)
      fun X hX ↦ by
        have h := congrArg (fun e : sp l R ≃ₗ[R] sp l R ↦
          ((e ⟨X, hX⟩ : sp l R) : Matrix (l ⊕ l) (l ⊕ l) R)) hA
        simp only [coe_adjointAction_apply, one_apply_eq_self] at h
        calc ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * X
            = ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) * X *
                (((A⁻¹ : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) *
                  ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R)) := by
              rw [(A : GL (l ⊕ l) R).inv_mul, Matrix.mul_one]
          _ = X * ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) := by
              rw [← Matrix.mul_assoc, h]
    cases isEmpty_or_nonempty l with
    | inl _ => exact ⟨1, by ext a; exact isEmptyElim a, one_pow 2⟩
    | inr _ =>
      refine ⟨c, hc.symm,
        (Matrix.smul_one_mul_mul_transpose_eq_self_iff (isUnit_J l R).isRegular.left).1 ?_⟩
      simpa only [← hc, scalar_apply, smul_one_eq_diagonal] using mem_iff.mp A.property
  · rintro ⟨c, hc, -⟩
    ext X : 2
    simp only [coe_adjointAction_apply, hc, one_apply_eq_self]
    rw [(scalar_commute c (fun r ↦ Commute.all c r) (X : Matrix (l ⊕ l) (l ⊕ l) R)).eq,
      Matrix.mul_assoc, ← hc, Units.mul_inv, Matrix.mul_one]

/-- Over a ring without zero divisors, the kernel of the adjoint action is the central subgroup
$`\{\pm 1\}`. -/
theorem mem_ker_adjointAction_iff_eq_one_or_eq_neg_one [NoZeroDivisors R]
    (A : GLSymplectic l R) :
    A ∈ (adjointAction l R).ker ↔
      ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) = 1 ∨
        ((A : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) = -1 := by
  rw [mem_ker_adjointAction_iff]
  constructor
  · rintro ⟨c, hc, hc2⟩
    rcases mul_self_eq_one_iff.mp (show c * c = 1 by rwa [← sq]) with rfl | rfl
    · exact .inl (by rw [hc, map_one])
    · exact .inr (by rw [hc, map_neg, map_one])
  · rintro (h | h)
    · exact ⟨1, by rw [h, map_one], one_pow 2⟩
    · exact ⟨-1, by rw [h, map_neg, map_one], by norm_num⟩

/-- The kernel of the adjoint action consists of orthogonal matrices. -/
theorem ker_adjointAction_le_GLOrthogonal_subgroupOf :
    (adjointAction l R).ker ≤ (GLOrthogonal (l ⊕ l) R).subgroupOf (GLSymplectic l R) := by
  intro A hA
  obtain ⟨c, hc, hc2⟩ := (mem_ker_adjointAction_iff A).mp hA
  have hcc : c * c = 1 := by rwa [← sq]
  rw [Subgroup.mem_subgroupOf, GLOrthogonal.mem_iff, hc]
  simp only [scalar_apply, diagonal_transpose, diagonal_mul_diagonal, hcc, diagonal_one]

/-- *$`\operatorname{Ad}^{-1}(\operatorname{Ad}(U(n))) = U(n)`*: an element of the symplectic group
whose adjoint action is that of an orthogonal symplectic matrix is itself orthogonal. Over
$`\mathbb{R}` the orthogonal symplectic matrices are the realified unitary group $`U(n)`. -/
theorem comap_map_adjointAction_GLOrthogonal_subgroupOf :
    (((GLOrthogonal (l ⊕ l) R).subgroupOf (GLSymplectic l R)).map (adjointAction l R)).comap
        (adjointAction l R) =
      (GLOrthogonal (l ⊕ l) R).subgroupOf (GLSymplectic l R) := by
  rw [Subgroup.comap_map_eq, sup_eq_left]
  exact ker_adjointAction_le_GLOrthogonal_subgroupOf

/-- *The Cartan metric pulled back by the adjoint action.* For {lean}`A` in the symplectic group,
$`\kappa(\operatorname{Ad}(A) X, \theta(\operatorname{Ad}(A) Y)) = \kappa(X, \theta(\operatorname{Ad}(A^T A) Y))`,
where $`\kappa` is the Killing form of {lean}`sp l R`, $`\theta` is its Cartan involution and
$`A^T A = (\theta A)^{-1} A`. This follows from the invariance of $`\kappa` under the Lie
automorphism $`\operatorname{Ad}(A)`. -/
theorem killingForm_adjointAction_cartanInvolution_adjointAction (A : GLSymplectic l R)
    (X Y : sp l R) :
    killingForm R (sp l R) (adjointAction l R A X)
        (LieAlgebra.Symplectic.cartanInvolution l R (adjointAction l R A Y)) =
      killingForm R (sp l R) X (LieAlgebra.Symplectic.cartanInvolution l R
        (adjointAction l R ((GLSymplectic.cartanInvolution A)⁻¹ * A) Y)) := by
  -- `θ (Ad(A) Y) = Ad(θ A) (θ Y) = Ad(A) (Ad(A⁻¹ θ A) (θ Y)) = Ad(A) (θ (Ad((θ A)⁻¹ A) Y))`.
  rw [← adjointAction_cartanInvolution_apply, ← adjointAction_cartanInvolution_apply, map_mul,
    map_inv, cartanInvolution_cartanInvolution]
  conv_lhs => rw [← mul_inv_cancel_left A (GLSymplectic.cartanInvolution A), map_mul,
    mul_apply_eq_comp]
  exact LieAlgebra.killingForm_of_equiv_apply (adjointAux A) X _

end CommRing

section Field

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- *The Cartan-adjoint of $`\operatorname{Ad}(A)` is $`\operatorname{Ad}(A^T)`*, where
$`A^T = (\theta A)^{-1}`:
$`\langle \operatorname{Ad}(A) X, Y \rangle = \langle X, \operatorname{Ad}(A^T) Y \rangle` for the
Cartan metric $`\langle X, Y \rangle = -\kappa(X, \theta Y)`, which is
$`(2n + 2) \operatorname{trace}(X Y^T)`
({name}`LieAlgebra.Symplectic.twistedKillingForm_cartanInvolution_apply`).
-/
theorem isAdjointPair_adjointAction (A : GLSymplectic l K) :
    LinearMap.IsAdjointPair (LieAlgebra.Symplectic.cartanInvolution l K).twistedKillingForm
      (LieAlgebra.Symplectic.cartanInvolution l K).twistedKillingForm
      (adjointAction l K A) (adjointAction l K (GLSymplectic.cartanInvolution A)⁻¹) := by
  intro X Y
  rw [twistedKillingForm_cartanInvolution_apply, twistedKillingForm_cartanInvolution_apply,
    coe_adjointAction_apply, coe_adjointAction_apply, Subgroup.coe_inv, inv_inv,
    coe_cartanInvolution_inv, GLSymplectic.coe_cartanInvolution,
    Matrix.GeneralLinearGroup.coe_inverseTranspose]
  -- `trace (A X A⁻¹ Yᵀ) = trace (X (Aᵀ Y A⁻ᵀ)ᵀ)` by cyclicity of the trace.
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Field

section OrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over an ordered field, $`\operatorname{Ad}(A^T A)` is the identity exactly when {lean}`A` is
orthogonal. Indeed $`A^T A` is then a scalar $`c` with $`c^2 = 1` whose diagonal entries are sums of
squares. -/
theorem cartanInvolution_inv_mul_mem_ker_adjointAction_iff (A : GLSymplectic l K) :
    (GLSymplectic.cartanInvolution A)⁻¹ * A ∈ (adjointAction l K).ker ↔
      (A : GL (l ⊕ l) K) ∈ GLOrthogonal (l ⊕ l) K := by
  constructor
  · intro h
    obtain ⟨c, hc, hc2⟩ := (mem_ker_adjointAction_iff _).mp h
    rw [coe_cartanInvolution_inv_mul] at hc
    rw [GLOrthogonal.mem_iff, hc]
    cases isEmpty_or_nonempty l with
    | inl _ => ext i; exact isEmptyElim i
    | inr h =>
      obtain ⟨i⟩ := h
      have hc0 : 0 ≤ c := by
        have := congrArg (fun M : Matrix (l ⊕ l) (l ⊕ l) K ↦ M (Sum.inl i) (Sum.inl i)) hc
        simp only [scalar_apply, diagonal_apply_eq, Matrix.mul_apply, transpose_apply] at this
        rw [← this]
        exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      rcases mul_self_eq_one_iff.mp (show c * c = 1 by rwa [← sq]) with rfl | rfl
      · rw [map_one]
      · exact absurd hc0 (by norm_num)
  · intro hA
    have hθ : GLSymplectic.cartanInvolution A = A := by
      rw [GLSymplectic.cartanInvolution_eq_self_iff, mem_orthogonalGroup_iff']
      exact GLOrthogonal.mem_iff.mp hA
    rw [hθ, inv_mul_cancel]
    exact one_mem _

/-- *The adjoint action is orthogonal for the Cartan metric exactly on orthogonal matrices.* For
{lean}`A` in the symplectic group over an ordered field, $`\operatorname{Ad}(A)` preserves the
Cartan metric $`(X, Y) \mapsto -\kappa(X, \theta Y)` of {lean}`sp l K`, built from the Killing form
$`\kappa` and the Cartan involution $`\theta X = -X^T`, exactly when {lean}`A` is an orthogonal
matrix. -/
theorem forall_killingForm_adjointAction_cartanInvolution_adjointAction_eq_iff
    (A : GLSymplectic l K) :
    (∀ X Y : sp l K, killingForm K (sp l K) (adjointAction l K A X)
        (LieAlgebra.Symplectic.cartanInvolution l K (adjointAction l K A Y)) =
          killingForm K (sp l K) X (LieAlgebra.Symplectic.cartanInvolution l K Y)) ↔
      (A : GL (l ⊕ l) K) ∈ GLOrthogonal (l ⊕ l) K := by
  simp only [killingForm_adjointAction_cartanInvolution_adjointAction]
  rw [← cartanInvolution_inv_mul_mem_ker_adjointAction_iff, MonoidHom.mem_ker]
  set e := adjointAction l K ((GLSymplectic.cartanInvolution A)⁻¹ * A)
  constructor
  · -- If `e` preserves the metric, `e Y - Y` is orthogonal to `sp l K`, so it vanishes.
    intro h
    refine LinearEquiv.ext fun Y ↦ ?_
    rw [one_apply_eq_self]
    by_contra hne
    refine (killingForm_cartanInvolution_self_neg (sub_ne_zero.mpr hne)).ne ?_
    rw [map_sub (LieAlgebra.Symplectic.cartanInvolution l K),
      map_sub (killingForm K (sp l K) (e Y - Y)), h, sub_self]
  · intro h X Y
    rw [h, one_apply_eq_self]

/-- *The compact part of the adjoint group.* For {lean}`A` in the symplectic group over an ordered
field, $`\operatorname{Ad}(A)` is orthogonal for the Cartan metric $`-\kappa(X, \theta Y)` exactly
when it is the adjoint action of an orthogonal symplectic matrix. Over $`\mathbb{R}` these are the
adjoint actions of the realified unitary group $`U(n)`. -/
theorem adjointAction_mem_map_GLOrthogonal_subgroupOf_iff (A : GLSymplectic l K) :
    adjointAction l K A ∈
        ((GLOrthogonal (l ⊕ l) K).subgroupOf (GLSymplectic l K)).map (adjointAction l K) ↔
      ∀ X Y : sp l K, killingForm K (sp l K) (adjointAction l K A X)
        (LieAlgebra.Symplectic.cartanInvolution l K (adjointAction l K A Y)) =
          killingForm K (sp l K) X (LieAlgebra.Symplectic.cartanInvolution l K Y) := by
  rw [forall_killingForm_adjointAction_cartanInvolution_adjointAction_eq_iff, ← Subgroup.mem_comap,
    comap_map_adjointAction_GLOrthogonal_subgroupOf, Subgroup.mem_subgroupOf]

end OrderedField

end TauCeti.GLSymplectic
