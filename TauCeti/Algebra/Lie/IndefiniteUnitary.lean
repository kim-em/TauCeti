/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import TauCeti.Algebra.Lie.Orthogonal.Basic
public import TauCeti.Algebra.Lie.Unitary.Form
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.Complex
import TauCeti.Algebra.Lie.GeneralLinear.Killing
import TauCeti.Algebra.Lie.Killing.Subalgebra
import TauCeti.LinearAlgebra.Trace.Complex
import TauCeti.LinearAlgebra.Trace.RestrictScalars
import scripts.DocRoles

set_option doc.verso true

/-!
# The indefinite unitary Lie algebras $`\mathfrak{u}(p, q)` and $`\mathfrak{su}(p, q)`

Let $`J = \operatorname{diag}(1, \ldots, 1, -1, \ldots, -1)`, that is
{name}`LieAlgebra.Orthogonal.indefiniteDiagonal` for $`p`, $`q` and $`\mathbb{C}`, the Gram matrix
of the Hermitian form of signature $`(p, q)` preserved by the indefinite unitary group
$`\operatorname{indefiniteUnitaryGroup}(p, q, \mathbb{C})`. Its Lie algebra is the real Lie algebra
$`\mathfrak{u}(p, q)` of the complex matrices $`X` with $`X^\mathsf{H} J + J X = 0`
({forward}`TauCeti.indefiniteUnitaryLieAlgebra` for $`p` and $`q`), and $`\mathfrak{su}(p, q)` is
its subalgebra of trace-free matrices ({forward}`TauCeti.specialIndefiniteUnitaryLieAlgebra` for
$`p` and $`q`). Both are real, not complex, Lie subalgebras of $`\mathfrak{gl}_n(\mathbb{C})`,
$`n = p + q`; for $`q` empty, $`\mathfrak{u}(p, q)` is the unitary Lie algebra $`\mathfrak{u}(n)`
of skew-Hermitian matrices.

The Killing form of $`\mathfrak{u}(p, q)` is the real part of the Killing form of
$`\mathfrak{gl}_n(\mathbb{C})`:

$`\kappa(X, Y) = \operatorname{Re}(2 n \operatorname{trace}(X Y) - 2 \operatorname{trace}(X) \operatorname{trace}(Y))`.

The map $`\sigma(Z) = J Z^\mathsf{H} J` is a conjugate-linear involution of
$`\mathfrak{gl}_n(\mathbb{C})` acting as $`-1` on $`\mathfrak{u}(p, q)`, so $`P Z = Z - \sigma Z`
maps $`\mathfrak{gl}_n(\mathbb{C})` onto $`\mathfrak{u}(p, q)` and acts on it as multiplication by
two. For $`X, Y \in \mathfrak{u}(p, q)` the operator $`L = ad X \circ ad Y` of
$`\mathfrak{gl}_n(\mathbb{C})` preserves $`\mathfrak{u}(p, q)`, so cycling the trace, twice the real
trace of $`ad X \circ ad Y` on $`\mathfrak{u}(p, q)` is the real trace of $`L` minus that of
$`\sigma \circ L`. The first is twice the real part of the complex trace of the complex-linear map
$`L` ({name}`LinearMap.trace_restrictScalars`), which is the Killing form of
$`\mathfrak{gl}_n(\mathbb{C})` ({name}`Matrix.killingForm_apply`). The second vanishes, since
$`\sigma \circ L` anticommutes with multiplication by $`i`
({name}`LinearMap.trace_eq_zero_of_map_I_smul_eq_neg`). This follows the computation of
{name (scope := "TauCeti.Algebra.Lie.Symplectic.Killing")}`LieAlgebra.Symplectic.killingForm_apply`
in {module -checked}`TauCeti.Algebra.Lie.Symplectic.Killing`.

Brackets in $`\mathfrak{u}(p, q)` are trace-free
({forward}`TauCeti.lie_mem_specialIndefiniteUnitaryLieAlgebra`), so the Killing form of
$`\mathfrak{su}(p, q)` is the restriction of that of $`\mathfrak{u}(p, q)`
({name}`LieSubalgebra.killingForm_inclusion_eq`):

$`\kappa(X, Y) = 2 n \operatorname{Re} \operatorname{trace}(X Y)`.

$`\mathfrak{u}(p, q)` and $`\mathfrak{su}(p, q)` are closed under conjugate transpose, and
$`\operatorname{Re} \operatorname{trace}(X^\mathsf{H} X)` is the sum of the squares of the absolute
values of the entries of $`X`. So the Killing form of $`\mathfrak{su}(p, q)` is nondegenerate, and
$`\mathfrak{su}(p, q)` is semisimple.

## Main definitions

* {forward}`TauCeti.indefiniteUnitaryLieAlgebra` for $`p` and $`q`: the real Lie algebra
  $`\mathfrak{u}(p, q)`.
* {forward}`TauCeti.specialIndefiniteUnitaryLieAlgebra` for $`p` and $`q`: the real Lie algebra
  $`\mathfrak{su}(p, q)`.

## Main results

* {forward}`TauCeti.killingForm_indefiniteUnitaryLieAlgebra_apply`: the Killing form of
  $`\mathfrak{u}(p, q)`.
* {forward}`TauCeti.killingForm_specialIndefiniteUnitaryLieAlgebra_apply`: the Killing form of
  $`\mathfrak{su}(p, q)`.
* {forward}`TauCeti.isKilling_specialIndefiniteUnitaryLieAlgebra`: the Killing form of
  $`\mathfrak{su}(p, q)` is nondegenerate; in particular $`\mathfrak{su}(p, q)` is semisimple
  ({forward}`TauCeti.isSemisimple_specialIndefiniteUnitaryLieAlgebra`).

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, second edition, Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter I (the real forms $`\mathfrak{u}(p, q)` and $`\mathfrak{su}(p, q)` and
  the Killing forms of the classical Lie algebras).
-/

public section

open LieAlgebra LieAlgebra.Orthogonal Matrix
open scoped ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable (p q : Type*) [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- The *indefinite unitary Lie algebra* $`\mathfrak{u}(p, q)`: the real Lie subalgebra of the
complex matrices $`X` with $`X^\mathsf{H} J = -(J X)`, for
$`J = \operatorname{diag}(1, \ldots, 1, -1, \ldots, -1)` the Gram matrix of the Hermitian form of
signature $`(p, q)`, that is, {name}`Matrix.unitaryLieAlgebraOf` of $`J`. It is the Lie algebra of
the indefinite unitary group $`\operatorname{indefiniteUnitaryGroup}(p, q, \mathbb{C})`. -/
def indefiniteUnitaryLieAlgebra : LieSubalgebra ℝ (Matrix (p ⊕ q) (p ⊕ q) ℂ) :=
  unitaryLieAlgebraOf (indefiniteDiagonal p q ℂ)

/-- $`\mathfrak{u}(p, q)` is the unitary Lie algebra
{lean}`Matrix.unitaryLieAlgebraOf (indefiniteDiagonal p q ℂ)` of the indefinite diagonal matrix
{name}`J`, so the general $`\mathfrak{u}(J)` API applies to it. -/
theorem indefiniteUnitaryLieAlgebra_def :
    indefiniteUnitaryLieAlgebra p q = unitaryLieAlgebraOf (indefiniteDiagonal p q ℂ) :=
  (rfl)

variable {p q}

/-- Membership in $`\mathfrak{u}(p, q)` as the equation $`X^\mathsf{H} J = -(J X)`. -/
@[simp]
theorem mem_indefiniteUnitaryLieAlgebra_iff {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    X ∈ indefiniteUnitaryLieAlgebra p q ↔
      Xᴴ * indefiniteDiagonal p q ℂ = -(indefiniteDiagonal p q ℂ * X) :=
  mem_unitaryLieAlgebraOf_iff

/-- Membership in $`\mathfrak{u}(p, q)` as the equation $`J X^\mathsf{H} J = -X`. -/
theorem mem_indefiniteUnitaryLieAlgebra_iff' {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    X ∈ indefiniteUnitaryLieAlgebra p q ↔
      indefiniteDiagonal p q ℂ * Xᴴ * indefiniteDiagonal p q ℂ = -X :=
  mem_unitaryLieAlgebraOf_iff' indefiniteDiagonal_mul_indefiniteDiagonal

/-- Membership in $`\mathfrak{u}(p, q)`, entrywise:
$`\operatorname{conj}(X_{b, a}, J_b) = -(J_a(X_{a, b}))`. -/
theorem mem_indefiniteUnitaryLieAlgebra_iff_forall {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    X ∈ indefiniteUnitaryLieAlgebra p q ↔
      ∀ a b, star (X b a) * indefiniteDiagonal p q ℂ b b =
        -(indefiniteDiagonal p q ℂ a a * X a b) := by
  rw [mem_indefiniteUnitaryLieAlgebra_iff, ← Matrix.ext_iff]
  simp [indefiniteDiagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- $`\mathfrak{u}(p, q)` is closed under conjugate transpose. -/
theorem conjTranspose_mem_indefiniteUnitaryLieAlgebra {X : Matrix (p ⊕ q) (p ⊕ q) ℂ}
    (hX : X ∈ indefiniteUnitaryLieAlgebra p q) : Xᴴ ∈ indefiniteUnitaryLieAlgebra p q := by
  have h := congrArg (· * indefiniteDiagonal p q ℂ) (mem_indefiniteUnitaryLieAlgebra_iff.mp hX)
  simp only [Matrix.mul_assoc, indefiniteDiagonal_mul_indefiniteDiagonal, Matrix.mul_one,
    Matrix.neg_mul] at h
  rw [mem_indefiniteUnitaryLieAlgebra_iff', conjTranspose_conjTranspose, h, neg_neg,
    Matrix.mul_assoc]

variable (p q) in
/-- The *special indefinite unitary Lie algebra* $`\mathfrak{su}(p, q)`: the trace-free matrices of
$`\mathfrak{u}(p, q)`. -/
def specialIndefiniteUnitaryLieAlgebra : LieSubalgebra ℝ (Matrix (p ⊕ q) (p ⊕ q) ℂ) where
  carrier := {X | X ∈ indefiniteUnitaryLieAlgebra p q ∧ X.trace = 0}
  add_mem' hX hY := ⟨add_mem hX.1 hY.1, by rw [trace_add, hX.2, hY.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, trace_zero _ _⟩
  smul_mem' r _ hX := ⟨SMulMemClass.smul_mem r hX.1, by rw [trace_smul, hX.2, smul_zero]⟩
  lie_mem' hX hY := ⟨LieSubalgebra.lie_mem _ hX.1 hY.1, matrix_trace_commutator_zero _ _ _ _⟩

/-- Membership in $`\mathfrak{su}(p, q)`: membership in $`\mathfrak{u}(p, q)` and trace zero. -/
@[simp]
theorem mem_specialIndefiniteUnitaryLieAlgebra_iff {X : Matrix (p ⊕ q) (p ⊕ q) ℂ} :
    X ∈ specialIndefiniteUnitaryLieAlgebra p q ↔
      X ∈ indefiniteUnitaryLieAlgebra p q ∧ X.trace = 0 :=
  Iff.rfl

/-- Brackets in $`\mathfrak{u}(p, q)` lie in $`\mathfrak{su}(p, q)`. -/
theorem lie_mem_specialIndefiniteUnitaryLieAlgebra {X Y : Matrix (p ⊕ q) (p ⊕ q) ℂ}
    (hX : X ∈ indefiniteUnitaryLieAlgebra p q) (hY : Y ∈ indefiniteUnitaryLieAlgebra p q) :
    ⁅X, Y⁆ ∈ specialIndefiniteUnitaryLieAlgebra p q :=
  ⟨LieSubalgebra.lie_mem _ hX hY, matrix_trace_commutator_zero _ _ X Y⟩

/-- $`\mathfrak{su}(p, q)` is contained in $`\mathfrak{u}(p, q)`. -/
theorem specialIndefiniteUnitaryLieAlgebra_le :
    specialIndefiniteUnitaryLieAlgebra p q ≤ indefiniteUnitaryLieAlgebra p q :=
  fun _ hX ↦ hX.1

/-- $`\mathfrak{su}(p, q)` is closed under conjugate transpose. -/
theorem conjTranspose_mem_specialIndefiniteUnitaryLieAlgebra {X : Matrix (p ⊕ q) (p ⊕ q) ℂ}
    (hX : X ∈ specialIndefiniteUnitaryLieAlgebra p q) :
    Xᴴ ∈ specialIndefiniteUnitaryLieAlgebra p q :=
  ⟨conjTranspose_mem_indefiniteUnitaryLieAlgebra hX.1, by rw [trace_conjTranspose, hX.2, star_zero]⟩

/-! ### The Killing forms -/

/-- $`\mathfrak{u}(p, q)` is finite-dimensional over $`\mathbb{R}`. -/
instance instModuleFiniteIndefiniteUnitaryLieAlgebra :
    Module.Finite ℝ (indefiniteUnitaryLieAlgebra p q) :=
  Module.Finite.of_injective (indefiniteUnitaryLieAlgebra p q).toSubmodule.subtype
    Subtype.val_injective

/-- $`\mathfrak{su}(p, q)` is finite-dimensional over $`\mathbb{R}`. -/
instance instModuleFiniteSpecialIndefiniteUnitaryLieAlgebra :
    Module.Finite ℝ (specialIndefiniteUnitaryLieAlgebra p q) :=
  Module.Finite.of_injective (specialIndefiniteUnitaryLieAlgebra p q).toSubmodule.subtype
    Subtype.val_injective

/-- The conjugate-linear map $`Z \mapsto J Z^\mathsf{H} J` of the complex matrices, as a real-linear
map. -/
private def sigma : Matrix (p ⊕ q) (p ⊕ q) ℂ →ₗ[ℝ] Matrix (p ⊕ q) (p ⊕ q) ℂ where
  toFun Z := indefiniteDiagonal p q ℂ * Zᴴ * indefiniteDiagonal p q ℂ
  map_add' Z W := by rw [conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' r Z := by
    rw [conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

private theorem sigma_apply (Z : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    sigma Z = indefiniteDiagonal p q ℂ * Zᴴ * indefiniteDiagonal p q ℂ :=
  rfl

private theorem sub_sigma_mem (Z : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    Z - sigma Z ∈ indefiniteUnitaryLieAlgebra p q := by
  simp only [mem_indefiniteUnitaryLieAlgebra_iff, sigma_apply, conjTranspose_sub,
    conjTranspose_mul, conjTranspose_conjTranspose, isHermitian_indefiniteDiagonal.eq,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, indefiniteDiagonal_mul_indefiniteDiagonal,
    indefiniteDiagonal_mul_indefiniteDiagonal_mul, Matrix.mul_one, neg_sub]

private theorem sigma_I_smul (Z : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    sigma (Complex.I • Z) = -(Complex.I • sigma Z) := by
  rw [sigma_apply, sigma_apply, conjTranspose_smul, Complex.star_def, Complex.conj_I,
    Matrix.mul_smul, Matrix.smul_mul, neg_smul]

/-- The projection $`Z \mapsto Z - J Z^\mathsf{H} J` of the complex matrices onto
$`\mathfrak{u}(p, q)`, which is multiplication by two on $`\mathfrak{u}(p, q)`. -/
private def project : Matrix (p ⊕ q) (p ⊕ q) ℂ →ₗ[ℝ] indefiniteUnitaryLieAlgebra p q where
  toFun Z := ⟨Z - sigma Z, sub_sigma_mem Z⟩
  map_add' Z W := by ext1; simp only [map_add, AddMemClass.coe_add]; abel
  map_smul' r Z := by ext1; simp [smul_sub]

private theorem coe_project_apply (Z : Matrix (p ⊕ q) (p ⊕ q) ℂ) :
    (project Z : Matrix (p ⊕ q) (p ⊕ q) ℂ) = Z - sigma Z :=
  rfl

/-- Twice the Killing form of $`\mathfrak{u}(p, q)` is twice the real part of that of
$`\mathfrak{gl}_n(\mathbb{C})`. -/
private theorem two_mul_killingForm_indefiniteUnitaryLieAlgebra_apply
    (X Y : indefiniteUnitaryLieAlgebra p q) :
    2 * killingForm ℝ (indefiniteUnitaryLieAlgebra p q) X Y =
      2 * (killingForm ℂ (Matrix (p ⊕ q) (p ⊕ q) ℂ) X Y).re := by
  let ι := (indefiniteUnitaryLieAlgebra p q).incl.toLinearMap
  -- `ad X ∘ ad Y` on `𝔤𝔩_n(ℂ)`, a complex-linear map viewed as a real-linear one.
  let L := (ad ℂ (Matrix (p ⊕ q) (p ⊕ q) ℂ) X ∘ₗ ad ℂ _ Y).restrictScalars ℝ
  have h1 : project ∘ₗ L ∘ₗ ι =
      (2 : ℝ) • (ad ℝ (indefiniteUnitaryLieAlgebra p q) X ∘ₗ ad ℝ _ Y) := by
    ext1 W
    have hW : L W ∈ indefiniteUnitaryLieAlgebra p q :=
      LieSubalgebra.lie_mem _ X.property (LieSubalgebra.lie_mem _ Y.property W.property)
    have hσ : sigma (L W) = -L W := mem_indefiniteUnitaryLieAlgebra_iff'.mp hW
    apply Subtype.ext
    simp only [ι, LinearMap.comp_apply, coe_project_apply, LieHom.coe_toLinearMap,
      LieSubalgebra.coe_incl, hσ, sub_neg_eq_add]
    simp [L, two_smul]
  have h2 : ι ∘ₗ project = LinearMap.id - sigma := by
    ext1 Z
    simp [ι, coe_project_apply]
  -- `σ ∘ L` anticommutes with multiplication by `i`, so its real trace vanishes.
  have h3 : LinearMap.trace ℝ _ (sigma ∘ₗ L) = 0 :=
    LinearMap.trace_eq_zero_of_map_I_smul_eq_neg _ fun Z ↦ by
      simp only [L, LinearMap.comp_apply, LinearMap.restrictScalars_apply, map_smul,
        sigma_I_smul]
  have htrace : LinearMap.trace ℝ _ (project ∘ₗ L ∘ₗ ι) =
      LinearMap.trace ℝ _ L - LinearMap.trace ℝ _ (sigma ∘ₗ L) := by
    rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, h2,
      LinearMap.sub_comp, map_sub, LinearMap.id_comp]
  rw [h1, map_smul, smul_eq_mul, h3, sub_zero, LinearMap.trace_restrictScalars,
    Algebra.trace_complex_apply] at htrace
  rw [killingForm_apply_apply, killingForm_apply_apply]
  exact htrace

/-- *The Killing form of $`\mathfrak{u}(p, q)`* is the real part of that of
$`\mathfrak{gl}_n(\mathbb{C})`:
$`\kappa(X, Y) = \operatorname{Re}(2 n \operatorname{trace}(X Y) - 2 \operatorname{trace}(X) \operatorname{trace}(Y))`
for $`n = p + q`. -/
theorem killingForm_indefiniteUnitaryLieAlgebra_apply (X Y : indefiniteUnitaryLieAlgebra p q) :
    killingForm ℝ (indefiniteUnitaryLieAlgebra p q) X Y =
      (2 * Fintype.card (p ⊕ q) * ((X : Matrix (p ⊕ q) (p ⊕ q) ℂ) * Y).trace -
        2 * (X : Matrix (p ⊕ q) (p ⊕ q) ℂ).trace * (Y : Matrix (p ⊕ q) (p ⊕ q) ℂ).trace).re := by
  rw [← Matrix.killingForm_apply]
  exact mul_left_cancel₀ two_ne_zero (two_mul_killingForm_indefiniteUnitaryLieAlgebra_apply X Y)

/-- *The Killing form of $`\mathfrak{su}(p, q)`*:
$`\kappa(X, Y) = 2 n \operatorname{Re} \operatorname{trace}(X Y)` for $`n = p + q`. -/
theorem killingForm_specialIndefiniteUnitaryLieAlgebra_apply
    (X Y : specialIndefiniteUnitaryLieAlgebra p q) :
    killingForm ℝ (specialIndefiniteUnitaryLieAlgebra p q) X Y =
      2 * Fintype.card (p ⊕ q) * ((X : Matrix (p ⊕ q) (p ⊕ q) ℂ) * Y).trace.re := by
  rw [LieSubalgebra.killingForm_inclusion_eq specialIndefiniteUnitaryLieAlgebra_le
      (fun _ hx _ hy ↦ lie_mem_specialIndefiniteUnitaryLieAlgebra hx.1 hy),
    killingForm_indefiniteUnitaryLieAlgebra_apply]
  simp only [LieSubalgebra.coe_inclusion, X.property.2, mul_zero, zero_mul, sub_zero]
  norm_cast
  simp [Complex.mul_re]

/-- *The Killing form of $`\mathfrak{su}(p, q)` is nondegenerate.* For nonzero $`X`, the element
$`X^\mathsf{H}` pairs with it to $`2 n` times the sum of the squares of the absolute values of its
entries. -/
instance isKilling_specialIndefiniteUnitaryLieAlgebra :
    IsKilling ℝ (specialIndefiniteUnitaryLieAlgebra p q) := by
  refine ⟨(LieSubmodule.eq_bot_iff _).mpr fun X hX ↦ ?_⟩
  rw [LieIdeal.mem_killingCompl] at hX
  have h := hX ⟨_, conjTranspose_mem_specialIndefiniteUnitaryLieAlgebra X.property⟩
    (LieSubmodule.mem_top _)
  rw [killingForm_specialIndefiniteUnitaryLieAlgebra_apply] at h
  rcases mul_eq_zero.mp h with h | h
  · have : IsEmpty (p ⊕ q) := by
      rw [← Fintype.card_eq_zero_iff]
      exact_mod_cast (mul_eq_zero.mp h).resolve_left two_ne_zero
    exact Subtype.ext (Subsingleton.elim _ _)
  · have hre : ((X : Matrix (p ⊕ q) (p ⊕ q) ℂ)ᴴ * X).trace = 0 := by
      have h0 := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self
        (X : Matrix (p ⊕ q) (p ⊕ q) ℂ)).trace_nonneg
      exact Complex.ext (by simpa using h) (by simpa using h0.2.symm)
    exact Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.mp hre)

/-- *$`\mathfrak{su}(p, q)` is semisimple.* -/
instance isSemisimple_specialIndefiniteUnitaryLieAlgebra :
    IsSemisimple ℝ (specialIndefiniteUnitaryLieAlgebra p q) :=
  inferInstance

end TauCeti
