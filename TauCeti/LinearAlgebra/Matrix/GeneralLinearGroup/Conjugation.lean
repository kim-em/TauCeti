/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `GL`, its coercion to matrices, the scalar embedding, and the determinant occur in the
-- statements below.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
-- The conjugation action `ConjAct (GL n R)` on matrices occurs in a statement below.
public import Mathlib.GroupTheory.GroupAction.ConjAct
-- Non-public: `Matrix.GeneralLinearGroup.center_eq_range_scalar`, that the centre of `GL n R`
-- is the scalars, is used only in a proof.
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
-- Non-public: `isNilpotent_sum` is used only in a proof.
import Mathlib.RingTheory.Nilpotent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation invariants in the general linear group

This file records elementary invariants of conjugation in a general linear group that are useful
across the concrete subgroup and conjugacy-class computations, and the fact that conjugation by an
element of $`\operatorname{GL}(n, R)` determines that element up to a unit scalar. The latter is
what makes the conjugators of a family of inner automorphisms of $`M_n(R)` multiply up to scalars,
as in the construction of the Galois $`2`-cocycle of a split central simple algebra.

It also records that two square matrices lie in the same conjugation orbit of
$`\operatorname{GL}(n, R)` exactly when the linear maps of $`n \to R` they define are conjugate by a
linear automorphism, so that conjugacy of matrices can be decided on the linear maps, for instance
through Jordan-chain bases.

## Main results

* {forward}`Matrix.GeneralLinearGroup.det_sub_algebraMap_conj`: shifting a matrix by a scalar and
  taking its determinant is invariant under conjugation by $`\operatorname{GL}(n, R)`.
* {forward}`Matrix.GeneralLinearGroup.forall_conj_eq_iff_exists_scalar_mul_eq`: two elements of
  $`\operatorname{GL}(n, R)` induce the same conjugation of $`\operatorname{GL}(n, R)` exactly when
  they differ by a unit scalar.
* {forward}`Matrix.GeneralLinearGroup.conj_sub_mulVec_mulVec` expresses the action of
  $`g \cdot B \cdot g^{-1} - B` on $`g v` as the action of $`g \cdot B - B \cdot g` on $`v`.
* {forward}`Matrix.GeneralLinearGroup.inv_mulVec_mulVec_of_eq_mul_mul_inv`: if
  $`A = g \cdot B \cdot g^{-1}` then $`g^{-1} (A v) = B (g^{-1} v)`.
* {forward}`Matrix.GeneralLinearGroup.inv_mulVec_mulVec`,
  {forward}`Matrix.GeneralLinearGroup.mulVec_inv_mulVec`: $`g^{-1} (g v) = v` and
  $`g (g^{-1} v) = v`; {forward}`Matrix.GeneralLinearGroup.inv_mulVec_eq_of_mulVec_eq`: a vector
  fixed by $`g` is fixed by $`g^{-1}`.
* {forward}`Matrix.GeneralLinearGroup.coe_mul_coe_inv_mul_mul_coe_mul_coe_inv`:
  $`g (g^{-1} X h) h^{-1} = X` for a rectangular matrix $`X`.
* {forward}`Matrix.GeneralLinearGroup.vecMul_eq_iff_eq_vecMul_inv`: $`a g = y` exactly when
  $`a = y g^{-1}`.
* {forward}`Matrix.GeneralLinearGroup.dotProduct_conj_sub_one_mulVec`: conjugation by $`g` carries
  $`u (h - 1) v` to $`(u g) (h - 1) (g^{-1} v)`.
* {forward}`Matrix.GeneralLinearGroup.coe_mul_diagonal_single_mul_coe_inv_apply`: the entries of the
  conjugate $`g \cdot \operatorname{diagonal}(\operatorname{single}(t, 1)) \cdot g^{-1}` of a
  diagonal matrix unit.
* {forward}`Matrix.GeneralLinearGroup.not_forall_conj_diagonal_single_entries`: over a nontrivial
  commutative semiring, these conjugates are not all scalar on a pair of indices $`a`, $`b`.
* {forward}`Matrix.GeneralLinearGroup.scalar_injective`: for nonempty $`n`, the scalar embedding
  $`R^x \to \operatorname{GL} n R` is injective.
* {forward}`Matrix.GeneralLinearGroup.scalar_neg`: the scalar embedding commutes with negation.
* {forward}`Matrix.GeneralLinearGroup.isConj_iff_exists_linearEquiv_conj_sub_one`: invertible
  matrices $`u` and $`v` are conjugate exactly when the linear maps of $`u - 1` and $`v - 1` are
  conjugate.
* {forward}`Matrix.mem_orbit_conjAct_iff_exists_linearEquiv_conj`: matrices are conjugate under
  $`\operatorname{GL}(n, R)` exactly when their linear maps are conjugate by a linear automorphism
  of $`n \to R`.

## Attribution

{forward}`Matrix.GeneralLinearGroup.not_forall_conj_diagonal_single_entries` is adapted from
grh-lean (https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/Lib/GaloisRep/KillingPolynomials.lean][KillingPolynomials], declaration the source's lemma
on the conjugate entries of a subspace containing the diagonal matrices, from a subspace containing
the diagonal matrices to the diagonal matrix units themselves.

[KillingPolynomials]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/KillingPolynomials.lean
-/

public section

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- For nonempty {lean}`n`, the scalar embedding {lean}`Rˣ → GL n R` is injective. -/
theorem scalar_injective [Semiring R] [Nonempty n] :
    Function.Injective (scalar n : Rˣ →* GL n R) :=
  fun u v h ↦
    Units.ext (Matrix.scalar_inj.mp (by simpa only [coe_scalar] using congrArg Units.val h))

/-- The scalar embedding {lean}`Rˣ → GL n R` commutes with negation; in particular it sends $`-1` to
$`-1`. -/
@[simp]
theorem scalar_neg [Ring R] (u : Rˣ) : scalar n (-u) = -scalar n u :=
  Units.ext <| by simp [coe_scalar]

/-- The difference between a conjugate and the original matrix acts on a transformed vector
by the commutator of the two matrices on the original vector. -/
theorem conj_sub_mulVec_mulVec [Ring R]
    (g : GL n R) (y : Matrix n n R) (w : n → R) :
    (g.val * y * (↑(g⁻¹) : Matrix n n R) - y) *ᵥ (g.val *ᵥ w) =
      g.val *ᵥ y *ᵥ w - y *ᵥ g.val *ᵥ w := by
  rw [Matrix.sub_mulVec]
  simp only [Matrix.mulVec_mulVec, Units.inv_mul_cancel_right]

/-- Conjugating a matrix by {lean}`g` and applying it to a vector is the same as applying the
original matrix to the vector moved by $`g^{-1}`: if $`A = g \cdot B \cdot g^{-1}` then
$`g^{-1} (A v) = B (g^{-1} v)`. -/
theorem inv_mulVec_mulVec_of_eq_mul_mul_inv [Semiring R] (g : GL n R)
    {A B : Matrix n n R} (h : A = (g : Matrix n n R) * B * (g⁻¹ : GL n R)) (v : n → R) :
    (g⁻¹ : GL n R) *ᵥ (A *ᵥ v) = B *ᵥ ((g⁻¹ : GL n R) *ᵥ v) := by
  rw [mulVec_mulVec, mulVec_mulVec, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Units.inv_mul, Matrix.one_mul]

/-- $`g^{-1} (g v) = v` for $`g \in \operatorname{GL} n R` and a vector {lean}`v`. -/
theorem inv_mulVec_mulVec [Semiring R] (g : GL n R) (v : n → R) :
    (g⁻¹ : GL n R) *ᵥ ((g : Matrix n n R) *ᵥ v) = v := by
  rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

/-- $`g (g^{-1} v) = v` for $`g \in \operatorname{GL} n R` and a vector {lean}`v`. -/
theorem mulVec_inv_mulVec [Semiring R] (g : GL n R) (v : n → R) :
    (g : Matrix n n R) *ᵥ ((g⁻¹ : GL n R) *ᵥ v) = v := by
  rw [mulVec_mulVec, Units.mul_inv, one_mulVec]

omit [DecidableEq n] in
/-- Conjugating a rectangular matrix by $`g^{-1}` and {lean}`h` and then by {lean}`g` and $`h^{-1}`
gives it back: $`g (g^{-1} X h) h^{-1} = X`. -/
theorem coe_mul_coe_inv_mul_mul_coe_mul_coe_inv {m : Type*} [Fintype m] [DecidableEq m]
    [Semiring R] [DecidableEq n] (g : GL m R) (h : GL n R) (X : Matrix m n R) :
    (g : Matrix m m R) * ((↑g⁻¹ : Matrix m m R) * X * (h : Matrix n n R)) *
      (↑h⁻¹ : Matrix n n R) = X := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Matrix.mul_assoc,
    Units.mul_inv, Matrix.mul_one]

/-- If $`g \in \operatorname{GL} n R` fixes a vector {lean}`v`, so does $`g^{-1}`. -/
theorem inv_mulVec_eq_of_mulVec_eq [Semiring R] {g : GL n R} {v : n → R}
    (hv : (g : Matrix n n R) *ᵥ v = v) : (g⁻¹ : GL n R) *ᵥ v = v := by
  conv_lhs => rw [← hv]
  exact inv_mulVec_mulVec g v

/-- Right multiplication of row vectors by $`g \in \operatorname{GL} n R` is inverted by $`g^{-1}`:
solving {lean}`a ᵥ* g = y` for the row vector {lean}`a` gives
{lean}`y ᵥ* ((g⁻¹ : GL n R) : Matrix n n R)`. -/
theorem vecMul_eq_iff_eq_vecMul_inv [Semiring R] (g : GL n R) (a y : n → R) :
    a ᵥ* (g : Matrix n n R) = y ↔ a = y ᵥ* ((g⁻¹ : GL n R) : Matrix n n R) := by
  constructor
  · rintro rfl
    rw [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
  · rintro rfl
    rw [vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]

/-- Conjugation by $`g \in \operatorname{GL} n R` carries $`u (h - 1) v` to
$`(u g) (h - 1) (g^{-1} v)`. -/
theorem dotProduct_conj_sub_one_mulVec [Ring R] (g h : GL n R) (u v : n → R) :
    u ⬝ᵥ ((((g * h * g⁻¹ : GL n R) : Matrix n n R) - 1) *ᵥ v) =
      (u ᵥ* (g : Matrix n n R)) ⬝ᵥ
        (((h : Matrix n n R) - 1) *ᵥ (((g⁻¹ : GL n R) : Matrix n n R) *ᵥ v)) := by
  have hconj : ((g * h * g⁻¹ : GL n R) : Matrix n n R) - 1 =
      (g : Matrix n n R) * (((h : Matrix n n R) - 1) * ((g⁻¹ : GL n R) : Matrix n n R)) := by
    rw [Units.val_mul, Units.val_mul, sub_mul, one_mul, mul_sub, ← Units.mul_inv g,
      ← Matrix.mul_assoc]
  rw [hconj, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]

/-- The conjugate $`g \cdot \operatorname{diagonal}(\operatorname{single}(t, 1)) \cdot g^{-1}` of a
diagonal matrix unit has entry {lean}`g i t * g⁻¹ t j` at $`(i, j)`. -/
theorem coe_mul_diagonal_single_mul_coe_inv_apply [Semiring R] (g : GL n R) (t i j : n) :
    ((g : Matrix n n R) * diagonal (Pi.single t (1 : R)) * ((g⁻¹ : GL n R) : Matrix n n R)) i j =
      (g : Matrix n n R) i t * ((g⁻¹ : GL n R) : Matrix n n R) t j := by
  simp [Matrix.mul_apply, diagonal_apply, Pi.single_apply]

/-- *Conjugates of the diagonal matrix units are not all scalar on a pair of indices.* For
$`g \in \operatorname{GL} n R` and $`a, b \in n`, the conjugates
$`g \cdot \operatorname{diagonal}(\operatorname{single}(t, 1)) \cdot g^{-1}` cannot all have entry
$`0` at $`(a, b)` and equal entries at $`(a, a)` and $`(b, b)`: then each
$`g(a, t) \cdot g^{-1}(t, a)` would square to $`0`, while their sum is $`1`. -/
theorem not_forall_conj_diagonal_single_entries [CommSemiring R] [Nontrivial R]
    (g : GL n R) (a b : n) :
    ¬∀ t : n, ((g : Matrix n n R) * diagonal (Pi.single t (1 : R)) *
        ((g⁻¹ : GL n R) : Matrix n n R)) a b = 0 ∧
      ((g : Matrix n n R) * diagonal (Pi.single t (1 : R)) *
          ((g⁻¹ : GL n R) : Matrix n n R)) a a =
        ((g : Matrix n n R) * diagonal (Pi.single t (1 : R)) *
          ((g⁻¹ : GL n R) : Matrix n n R)) b b := by
  intro h
  have h_nil (t : n) :
      IsNilpotent ((g : Matrix n n R) a t * ((g⁻¹ : GL n R) : Matrix n n R) t a) := by
    obtain ⟨h_off, h_eq⟩ := h t
    simp only [coe_mul_diagonal_single_mul_coe_inv_apply] at h_off h_eq
    refine ⟨2, ?_⟩
    calc ((g : Matrix n n R) a t * ((g⁻¹ : GL n R) : Matrix n n R) t a) ^ 2
        = (g : Matrix n n R) a t * ((g⁻¹ : GL n R) : Matrix n n R) t a *
            ((g : Matrix n n R) b t * ((g⁻¹ : GL n R) : Matrix n n R) t b) := by
          rw [pow_two, ← h_eq]
      _ = (g : Matrix n n R) a t * ((g⁻¹ : GL n R) : Matrix n n R) t b *
            (((g⁻¹ : GL n R) : Matrix n n R) t a * (g : Matrix n n R) b t) := by ring
      _ = 0 := by rw [h_off, zero_mul]
  have h_one := congrFun₂ (Units.mul_inv g) a a
  rw [Matrix.mul_apply, one_apply_eq] at h_one
  exact not_isNilpotent_one (h_one ▸ isNilpotent_sum fun t _ ↦ h_nil t)

variable [CommRing R]

/-- Shifting a matrix by a scalar and taking its determinant is invariant under conjugation by an
element of the general linear group. -/
theorem det_sub_algebraMap_conj (x : GL n R) (M : Matrix n n R) (a : R) :
    ((x⁻¹ : GL n R) * M * (x : Matrix n n R) - algebraMap R (Matrix n n R) a).det =
      (M - algebraMap R (Matrix n n R) a).det := by
  simpa [mul_sub, sub_mul, mul_assoc, ← Algebra.commutes] using
    det_units_conj' x (M - algebraMap R _ a)

/-- *An inner automorphism determines its conjugator up to a scalar.* Two elements {lean}`g` and
{lean}`h` of {lean}`GL n R` conjugate every element of {lean}`GL n R` in the same way exactly when
{lean}`g` is {lean}`h` multiplied by the scalar matrix of a unit $`u`. -/
theorem forall_conj_eq_iff_exists_scalar_mul_eq {g h : GL n R} :
    (∀ x : GL n R, g * x * g⁻¹ = h * x * h⁻¹) ↔ ∃ u : Rˣ, scalar n u * h = g := by
  refine ⟨fun H ↦ ?_, ?_⟩
  · -- `h⁻¹ * g` commutes with every unit, so it is a scalar
    have hz : h⁻¹ * g ∈ Subgroup.center (GL n R) := Subgroup.mem_center_iff.mpr fun x ↦ by
      calc x * (h⁻¹ * g) = h⁻¹ * (h * x * h⁻¹) * g := by group
        _ = h⁻¹ * (g * x * g⁻¹) * g := by rw [H]
        _ = h⁻¹ * g * x := by group
    rw [center_eq_range_scalar] at hz
    obtain ⟨u, hu⟩ := hz
    exact ⟨u, by rw [scalar_commute, hu, mul_inv_cancel_left]⟩
  · rintro ⟨u, rfl⟩ x
    calc scalar n u * h * x * (scalar n u * h)⁻¹
        = scalar n u * (h * x * h⁻¹) * (scalar n u)⁻¹ := by group
      _ = h * x * h⁻¹ := by rw [scalar_commute, mul_inv_cancel_right]

end Matrix.GeneralLinearGroup

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]

/-- *Matrix conjugacy is conjugacy of linear maps.* The matrix {lean}`B` lies in the conjugation
orbit of {lean}`A` under {lean}`GL n R` exactly when a linear automorphism $`e` of $`n \to R`
conjugates {lean}`toLin' A` to {lean}`toLin' B`. -/
theorem mem_orbit_conjAct_iff_exists_linearEquiv_conj {A B : Matrix n n R} :
    B ∈ MulAction.orbit (ConjAct (GL n R)) A ↔
      ∃ e : (n → R) ≃ₗ[R] n → R, e.conj (toLin' A) = toLin' B := by
  -- `GL n R` is the group of linear automorphisms of `n → R`, through `toLin'`.
  let ψ : GL n R ≃* ((n → R) ≃ₗ[R] n → R) :=
    (Units.mapEquiv toLinAlgEquiv'.toMulEquiv).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv R _)
  have key (g : GL n R) :
      (ψ g).conj (toLin' A) =
        toLin' ((g : Matrix n n R) * A * ((g⁻¹ : GL n R) : Matrix n n R)) := by
    refine LinearMap.ext fun v ↦ ?_
    -- Rewrite `(ψ g).symm` as `ψ g⁻¹`, and keep `simp` from turning it back.
    rw [LinearEquiv.conj_apply_apply, ← LinearEquiv.coe_inv, ← map_inv]
    simp [ψ, -map_inv, -LinearEquiv.coe_inv]
  simp only [MulAction.mem_orbit_iff, ConjAct.toConjAct.surjective.exists, ConjAct.units_smul_def,
    ConjAct.ofConjAct_toConjAct, ψ.surjective.exists, key, toLin'.injective.eq_iff]

namespace GeneralLinearGroup

variable {S : Type*} [CommRing S]

/-- *Conjugacy of invertible matrices is conjugacy of linear maps.* Two invertible matrices
{lean}`u` and {lean}`v` are conjugate exactly when a linear automorphism $`e` of $`n \to S`
conjugates the linear map of $`u - 1` to the linear map of $`v - 1`. -/
theorem isConj_iff_exists_linearEquiv_conj_sub_one {u v : GL n S} :
    IsConj u v ↔ ∃ e : (n → S) ≃ₗ[S] n → S,
      e.conj (Matrix.toLin' (u.val - 1)) = Matrix.toLin' (v.val - 1) := by
  rw [← mem_orbit_conjAct_iff_exists_linearEquiv_conj, MulAction.mem_orbit_iff, isConj_iff,
    ConjAct.toConjAct.surjective.exists]
  refine exists_congr fun c ↦ ?_
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, mul_sub, sub_mul, mul_one, Units.mul_inv,
    sub_left_inj, Units.ext_iff, Units.val_mul, Units.val_mul]

end GeneralLinearGroup

end Matrix
