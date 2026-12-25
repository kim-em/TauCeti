/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.NumberTheory.Modular.Representation
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.LinearAlgebra.End.Invariant
import TauCeti.LinearAlgebra.Matrix.Intertwining
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.LinearAlgebra.Matrix.ToLin
import scripts.DocRoles

set_option doc.verso true

/-!
# Invariant subspaces with a prescribed central sign, in coordinates

Let $`\rho` be a representation of $`\operatorname{SL}(2, \mathbb{Z})`, with $`A = \rho S` and
$`B = \rho T`. If $`F` is a vector-valued modular form of weight $`k` for $`\rho`, then $`-I` acts
trivially on the upper half-plane and has automorphy factor $`(-1)^k`, so the values of $`F` span an
invariant subspace on which the central matrix $`A^2 = \rho (-I)` acts by $`(-1)^k`. This file
describes the subspaces with these two properties by finitely many matrix equations. Let the columns
of $`J` be a basis of a subspace $`U`, that is, let $`J` be injective with range $`U`. Then $`U` is
invariant and $`A^2` acts on it by the scalar $`\varepsilon` exactly when

$`A J = J A_U`, $`B J = J B_U` and $`A^2 J = \varepsilon J`

for some square matrices $`A_U` and $`B_U`. The matrices $`A_U` and $`B_U` are then the values at
$`S` and $`T` of a unique representation on $`U`. They need not be assumed invertible, nor to
satisfy the relations of $`\operatorname{SL}(2, \mathbb{Z})`: both follow from the injectivity of
$`J`. Nothing is required of $`\varepsilon`; for weight $`k` it is $`(-1)^k`. For the existence of
$`A_U` and $`B_U` alone, the columns of $`J` need only span $`U`; they may be linearly dependent.
The subspace $`U` need not be the whole space, and $`U = 0` is allowed with every $`\varepsilon`:
its basis is empty, so the corresponding $`J` has no columns, and for the existence of $`A_U` and
$`B_U` any zero matrix $`J` serves as well.

## Main results

* {forward}`Representation.range_le_eigenspace_neg_one_iff`: $`\rho (-1)` acts by $`\varepsilon` on
  the range of $`j` exactly when $`(\rho S)^2 \circ j = \varepsilon j`.
* {forward}`Representation.exists_comp_eq_comp_and_sq_comp_eq_smul_iff_S_T`,
  {forward}`MonoidHom.exists_mul_eq_mul_and_sq_mul_eq_smul_iff_S_T`: the three equations have a
  solution $`(A_U, B_U)` exactly when the range of $`J` is invariant with central scalar
  $`\varepsilon`, for injective linear maps and for arbitrary matrices.
* {forward}`Representation.existsUnique_isIntertwiningMap_of_S_T`,
  {forward}`MonoidHom.existsUnique_mul_eq_mul_of_S_T`: the representation on $`U` with values $`A_U`
  at $`S` and $`B_U` at $`T`.
* {forward}`Representation.map_neg_one_eq_smul_one_iff`,
  {forward}`MonoidHom.coe_map_neg_one_eq_smul_one_iff`: $`A^2 J = \varepsilon J` exactly when that
  representation sends $`-1` to the scalar $`\varepsilon`.
* {forward}`Matrix.mul_eq_mul_and_sq_mul_eq_smul_iff_of_mul_eq_mul`: an injective change of
  coordinates $`P` replaces $`J` by $`P J` and keeps $`A_U`, $`B_U` and $`\varepsilon`. This holds
  for arbitrary square matrices in place of $`\rho S` and $`\rho T`.

## References

* T. Gannon, _The theory of vector-valued modular forms for the modular group_,
  [arXiv:1310.4458](https://arxiv.org/abs/1310.4458), Definition 2.1, for the compatibility of the
  weight with the action of $`-I`.
-/

public section

open Matrix ModularGroup
open scoped MatrixGroups

namespace Representation

section CommRing

variable {R U V : Type*} [CommRing R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

/-- The central element $`-1` acts by the scalar {lean}`ε` on the range of {lean}`j` exactly when
$`(\rho S)^2 \circ j = \varepsilon j`. -/
theorem range_le_eigenspace_neg_one_iff (ρ : Representation R SL(2, ℤ) V) (j : U →ₗ[R] V)
    (ε : R) :
    LinearMap.range j ≤ Module.End.eigenspace (ρ (-1)) ε ↔ (ρ S ^ 2) ∘ₗ j = ε • j := by
  rw [← map_pow, TauCeti.ModularGroup.S_sq, LinearMap.range_le_iff_comap, Submodule.eq_top_iff',
    LinearMap.ext_iff]
  simp only [Submodule.mem_comap, Module.End.mem_eigenspace_iff, LinearMap.comp_apply,
    LinearMap.smul_apply]

/-- *Finite equations for a compatible subspace.* For an injective {lean}`j`, there are
endomorphisms $`a` and $`b` with $`\rho S \circ j = j \circ a`, $`\rho T \circ j = j \circ b` and
$`(\rho S)^2 \circ j = \varepsilon j` exactly when the range of {lean}`j` is invariant under
{lean}`ρ` and $`-1` acts on it by {lean}`ε`. -/
theorem exists_comp_eq_comp_and_sq_comp_eq_smul_iff_S_T (ρ : Representation R SL(2, ℤ) V)
    {j : U →ₗ[R] V} (hj : Function.Injective j) (ε : R) :
    (∃ a b : Module.End R U, ρ S ∘ₗ j = j ∘ₗ a ∧ ρ T ∘ₗ j = j ∘ₗ b ∧ (ρ S ^ 2) ∘ₗ j = ε • j) ↔
      LinearMap.range j ∈ ρ.invtSubmodule ∧
        LinearMap.range j ≤ Module.End.eigenspace (ρ (-1)) ε := by
  rw [mem_invtSubmodule_iff_S_T, range_le_eigenspace_neg_one_iff,
    j.range_mem_invtSubmodule_iff_exists_comp_eq_comp hj,
    j.range_mem_invtSubmodule_iff_exists_comp_eq_comp hj]
  simp only [exists_and_left, exists_and_right, ← and_assoc]

end CommRing

section CommSemiring

variable {R U V : Type*} [CommSemiring R] [AddCommMonoid U] [Module R U] [AddCommMonoid V]
  [Module R V]

/-- If {lean}`j` is injective, {lean}`ρ S ∘ j = j ∘ a` and {lean}`ρ T ∘ j = j ∘ b`, then there is a
unique representation $`\sigma` of $`\operatorname{SL}(2, \mathbb{Z})` on the source of {lean}`j`
that {lean}`j` intertwines with {lean}`ρ` and that satisfies $`\sigma S = a` and $`\sigma T = b`. -/
theorem existsUnique_isIntertwiningMap_of_S_T (ρ : Representation R SL(2, ℤ) V)
    {j : U →ₗ[R] V} (hj : Function.Injective j) {a b : Module.End R U}
    (ha : ρ S ∘ₗ j = j ∘ₗ a) (hb : ρ T ∘ₗ j = j ∘ₗ b) :
    ∃! σ : Representation R SL(2, ℤ) U, IsIntertwiningMap σ ρ j ∧ σ S = a ∧ σ T = b := by
  obtain ⟨σ, hσ, huniq⟩ := ρ.existsUnique_isIntertwiningMap_of_injective hj
    (ρ.mem_invtSubmodule_iff_S_T.2
      ⟨(j.range_mem_invtSubmodule_iff_exists_comp_eq_comp hj).2 ⟨a, ha⟩,
        (j.range_mem_invtSubmodule_iff_exists_comp_eq_comp hj).2 ⟨b, hb⟩⟩)
  have h := (isIntertwiningMap_iff_S_T σ ρ j).1 hσ
  exact ⟨σ, ⟨hσ, (LinearMap.cancel_left hj).1 (h.1.trans ha),
    (LinearMap.cancel_left hj).1 (h.2.trans hb)⟩, fun τ hτ ↦ huniq τ hτ.1⟩

/-- If {lean}`j` is injective and intertwines the actions of $`-1` under {lean}`σ` and {lean}`ρ`, in
particular if it intertwines {lean}`σ` with {lean}`ρ`, then {lean}`σ` sends $`-1` to the scalar
{lean}`ε` exactly when $`(\rho S)^2 \circ j = \varepsilon j`. -/
theorem map_neg_one_eq_smul_one_iff (σ : Representation R SL(2, ℤ) U)
    {ρ : Representation R SL(2, ℤ) V} {j : U →ₗ[R] V} (hj : Function.Injective j)
    (h : ρ (-1) ∘ₗ j = j ∘ₗ σ (-1)) (ε : R) :
    σ (-1) = ε • 1 ↔ (ρ S ^ 2) ∘ₗ j = ε • j := by
  rw [← map_pow, TauCeti.ModularGroup.S_sq, h, ← LinearMap.cancel_left hj, LinearMap.comp_smul,
    Module.End.one_eq_id, LinearMap.comp_id]

end CommSemiring

end Representation

namespace Matrix

/-- *Change of coordinates.* Let {lean}`P` act injectively on column vectors and satisfy
{lean}`P * X = X' * P` and {lean}`P * Y = Y' * P`. Then $`P J` satisfies the equations
{lean}`X' * (P * J) = P * J * A`, {lean}`Y' * (P * J) = P * J * B` and
$`X'^2 (P J) = \varepsilon (P J)` exactly when {lean}`J` satisfies them for {lean}`X` and {lean}`Y`.
An invertible {lean}`P` is the case of a change of basis. -/
theorem mul_eq_mul_and_sq_mul_eq_smul_iff_of_mul_eq_mul {R α l m n : Type*} [Semiring R]
    [Monoid α] [DistribMulAction α R] [SMulCommClass α R R] [Fintype l] [DecidableEq l] [Fintype m]
    [Fintype n] [DecidableEq n] (J : Matrix n m R) {X Y : Matrix n n R} {X' Y' : Matrix l l R}
    {P : Matrix l n R}
    (hP : Function.Injective P.mulVec) (hX : P * X = X' * P) (hY : P * Y = Y' * P)
    (A B : Matrix m m R) (ε : α) :
    (X' * (P * J) = P * J * A ∧ Y' * (P * J) = P * J * B ∧ X' ^ 2 * (P * J) = ε • (P * J)) ↔
      X * J = J * A ∧ Y * J = J * B ∧ X ^ 2 * J = ε • J := by
  -- Each equation for `P J` is `P` times the corresponding equation for `J`.
  have hmul {M : Matrix n n R} {M' : Matrix l l R} (h : P * M = M' * P) :
      M' * (P * J) = P * (M * J) := by
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc]
  rw [hmul hX, hmul hY, hmul (pow_mul_eq_mul_pow_of_mul_eq_mul hX.symm 2).symm, Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_smul]
  simp only [mul_left_cancel_iff_of_mulVec_injective hP]

end Matrix

namespace MonoidHom

variable {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n] [DecidableEq n]

/-- *Finite matrix equations for a compatible subspace.* Let {lean}`J` be a matrix, whose columns
may be linearly dependent. There are matrices $`A` and $`B` with $`\rho(S) J = J A`,
$`\rho(T) J = J B` and $`\rho(S)^2 J = \varepsilon J` exactly when the column space of {lean}`J` is
invariant under {lean}`ρ` and $`-1` acts on it by {lean}`ε`. For the span of the values of a form of
weight $`k`, take $`\varepsilon = (-1)^k`. -/
theorem exists_mul_eq_mul_and_sq_mul_eq_smul_iff_S_T {R : Type*} [CommRing R]
    (ρ : SL(2, ℤ) →* GL n R) (J : Matrix n m R) (ε : R) :
    (∃ A B : Matrix m m R, (ρ S : Matrix n n R) * J = J * A ∧ (ρ T : Matrix n n R) * J = J * B ∧
        (ρ S : Matrix n n R) ^ 2 * J = ε • J) ↔
      LinearMap.range J.mulVecLin ∈ (Representation.ofGL ρ).invtSubmodule ∧
        LinearMap.range J.mulVecLin ≤
          Module.End.eigenspace (Representation.ofGL ρ (-1)) ε := by
  classical
  rw [Representation.mem_invtSubmodule_iff_S_T, Representation.range_le_eigenspace_neg_one_iff,
    J.mulVecLin.range_mem_invtSubmodule_iff_exists_comp_eq_comp_of_projective,
    J.mulVecLin.range_mem_invtSubmodule_iff_exists_comp_eq_comp_of_projective,
    (Matrix.toLin' (R := R) (m := m) (n := m)).surjective.exists,
    (Matrix.toLin' (R := R) (m := m) (n := m)).surjective.exists]
  simp only [Representation.ofGL_apply, Matrix.toLin'_apply',
    Matrix.mulVecLin_comp_mulVecLin_eq_iff, Matrix.mulVecLin_pow_comp_mulVecLin_eq_smul_iff,
    exists_and_left, exists_and_right, ← and_assoc]

/-- *The representation on a compatible subspace.* Let {lean}`J` act injectively on column vectors,
with $`\rho(S) J = J A` and $`\rho(T) J = J B`. Then there is a unique homomorphism $`\sigma` from
$`\operatorname{SL}(2, \mathbb{Z})` to invertible matrices with $`\sigma(S) = A`, $`\sigma(T) = B`
and $`\rho(\gamma) J = J \sigma(\gamma)` for every $`\gamma`. Neither the invertibility of {lean}`A`
and {lean}`B` nor the relations between them are assumed. -/
theorem existsUnique_mul_eq_mul_of_S_T [DecidableEq m] (ρ : SL(2, ℤ) →* GL n R)
    {J : Matrix n m R} (hJ : Function.Injective J.mulVec) {A B : Matrix m m R}
    (hA : (ρ S : Matrix n n R) * J = J * A) (hB : (ρ T : Matrix n n R) * J = J * B) :
    ∃! σ : SL(2, ℤ) →* GL m R,
      (∀ γ, (ρ γ : Matrix n n R) * J = J * (σ γ : Matrix m m R)) ∧
        (σ S : Matrix m m R) = A ∧ (σ T : Matrix m m R) = B := by
  -- A matrix equation `ρ(γ) J = J C` is the corresponding equation of linear maps.
  have hlin {γ : SL(2, ℤ)} {C : Matrix m m R} (h : (ρ γ : Matrix n n R) * J = J * C) :
      Representation.ofGL ρ γ ∘ₗ J.mulVecLin = J.mulVecLin ∘ₗ Matrix.toLin' C := by
    rwa [Representation.ofGL_apply, Matrix.toLin'_apply', Matrix.toLin'_apply',
      Matrix.mulVecLin_comp_mulVecLin_eq_iff]
  obtain ⟨τ, ⟨hτ, hτS, hτT⟩, huniq⟩ :=
    (Representation.ofGL ρ).existsUnique_isIntertwiningMap_of_S_T
      (by rwa [Matrix.coe_mulVecLin]) (hlin hA) (hlin hB)
  -- Read the representation on `m → R` through the standard basis.
  obtain ⟨σ, rfl⟩ : ∃ σ : SL(2, ℤ) →* GL m R, Representation.ofGL σ = τ :=
    ⟨_, Representation.ofGL_mapEquiv_toMatrix_asGroupHom τ⟩
  have hiff (σ' : SL(2, ℤ) →* GL m R) :
      Representation.IsIntertwiningMap (Representation.ofGL σ') (Representation.ofGL ρ)
        J.mulVecLin ↔ ∀ γ, (ρ γ : Matrix n n R) * J = J * (σ' γ : Matrix m m R) := by
    simpa [eq_comm] using Representation.isIntertwiningMap_ofGL_comp_mulVecLin_iff σ' ρ
      (MonoidHom.id _) (MonoidHom.id _) J
  simp only [Representation.ofGL_apply, EmbeddingLike.apply_eq_iff_eq] at hτS hτT
  refine ⟨σ, ⟨(hiff σ).1 hτ, hτS, hτT⟩, fun σ' ⟨hσ', hS, hT⟩ ↦ MonoidHom.ext fun γ ↦ ?_⟩
  have h := huniq (Representation.ofGL σ') ⟨(hiff σ').2 hσ', by simp [hS], by simp [hT]⟩
  simpa [Units.ext_iff] using DFunLike.congr_fun h γ

/-- If {lean}`J` acts injectively on column vectors and $`\rho(-1) J = J \sigma(-1)`, in particular
if $`\rho(\gamma) J = J \sigma(\gamma)` for every $`\gamma`, then {lean}`σ` sends $`-1` to the
scalar matrix {lean}`ε` exactly when $`\rho(S)^2 J = \varepsilon J`. -/
theorem coe_map_neg_one_eq_smul_one_iff {R α : Type*} [Semiring R] [Monoid α]
    [DistribMulAction α R] [SMulCommClass α R R] [DecidableEq m] (σ : SL(2, ℤ) →* GL m R)
    {ρ : SL(2, ℤ) →* GL n R} {J : Matrix n m R} (hJ : Function.Injective J.mulVec)
    (h : (ρ (-1) : Matrix n n R) * J = J * (σ (-1) : Matrix m m R)) (ε : α) :
    (σ (-1) : Matrix m m R) = ε • 1 ↔ (ρ S : Matrix n n R) ^ 2 * J = ε • J := by
  rw [← Units.val_pow_eq_pow_val, ← map_pow, TauCeti.ModularGroup.S_sq, h,
    ← Matrix.mul_left_cancel_iff_of_mulVec_injective hJ,
    Matrix.mul_smul, Matrix.mul_one]

end MonoidHom
