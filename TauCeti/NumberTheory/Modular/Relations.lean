/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import scripts.DocRoles

set_option doc.verso true

/-!
# Relations among the generators of $`\operatorname{PSL}(2, \mathbb{Z})`

In $`\operatorname{PSL}(2, \mathbb{Z})` the classes of
$`S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}` and
$`U = T \cdot S = \begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix}`, where
$`T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}`, satisfy $`S^2 = 1` and $`U^3 = 1`, and
$`U \cdot S = T`. In $`\operatorname{SL}(2, \mathbb{Z})` the first two products are $`-1` and the
last is $`-T`, so each relation is proved by checking that the corresponding element of
$`\operatorname{SL}(2, \mathbb{Z})` is $`\pm1`, that is, central. Likewise $`U^2 \cdot S` is the
class of the lower-triangular matrix $`T' = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}`. The
classes of $`S` and $`U` generate $`\operatorname{PSL}(2, \mathbb{Z})`, and hence also its opposite
group.

$`U` is written $`(T : \operatorname{PSL}(2, \mathbb{Z})) \cdot S`, the simp-normal form of the
class of $`T \cdot S`.

## Main results

* {forward}`TauCeti.ModularGroup.T_mul_S_pow_three`: $`(T \cdot S)^3 = -1` in
  $`\operatorname{SL}(2, \mathbb{Z})`.
* {forward}`TauCeti.ModularGroup.coe_S_sq`, {forward}`TauCeti.ModularGroup.coe_S_inv`: $`S^2 = 1`
  and $`S^{-1} = S`.
* {forward}`TauCeti.ModularGroup.coe_T_mul_coe_S_pow_three`,
  {forward}`TauCeti.ModularGroup.coe_T_mul_coe_S_inv`,
  {forward}`TauCeti.ModularGroup.coe_T_mul_coe_S_sq_inv`: $`U^3 = 1`, $`U^{-1} = U^2` and
  $`(U^2)^{-1} = U`.
* {forward}`Matrix.ProjectiveSpecialLinearGroup.mul_coe_S_mul_coe_S`: $`g \cdot S \cdot S = g`, the
  product form of $`S^2 = 1`; in particular $`U \cdot S = T`.
* {forward}`TauCeti.ModularGroup.closure_coe_S_coe_T_mul_coe_S`,
  {forward}`TauCeti.ModularGroup.closure_op_coe_S_op_coe_T_mul_coe_S`: $`S` and $`U` generate
  $`\operatorname{PSL}(2, \mathbb{Z})` and, as right multipliers,
  $`\operatorname{PSL}(2, \mathbb{Z})^{mop}`.
* {forward}`TauCeti.ModularGroup.tPrime`, {forward}`TauCeti.ModularGroup.coe_tPrime`,
  {forward}`TauCeti.ModularGroup.coe_T_mul_coe_S_sq_mul_coe_S`: the matrix
  $`T' = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}` and $`U^2 \cdot S = T'`.
* {forward}`TauCeti.ModularGroup.T_eq_transvection`,
  {forward}`TauCeti.ModularGroup.tPrime_eq_transvection`: $`T` and $`T'` are the elementary
  transvections {name}`Matrix.SpecialLinearGroup.transvection` with parameter $`1`.
* {forward}`TauCeti.ModularGroup.map_T_eq_transvection`,
  {forward}`TauCeti.ModularGroup.map_tPrime_eq_transvection`: so are their images in
  $`\operatorname{SL}(2, A)` under every ring homomorphism from $`\mathbb{Z}` to $`A`.
* {forward}`TauCeti.ModularGroup.coe_tPrime_sq`, {forward}`TauCeti.ModularGroup.tPrime_sq_eq`: the
  matrix $`T'^2 = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}` and $`T'^2 = S T^{-2} S^{-1}`.
* {forward}`TauCeti.ModularGroup.closure_T_tPrime`: $`T` and $`T'` generate
  $`\operatorname{SL}(2, \mathbb{Z})`.
* {forward}`TauCeti.ModularGroup.hom_ext_T_tPrime`: homomorphisms out of
  $`\operatorname{SL}(2, \mathbb{Z})` agreeing on $`T` and $`T'` are equal.
* {forward}`TauCeti.ModularGroup.existsUnique_comp_eq_iff_exists_map_T_tPrime`: a homomorphism out
  of $`\operatorname{SL}(2, \mathbb{Z})` factors through a surjection $`\pi` iff some homomorphism
  agrees with it on $`\pi T` and $`\pi T'`.
* {forward}`TauCeti.ModularGroup.existsUnique_comp_eq_iff_exists_map_S_T`: the same for the
  generators $`S` and $`T`.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti.ModularGroup

open _root_.ModularGroup

/-- $`U^3 = -1` in $`\operatorname{SL}(2, \mathbb{Z})`, for $`U = T \cdot S`. -/
theorem T_mul_S_pow_three : (T * S) ^ 3 = (-1 : SL(2, ℤ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The class of {name}`S` has order dividing $`2` in $`\operatorname{PSL}(2, \mathbb{Z})`: in
$`\operatorname{SL}(2, \mathbb{Z})`, $`S^2 = -1`. -/
@[simp]
theorem coe_S_sq : (S : PSL(2, ℤ)) ^ 2 = 1 := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
    SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  exact Or.inr (by decide +kernel)

/-- The projective involution {name}`S` has exact order two. -/
@[simp]
theorem orderOf_coe_S : orderOf (S : PSL(2, ℤ)) = 2 := by
  apply orderOf_eq_prime coe_S_sq
  rw [ne_eq, QuotientGroup.eq_one_iff,
    SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  decide

/-- A projective translation is the identity exactly when its integer exponent is zero. -/
@[simp]
theorem coe_T_zpow_eq_one_iff (n : ℤ) : (T : PSL(2, ℤ)) ^ n = 1 ↔ n = 0 := by
  constructor
  · intro h
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff,
      SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h
    rcases h with h | h <;>
      simpa [coe_T_zpow] using congrArg (fun g : SL(2, ℤ) ↦ g 0 1) h
  · rintro rfl
    simp

/-- The projective cusp translation has infinite order, encoded by
{lean}`orderOf (T : PSL(2, ℤ)) = 0`. -/
@[simp]
theorem orderOf_coe_T : orderOf (T : PSL(2, ℤ)) = 0 := by
  apply orderOf_eq_zero_iff'.mpr
  intro n hn h
  have hz : (T : PSL(2, ℤ)) ^ (n : ℤ) = 1 := by simpa using h
  exact (Nat.ne_of_gt hn) (Int.natCast_eq_zero.mp ((coe_T_zpow_eq_one_iff _).mp hz))

/-- The standard classes of {name}`S` and {name}`T` generate the projective modular group. -/
theorem closure_coe_S_coe_T : Subgroup.closure {(S : PSL(2, ℤ)), (T : PSL(2, ℤ))} = ⊤ := by
  have h := congrArg (Subgroup.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
    _root_.SpecialLinearGroup.SL2Z_generators
  rwa [MonoidHom.map_closure, Set.image_pair,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h

/-- The class of {name}`S` is its own inverse in $`\operatorname{PSL}(2, \mathbb{Z})`. -/
@[simp]
theorem coe_S_inv : (S : PSL(2, ℤ))⁻¹ = S :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, coe_S_sq])

/-- The class of $`U = T \cdot S` has order dividing $`3` in $`\operatorname{PSL}(2, \mathbb{Z})`:
in $`\operatorname{SL}(2, \mathbb{Z})`, $`(T \cdot S)^3 = -1`. -/
@[simp]
theorem coe_T_mul_coe_S_pow_three : ((T : PSL(2, ℤ)) * S) ^ 3 = 1 := by
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
    SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  exact Or.inr (by decide +kernel)

/-- The inverse of the class of $`U = T \cdot S` in $`\operatorname{PSL}(2, \mathbb{Z})` is $`U^2`.
-/
theorem coe_T_mul_coe_S_inv : ((T : PSL(2, ℤ)) * S)⁻¹ = ((T : PSL(2, ℤ)) * S) ^ 2 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', coe_T_mul_coe_S_pow_three])

/-- The inverse of $`U^2`, for $`U = T \cdot S` in $`\operatorname{PSL}(2, \mathbb{Z})`, is $`U`. -/
@[simp]
theorem coe_T_mul_coe_S_sq_inv : (((T : PSL(2, ℤ)) * S) ^ 2)⁻¹ = (T : PSL(2, ℤ)) * S := by
  rw [← coe_T_mul_coe_S_inv, inv_inv]

/-- The classes of {name}`S` and $`U = T \cdot S` generate $`\operatorname{PSL}(2, \mathbb{Z})`. -/
theorem closure_coe_S_coe_T_mul_coe_S :
    Subgroup.closure {(S : PSL(2, ℤ)), (T : PSL(2, ℤ)) * S} = ⊤ := by
  have h := congrArg (Subgroup.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))))
    TauCeti.Matrix.SpecialLinearGroup.closure_S_T_mul_S
  rwa [MonoidHom.map_closure, Set.image_pair,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h

/-- The classes of {name}`S` and $`U = T \cdot S` generate
$`\operatorname{PSL}(2, \mathbb{Z})^{mop}`, the group acting on the right. -/
theorem closure_op_coe_S_op_coe_T_mul_coe_S :
    Subgroup.closure {MulOpposite.op (S : PSL(2, ℤ)), .op ((T : PSL(2, ℤ)) * S)} = ⊤ := by
  have hop := congrArg Subgroup.op closure_coe_S_coe_T_mul_coe_S
  rw [Subgroup.op_closure, Subgroup.op_top] at hop
  convert hop using 2
  ext g
  obtain ⟨g, rfl⟩ := MulOpposite.op_surjective g
  simp [-MulOpposite.op_mul]

/-- Right multiplication by {name}`S` is an involution of $`\operatorname{PSL}(2, \mathbb{Z})`. -/
@[simp]
theorem _root_.Matrix.ProjectiveSpecialLinearGroup.mul_coe_S_mul_coe_S (g : PSL(2, ℤ)) :
    g * S * S = g := by
  rw [mul_assoc, ← sq, coe_S_sq, mul_one]

/-- Popa and Zagier's $`T' = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}`, the lower-triangular
counterpart of {name}`T`. -/
def tPrime : SL(2, ℤ) := .mk !![1, 0; 1, 1] (by decide +kernel)

/-- The matrix of $`T'`. -/
@[simp]
theorem coe_tPrime : (tPrime : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1] :=
  (rfl)

/-- $`T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}` is the elementary transvection adding the
second coordinate to the first. -/
theorem T_eq_transvection :
    T = Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.transvection_coe]

/-- $`T' = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}` is the elementary transvection adding the
first coordinate to the second. -/
theorem tPrime_eq_transvection :
    tPrime = Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.transvection_coe]

/-- The image of {name}`T` in $`\operatorname{SL}(2, A)` under a ring homomorphism {lean}`ℤ →+* A`
is the elementary transvection with parameter $`1`. -/
theorem map_T_eq_transvection {A : Type*} [CommRing A] (f : ℤ →+* A) :
    SpecialLinearGroup.map f T =
      Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) 1 := by
  rw [T_eq_transvection, SpecialLinearGroup.map_transvection, map_one]

/-- The image of $`T'` in $`\operatorname{SL}(2, A)` under a ring homomorphism {lean}`ℤ →+* A` is
the elementary transvection with parameter $`1`. -/
theorem map_tPrime_eq_transvection {A : Type*} [CommRing A] (f : ℤ →+* A) :
    SpecialLinearGroup.map f tPrime =
      Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) 1 := by
  rw [tPrime_eq_transvection, SpecialLinearGroup.map_transvection, map_one]

/-- The matrix of $`T'^2 = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}`. -/
theorem coe_tPrime_sq : ((tPrime ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] := by
  rw [SpecialLinearGroup.coe_pow, coe_tPrime]
  decide

/-- $`T'^2 = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}` is the conjugate $`S T^{-2} S^{-1}` of
the translation by $`-2`. -/
theorem tPrime_sq_eq : tPrime ^ 2 = S * T ^ (-2 : ℤ) * S⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

/-- {name}`T` and $`T'` generate $`\operatorname{SL}(2, \mathbb{Z})`: $`S = (T T'^{-1} T)^{-1}`. -/
theorem closure_T_tPrime : Subgroup.closure {T, tPrime} = (⊤ : Subgroup SL(2, ℤ)) := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  have hT : T ∈ Subgroup.closure {T, tPrime} := Subgroup.subset_closure (by simp)
  have hT' : tPrime ∈ Subgroup.closure {T, tPrime} := Subgroup.subset_closure (by simp)
  have hS : S = (T * tPrime⁻¹ * T)⁻¹ := by decide +kernel
  exact Set.pair_subset (hS ▸ inv_mem (mul_mem (mul_mem hT (inv_mem hT')) hT)) hT

/-- Homomorphisms out of $`\operatorname{SL}(2, \mathbb{Z})` that agree on {name}`T` and on
$`T' = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}` are equal. -/
theorem hom_ext_T_tPrime {G : Type*} [Monoid G] {f g : SL(2, ℤ) →* G} (hT : f T = g T)
    (hT' : f tPrime = g tPrime) : f = g :=
  MonoidHom.eq_of_eqOn_dense closure_T_tPrime (by rintro x (rfl | rfl) <;> assumption)

/-- *Factorization through the generators {name}`T` and $`T'`.* For a surjective homomorphism
{lean}`π : SL(2, ℤ) →* H`, a homomorphism {lean}`f` out of $`\operatorname{SL}(2, \mathbb{Z})`
factors through {lean}`π`, necessarily uniquely, exactly when some homomorphism out of {lean}`H`
agrees with {lean}`f` on {lean}`π T` and on $`\pi T'`. -/
theorem existsUnique_comp_eq_iff_exists_map_T_tPrime {H G : Type*} [Monoid H] [Monoid G]
    {π : SL(2, ℤ) →* H} (hπ : Function.Surjective π) (f : SL(2, ℤ) →* G) :
    (∃! φ : H →* G, φ.comp π = f) ↔ ∃ φ : H →* G, φ (π T) = f T ∧ φ (π tPrime) = f tPrime := by
  refine ⟨fun ⟨φ, hφ, _⟩ ↦ ⟨φ, by simp [← hφ]⟩, fun ⟨φ, hT, hT'⟩ ↦ ⟨φ, ?_, fun ψ hψ ↦ ?_⟩⟩
  · exact hom_ext_T_tPrime hT hT'
  · exact (MonoidHom.cancel_right hπ).mp (hψ.trans (hom_ext_T_tPrime hT hT').symm)

/-- *Factorization through the generators {name}`S` and {name}`T`.* For a surjective homomorphism
{lean}`π : SL(2, ℤ) →* H`, a homomorphism {lean}`f` out of $`\operatorname{SL}(2, \mathbb{Z})`
factors through {lean}`π`, necessarily uniquely, exactly when some homomorphism out of {lean}`H`
agrees with {lean}`f` on {lean}`π S` and on {lean}`π T`. -/
theorem existsUnique_comp_eq_iff_exists_map_S_T {H G : Type*} [Monoid H] [Monoid G]
    {π : SL(2, ℤ) →* H} (hπ : Function.Surjective π) (f : SL(2, ℤ) →* G) :
    (∃! φ : H →* G, φ.comp π = f) ↔ ∃ φ : H →* G, φ (π S) = f S ∧ φ (π T) = f T := by
  refine ⟨fun ⟨φ, hφ, _⟩ ↦ ⟨φ, by simp [← hφ]⟩, fun ⟨φ, hS, hT⟩ ↦ ?_⟩
  have hφ : φ.comp π = f := monoidHom_ext hS hT
  exact ⟨φ, hφ, fun ψ hψ ↦ (MonoidHom.cancel_right hπ).mp (hψ.trans hφ.symm)⟩

/-- In $`\operatorname{PSL}(2, \mathbb{Z})`, $`U^2 \cdot S = T'` for $`U = T \cdot S`; in
$`\operatorname{SL}(2, \mathbb{Z})` the product is $`-T'`. -/
@[simp]
theorem coe_T_mul_coe_S_sq_mul_coe_S : ((T : PSL(2, ℤ)) * S) ^ 2 * S = (tPrime : PSL(2, ℤ)) := by
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, QuotientGroup.eq,
    SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
  exact Or.inr (by decide +kernel)

end TauCeti.ModularGroup
