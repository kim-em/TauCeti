/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.Scale
public import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Modified $`q`-connections on a Laurent torus

Let $`B` be a commutative ring with a unit $`q`, and let $`C = B[x_i^{\pm1} : i \in K]` be the
Laurent ring. For each coordinate $`i` the $`q`-shift $`\sigma_i : x_i \mapsto q x_i`, fixing the
other coordinates ({name}`TauCeti.LaurentRing.qShift`), is a $`B`-algebra automorphism of $`C`; it
is the integer coordinate scaling by the $`i`-th standard basis vector, and the $`\sigma_i` commute.

A *modified $`q`-connection* on a $`C`-module $`M`
({forward}`TauCeti.LaurentRing.ModifiedQConnection`) is a family of commuting invertible operators
$`\Gamma_i : M \to M` such that each $`\Gamma_i` is $`\sigma_i`-semilinear,
$`\Gamma_i (f \cdot m) = \sigma_i f \cdot \Gamma_i m`. Mathematically, such a family is an action of
the lattice $`\mathbb{Z}^{(K)} = K \to_0 \mathbb{Z}` (finitely supported exponents) on $`M`
compatible with its action on $`C` by coordinate scalings, that is, a module over the skew group
ring $`C \rtimes \mathbb{Z}^K`; it is the descent datum of $`M` along
$`\operatorname{Spec} C \to [\operatorname{Spec} C / \mathbb{Z}^K]`.

Its *modified derivatives* are $`\nabla'_i m = x_i^{-1} (\Gamma_i m - m)`
({forward}`TauCeti.LaurentRing.ModifiedQConnection.nabla`), so that
$`\Gamma_i = \operatorname{id} + x_i \nabla'_i`. They are $`B`-linear and satisfy the twisted
Leibniz rule $`\nabla'_i (f m) = \sigma_i(f) \nabla'_i m + x_i^{-1} (\sigma_i f - f) m` and the
flatness condition $`\nabla'_i \nabla'_j = \nabla'_j \nabla'_i`, and they determine the connection.
Unlike an ordinary $`q`-connection $`\nabla_i`, the operator $`\nabla'_i` involves no division by
$`q - 1`: on a complete formal module one has
$`\Gamma_i = \operatorname{id} + (q - 1) x_i \nabla_i`, so $`\nabla'_i = (q - 1) \nabla_i`, but
recovering $`\nabla_i` from $`\nabla'_i` needs completeness and divisibility hypotheses that are not
part of this structure.

The *unit* ({forward}`TauCeti.LaurentRing.ModifiedQConnection.unit`) is $`C` itself with
$`\Gamma_i = \sigma_i`; its modified derivatives send $`x^m` to $`(q^m_i - 1) x^{m - e_i}`,
including for negative exponents. The *tensor product*
({forward}`TauCeti.LaurentRing.ModifiedQConnection.tensor`) of two modified $`q`-connections is
$`M \otimes_C N` with the balanced semilinear operators $`\Gamma_i \otimes \Gamma_i`, whose modified
derivatives satisfy
$`\nabla'_i (m \otimes n) = \nabla'_i m \otimes \Gamma_i n + m \otimes \nabla'_i n`.

## Main definitions

* {forward}`TauCeti.LaurentRing.ModifiedQConnection` applied to $`K`, $`q` and $`M`: commuting
  invertible $`\sigma_i`-semilinear operators $`\Gamma_i` on a module $`M` over the Laurent ring.
* {forward}`TauCeti.LaurentRing.ModifiedQConnection.nabla`: the modified derivatives
  $`\nabla'_i = x_i^{-1} (\Gamma_i - \operatorname{id})`.
* {forward}`TauCeti.LaurentRing.ModifiedQConnection.unit`: the unit object $`C` with
  $`\Gamma_i = \sigma_i`.
* {forward}`TauCeti.LaurentRing.ModifiedQConnection.tensor`: the tensor product $`M \otimes_C N`
  with $`\Gamma_i \otimes \Gamma_i`.

## Main results

* {forward}`TauCeti.LaurentRing.ModifiedQConnection.gamma_eq_add`:
  $`\Gamma_i m = m + x_i \nabla'_i m`.
* {forward}`TauCeti.LaurentRing.ModifiedQConnection.nabla_smul`: the twisted Leibniz rule.
* {forward}`TauCeti.LaurentRing.ModifiedQConnection.nabla_comm`: the modified derivatives commute.
* {forward}`TauCeti.LaurentRing.ModifiedQConnection.ext_nabla`: a modified $`q`-connection is
  determined by its modified derivatives.
* {forward}`TauCeti.LaurentRing.ModifiedQConnection.unit_nabla_single`:
  $`\nabla'_i x^m = (q^{m_i} - 1) x^{m - e_i}`.
* {forward}`TauCeti.LaurentRing.ModifiedQConnection.tensor_nabla_tmul`: the Leibniz rule for tensor
  products.

## References

* P. Scholze, _Canonical q-deformations in arithmetic geometry_, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, Definition 7.3 and Remark 7.4 ($`q`-connections on framed algebras) and
  §8 (the coordinate torus action).
* J. Lurie, *Derived Algebraic Geometry VIII: Quasi-Coherent Sheaves and Tannaka Duality
  Theorems*, §2.7, for quasi-coherent sheaves on a quotient by a group action as descent data.
-/

public section

noncomputable section

open AddMonoidAlgebra TensorProduct

namespace TauCeti

namespace LaurentRing

variable {B : Type*} {K : Type*} [DecidableEq K]

/-! ### Modified $`q`-connections -/

variable [CommRing B]

/-- A *modified {lean}`q`-connection* on a module {lean}`M` over the Laurent ring
$`C = B[x_i^{\pm1}]`: a family of commuting invertible operators $`\Gamma_i` on {lean}`M` such that
each $`\Gamma_i` is semilinear over the {lean}`q`-shift $`\sigma_i : x_i \mapsto q x_i`, that is
$`\Gamma_i (f \cdot m) = \sigma_i f \cdot \Gamma_i m`: an action of the lattice $`\mathbb{Z}^{(K)}`,
the finitely supported functions from $`K` to $`\mathbb{Z}` on {lean}`M` compatible with its action
on $`C` by coordinate scalings. The associated modified derivatives are
$`\nabla'_i = x_i^{-1} (\Gamma_i - \operatorname{id})`
({forward}`TauCeti.LaurentRing.ModifiedQConnection.nabla`). -/
structure ModifiedQConnection (K : Type*) [DecidableEq K] (q : Bˣ) (M : Type*) [AddCommGroup M]
    [Module (LaurentRing B K) M] where
  /-- The $`\sigma_i`-semilinear automorphism $`\Gamma_i` of the module. -/
  gamma (i : K) : M ≃ₛₗ[(qShift q i : LaurentRing B K →+* LaurentRing B K)] M
  /-- The operators $`\Gamma_i` commute. -/
  gamma_comm (i j : K) (m : M) : gamma i (gamma j m) = gamma j (gamma i m)

namespace ModifiedQConnection

variable {q : Bˣ} {M N : Type*} [AddCommGroup M] [Module (LaurentRing B K) M] [AddCommGroup N]
  [Module (LaurentRing B K) N]

/-- Two modified {lean}`q`-connections with the same operators $`\Gamma_i` are equal. -/
@[ext]
theorem ext {Γ Γ' : ModifiedQConnection K q M} (h : ∀ i m, Γ.gamma i m = Γ'.gamma i m) :
    Γ = Γ' := by
  obtain ⟨γ, _⟩ := Γ
  obtain ⟨γ', _⟩ := Γ'
  congr
  funext i
  exact LinearEquiv.ext (h i)

variable (Γ : ModifiedQConnection K q M)

/-- $`\Gamma_i` is semilinear over the {lean}`q`-shift of the {lean}`i`-th coordinate. -/
theorem gamma_smul (i : K) (f : LaurentRing B K) (m : M) :
    Γ.gamma i (f • m) = qShift q i f • Γ.gamma i m :=
  map_smulₛₗ (Γ.gamma i) f m

section Nabla

variable [Module B M] [IsScalarTower B (LaurentRing B K) M]

/-- The {lean}`i`-th *modified derivative* $`\nabla'_i m = x_i^{-1} (\Gamma_i m - m)` of a modified
{lean}`q`-connection. It is {lean}`B`-linear and determines
$`\Gamma_i = \operatorname{id} + x_i \nabla'_i`
({forward}`TauCeti.LaurentRing.ModifiedQConnection.gamma_eq_add`); no division by $`q - 1` is
involved. -/
def nabla (i : K) : M →ₗ[B] M where
  toFun m := (((unitX i)⁻¹ : (LaurentRing B K)ˣ) : LaurentRing B K) • (Γ.gamma i m - m)
  map_add' m n := by
    rw [map_add, add_sub_add_comm, smul_add]
  map_smul' b m := by
    simp only [← algebraMap_smul (LaurentRing B K) b m, Γ.gamma_smul, qShift_algebraMap,
      RingHom.id_apply]
    module

/-- The defining formula $`\nabla'_i m = x_i^{-1} (\Gamma_i m - m)`. -/
theorem nabla_apply (i : K) (m : M) :
    Γ.nabla i m = (((unitX i)⁻¹ : (LaurentRing B K)ˣ) : LaurentRing B K) • (Γ.gamma i m - m) :=
  (rfl)

/-- $`x_i \nabla'_i m = \Gamma_i m - m`. -/
@[simp]
theorem X_smul_nabla (i : K) (m : M) : (X i : LaurentRing B K) • Γ.nabla i m = Γ.gamma i m - m := by
  rw [nabla_apply, smul_smul, ← val_unitX, Units.mul_inv, one_smul]

/-- The modified derivative is characterized by $`x_i \nabla'_i m = \Gamma_i m - m`, since $`x_i` is
a unit. -/
theorem nabla_eq_iff (i : K) (m n : M) :
    Γ.nabla i m = n ↔ (X i : LaurentRing B K) • n = Γ.gamma i m - m := by
  refine ⟨fun h ↦ h ▸ Γ.X_smul_nabla i m, fun h ↦ ?_⟩
  rw [nabla_apply, ← h, smul_smul, ← val_unitX, Units.inv_mul, one_smul]

/-- *$`\Gamma_i = \operatorname{id} + x_i \nabla'_i`*: a modified {lean}`q`-connection is recovered
from its modified derivatives. -/
theorem gamma_eq_add (i : K) (m : M) : Γ.gamma i m = m + (X i : LaurentRing B K) • Γ.nabla i m := by
  rw [X_smul_nabla, add_sub_cancel]

/-- A modified {lean}`q`-connection is determined by its modified derivatives. -/
theorem ext_nabla {Γ Γ' : ModifiedQConnection K q M} (h : ∀ i m, Γ.nabla i m = Γ'.nabla i m) :
    Γ = Γ' :=
  ext fun i m ↦ by rw [Γ.gamma_eq_add, Γ'.gamma_eq_add, h]

/-- The modified derivatives commute: $`\nabla'_i \nabla'_j = \nabla'_j \nabla'_i`. -/
theorem nabla_comm (i j : K) (m : M) : Γ.nabla i (Γ.nabla j m) = Γ.nabla j (Γ.nabla i m) := by
  obtain rfl | h := eq_or_ne i j
  · rfl
  -- `σ_i` fixes `x_j⁻¹` and `σ_j` fixes `x_i⁻¹`, so both sides are
  -- `x_i⁻¹ x_j⁻¹ (Γ_i Γ_j m - Γ_i m - Γ_j m + m)`.
  simp only [nabla_apply, map_sub, Γ.gamma_smul, qShift_inv_unitX_of_ne q h.symm,
    qShift_inv_unitX_of_ne q h, Γ.gamma_comm i j]
  module

end Nabla

/-! ### The unit -/

/-- The *unit* modified {lean}`q`-connection: the Laurent ring itself, with $`\Gamma_i = \sigma_i`
the {lean}`q`-shift of the $`i`-th coordinate. -/
def unit (K : Type*) [DecidableEq K] (q : Bˣ) : ModifiedQConnection K q (LaurentRing B K) where
  gamma i := (qShift q i).toSemilinearEquiv
  gamma_comm := qShift_qShift_comm q

/-- The operators of the unit are the coordinate {lean}`q`-shifts. -/
@[simp]
theorem unit_gamma (q : Bˣ) (i : K) (f : LaurentRing B K) : (unit K q).gamma i f = qShift q i f :=
  (rfl)

/-- The modified derivatives of the unit are $`\nabla'_i f = x_i^{-1} (\sigma_i f - f)`. -/
theorem unit_nabla (q : Bˣ) (i : K) (f : LaurentRing B K) :
    (unit K q).nabla i f =
      (((unitX i)⁻¹ : (LaurentRing B K)ˣ) : LaurentRing B K) * (qShift q i f - f) := by
  rw [nabla_apply, unit_gamma, smul_eq_mul]

/-- The modified derivatives of the unit on monomials:
$`\nabla'_i x^m = (q^{m_i} - 1) x^{m - e_i}`, for every integer exponent {lean}`m`. -/
@[simp]
theorem unit_nabla_single (q : Bˣ) (i : K) (m : K →₀ ℤ) (r : B) :
    (unit K q).nabla i (single m r) =
      single (m - Finsupp.single i 1) ((((q ^ m i : Bˣ) : B) - 1) * r) := by
  -- `x_i⁻¹ (q ^ m_i x^m - x^m)` is the monomial `x^(-e_i + m)` with coefficient `q ^ m_i r - r`.
  simp only [unit_nabla, qShift_single, val_inv_unitX, ← single_sub, single_mul_single, one_mul]
  congr 1
  · rw [Finsupp.single_neg, neg_add_eq_sub]
  · ring

/-- *The twisted Leibniz rule*
$`\nabla'_i (f m) = \sigma_i(f) \nabla'_i m + x_i^{-1} (\sigma_i f - f) m`, where
$`x_i^{-1} (\sigma_i f - f)` is the modified derivative of {lean}`f` in the unit. -/
theorem nabla_smul [Module B M] [IsScalarTower B (LaurentRing B K) M] (i : K)
    (f : LaurentRing B K) (m : M) :
    Γ.nabla i (f • m) = qShift q i f • Γ.nabla i m + (unit K q).nabla i f • m := by
  rw [nabla_apply, nabla_apply, unit_nabla, Γ.gamma_smul]
  module

/-! ### Tensor products -/

/-- The *tensor product* of two modified {lean}`q`-connections: $`M \otimes_C N` with the balanced
$`\sigma_i`-semilinear operators $`\Gamma_i \otimes \Gamma_i`. -/
def tensor (Γ : ModifiedQConnection K q M) (Γ' : ModifiedQConnection K q N) :
    ModifiedQConnection K q (M ⊗[LaurentRing B K] N) where
  gamma i := TensorProduct.congr (Γ.gamma i) (Γ'.gamma i)
  gamma_comm i j x := by
    induction x using TensorProduct.inductionOn with
    | tmul m n => simp [Γ.gamma_comm i j, Γ'.gamma_comm i j]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The operators of a tensor product act factorwise:
$`\Gamma_i (m \otimes n) = \Gamma_i m \otimes \Gamma_i n`. -/
@[simp]
theorem tensor_gamma_tmul (Γ' : ModifiedQConnection K q N) (i : K) (m : M) (n : N) :
    (Γ.tensor Γ').gamma i (m ⊗ₜ n) = Γ.gamma i m ⊗ₜ Γ'.gamma i n :=
  TensorProduct.congr_tmul _ _ m n

/-- The inverse operators of a tensor product act factorwise:
$`\Gamma_i^{-1} (m \otimes n) = \Gamma_i^{-1} m \otimes \Gamma_i^{-1} n`. -/
@[simp]
theorem tensor_gamma_symm_tmul (Γ' : ModifiedQConnection K q N) (i : K) (m : M) (n : N) :
    ((Γ.tensor Γ').gamma i).symm (m ⊗ₜ n) = (Γ.gamma i).symm m ⊗ₜ (Γ'.gamma i).symm n :=
  TensorProduct.congr_symm_tmul _ _ m n

/-- *The Leibniz rule for tensor products*:
$`\nabla'_i (m \otimes n) = \nabla'_i m \otimes \Gamma_i n + m \otimes \nabla'_i n`. -/
theorem tensor_nabla_tmul [Module B M] [IsScalarTower B (LaurentRing B K) M] [Module B N]
    [IsScalarTower B (LaurentRing B K) N] (Γ' : ModifiedQConnection K q N) (i : K) (m : M)
    (n : N) :
    (Γ.tensor Γ').nabla i (m ⊗ₜ n) = Γ.nabla i m ⊗ₜ Γ'.gamma i n + m ⊗ₜ Γ'.nabla i n := by
  -- Distribute `x_i⁻¹` over both factors; the cross terms `m ⊗ Γ_i n` cancel.
  simp only [nabla_apply, tensor_gamma_tmul, sub_tmul, tmul_sub, ← smul_tmul', tmul_smul]
  module

/-! ### Checks -/

/-- `Γ_i = id + x_i ∇'_i` on the unit, at a negative exponent: both sides of the identity evaluated
at `x_i⁻¹` are `q⁻¹ x_i⁻¹`. -/
example (q : Bˣ) (i : K) :
    single (Finsupp.single i (-1)) 1 +
        (X i : LaurentRing B K) • (unit K q).nabla i (single (Finsupp.single i (-1)) 1) =
      single (Finsupp.single i (-1)) ((q⁻¹ : Bˣ) : B) := by
  rw [← gamma_eq_add, unit_gamma, qShift_single]
  simp

/-- The balanced tensor action: `Γ_i ((f m) ⊗ n) = σ_i(f) Γ_i m ⊗ Γ_i n = Γ_i m ⊗ σ_i(f) Γ_i n`. -/
example (Γ' : ModifiedQConnection K q N) (i : K) (f : LaurentRing B K) (m : M) (n : N) :
    (Γ.tensor Γ').gamma i ((f • m) ⊗ₜ n) = (qShift q i f • Γ.gamma i m) ⊗ₜ Γ'.gamma i n ∧
      (Γ.tensor Γ').gamma i ((f • m) ⊗ₜ n) = Γ.gamma i m ⊗ₜ (qShift q i f • Γ'.gamma i n) := by
  simp [gamma_smul, smul_tmul]

end ModifiedQConnection

end LaurentRing

end TauCeti
