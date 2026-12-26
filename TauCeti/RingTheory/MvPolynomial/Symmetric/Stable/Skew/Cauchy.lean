/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Cauchy
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur

import TauCeti.LinearAlgebra.TensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The skew Cauchy identity

Write $`C_k = \sum_{\nu \vdash k} s_\nu \otimes s_\nu` for the Cauchy element of degree $`k` and
$`C'_k = \sum_{\nu \vdash k} s_\nu \otimes s_{\nu^t}` for the dual Cauchy element, both placed in
$`\Lambda_R \otimes \Lambda_R`, and $`s_{\lambda/\mu} = s_\mu^\perp s_\lambda` for the skew Schur
functions. This file proves the *skew Cauchy identity*: for Young diagrams $`\lambda` and $`\mu` and
natural numbers $`a` and $`b` with $`a + |\lambda| = b + |\mu|`,

$`\sum_\rho s_{\rho/\lambda} \otimes s_{\rho/\mu} = \sum_{k \ge 0} \sum_\tau C_k \cdot (s_{\mu/\tau} \otimes s_{\lambda/\tau})`

in $`\Lambda^a \otimes \Lambda^b`, where $`\rho` runs over the partitions of $`a + |\lambda|`,
$`\tau` over the partitions with $`|\mu| + k = a + |\tau|`, and the product is that of the algebra
$`\Lambda_R \otimes \Lambda_R`. Its image under $`id \otimes \omega` is the *dual skew Cauchy
identity*
$`\sum_\rho s_{\rho/\lambda} \otimes s_{\rho^t/\mu^t} = \sum_{k \ge 0} \sum_\tau C'_k \cdot (s_{\mu/\tau} \otimes s_{\lambda^t/\tau^t})`.
The statements below are equalities in $`\Lambda_R \otimes \Lambda_R`, whose two sides lie in the
image of $`\Lambda^a \otimes \Lambda^b`. In them $`b` is not a parameter: it is determined by $`a`,
and when $`a + |\lambda| < |\mu|` both sides vanish. The sum over $`k` and $`\tau` is indexed by the
size $`j = |\tau|`, with $`k = a + j - |\mu|`; only $`j \le |\lambda|` contributes, since
$`s_{\lambda/\tau} = 0` when $`|\lambda| < |\tau|`.

The identity rests on two facts about the Cauchy element, which hold because $`f^\perp` is the
adjoint of multiplication by $`f` and the Schur functions are orthonormal: skewing one tensor factor
of $`C_{r + n}` by a function $`f` of degree $`r` gives $`C_n` with the other factor multiplied by
$`f`, $`(\operatorname{id} \otimes f^\perp)(C_{r + n}) = (f \otimes 1) C_n` and
$`(f^\perp \otimes \operatorname{id})(C_{r + n}) = (1 \otimes f) C_n`. The left side of the skew
Cauchy identity is $`(s_\lambda^\perp \otimes s_\mu^\perp)(C_{a + |\lambda|})`, and the coproduct of
$`s_\lambda` relates it to the right side through the Leibniz rule for $`s_\lambda^\perp`.

## Main results

* {forward}`TauCeti.SymmetricFunction.lTensor_skew_map_lof_stableCauchy`,
  {forward}`TauCeti.SymmetricFunction.rTensor_skew_map_lof_stableCauchy`: for $`f` of degree $`r`,
  $`(\operatorname{id} \otimes f^\perp)(C_{r + n}) = (f \otimes 1) C_n` and
  $`(f^\perp \otimes \operatorname{id})(C_{r + n}) = (1 \otimes f) C_n`.
* {forward}`YoungDiagram.sum_skewSchur_tmul_skewSchur`: *the skew Cauchy identity*.
* {forward}`YoungDiagram.sum_skewSchur_tmul_skewSchur_transpose`: *the dual skew Cauchy identity*.
* {forward}`YoungDiagram.sum_skewSchur_tmul_skewSchur_mem_range`,
  {forward}`YoungDiagram.sum_skewSchur_tmul_skewSchur_transpose_mem_range`: the left sides of both
  identities, and hence their right sides, lie in the image of $`\Lambda^a \otimes \Lambda^b`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 5, Example 26, due to A. V. Zelevinsky: the skew Cauchy identity and its dual form.
* R. P. Stanley, _Enumerative Combinatorics, Vol. 2_, Exercise 7.27.
* D. Grinberg, V. Reiner, _Hopf algebras in combinatorics_, Exercise 2.5.11.
-/

public section

open DirectSum Finset TensorProduct YoungDiagram

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- *Skewing the second factor of the Cauchy element multiplies the first*: for {lean}`f` of degree
{lean}`r`, $`(\operatorname{id} \otimes f^\perp)(C_{r + n}) = (f \otimes 1)(C_n)` in
$`\Lambda_R \otimes \Lambda_R`, where $`C_n = \sum_{\rho \vdash n} s_\rho \otimes s_\rho` is the
Cauchy element. -/
theorem lTensor_skew_map_lof_stableCauchy {n r : ℕ} (f : stableSymmetricSubmodule R r) :
    (skew R (of _ r f)).lTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n))
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n)) (stableCauchy R (r + n))) =
      (LinearMap.mulLeft R (of _ r f : SymmetricFunction R)).rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) := by
  simp only [map_lof_stableCauchy, map_sum, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, skew_of_apply_of_eq_sum f _ (add_comm n r),
    tmul_sum, tmul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [smul_tmul', ← sum_tmul]
  -- Expand `f s_σ`, of degree `r + n`, in the Schur basis of that degree.
  simp_rw [of_mul_of, hallInner_of_stableSchur_left, of_eq_same, ← DirectSum.of_smul, ← map_sum,
    ← stableSchurBasis_apply, Module.Basis.sum_repr]

/-- *Skewing the first factor of the Cauchy element multiplies the second*: for {lean}`f` of degree
{lean}`r`, $`(f^\perp \otimes \operatorname{id})(C_{r + n}) = (1 \otimes f)(C_n)` in
$`\Lambda_R \otimes \Lambda_R`, where $`C_n = \sum_{\rho \vdash n} s_\rho \otimes s_\rho` is the
Cauchy element. -/
theorem rTensor_skew_map_lof_stableCauchy {n r : ℕ} (f : stableSymmetricSubmodule R r) :
    (skew R (of _ r f)).rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n))
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n)) (stableCauchy R (r + n))) =
      (LinearMap.mulLeft R (of _ r f : SymmetricFunction R)).lTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) := by
  -- The Cauchy element is symmetric, so this is the previous statement read through the swap.
  have hcomm (m : ℕ) : TensorProduct.comm R _ _
      (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) m)
        (lof R ℕ (fun i => stableSymmetricSubmodule R i) m) (stableCauchy R m)) =
        TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) m)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) m) (stableCauchy R m) := by
    rw [← TensorProduct.map_comm, comm_stableCauchy]
  rw [← hcomm (r + n), LinearMap.rTensor_comm, lTensor_skew_map_lof_stableCauchy,
    ← LinearMap.lTensor_comm, hcomm]

/-- Multiplying the first factor of $`(f^\perp \otimes \operatorname{id})(C_b)` by {lean}`u`, for
{lean}`f` of degree {lean}`r`: this is $`C_{b - r} \cdot (u \otimes f)` when $`r \le b`, and $`0`
when $`b < r`. -/
private theorem rTensor_mulLeft_rTensor_skew_map_lof_stableCauchy {b r : ℕ}
    (u : SymmetricFunction R) (f : stableSymmetricSubmodule R r) :
    (LinearMap.mulLeft R u).rTensor _ ((skew R (of _ r f)).rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) b)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) b) (stableCauchy R b))) =
      if r ≤ b then
        TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (b - r))
            (lof R ℕ (fun i => stableSymmetricSubmodule R i) (b - r)) (stableCauchy R (b - r)) *
          (u ⊗ₜ[R] of _ r f)
      else 0 := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, rTensor_skew_map_lof_stableCauchy, ← LinearMap.comp_apply,
      LinearMap.rTensor_comp_lTensor]
    -- `(u · ⊗ f ·)` is multiplication by `u ⊗ f` in the algebra `Λ_R ⊗ Λ_R`.
    rw [← LinearMap.mulLeft_tmul, LinearMap.mulLeft_apply, mul_comm]
  · -- Each term `f^⊥ s_ρ ⊗ s_ρ` of `(f^⊥ ⊗ id)(C_b)` vanishes, since `f^⊥` lowers degrees by `r`.
    rw [map_lof_stableCauchy, map_sum, map_sum]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [LinearMap.rTensor_tmul, skew_of_of_eq_zero_of_lt f _ (by omega), zero_tmul, map_zero]

/-- The left side of the skew Cauchy identity is
$`(s_\lambda^\perp \otimes s_\mu^\perp)(C_{|\mu| + b})`, which is
$`(s_\lambda^\perp \circ s_\mu \otimes \operatorname{id})(C_b)`. -/
private theorem sum_skewSchur_tmul_skewSchur_eq_rTensor (inner₁ inner₂ : YoungDiagram) {a b : ℕ}
    (hb : a + inner₁.card = inner₂.card + b) :
    ∑ ρ : (a + inner₁.card).Partition,
        skewSchur R inner₁ (ofPartition ρ) ⊗ₜ[R] skewSchur R inner₂ (ofPartition ρ) =
      (skew R (of _ inner₁.card (stableSchur R (shapePartition inner₁))) ∘ₗ
          LinearMap.mulLeft R (of _ inner₂.card (stableSchur R (shapePartition inner₂)) :
            SymmetricFunction R)).rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) b)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) b) (stableCauchy R b)) := by
  rw [LinearMap.rTensor_comp_apply, ← lTensor_skew_map_lof_stableCauchy, ← hb,
    ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
  simp [map_lof_stableCauchy, skewSchur_def]

end TauCeti.SymmetricFunction

namespace YoungDiagram

open TauCeti TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- *The left side of the skew Cauchy identity has bidegree $`(a, b)`*: if
$`a + |\lambda| = b + |\mu|`, then $`\sum_\rho s_{\rho/\lambda} \otimes s_{\rho/\mu}`, with $`\rho`
running over the partitions of $`a + |\lambda|`, lies in the image of $`\Lambda^a \otimes \Lambda^b`
in $`\Lambda_R \otimes \Lambda_R`. By {forward}`YoungDiagram.sum_skewSchur_tmul_skewSchur`, so does
the right side of the identity. -/
theorem sum_skewSchur_tmul_skewSchur_mem_range (inner₁ inner₂ : YoungDiagram) {a b : ℕ}
    (h : a + inner₁.card = b + inner₂.card) :
    ∑ ρ : (a + inner₁.card).Partition,
        skewSchur R inner₁ (ofPartition ρ) ⊗ₜ[R] skewSchur R inner₂ (ofPartition ρ) ∈
      LinearMap.range (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) a)
        (lof R ℕ (fun i => stableSymmetricSubmodule R i) b)) :=
  Submodule.sum_mem _ fun ρ _ =>
    ⟨skewSchur R inner₁ (ofPartition ρ) a ⊗ₜ skewSchur R inner₂ (ofPartition ρ) b, by
      simp [card_ofPartition, h, lof_eq_of]⟩

/-- *The skew Cauchy identity*: for Young diagrams $`\lambda` and $`\mu` and a natural number
{lean}`a`,

$`\sum_\rho s_{\rho/\lambda} \otimes s_{\rho/\mu} = \sum_\tau C_k \cdot (s_{\mu/\tau} \otimes s_{\lambda/\tau})`

in $`\Lambda_R \otimes \Lambda_R`, where $`\rho` runs over the partitions of $`a + |\lambda|`,
$`\tau` over the partitions of the numbers $`j \le |\lambda|` with $`|\mu| \le a + j`,
$`k = a + j - |\mu|`, and $`C_k = \sum_{\nu \vdash k} s_\nu \otimes s_\nu` is the Cauchy element,
multiplied in the algebra $`\Lambda_R \otimes \Lambda_R`. Both sides lie in
$`\Lambda^a \otimes \Lambda^b` for $`b = a + |\lambda| - |\mu|`, and both vanish when
$`a + |\lambda| < |\mu|`. The partitions $`\tau` with $`j > |\lambda|` contribute nothing, since
$`s_{\lambda/\tau} = 0` for them. For $`\lambda = \mu = \emptyset` the identity is the definition of
$`C_a`. -/
theorem sum_skewSchur_tmul_skewSchur (inner₁ inner₂ : YoungDiagram) (a : ℕ) :
    ∑ ρ : (a + inner₁.card).Partition,
        skewSchur R inner₁ (ofPartition ρ) ⊗ₜ[R] skewSchur R inner₂ (ofPartition ρ) =
      ∑ j ∈ range (inner₁.card + 1) with inner₂.card ≤ a + j, ∑ τ : j.Partition,
        TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + j - inner₂.card))
            (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + j - inner₂.card))
            (stableCauchy R (a + j - inner₂.card)) *
          (skewSchur R (ofPartition τ) inner₂ ⊗ₜ[R] skewSchur R (ofPartition τ) inner₁) := by
  by_cases hμ : inner₂.card ≤ a + inner₁.card
  swap
  · -- Both sides vanish: `s_(ρ/μ) = 0` for `|ρ| < |μ|`, and the sum over `j` is empty.
    rw [Finset.sum_eq_zero fun ρ _ => by
      rw [skewSchur_eq_zero_of_card_lt (inner := inner₂) (by rw [card_ofPartition]; omega),
        tmul_zero]]
    refine (Finset.sum_eq_zero fun j hj => ?_).symm
    rw [Finset.mem_filter, Finset.mem_range] at hj
    omega
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hμ
  rw [sum_skewSchur_tmul_skewSchur_eq_rTensor inner₁ inner₂ hb, skew_comp_mulLeft_eq_sum,
    Finset.sum_filter]
  -- Expand `(∑_j ∑_τ s_(μ/τ) ∘ s_(λ/τ)^⊥) ⊗ id` into a double sum, and compare terms.
  simp only [LinearMap.rTensor_sum, LinearMap.sum_apply, LinearMap.rTensor_comp_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  -- `s_(λ/τ)` has degree `r = |λ| - j`, and `r ≤ b` exactly when `|μ| ≤ a + j`.
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Finset.mem_range_succ_iff.1 hj)
  have hτ (τ : j.Partition) : r + (ofPartition τ).card = inner₁.card := by
    rw [card_ofPartition, hr]
  -- The Cauchy element of degree `b - r` is the one of degree `a + j - |μ|`.
  have hk : b - r = a + j - inner₂.card := by omega
  split_ifs with hj'
  · refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← of_skewSchur_apply (hτ τ), rTensor_mulLeft_rTensor_skew_map_lof_stableCauchy,
      ite_eq_left (by omega), hk]
  · refine Finset.sum_eq_zero fun τ _ => ?_
    rw [← of_skewSchur_apply (hτ τ), rTensor_mulLeft_rTensor_skew_map_lof_stableCauchy,
      ite_eq_right (by omega)]

/-- *The left side of the dual skew Cauchy identity has bidegree $`(a, b)`*: if
$`a + |\lambda| = b + |\mu|`, then $`\sum_\rho s_{\rho/\lambda} \otimes s_{\rho^t/\mu^t}`, with
$`\rho` running over the partitions of $`a + |\lambda|`, lies in the image of
$`\Lambda^a \otimes \Lambda^b` in $`\Lambda_R \otimes \Lambda_R`. By
{forward}`YoungDiagram.sum_skewSchur_tmul_skewSchur_transpose`, so does the right side of the
identity. -/
theorem sum_skewSchur_tmul_skewSchur_transpose_mem_range (inner₁ inner₂ : YoungDiagram) {a b : ℕ}
    (h : a + inner₁.card = b + inner₂.card) :
    ∑ ρ : (a + inner₁.card).Partition,
        skewSchur R inner₁ (ofPartition ρ) ⊗ₜ[R]
          skewSchur R inner₂.transpose (ofPartition ρ).transpose ∈
      LinearMap.range (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) a)
        (lof R ℕ (fun i => stableSymmetricSubmodule R i) b)) :=
  Submodule.sum_mem _ fun ρ _ =>
    ⟨skewSchur R inner₁ (ofPartition ρ) a ⊗ₜ
        skewSchur R inner₂.transpose (ofPartition ρ).transpose b, by
      simp [card_ofPartition, card_transpose, h, lof_eq_of]⟩

/-- *The dual skew Cauchy identity*: for Young diagrams $`\lambda` and $`\mu` and a natural number
{lean}`a`,

$`\sum_\rho s_{\rho/\lambda} \otimes s_{\rho^t/\mu^t} = \sum_\tau C'_k \cdot (s_{\mu/\tau} \otimes s_{\lambda^t/\tau^t})`

in $`\Lambda_R \otimes \Lambda_R`, where $`\rho` runs over the partitions of $`a + |\lambda|`,
$`\tau` over the partitions of the numbers $`j \le |\lambda|` with $`|\mu| \le a + j`,
$`k = a + j - |\mu|`, and $`C'_k = \sum_{\nu \vdash k} s_\nu \otimes s_{\nu^t}` is the dual Cauchy
element, multiplied in the algebra $`\Lambda_R \otimes \Lambda_R`. It is the image of the skew
Cauchy identity {name}`YoungDiagram.sum_skewSchur_tmul_skewSchur` under $`id \otimes \omega`. -/
theorem sum_skewSchur_tmul_skewSchur_transpose (inner₁ inner₂ : YoungDiagram) (a : ℕ) :
    ∑ ρ : (a + inner₁.card).Partition,
        skewSchur R inner₁ (ofPartition ρ) ⊗ₜ[R]
          skewSchur R inner₂.transpose (ofPartition ρ).transpose =
      ∑ j ∈ range (inner₁.card + 1) with inner₂.card ≤ a + j, ∑ τ : j.Partition,
        TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + j - inner₂.card))
            (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + j - inner₂.card))
            (stableDualCauchy R (a + j - inner₂.card)) *
          (skewSchur R (ofPartition τ) inner₂ ⊗ₜ[R]
            skewSchur R (ofPartition τ).transpose inner₁.transpose) := by
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id R _) (omega R).toAlgHom)
    (sum_skewSchur_tmul_skewSchur (R := R) inner₁ inner₂ a)
  simp only [map_sum, map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgEquiv.coe_toAlgHom, omega_skewSchur, map_omega_map_lof_stableCauchy] at h
  exact h

end YoungDiagram
