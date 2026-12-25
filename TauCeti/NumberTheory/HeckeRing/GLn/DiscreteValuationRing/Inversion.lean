/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.NumberTheory.HeckeRing.AntiInvolution
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.HeckeRing.Normalizer
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.GroupTheory.DoubleCoset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The central coset and the inversion formula in the local Hecke ring of $`\operatorname{GL}_n`

Let $`R` be a domain with fraction field $`K` whose quotients by nonzero ideals are finite, such as
a discrete valuation ring with finite residue field, let $`\pi \in K^x` (in the application, the
image of a uniformizer), and $`\eta_j = \operatorname{diag}(\pi^{(j)}, 1^{(n - j)})`
({name}`HeckeRing.GLn.minusculeDiag`). In the Hecke ring
$`H = \mathbb{T} \top \operatorname{GL}_n(R) S` of
$`(\operatorname{GL}_n(K), \operatorname{GL}_n(R))`, over any coefficient semiring $`S`, write
$`T^{(j)} = [K \eta_j K]`.

* The operator $`T^{(n)}` is the single coset of the central element $`\pi`, and it is a unit of
  $`H` with inverse the coset of $`\pi^{-1}` ({forward}`HeckeRing.GLn.scalarCosetUnit`).
* *Inversion.* For $`0 \le j \le n`, $`T^{(n)} [K \eta_j^{-1} K] = T^{(n - j)}`
  ({forward}`HeckeRing.GLn.single_minusculeCoset_self_mul_single_inv`). Indeed
  $`\pi \eta_j^{-1} = \operatorname{diag}(1^{(j)}, \pi^{(n - j)})` is conjugate to $`\eta_{n - j}`
  by the permutation matrix of $`i \mapsto n - 1 - i`, which lies in $`\operatorname{GL}_n(R)`, and
  the central coset multiplies with coefficient one
  ({name}`HeckeCosetModule.single_mul_single_of_mem_normalizer`). Hence
  $`[K \eta_j^{-1} K] = (T^{(n)})^{-1} T^{(n - j)}`
  ({forward}`HeckeRing.GLn.single_inv_minusculeDiag_eq`), which is how the slash operators of the
  inverse elements are expressed through the operators $`T^{(j)}`; at a split place $`v = w w^c` of
  a unitary group the operators at $`w^c` are of this form.
* *The Hecke involution.* Inversion $`g \mapsto g^{-1}` is an anti-involution of the Hecke datum
  ({name}`HeckeAntiInvolution.inv`), so $`\iota = [K g K] \mapsto [K g^{-1} K]` is an $`S`-linear
  involution of $`H` ({name}`HeckeAntiInvolution.heckeLinearEquiv`), which reverses products when
  $`S` is commutative ({name}`HeckeAntiInvolution.heckeLinearEquiv_mul`), and the inversion formula
  computes it on the generators: $`\iota(T^{(j)}) = (T^{(n)})^{-1} T^{(n - j)}`. This is the
  involution through which a maximal ideal of a spherical Hecke algebra has a dual ideal.

## Main definitions

* {forward}`HeckeRing.GLn.scalarCosetUnit` (with arguments $`R`, $`S`, $`\pi`, $`n`): the unit
  $`[K \pi K]` of the local Hecke ring.

## Main results

* {forward}`HeckeRing.GLn.single_minusculeCoset_self_mul_single_inv`:
  $`T^{(n)} [K \eta_j^{-1} K] = T^{(n - j)}`.
* {forward}`HeckeRing.GLn.single_inv_minusculeDiag_eq`:
  $`[K \eta_j^{-1} K] = (T^{(n)})^{-1} T^{(n - j)}`.
* {forward}`HeckeRing.GLn.heckeLinearEquiv_inv_single_minusculeCoset`:
  $`\iota(T^{(j)}) = (T^{(n)})^{-1} T^{(n - j)}`, and
  {forward}`HeckeRing.GLn.heckeLinearEquiv_inv_val_scalarCosetUnit`:
  $`\iota(T^{(n)}) = (T^{(n)})^{-1}`.
* {forward}`Representation.doubleCosetOperator_inv_minusculeDiag_apply`: on
  $`\operatorname{GL}_n(R)`-fixed vectors of any representation $`\rho` of $`\operatorname{GL}_n(K)`
  over a commutative semiring, $`[K \eta_j^{-1} K]` acts as
  $`\rho(\eta_n^{-1}) \circ [K \eta_{n - j} K]`.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), §3.2.
* M. Emerton and T. Gee, _A geometric perspective on the Breuil–Mézard conjecture_, J. Inst.
  Math. Jussieu 13 (2014), §5.3.

The inversion formula is adapted from grh-lean ({url}`https://github.com/lsernau/grh-lean`, Apache
2.0, Copyright 2026 Anthropic PBC),
[Lib/Weil/Unramified/HeckeGL.lean](https://github.com/lsernau/grh-lean/blob/main/Lib/Weil/Unramified/HeckeGL.lean),
declarations the source's lemma on the dual of a Hecke operator and the source's lemma
characterizing when a scalar multiple lies in a basic double coset, where it is stated for the
action of the Hecke operators on $`\operatorname{GL}_n(O_w)`-fixed vectors of a representation.
-/

public section

open Matrix DoubleCoset HeckeCosetModule TauCeti
open scoped HeckeCosetModule

namespace HeckeRing.GLn

variable {K : Type*} [Field K] {n : ℕ}

/-- $`\eta_n` is the scalar matrix {lean}`π`, which is central in $`\operatorname{GL}_n(K)`. -/
theorem minusculeDiag_self_mem_center (π : Kˣ) (n : ℕ) :
    minusculeDiag π n n ∈ Subgroup.center (GL (Fin n) K) := by
  rw [minusculeDiag_of_le π le_rfl, GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨π, rfl⟩

/-- $`\eta_n(\eta_j^{-1}) = \operatorname{diag}(1^{(j)}, \pi^{(n - j)})` is the conjugate of
$`\eta_{n - j}` by the permutation matrix of the reversal $`i \mapsto n - 1 - i`. -/
theorem minusculeDiag_self_mul_inv_eq (π : Kˣ) {j : ℕ} (hj : j ≤ n) :
    minusculeDiag π n n * (minusculeDiag π n j)⁻¹ =
      (permutationGL (k := K) Fin.revPerm)⁻¹ * minusculeDiag π n (n - j) *
        permutationGL (k := K) Fin.revPerm := by
  set p := permutationGL (k := K) (Fin.revPerm : Equiv.Perm (Fin n))
  have h : p * (minusculeDiag π n n * (minusculeDiag π n j)⁻¹) * p⁻¹ =
      minusculeDiag π n (n - j) := by
    rw [minusculeDiag_def, minusculeDiag_def, minusculeDiag_def, ← map_inv, ← map_mul,
      permutationGL_mul_diagGL_mul_inv]
    congr 1
    funext i
    have hi := i.isLt
    have hrev : ((Fin.revPerm⁻¹ i : Fin n) : ℕ) = n - (i + 1) := by
      rw [Equiv.Perm.inv_def, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
    by_cases h : (i : ℕ) < n - j
    · simp only [Pi.mul_apply, Pi.inv_apply, hrev, show n - (i + 1) < n by omega, ite_true,
        show ¬ n - (i + 1) < j by omega, ite_false, inv_one, _root_.mul_one, h]
    · simp only [Pi.mul_apply, Pi.inv_apply, hrev, show n - (i + 1) < n by omega, ite_true,
        show n - (i + 1) < j by omega, mul_inv_cancel, h, ite_false]
  rw [← h]
  group

variable {R : Type*} [CommRing R] [Algebra R K]

/-- The permutation matrices lie in $`\operatorname{GL}_n(R)`. -/
theorem permutationGL_mem_integralGL (σ : Equiv.Perm (Fin n)) :
    permutationGL (k := K) σ ∈ integralGL R K (Fin n) :=
  ⟨permutationGL σ, map_permutationGL _ σ⟩

/-- $`\eta_n \eta_j^{-1}` lies in the double coset of $`\eta_{n - j}`. -/
theorem minusculeDiag_self_mul_inv_mem_doubleCoset (π : Kˣ) {j : ℕ} (hj : j ≤ n) :
    minusculeDiag π n n * (minusculeDiag π n j)⁻¹ ∈
      doubleCoset (minusculeDiag π n (n - j)) (integralGL R K (Fin n))
        (integralGL R K (Fin n)) := by
  rw [minusculeDiag_self_mul_inv_eq π hj]
  exact mem_doubleCoset.mpr ⟨_, inv_mem (permutationGL_mem_integralGL _), _,
    permutationGL_mem_integralGL _, rfl⟩

section Units

variable [IsFractionRing R K] [Ring.HasFiniteQuotients R] (S : Type*) [Semiring S]

variable (R) in
/-- *The central coset is a unit of the local Hecke ring.* The double coset $`[K \pi K] = T^{(n)}`
of the central element $`\eta_n = \pi` is a unit of the Hecke ring of
$`(\operatorname{GL}_n(K), \operatorname{GL}_n(R))` over any coefficient semiring {lean}`S`, with
inverse $`[K \pi^{-1} K]`. -/
noncomputable def scalarCosetUnit (π : Kˣ) (n : ℕ) :
    (𝕋 (⊤ : Submonoid (GL (Fin n) K)) (integralGL R K (Fin n)) S)ˣ :=
  unitOfMemNormalizer S (Submonoid.mem_top _) (Submonoid.mem_top _)
    (Subgroup.center_le_normalizer _ (minusculeDiag_self_mem_center π n))

/-- The underlying element of {name}`scalarCosetUnit` is $`T^{(n)} = [K \eta_n K]`. -/
@[simp]
theorem val_scalarCosetUnit (π : Kˣ) :
    (scalarCosetUnit R S π n : 𝕋 (⊤ : Submonoid (GL (Fin n) K)) (integralGL R K (Fin n)) S) =
      single S (minusculeCoset R π n n) 1 := by
  rw [scalarCosetUnit, val_unitOfMemNormalizer, minusculeCoset_def]

/-- The inverse of {name}`scalarCosetUnit` is the coset $`[K \pi^{-1} K]`. -/
@[simp]
theorem val_inv_scalarCosetUnit (π : Kˣ) :
    (↑(scalarCosetUnit R S π n)⁻¹ :
        𝕋 (⊤ : Submonoid (GL (Fin n) K)) (integralGL R K (Fin n)) S) =
      single S (HeckeCoset.mk _ _ ⟨(minusculeDiag π n n)⁻¹, Submonoid.mem_top _⟩) 1 :=
  by rw [scalarCosetUnit, val_inv_unitOfMemNormalizer]

/-- *The inversion formula* $`T^{(n)} [K \eta_j^{-1} K] = T^{(n - j)}` for $`0 \le j \le n`, in the
Hecke ring of $`(\operatorname{GL}_n(K), \operatorname{GL}_n(R))` over any coefficient semiring. -/
theorem single_minusculeCoset_self_mul_single_inv (π : Kˣ) {j : ℕ} (hj : j ≤ n) :
    single S (minusculeCoset R π n n) 1 *
        single S (HeckeCoset.mk (integralGL R K (Fin n)) (integralGL R K (Fin n))
          ⟨(minusculeDiag π n j)⁻¹, Submonoid.mem_top _⟩) 1 =
      single S (minusculeCoset R π n (n - j)) 1 := by
  rw [minusculeCoset_def, minusculeCoset_def, single_mul_single_of_mem_normalizer S
    (Subgroup.center_le_normalizer _ (minusculeDiag_self_mem_center π n))]
  exact congrArg (single S · 1)
    (HeckeCoset.mk_eq_mk_of_mem (minusculeDiag_self_mul_inv_mem_doubleCoset π hj))

/-- *The coset of $`\eta_j^{-1}` through the operators $`T^{(j)}`*:
$`[K \eta_j^{-1} K] = (T^{(n)})^{-1} T^{(n - j)}` for $`0 \le j \le n`. -/
theorem single_inv_minusculeDiag_eq (π : Kˣ) {j : ℕ} (hj : j ≤ n) :
    single S (HeckeCoset.mk (integralGL R K (Fin n)) (integralGL R K (Fin n))
        ⟨(minusculeDiag π n j)⁻¹, Submonoid.mem_top _⟩) 1 =
      ↑(scalarCosetUnit R S π n)⁻¹ * single S (minusculeCoset R π n (n - j)) 1 := by
  rw [← single_minusculeCoset_self_mul_single_inv S π hj, ← _root_.mul_assoc,
    ← val_scalarCosetUnit, Units.inv_mul, _root_.one_mul]

end Units

section Involution

variable [IsFractionRing R K] [Ring.HasFiniteQuotients R] (S : Type*)

/-- Inversion sends $`T^{(j)} = [K \eta_j K]` to $`[K \eta_j^{-1} K]`. -/
theorem onHeckeCoset_inv_minusculeCoset (π : Kˣ) (j : ℕ) :
    (HeckeAntiInvolution.inv (integralGL R K (Fin n))).onHeckeCoset (minusculeCoset R π n j) =
      HeckeCoset.mk _ _ ⟨(minusculeDiag π n j)⁻¹, Submonoid.mem_top _⟩ := by
  rw [minusculeCoset_def, HeckeAntiInvolution.onHeckeCoset_mk]
  exact HeckeCoset.mk_congr_val (HeckeAntiInvolution.inv_bar _ _)

/-- *The Hecke involution on the operators $`T^{(j)}`*: the involution
$`\iota = [K g K] \mapsto [K g^{-1} K]` of the local Hecke ring sends $`T^{(j)}` to
$`(T^{(n)})^{-1} T^{(n - j)}` for $`0 \le j \le n`, over any coefficient semiring. -/
theorem heckeLinearEquiv_inv_single_minusculeCoset [Semiring S] (π : Kˣ) {j : ℕ}
    (hj : j ≤ n) :
    (HeckeAntiInvolution.inv (integralGL R K (Fin n))).heckeLinearEquiv S
        (single S (minusculeCoset R π n j) 1) =
      ↑(scalarCosetUnit R S π n)⁻¹ * single S (minusculeCoset R π n (n - j)) 1 := by
  rw [HeckeAntiInvolution.heckeLinearEquiv_single, onHeckeCoset_inv_minusculeCoset,
    single_inv_minusculeDiag_eq S π hj]

/-- The Hecke involution inverts the central operator: $`\iota(T^{(n)}) = (T^{(n)})^{-1}`. -/
theorem heckeLinearEquiv_inv_val_scalarCosetUnit [Semiring S] (π : Kˣ) :
    (HeckeAntiInvolution.inv (integralGL R K (Fin n))).heckeLinearEquiv S
        (scalarCosetUnit R S π n) =
      ↑(scalarCosetUnit R S π n)⁻¹ := by
  rw [val_scalarCosetUnit, heckeLinearEquiv_inv_single_minusculeCoset S π le_rfl, Nat.sub_self,
    minusculeCoset_zero, ← one_def, _root_.mul_one]

end Involution

end HeckeRing.GLn

namespace Representation

open HeckeRing.GLn

variable {R K A W : Type*} [CommRing R] [Field K] [Algebra R K]
  [CommSemiring A] [AddCommMonoid W] [Module A W] {n : ℕ}

/-- *Inversion duality for minuscule double coset operators on representations.* For any commutative
ring {lean}`R` with {lean}`Algebra R K`, any commutative semiring {lean}`A`, and any representation
{lean}`ρ` of $`\operatorname{GL}_n(K)` on an {lean}`A`-module {lean}`W`, on any
$`\operatorname{GL}_n(R)`-fixed vector {lean}`v`, the inverse minuscule double coset operator
$`[K_0 \eta_j^{-1} K_0]` equals $`\rho(\eta_n^{-1})` applied to $`[K_0 \eta_{n - j} K_0]`. -/
theorem doubleCosetOperator_inv_minusculeDiag_apply
    (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ) (j : ℕ) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n j)⁻¹ v =
      ρ (minusculeDiag π n n)⁻¹
        (ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n (n - j)) v) := by
  classical
  set K₀ := integralGL R K (Fin n)
  have hsub : n - min j n = n - j := by omega
  have hset :
      doubleCoset (minusculeDiag π n j)⁻¹ (K₀ : Set _) K₀ =
        ((minusculeDiag π n n)⁻¹⁻¹ * ·) ⁻¹'
          doubleCoset (minusculeDiag π n (n - j)) (K₀ : Set _) K₀ := by
    ext g
    simp only [Set.mem_preimage, inv_inv]
    rw [← minusculeDiag_min π n j, ← hsub, ← DoubleCoset.doubleCoset_eq_of_mem
        (minusculeDiag_self_mul_inv_mem_doubleCoset (R := R) π (min_le_right j n)),
      DoubleCoset.mul_mem_doubleCoset_mul_iff_of_mem_center (minusculeDiag_self_mem_center π n)]
  have hfun :
      (doubleCoset (minusculeDiag π n j)⁻¹ (K₀ : Set _) K₀).indicator (1 : GL (Fin n) K → A) =
        fun g ↦ (doubleCoset (minusculeDiag π n (n - j)) (K₀ : Set _) K₀).indicator 1
          ((minusculeDiag π n n)⁻¹⁻¹ * g) := by
    funext g
    rw [hset, ← Pi.one_comp ((minusculeDiag π n n)⁻¹⁻¹ * ·)]
    exact Set.indicator_comp_right ((minusculeDiag π n n)⁻¹⁻¹ * ·)
  rw [Representation.doubleCosetOperator_def, hfun, Representation.heckeOperator_apply_comp_inv_mul
    (fun g k hk ↦ DoubleCoset.indicator_doubleCoset_mul_right _ g hk) hv,
    Representation.doubleCosetOperator_def]

end Representation
