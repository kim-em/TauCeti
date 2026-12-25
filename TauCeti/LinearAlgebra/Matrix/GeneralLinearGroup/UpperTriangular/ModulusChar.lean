/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusChar

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Finset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Borel modulus character of $`\operatorname{GL}_m` and normalized principal-series
factorization

For a finite ordered index type $`m`, a monoid $`G`, a commutative group $`H`, and a base character
$`\nu`, a monoid homomorphism from $`G` to $`H` (such as the normalized absolute value
$`x \mapsto |x|` on $`F^x`), the Borel modulus character $`\operatorname{borelModulusChar}(\nu)`, a
monoid homomorphism from $`m \to G` to $`H` is

$`\delta_{\mathcal{B}}(t) = \prod_{i < j} \nu(t(i))\, \nu(t(j))^{-1}`.

Collecting occurrences of each coordinate $`i : m` expresses
$`\operatorname{borelModulusChar}(\nu)(t)` as
$`\prod_{i : m} \nu(t(i))^{\#\{k \mid i < k\} - \#\{k \mid k < i\}}`, which for
{forward_lean}`m = Fin N` specializes to $`\prod_{i : \operatorname{Fin} N} \nu(t(i))^{N - 1 - 2i}`.
When $`\nu` has a square-root character $`\nu_{\mathrm{half}}`, a monoid homomorphism from $`G` to
$`H` (meaning $`\nu(x) = \nu_{\mathrm{half}}(x)^2` for all $`x`, e.g.
$`\nu_{\mathrm{half}}(x) = |x|^{1/2}`), $`\operatorname{borelModulusChar}(\nu_{\mathrm{half}})` is
$`\delta_{\mathcal{B}}^{1/2}` and $`\operatorname{shiftedTorusChar}(\nu, \theta)` factors as

$`\xi_{\theta}(t) = \delta_{\mathcal{B}}^{1/2}(t) \prod_{i : m} \theta(i)(t(i))\, \nu_{\mathrm{half}}(t(i))^{|m| - 1}`,

identifying the unnormalized principal series $`I_{\mathcal{B}}(\xi_{\theta})` with the normalized
principal series of the character $`t \mapsto \prod_i \theta(i)(t(i))\, |t(i)|^{(N - 1)/2}`.

## Main definitions

* {forward}`TauCeti.borelModulusChar`: the Borel modulus character (a monoid homomorphism from
  $`m \to G` to $`H`) sending $`t` to $`\prod_{i < j} \nu(t(i))\, \nu(t(j))^{-1}`.

## Main results

* {forward}`TauCeti.borelModulusChar_apply`, {forward}`TauCeti.inv_borelModulusChar_apply`: defining
  product formulas for $`\delta_{\mathcal{B}}(t)` and $`\delta_{\mathcal{B}}(t)^{-1}`.
* {forward}`TauCeti.borelModulusChar_eq_prod_zpow`,
  {forward}`TauCeti.borelModulusChar_eq_prod_zpow_fin`: coordinatewise exponent formula
  $`\prod_i \nu(t(i))^{\#\{k \mid i < k\} - \#\{k \mid k < i\}}` and its {forward_lean}`Fin N`
  specialization $`\prod_i \nu(t(i))^{N - 1 - 2i}`.
* {forward}`TauCeti.borelModulusChar_mulSingle`, {forward}`TauCeti.borelModulusChar_mulSingle_fin`:
  evaluation on a single-coordinate torus element {name}`Pi.mulSingle` applied to $`i` and $`x`.
* {forward}`TauCeti.borelModulusChar_one`, {forward}`TauCeti.borelModulusChar_mul`,
  {forward}`TauCeti.borelModulusChar_inv`, {forward}`TauCeti.borelModulusChar_pow`: multiplicativity
  of {forward (full := TauCeti.borelModulusChar)}`borelModulusChar` in the base character $`\nu`.
* {forward}`TauCeti.shiftedTorusChar_eq_borelModulusChar_mul`: the normalized principal-series
  factorization
  $`\operatorname{shiftedTorusChar}(\nu_{\mathrm{half}}^2, \theta)(t) = \operatorname{borelModulusChar}(\nu_{\mathrm{half}})(t) \prod_i \theta(i)(t(i)) \cdot`
  $`\nu_{\mathrm{half}}(t(i))^{|m| - 1}`.

## References

* W. Casselman, _The unramified principal series of $`p`-adic groups. I. The spherical function_,
  Compositio Math. *40* (1980), 387–406.
* A. Borel and W. Casselman (eds.), _Automorphic Forms, Representations and L-Functions_,
  Proc. Sympos. Pure Math. *33* (1979), Part 1.
-/

public section

open Finset

namespace TauCeti

section BorelModulus

variable {m G H : Type*} [Fintype m] [LT m] [DecidableRel ((· < ·) : m → m → Prop)]
  [Monoid G] [CommGroup H]

/-- The Borel modulus character
$`\delta_{\mathcal{B}}(t) = \prod_{i < j} \nu(t(i))\, \nu(t(j))^{-1}` on the diagonal torus
$`m \to G` relative to a base character {lean}`ν : G →* H`. -/
def borelModulusChar (ν : G →* H) : (m → G) →* H where
  toFun t :=
    ∏ p ∈ (Finset.univ : Finset (m × m)).filter (fun p ↦ p.fst < p.snd),
      ν (t p.fst) * (ν (t p.snd))⁻¹
  map_one' := by simp
  map_mul' t₁ t₂ := by
    simp only [Pi.mul_apply, map_mul, mul_inv]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    exact mul_mul_mul_comm _ _ _ _

/-- Defining formula for {name}`TauCeti.borelModulusChar`. -/
theorem borelModulusChar_apply (ν : G →* H) (t : m → G) :
    borelModulusChar ν t =
      ∏ p ∈ (Finset.univ : Finset (m × m)).filter (fun p ↦ p.fst < p.snd),
        ν (t p.fst) * (ν (t p.snd))⁻¹ := by
  rfl

/-- The inverse of the Borel modulus character is $`\prod_{i < j} \nu(t(j))\, \nu(t(i))^{-1}`. -/
theorem inv_borelModulusChar_apply (ν : G →* H) (t : m → G) :
    (borelModulusChar ν t)⁻¹ =
      ∏ p ∈ (Finset.univ : Finset (m × m)).filter (fun p ↦ p.fst < p.snd),
        ν (t p.snd) * (ν (t p.fst))⁻¹ := by
  rw [borelModulusChar_apply, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [mul_inv, inv_inv, mul_comm]

/-- Coordinatewise factorization of {name}`TauCeti.borelModulusChar`:
$`\delta_{\mathcal{B}}(t) = \prod_i \nu(t(i))^{\#\{k \mid i < k\} - \#\{k \mid k < i\}}`. -/
theorem borelModulusChar_eq_prod_zpow (ν : G →* H) (t : m → G) :
    borelModulusChar ν t =
      ∏ i : m, ν (t i) ^
        ((#(Finset.univ.filter fun k : m ↦ i < k) : ℤ) -
          #(Finset.univ.filter fun k : m ↦ k < i)) := by
  rw [borelModulusChar_apply, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hprod (r : m → m → Prop) [DecidableRel r] :
      ∏ p ∈ (Finset.univ : Finset (m × m)).filter (fun p ↦ r p.fst p.snd), ν (t p.fst) =
        ∏ i : m, ν (t i) ^ #(Finset.univ.filter fun k : m ↦ r i k) := by
    rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Finset.prod_ite, Finset.prod_const]
  have h1 := hprod (· < ·)
  have h2 : ∏ p ∈ (Finset.univ : Finset (m × m)).filter (fun p ↦ p.fst < p.snd), ν (t p.snd) =
      ∏ j : m, ν (t j) ^ #(Finset.univ.filter fun k : m ↦ k < j) := by
    rw [Finset.prod_equiv (Equiv.prodComm m m) (s := (Finset.univ : Finset (m × m)).filter
        fun p ↦ p.fst < p.snd) (t := (Finset.univ : Finset (m × m)).filter fun p ↦ p.snd < p.fst)
        (g := fun p ↦ ν (t p.fst)) (by simp) (by simp)]
    exact hprod (fun i k ↦ k < i)
  rw [h1, h2, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [zpow_sub, zpow_natCast, zpow_natCast]

/-- Evaluation of {name}`TauCeti.borelModulusChar` on a single-coordinate torus element. -/
@[simp]
theorem borelModulusChar_mulSingle [DecidableEq m] (ν : G →* H) (i : m) (x : G) :
    borelModulusChar ν (Pi.mulSingle i x) =
      ν x ^ ((#(Finset.univ.filter fun k : m ↦ i < k) : ℤ) -
        #(Finset.univ.filter fun k : m ↦ k < i)) := by
  rw [borelModulusChar_eq_prod_zpow, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.mulSingle_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- The Borel modulus character of the trivial character is trivial. -/
@[simp]
theorem borelModulusChar_one :
    borelModulusChar (m := m) (1 : G →* H) = (1 : (m → G) →* H) := by
  ext t
  simp [borelModulusChar_apply]

/-- {name}`TauCeti.borelModulusChar` is multiplicative in the base character $`\nu`. -/
@[simp]
theorem borelModulusChar_mul (ν₁ ν₂ : G →* H) :
    borelModulusChar (m := m) (ν₁ * ν₂) =
      borelModulusChar (m := m) ν₁ * borelModulusChar (m := m) ν₂ := by
  ext t
  simp only [MonoidHom.mul_apply, borelModulusChar_apply, mul_inv, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  exact mul_mul_mul_comm _ _ _ _

/-- {name}`TauCeti.borelModulusChar` commutes with inversion of the base character {lean}`ν`. -/
@[simp]
theorem borelModulusChar_inv (ν : G →* H) :
    borelModulusChar (m := m) ν⁻¹ = (borelModulusChar (m := m) ν)⁻¹ := by
  ext t
  rw [MonoidHom.inv_apply, borelModulusChar_apply, inv_borelModulusChar_apply]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp [mul_comm]

/-- {name}`TauCeti.borelModulusChar` commutes with natural powers of the base character {lean}`ν`.
-/
@[simp]
theorem borelModulusChar_pow (ν : G →* H) (n : ℕ) :
    borelModulusChar (m := m) (ν ^ n) = borelModulusChar (m := m) ν ^ n := by
  ext t
  simp only [MonoidHom.pow_apply, borelModulusChar_apply, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [mul_pow, inv_pow]

end BorelModulus

section FinSpecialization

variable {G H : Type*} [Monoid G] [CommGroup H]

/-- Coordinatewise formula for {name}`TauCeti.borelModulusChar` on {lean}`Fin N`:
$`\delta_{\mathcal{B}}(t) = \prod_{i : \operatorname{Fin} N} \nu(t(i))^{N - 1 - 2i}`. -/
theorem borelModulusChar_eq_prod_zpow_fin {N : ℕ} (ν : G →* H) (t : Fin N → G) :
    borelModulusChar ν t = ∏ i : Fin N, ν (t i) ^ ((N : ℤ) - 1 - 2 * (i : ℤ)) := by
  simp only [borelModulusChar_eq_prod_zpow, Fin.card_filter_lt_sub_card_filter_gt]

/-- Single-coordinate evaluation of {name}`TauCeti.borelModulusChar` on {lean}`Fin N`:
$`\delta_{\mathcal{B}}(\operatorname{Pi.mulSingle}(i, x)) = \nu(x)^{N - 1 - 2i}`. -/
theorem borelModulusChar_mulSingle_fin {N : ℕ} (ν : G →* H) (i : Fin N) (x : G) :
    borelModulusChar ν (Pi.mulSingle i x) = ν x ^ ((N : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [borelModulusChar_mulSingle, Fin.card_filter_lt_sub_card_filter_gt]

end FinSpecialization

section ShiftedFactorization

variable {m G H : Type*} [Fintype m] [LinearOrder m] [Monoid G] [CommGroup H]

/-- *Normalized principal-series factorization.* The unnormalized principal-series torus character
{lean}`TauCeti.shiftedTorusChar (ν_half ^ 2) θ` factors as $`\delta_{\mathcal{B}}^{1/2}` times
$`t \mapsto \prod_i \theta(i)(t(i))\, \nu_{\mathrm{half}}(t(i))^{|m| - 1}`. -/
theorem shiftedTorusChar_eq_borelModulusChar_mul (ν_half : G →* H) (θ : m → G →* H) (t : m → G) :
    shiftedTorusChar (ν_half ^ 2) θ t =
      borelModulusChar ν_half t *
        ∏ i : m, θ i (t i) * ν_half (t i) ^ (Fintype.card m - 1) := by
  rw [shiftedTorusChar_apply, borelModulusChar_eq_prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpart := (Finset.card_filter_lt_add_card_filter_gt_add_one (Finset.mem_univ i)).trans
    Finset.card_univ
  have hexp : ((2 * #(Finset.univ.filter fun k : m ↦ i < k) : ℕ) : ℤ) =
      ((#(Finset.univ.filter fun k : m ↦ i < k) : ℤ) -
        #(Finset.univ.filter fun k : m ↦ k < i)) + ((Fintype.card m - 1 : ℕ) : ℤ) := by
    omega
  rw [MonoidHom.pow_apply, ← pow_mul, ← zpow_natCast (ν_half (t i)), ← zpow_natCast (ν_half (t i)),
    hexp, zpow_add]
  ac_rfl

end ShiftedFactorization

end TauCeti
