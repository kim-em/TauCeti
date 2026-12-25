/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Order.Cover
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Fintype.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Shifted torus characters for $`\operatorname{GL}_m`

For a finite index type $`m` with a strict order $`<`, a monoid $`G`, a commutative monoid $`H`, and
a base character $`\nu`, a monoid homomorphism from $`G` to $`H`,
$`\operatorname{shiftedTorusChar}(\nu, \theta)` is the character (a monoid homomorphism from
$`m \to G` to $`H`) sending $`t` to
$`\prod_{i : m} \theta(i)(t(i)) \cdot \nu(t(i))^{\#\{k \mid i < k\}}`. When $`H` is a commutative
group, $`\operatorname{shiftedTorusCharEquiv}(\nu)` packages $`\operatorname{shiftedTorusChar}(\nu)`
as a bijection between $`m`-indexed families of monoid homomorphisms from $`G` to $`H` and monoid
homomorphisms from $`m \to G` to $`H`. For {forward_lean}`m = Fin N`,
$`\#\{k : \operatorname{Fin}(N) \mid i < k\} = N - 1 - i`, recovering the unnormalized
principal-series torus character $`\xi_\theta(t) = \prod_i \theta_i(t_i) \cdot |t_i|^{N - 1 - i}`
for $`\operatorname{GL}_N`.

For a valuation $`v` on a ring $`R` and a preorder on $`m`, {forward}`Valuation.dominantDiagChar`
restricts any character $`\chi`, a monoid homomorphism from $`m \to R^\times` to $`H` of the torus
along {name}`Matrix.GeneralLinearGroup.diagonal` to the dominant diagonal submonoid
$`\operatorname{dominantDiagSubmonoid}(v, m)` of $`\operatorname{GL}_m(R)`; for instance
$`v.\operatorname{dominantDiagChar}(\operatorname{shiftedTorusChar}(\nu, \theta))` is the shifted
torus character on dominant diagonal matrices.

## Main definitions and results

* {forward}`TauCeti.shiftedTorusChar`, {forward}`TauCeti.shiftedTorusChar_apply`,
  {forward}`TauCeti.shiftedTorusChar_mulSingle`,
  {forward}`TauCeti.shiftedTorusChar_eq_prod_of_map_eq_one`: the shifted torus character and its
  basic evaluation lemmas.
* {forward}`TauCeti.shiftedTorusCharEquiv`, {forward}`TauCeti.shiftedTorusCharEquiv_apply`,
  {forward}`TauCeti.shiftedTorusCharEquiv_symm_apply`: the bijection between $`m`-indexed families
  of monoid homomorphisms from $`G` to $`H` and monoid homomorphisms from $`m \to G` to $`H` when
  $`H` is a commutative group.
* {forward}`TauCeti.shiftedTorusChar_comp_equiv`, {forward}`TauCeti.shiftedTorusChar_comp_swap`:
  permutation and adjacent-swap ($`i \lessdot j`) transformation laws.
* {forward}`Valuation.dominantDiagChar`, {forward}`Valuation.dominantDiagChar_diagGL`: the
  restriction of a torus character to {name}`Valuation.dominantDiagSubmonoid` of $`v` and $`m`.

## References

* W. Casselman, _The unramified principal series of p-adic groups I_, Compositio Math. 40 (1980),
  387–406.
* T. J. Haines, R. E. Kottwitz, and A. Prasad, _Iwahori–Hecke algebras_, J. Ramanujan Math. Soc.
  25 (2010), 113–145.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), files [src/Lib/LocalGL/Iwahori/ParahoricStructure.lean][ParahoricStructure] (the source's
  torus character, its single-coordinate evaluation lemma) and
  [src/Lib/LocalGL/Iwahori/SortedExponents.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/LocalGL/Iwahori/SortedExponents.lean)
  (the source's adjacent-swap lemma for the torus character), generalized to arbitrary monoids $`G`,
  commutative monoids/groups $`H`, characters $`\nu`, a monoid homomorphism from $`G` to $`H`, and
  finite ordered $`m`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ParahoricStructure]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/ParahoricStructure.lean
-/

public section

namespace TauCeti

open Finset

section Monoid

variable {m G H : Type*} [Fintype m] [LT m] [DecidableLT m] [Monoid G] [CommMonoid H]

/-- The shifted torus character {lean}`(m → G) →* H` twisting each coordinate character $`\theta i`
by $`\nu^{\#\{k : m \mid i < k\}}` before taking the product over $`i : m`. -/
def shiftedTorusChar (ν : G →* H) (θ : m → G →* H) : (m → G) →* H where
  toFun t := ∏ i : m, θ i (t i) * ν (t i) ^ #{k : m | i < k}
  map_one' := by simp
  map_mul' t₁ t₂ := by
    simp only [Pi.mul_apply, map_mul, mul_pow, prod_mul_distrib]; ac_rfl

/-- Explicit product formula for {lean}`shiftedTorusChar ν θ t`. -/
theorem shiftedTorusChar_apply (ν : G →* H) (θ : m → G →* H) (t : m → G) :
    shiftedTorusChar ν θ t = ∏ i : m, θ i (t i) * ν (t i) ^ #{k : m | i < k} := by rfl

/-- Evaluation of {lean}`shiftedTorusChar ν θ` on a single-coordinate tuple
{lean}`(Pi.mulSingle i x : m → G)`. -/
@[simp]
theorem shiftedTorusChar_mulSingle [DecidableEq m] (ν : G →* H) (θ : m → G →* H) (i : m) (x : G) :
    shiftedTorusChar ν θ (Pi.mulSingle i x) = θ i x * ν x ^ #{k : m | i < k} := by
  rw [shiftedTorusChar_apply,
    prod_eq_single i (fun j _ hji ↦ by simp [Pi.mulSingle_eq_of_ne hji]) (by simp)]; simp

/-- If every entry of {lean}`t` lies in the kernel of {lean}`ν`, then {lean}`shiftedTorusChar ν θ t`
reduces to {lean}`∏ i, θ i (t i)`. -/
theorem shiftedTorusChar_eq_prod_of_map_eq_one (ν : G →* H) (θ : m → G →* H) {t : m → G}
    (ht : ∀ i : m, ν (t i) = 1) :
    shiftedTorusChar ν θ t = ∏ i : m, θ i (t i) := by
  simp [shiftedTorusChar_apply, ht]

end Monoid

section CommGroup

variable {m G H : Type*} [Fintype m] [LT m] [DecidableLT m] [Monoid G] [CommGroup H]

/-- The bijection {lean}`(m → G →* H) ≃ ((m → G) →* H)` induced by
{lean}`shiftedTorusChar (m := m) (ν : G →* H)`. -/
def shiftedTorusCharEquiv [DecidableEq m] (ν : G →* H) : (m → G →* H) ≃ ((m → G) →* H) where
  toFun := shiftedTorusChar ν
  invFun ξ i :=
    { toFun x := ξ (Pi.mulSingle i x) / ν x ^ #{k : m | i < k}
      map_one' := by simp
      map_mul' x y := by rw [Pi.mulSingle_mul, map_mul, map_mul, mul_pow, mul_div_mul_comm] }
  left_inv θ := by
    ext i x
    simp [shiftedTorusChar_mulSingle]
  right_inv ξ := by
    apply MonoidHom.pi_ext
    intro i x
    simp [shiftedTorusChar_mulSingle]

/-- {lean}`shiftedTorusCharEquiv (m := m) (ν : G →* H)` acts by
{lean}`shiftedTorusChar (m := m) (ν : G →* H)`. -/
@[simp]
theorem shiftedTorusCharEquiv_apply [DecidableEq m] (ν : G →* H) (θ : m → G →* H) :
    shiftedTorusCharEquiv ν θ = shiftedTorusChar ν θ := by rfl

/-- Explicit formula for the inverse
{lean}`(shiftedTorusCharEquiv (m := m) (ν : G →* H)).symm`. -/
@[simp]
theorem shiftedTorusCharEquiv_symm_apply [DecidableEq m] (ν : G →* H) (ξ : (m → G) →* H)
    (i : m) (x : G) :
    (shiftedTorusCharEquiv ν).symm ξ i x = ξ (Pi.mulSingle i x) / ν x ^ #{k : m | i < k} := by rfl

/-- Permuting {lean}`θ` by {lean}`σ : Equiv.Perm m` corresponds to permuting {lean}`t` by
{lean}`σ.symm` up to the modulus discrepancy
{lean}`∏ i, ν (t i) ^ ((#{k : m | i < k} : ℤ) - #{k : m | σ i < k})`. -/
theorem shiftedTorusChar_comp_equiv (ν : G →* H) (θ : m → G →* H) (σ : Equiv.Perm m) (t : m → G) :
    shiftedTorusChar ν (θ ∘ σ) t =
      shiftedTorusChar ν θ (t ∘ σ.symm) *
        ∏ i : m, ν (t i) ^ ((#{k : m | i < k} : ℤ) - #{k : m | σ i < k}) := by
  have hshift : shiftedTorusChar ν θ (t ∘ σ.symm) =
      ∏ i : m, θ (σ i) (t i) * ν (t i) ^ #{k : m | σ i < k} := by
    rw [shiftedTorusChar_apply]
    exact Fintype.prod_equiv σ.symm _ _ fun j ↦ by simp [Function.comp_apply]
  rw [shiftedTorusChar_apply, hshift, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  simp [zpow_sub, mul_assoc]

end CommGroup

section LinearOrder

variable {m G H : Type*} [Fintype m] [LinearOrder m] [Monoid G] [CommGroup H]

/-- Exchanging two adjacent coordinate characters ({lean}`i ⋖ j`) in {lean}`shiftedTorusChar ν θ`
amounts to exchanging the corresponding entries of {lean}`t`, up to the factor
{lean}`ν (t i) / ν (t j)`. -/
theorem shiftedTorusChar_comp_swap (ν : G →* H) (θ : m → G →* H) {i j : m} (hcov : i ⋖ j)
    (t : m → G) :
    shiftedTorusChar ν (θ ∘ Equiv.swap i j) t =
      shiftedTorusChar ν θ (t ∘ Equiv.swap i j) * (ν (t i) / ν (t j)) := by
  have hcard : #{k : m | i < k} = #{k : m | j < k} + 1 := by
    have hset : (univ.filter fun k : m ↦ i < k) = insert j (univ.filter fun k : m ↦ j < k) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert]
      exact ⟨fun hik ↦ (hcov.ge_of_gt hik).eq_or_lt.imp Eq.symm id,
        fun h ↦ h.elim (fun hk ↦ hk ▸ hcov.lt) hcov.lt.trans⟩
    rw [hset, card_insert_of_notMem (by simp)]
  rw [shiftedTorusChar_comp_equiv, Equiv.symm_swap]
  congr 1
  have hterm :
      ∏ a : m, ν (t a) ^ ((#{k : m | a < k} : ℤ) - #{k : m | Equiv.swap i j a < k}) =
        ∏ a ∈ ({i, j} : Finset m),
          ν (t a) ^ ((#{k : m | a < k} : ℤ) - #{k : m | Equiv.swap i j a < k}) := by
    refine (prod_subset (subset_univ _) fun a _ ha ↦ ?_).symm
    have ⟨hai, haj⟩ : a ≠ i ∧ a ≠ j := by simpa using ha
    simp [Equiv.swap_apply_of_ne_of_ne hai haj]
  rw [hterm, prod_pair hcov.ne, Equiv.swap_apply_left, Equiv.swap_apply_right, hcard]
  push_cast; simp [sub_add_cancel_left, div_eq_mul_inv]

end LinearOrder

end TauCeti

namespace Valuation

variable {R Γ₀ m H : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]
  [Fintype m] [DecidableEq m] [Preorder m] [MulOneClass H] (v : Valuation R Γ₀)

/-- The restriction of a character {lean}`χ` of the torus $`m \to R^x` to the dominant diagonal
submonoid {lean}`v.dominantDiagSubmonoid m` of $`\operatorname{GL}_m(R)`, along
{name}`Matrix.GeneralLinearGroup.diagonal`. -/
noncomputable def dominantDiagChar (χ : (m → Rˣ) →* H) : v.dominantDiagSubmonoid m →* H :=
  (χ.comp (MonoidHom.ofInjective
      Matrix.GeneralLinearGroup.diagonal_injective).symm.toMonoidHom).comp
    (Submonoid.inclusion (fun _ hg ↦
      let ⟨t, _, ht⟩ := v.mem_dominantDiagSubmonoid_iff.mp hg
      ⟨t, ht⟩))

/-- On a dominant diagonal matrix {lean}`Matrix.GeneralLinearGroup.diagonal t`,
{lean}`v.dominantDiagChar χ` takes the value {lean}`χ t`. -/
@[simp]
theorem dominantDiagChar_diagGL (χ : (m → Rˣ) →* H) {t : m → Rˣ}
    (ht : Matrix.GeneralLinearGroup.diagonal t ∈ v.dominantDiagSubmonoid m) :
    v.dominantDiagChar χ ⟨Matrix.GeneralLinearGroup.diagonal t, ht⟩ = χ t := by
  rw [dominantDiagChar, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  congr 1
  exact (MonoidHom.ofInjective Matrix.GeneralLinearGroup.diagonal_injective).symm_apply_eq.mpr
    (Subtype.ext (MonoidHom.ofInjective_apply Matrix.GeneralLinearGroup.diagonal_injective).symm)

end Valuation
