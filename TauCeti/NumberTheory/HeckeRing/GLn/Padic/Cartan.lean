/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Basic
public import TauCeti.NumberTheory.LocalField.Padic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing

set_option doc.verso true

/-!
# Positive Cartan representatives for the integral local Hecke ring of $`\mathrm{GL}_n`

The Cartan decomposition writes every $`g \in \mathrm{GL}_n(\mathbb{Q}_p)` as
$`k_1 \operatorname{diag}(p^{a_1}, \ldots, p^{a_n}) k_2` with
$`k_1, k_2 \in \mathrm{GL}_n(\mathbb{Z}_p)` and $`a : \mathrm{Fin}\, n \to \mathbb{Z}` monotone
({name}`TauCeti.exists_monotone_mem_doubleCoset_diagGL_zpow`). When $`g` has entries in
$`\mathbb{Z}_p`, so does $`\operatorname{diag}(p^{a_1}, \ldots, p^{a_n}) = k_1^{-1} g k_2^{-1}`,
and the exponents are nonnegative. Hence every double coset of the integral local Hecke ring
$`H(\mathrm{GL}_n(\mathbb{Z}_p), M_n(\mathbb{Z}_p) \cap \mathrm{GL}_n(\mathbb{Q}_p))`
is that of $`\operatorname{diag}(p^{e_1}, \ldots, p^{e_n})`
for a monotone $`e : \mathrm{Fin}\, n \to \mathbb{N}`.

## Main results

* {forward}`HeckeRing.GLn.diagGL_padicPrimeUnit_pow_mem_padicIntEntries`:
  $`\operatorname{diag}(p^{e_1}, \ldots, p^{e_n})` has entries in $`\mathbb{Z}_p`.
* {forward}`HeckeRing.GLn.exists_monotone_mem_doubleCoset_diagGL_pow`: an invertible matrix with
  entries in $`\mathbb{Z}_p` lies in
  $`\mathrm{GL}_n(\mathbb{Z}_p) \operatorname{diag}(p^{e_1}, \ldots, p^{e_n}) \mathrm{GL}_n(\mathbb{Z}_p)`
  for a monotone $`e : \mathrm{Fin}\, n \to \mathbb{N}`.
* {forward}`HeckeRing.GLn.exists_monotone_eq_mk_diagGL`: every double coset of the integral local
  Hecke ring is that of $`\operatorname{diag}(p^{e_1}, \ldots, p^{e_n})` for a monotone $`e`.

## References

* I. G. Macdonald, _Spherical Functions on a Group of p-adic Type_, Ramanujan Institute (1971),
  Chapter II, §2.6.
* \[J. A. Rhodes and T. R. Shemanske,
  _Rationality theorems for Hecke operators on_ $`\mathrm{GL}_n`\]\[rhodes1999\], §3.
-/

public section

open Matrix DoubleCoset TauCeti

namespace HeckeRing.GLn

variable (n p : ℕ) [Fact p.Prime]

/-- $`\operatorname{diag}(p^{e_1}, \ldots, p^{e_n})` has entries in $`\mathbb{Z}_p`. -/
theorem diagGL_padicPrimeUnit_pow_mem_padicIntEntries (e : Fin n → ℕ) :
    (GeneralLinearGroup.diagonal fun i ↦ padicPrimeUnit p ^ e i) ∈ padicIntEntries (Fin n) p := by
  refine mem_padicIntEntries_iff_norm_le_one.mpr fun i j ↦ ?_
  rw [GeneralLinearGroup.coe_diagonal_apply, diagonal_apply]
  split_ifs
  · rw [Units.val_pow_eq_pow_val, coe_padicPrimeUnit, norm_pow, Padic.norm_p]
    exact pow_le_one₀ (by positivity)
      (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Fact.out : p.Prime).one_le))
  · simp

variable {n p}

/-- *Positive Cartan representatives of integral matrices*: an invertible matrix with entries in
$`\mathbb{Z}_p` lies in
$`\operatorname{GL}_n(\mathbb{Z}_p) \operatorname{diag}(p^{e_1}, \ldots, p^{e_n}) \operatorname{GL}_n(\mathbb{Z}_p)`
for a monotone $`e : \operatorname{Fin}(n) \to \mathbb{N}`. -/
theorem exists_monotone_mem_doubleCoset_diagGL_pow {δ : GL (Fin n) ℚ_[p]}
    (hδ : δ ∈ padicIntEntries (Fin n) p) :
    ∃ e : Fin n → ℕ, Monotone e ∧ δ ∈ doubleCoset (GeneralLinearGroup.diagonal fun i ↦
        padicPrimeUnit p ^ e i)
      (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p) := by
  obtain ⟨a, ha, hδ'⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow
    (PadicInt.irreducible_p (p := p)) (π := padicPrimeUnit p)
    (by rw [coe_padicPrimeUnit, map_natCast]) δ
  rw [← integralGL, ← glPadicInt_eq_integralGL] at hδ'
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := mem_doubleCoset.mp hδ'
  have hd : (GeneralLinearGroup.diagonal fun i ↦ padicPrimeUnit p ^ a i) ∈ padicIntEntries (Fin n)
      p := by
    have := (padicIntEntries (Fin n) p).mul_mem
      ((padicIntEntries (Fin n) p).mul_mem
        (glPadicInt_le_padicIntEntries (Subgroup.inv_mem _ hk₁)) hδ)
      (glPadicInt_le_padicIntEntries (Subgroup.inv_mem _ hk₂))
    convert this using 1
    group
  have hnonneg (i : Fin n) : 0 ≤ a i := by
    have h := mem_padicIntEntries_iff_norm_le_one.mp hd i i
    rw [GeneralLinearGroup.coe_diagonal_apply, diagonal_apply_eq, Units.val_zpow_eq_zpow_val,
        coe_padicPrimeUnit,
      Padic.norm_p_zpow] at h
    exact neg_nonpos.mp ((zpow_le_one_iff_right₀ (Nat.one_lt_cast.mpr
      (Fact.out : p.Prime).one_lt)).mp h)
  refine ⟨fun i ↦ (a i).toNat, fun i j hij ↦ Int.toNat_le_toNat (ha hij), ?_⟩
  have hdiag : (GeneralLinearGroup.diagonal fun i ↦ padicPrimeUnit p ^ (a i).toNat) =
      GeneralLinearGroup.diagonal fun i ↦ padicPrimeUnit p ^ a i := by
    congr 1
    funext i
    rw [← zpow_natCast, Int.toNat_of_nonneg (hnonneg i)]
  rw [hdiag]
  exact mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, rfl⟩

variable (n p) in
/-- *Positive Smith representatives* of the integral local Hecke ring: every double coset of
$`(\operatorname{GL}_n(\mathbb{Z}_p), M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p))` is
that of $`\operatorname{diag}(p^{e_1}, \ldots, p^{e_n})` for a monotone $`e`. -/
theorem exists_monotone_eq_mk_diagGL (D : HeckeCoset (padicIntEntries (Fin n) p)
    (GLPadicInt (Fin n) p) (GLPadicInt (Fin n) p)) :
    ∃ e : Fin n → ℕ, Monotone e ∧ D = HeckeCoset.mk _ _
      ⟨GeneralLinearGroup.diagonal fun i ↦ padicPrimeUnit p ^ e i,
        diagGL_padicPrimeUnit_pow_mem_padicIntEntries n p e⟩ := by
  induction D using HeckeCoset.induction with
  | h δ =>
    obtain ⟨e, he, hδ⟩ := exists_monotone_mem_doubleCoset_diagGL_pow δ.property
    exact ⟨e, he, HeckeCoset.mk_eq_mk_of_mem hδ⟩

end HeckeRing.GLn
