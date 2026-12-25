/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# The elliptic points of $`\Gamma_0(N)`

The elliptic points of order two of $`\Gamma_0(N)` correspond to the square roots of $`-1` modulo
$`N`, and those of order three to the roots of $`x^2 - x + 1` modulo $`N`. These are the counts
$`\varepsilon_2` and $`\varepsilon_3` of the dimension formulas for $`\Gamma_0(N)`. Orbits and
stabilizers are taken for the effective image of $`\Gamma_0(N)` in
$`\operatorname{PSL}(2, \mathbb{R})`, the group whose quotient is the analytic modular curve.

Every elliptic point lies in the $`\operatorname{SL}(2, \mathbb{Z})`-orbit of $`i` or $`\rho`. For
$`\gamma` with bottom row $`(c, d)`, the point $`\gamma \cdot i` is elliptic for $`\Gamma_0(N)`
exactly when $`N \mid c^2 + d^2`, and $`\gamma \cdot \rho` exactly when $`N \mid c^2 - c d + d^2`.
In either case $`d` is invertible modulo $`N`, and the residue $`x = c / d` is a root of the
corresponding polynomial. Left multiplication by $`\Gamma_0(N)` preserves $`x`, and so does right
multiplication by the stabilizer of $`i` or $`\rho` in $`\operatorname{SL}(2, \mathbb{Z})`, because
$`x` is a root. Conversely two matrices with the same residue differ on the left by an element of
$`\Gamma_0(N)`. So $`x` is a complete invariant of the elliptic orbit.

Substituting $`x \mapsto -x` turns $`x^2 - x + 1` into the polynomial $`x^2 + x + 1` of the
classical count.

## Main definitions

* {forward}`CongruenceSubgroup.gamma0EllipticTwo`,
  {forward}`CongruenceSubgroup.gamma0EllipticThree`: the closed forms of $`\varepsilon_2` and
  $`\varepsilon_3` as rational numbers, the terms of the closed form of the genus of $`X_0(N)`.

## Main results

* {forward}`Matrix.SpecialLinearGroup.conj_S_mem_Gamma0_iff`,
  {forward}`Matrix.SpecialLinearGroup.conj_T_inv_mul_S_mem_Gamma0_iff`: the congruence conditions
  for the conjugated elliptic generators.
* {forward}`TauCeti.gamma0OrderTwoEllipticEquiv`: the orbits of $`\Gamma_0(N)` with stabilizer of
  order two are in bijection with the roots of $`x^2 + 1` in {forward_lean}`ZMod N`.
* {forward}`TauCeti.gamma0OrderThreeEllipticEquiv`: the orbits of $`\Gamma_0(N)` with stabilizer of
  order three are in bijection with the roots of $`x^2 - x + 1` in {forward_lean}`ZMod N`.
* {forward}`TauCeti.card_orderTwoElliptic_Gamma0`,
  {forward}`TauCeti.card_orderThreeElliptic_Gamma0`: the resulting counts $`\varepsilon_2` and
  $`\varepsilon_3`.
* {forward}`TauCeti.card_orderTwoElliptic_Gamma0_eq_prod`,
  {forward}`TauCeti.card_orderThreeElliptic_Gamma0_eq_prod`: the closed forms
  $`\varepsilon_2 = \prod_{p \mid N} (1 + \chi_4(p))` unless $`4 \mid N`, and
  $`\varepsilon_3 = \prod_{p \mid N} (1 + (p | 3))` unless $`9 \mid N`, in which cases the count is
  $`0`. Here $`\chi_4` is the character of $`\mathbb{Z}/4\mathbb{Z}`, so $`\chi_4(p) = (-1 | p)` for
  odd $`p` and $`\chi_4(2) = 0`, and $`(p | 3)` is the Kronecker symbol $`(-3 | p)` at every prime
  $`p`.
* {forward}`CongruenceSubgroup.gamma0EllipticTwo_eq_card`,
  {forward}`CongruenceSubgroup.gamma0EllipticThree_eq_card`: the rational closed forms are the
  counts $`\varepsilon_2` and $`\varepsilon_3`.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, §3.7.
* G. Shimura, _Introduction to the Arithmetic Theory of Automorphic Functions_, §1.6,
  Proposition 1.43.
-/

public section

open Matrix Matrix.SpecialLinearGroup MulAction UpperHalfPlane ModularGroup CongruenceSubgroup
open _root_.UpperHalfPlane (I)
open scoped MatrixGroups

namespace TauCeti

variable {N : ℕ}

/-- The conjugate $`\gamma S \gamma^{-1}` lies in $`\Gamma_0(N)` exactly when $`N \mid c^2 + d^2`,
for $`(c, d)` the bottom row of {lean}`γ`. -/
theorem _root_.Matrix.SpecialLinearGroup.conj_S_mem_Gamma0_iff (γ : SL(2, ℤ)) :
    γ * S * γ⁻¹ ∈ Gamma0 N ↔ (N : ℤ) ∣ γ 1 0 ^ 2 + γ 1 1 ^ 2 := by
  rw [mem_Gamma0_iff_dvd]
  convert Iff.rfl using 2
  simp [coe_mul, coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The conjugate {lean}`γ * (T⁻¹ * S) * γ⁻¹` lies in $`\Gamma_0(N)` exactly when
$`N \mid c^2 - c d + d^2`, for $`(c, d)` the bottom row of {lean}`γ`. -/
theorem _root_.Matrix.SpecialLinearGroup.conj_T_inv_mul_S_mem_Gamma0_iff (γ : SL(2, ℤ)) :
    γ * (T⁻¹ * S) * γ⁻¹ ∈ Gamma0 N ↔ (N : ℤ) ∣ γ 1 0 ^ 2 - γ 1 0 * γ 1 1 + γ 1 1 ^ 2 := by
  rw [mem_Gamma0_iff_dvd]
  convert Iff.rfl using 2
  simp [coe_mul, coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The bottom row of {lean}`γ` is proportional to $`(x, 1)` modulo {lean}`N`: $`c \equiv x d`. -/
private def IsRatio (x : ZMod N) (γ : SL(2, ℤ)) : Prop :=
  ((γ 1 0 : ℤ) : ZMod N) = x * (γ 1 1 : ℤ)

/-- The residue {lean}`x` is determined by the matrix: $`d` is a unit modulo {lean}`N` once
$`c \equiv x d`. -/
private theorem IsRatio.eq {x y : ZMod N} {γ : SL(2, ℤ)} (hx : IsRatio x γ) (hy : IsRatio y γ) :
    x = y := by
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod N) γ
  unfold IsRatio at hx hy
  rw [hx] at hdet
  have e : x * ((γ 1 1 : ℤ) : ZMod N) = y * (γ 1 1 : ℤ) := hx.symm.trans hy
  linear_combination ((γ 0 0 : ℤ) - (γ 0 1 : ℤ) * x : ZMod N) * e - (x - y) * hdet

/-- Left multiplication by $`\Gamma_0(N)` preserves the residue. -/
private theorem IsRatio.mul_left {x : ZMod N} {g γ : SL(2, ℤ)} (hg : g ∈ Gamma0 N)
    (h : IsRatio x γ) : IsRatio x (g * γ) := by
  have hg0 : ((g 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.mp hg
  unfold IsRatio at *
  simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hg0, h]
  ring

/-- The lower-triangular matrix $`\begin{pmatrix} 1 & 0 \\ x & 1 \end{pmatrix}`, whose residue is
{lean}`x`. -/
private def lowerRep (x : ZMod N) : SL(2, ℤ) :=
  Matrix.SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (x.cast : ℤ)

private theorem isRatio_lowerRep (x : ZMod N) : IsRatio x (lowerRep x) := by
  simp [IsRatio, lowerRep]

/-- Matrices with the same residue give the same $`\Gamma_0(N)`-orbit. -/
private theorem quotientMk_eq_of_isRatio (z₀ : ℍ) {x : ZMod N} {γ γ' : SL(2, ℤ)}
    (h : IsRatio x γ) (h' : IsRatio x γ') :
    (Quotient.mk'' (γ • z₀) : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ) =
      Quotient.mk'' (γ' • z₀) := by
  refine Quotient.sound' ((Subgroup.orbitRel_map_sl2zToPSL2R_iff _).mpr
    ⟨γ * γ'⁻¹, ?_, by rw [mul_smul, inv_smul_smul]⟩)
  unfold IsRatio at h h'
  rw [Gamma0_mem]
  simp only [coe_mul, coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Int.cast_add, Int.cast_mul, Int.cast_neg, h, h']
  ring

/-- *The orbit classification, once the local data are known.* If the points $`\gamma \cdot z_0`
with stabilizer order {lean}`e` are exactly those whose residue satisfies {lean}`P`, if the residue
of a root of {lean}`P` is invariant under the stabilizer of {lean}`z₀`, and if every point of
stabilizer order {lean}`e` lies in the $`\operatorname{SL}(2, \mathbb{Z})`-orbit of {lean}`z₀`, then
the residue classifies the orbits of stabilizer order {lean}`e`. -/
private noncomputable def ellipticEquivOfIsRatio (z₀ : ℍ) (e : ℕ) (P : ZMod N → Prop)
    (hcard : ∀ γ : SL(2, ℤ), Nat.card (stabilizer ((Gamma0 N).map sl2zToPSL2R) (γ • z₀)) = e ↔
      ∃ x, P x ∧ IsRatio x γ)
    (hinv : ∀ x γ s, P x → IsRatio x γ → s • z₀ = z₀ → IsRatio x (γ * s))
    (horbit : ∀ z : ℍ, Nat.card (stabilizer ((Gamma0 N).map sl2zToPSL2R) z) = e →
      ∃ γ : SL(2, ℤ), γ • z₀ = z) :
    {x : ZMod N // P x} ≃
      {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = e} :=
  Equiv.ofBijective
    (fun x ↦ ⟨Quotient.mk'' (lowerRep x.val • z₀), by
      rw [cardStabilizerOnOrbit_mk]
      exact (hcard _).mpr ⟨x.val, x.property, isRatio_lowerRep x.val⟩⟩)
    ⟨fun x y hxy ↦ by
      obtain ⟨g, hg, hgz⟩ := (Subgroup.orbitRel_map_sl2zToPSL2R_iff _).mp
        (Quotient.exact' (congrArg Subtype.val hxy))
      -- `s` fixes `z₀`, and transports the residue of `y` to the representative of `x`
      set s := (lowerRep x.val)⁻¹ * g * lowerRep y.val
      have hs : s⁻¹ • z₀ = z₀ := by
        rw [inv_smul_eq_iff, mul_smul, mul_smul, hgz, inv_smul_smul]
      have hrep : g * lowerRep y.val * s⁻¹ = lowerRep x.val := by
        simp only [s]
        group
      have h := hinv y.val _ s⁻¹ y.property ((isRatio_lowerRep y.val).mul_left hg) hs
      rw [hrep] at h
      exact Subtype.ext ((isRatio_lowerRep x.val).eq h),
    fun ⟨q, hq⟩ ↦ by
      induction q using Quotient.inductionOn with
      | h z =>
        rw [cardStabilizerOnOrbit_mk] at hq
        obtain ⟨γ, rfl⟩ := horbit z hq
        obtain ⟨x, hx, hγ⟩ := (hcard γ).mp hq
        exact ⟨⟨x, hx⟩, Subtype.ext (quotientMk_eq_of_isRatio z₀ (isRatio_lowerRep x) hγ)⟩⟩

/-- Right multiplication by the stabilizer of $`i` preserves a residue {lean}`x` with
$`x^2 + 1 = 0`. -/
private theorem IsRatio.mul_of_smul_I {x : ZMod N} (hx : x ^ 2 + 1 = 0) {γ s : SL(2, ℤ)}
    (h : IsRatio x γ) (hs : s • I = I) : IsRatio x (γ * s) := by
  have hmem := stabilizer_I.mp hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  unfold IsRatio at *
  rcases hmem with rfl | rfl | rfl | rfl <;>
    simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> grind

/-- Right multiplication by the stabilizer of {name}`ρ` preserves a residue {lean}`x` with
$`x^2 - x + 1 = 0`. -/
private theorem IsRatio.mul_of_smul_ρ {x : ZMod N} (hx : x ^ 2 - x + 1 = 0) {γ s : SL(2, ℤ)}
    (h : IsRatio x γ) (hs : s • ρ = ρ) : IsRatio x (γ * s) := by
  have hmem := stabilizer_ρ.mp hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  unfold IsRatio at *
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> grind

/-- The point $`\gamma \cdot i` is elliptic for $`\Gamma_0(N)` exactly when the bottom row of
{lean}`γ` has a residue that is a square root of $`-1`. -/
private theorem card_stabilizer_smul_I_eq_two_iff (γ : SL(2, ℤ)) :
    Nat.card (stabilizer ((Gamma0 N).map sl2zToPSL2R) (γ • I)) = 2 ↔
      ∃ x : ZMod N, x ^ 2 + 1 = 0 ∧ IsRatio x γ := by
  have key : Nat.card (stabilizer ((Gamma0 N).map sl2zToPSL2R) (γ • I)) = 2 ↔
      γ * S * γ⁻¹ ∈ Gamma0 N := by
    rw [Subgroup.card_stabilizer_map_smul_I]
    split_ifs with h <;> simp [h]
  rw [key, conj_S_mem_Gamma0_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod N) γ
  unfold IsRatio
  set a : ZMod N := ((γ 0 0 : ℤ) : ZMod N)
  set b : ZMod N := ((γ 0 1 : ℤ) : ZMod N)
  set c : ZMod N := ((γ 1 0 : ℤ) : ZMod N)
  set d : ZMod N := ((γ 1 1 : ℤ) : ZMod N)
  constructor
  · intro h
    -- `u` inverts `d`, so the residue is `c u`
    set u := a - a * b * c - b ^ 2 * d
    have hu : d * u = 1 := by linear_combination (1 - b * c) * hdet - b ^ 2 * h
    exact ⟨c * u, by linear_combination u ^ 2 * h - (d * u + 1) * hu,
      by linear_combination (-c) * hu⟩
  · rintro ⟨x, hx, hc⟩
    linear_combination (c + x * d) * hc + d ^ 2 * hx

/-- The point $`\gamma \cdot \rho` is elliptic for $`\Gamma_0(N)` exactly when the bottom row of
{lean}`γ` has a residue that is a root of $`x^2 - x + 1`. -/
private theorem card_stabilizer_smul_ρ_eq_three_iff (γ : SL(2, ℤ)) :
    Nat.card (stabilizer ((Gamma0 N).map sl2zToPSL2R) (γ • ρ)) = 3 ↔
      ∃ x : ZMod N, x ^ 2 - x + 1 = 0 ∧ IsRatio x γ := by
  have key : Nat.card (stabilizer ((Gamma0 N).map sl2zToPSL2R) (γ • ρ)) = 3 ↔
      γ * (T⁻¹ * S) * γ⁻¹ ∈ Gamma0 N := by
    rw [Subgroup.card_stabilizer_map_smul_ρ]
    split_ifs with h <;> simp [h]
  rw [key, conj_T_inv_mul_S_mem_Gamma0_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod N) γ
  unfold IsRatio
  set a : ZMod N := ((γ 0 0 : ℤ) : ZMod N)
  set b : ZMod N := ((γ 0 1 : ℤ) : ZMod N)
  set c : ZMod N := ((γ 1 0 : ℤ) : ZMod N)
  set d : ZMod N := ((γ 1 1 : ℤ) : ZMod N)
  constructor
  · intro h
    -- `u` inverts `d`, so the residue is `c u`
    set u := a - a * b * c + b ^ 2 * c - b ^ 2 * d
    have hu : d * u = 1 := by linear_combination (1 - b * c) * hdet - b ^ 2 * h
    exact ⟨c * u, by linear_combination u ^ 2 * h + (c * u - d * u - 1) * hu,
      by linear_combination (-c) * hu⟩
  · rintro ⟨x, hx, hc⟩
    linear_combination (c + x * d - d) * hc + d ^ 2 * hx

variable (N) in
/-- *The elliptic points of order two of $`\Gamma_0(N)`.* The orbits of the effective image of
$`\Gamma_0(N)` on $`\mathbb{H}` whose stabilizer has order $`2` are in bijection with the square
roots of $`-1` in {lean}`ZMod N`. The root $`x` corresponds to the orbit of $`\gamma \cdot i` for
any $`\gamma` with bottom row $`(c, d)` satisfying $`c \equiv x d`
({forward}`gamma0OrderTwoEllipticEquiv_apply`). -/
noncomputable def gamma0OrderTwoEllipticEquiv :
    {x : ZMod N // x ^ 2 + 1 = 0} ≃
      {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} :=
  ellipticEquivOfIsRatio I 2 _ card_stabilizer_smul_I_eq_two_iff
    (fun _ _ _ hx h hs ↦ h.mul_of_smul_I hx hs) fun z hz ↦ by
      rcases (Gamma0 N).exists_smul_eq_of_card_stabilizer_ne_one (z := z) (by omega) with
        ⟨γ, hγ, -⟩ | ⟨γ, -, h3⟩
      exacts [⟨γ, hγ⟩, absurd (h3.symm.trans hz) (by decide)]

/-- The orbit attached to a square root {lean}`x` of $`-1` modulo {lean}`N` is that of
$`\gamma \cdot i`, for any {lean}`γ` whose bottom row $`(c, d)` satisfies $`c \equiv x d` modulo
{lean}`N`. -/
theorem gamma0OrderTwoEllipticEquiv_apply (x : {x : ZMod N // x ^ 2 + 1 = 0}) (γ : SL(2, ℤ))
    (hγ : ((γ 1 0 : ℤ) : ZMod N) = x.val * (γ 1 1 : ℤ)) :
    (gamma0OrderTwoEllipticEquiv N x : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ) =
      Quotient.mk'' (γ • I) :=
  quotientMk_eq_of_isRatio I (isRatio_lowerRep x.val) hγ

variable (N) in
/-- *The elliptic points of order three of $`\Gamma_0(N)`.* The orbits of the effective image of
$`\Gamma_0(N)` on $`\mathbb{H}` whose stabilizer has order $`3` are in bijection with the roots of
$`x^2 - x + 1` in {lean}`ZMod N`. The root $`x` corresponds to the orbit of $`\gamma \cdot \rho` for
any $`\gamma` with bottom row $`(c, d)` satisfying $`c \equiv x d`
({forward}`gamma0OrderThreeEllipticEquiv_apply`). -/
noncomputable def gamma0OrderThreeEllipticEquiv :
    {x : ZMod N // x ^ 2 - x + 1 = 0} ≃
      {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} :=
  ellipticEquivOfIsRatio ρ 3 _ card_stabilizer_smul_ρ_eq_three_iff
    (fun _ _ _ hx h hs ↦ h.mul_of_smul_ρ hx hs) fun z hz ↦ by
      rcases (Gamma0 N).exists_smul_eq_of_card_stabilizer_ne_one (z := z) (by omega) with
        ⟨γ, -, h2⟩ | ⟨γ, hγ, -⟩
      exacts [absurd (h2.symm.trans hz) (by decide), ⟨γ, hγ⟩]

/-- The orbit attached to a root {lean}`x` of $`x^2 - x + 1` modulo {lean}`N` is that of
$`\gamma \cdot \rho`, for any {lean}`γ` whose bottom row $`(c, d)` satisfies $`c \equiv x d` modulo
{lean}`N`. -/
theorem gamma0OrderThreeEllipticEquiv_apply (x : {x : ZMod N // x ^ 2 - x + 1 = 0})
    (γ : SL(2, ℤ)) (hγ : ((γ 1 0 : ℤ) : ZMod N) = x.val * (γ 1 1 : ℤ)) :
    (gamma0OrderThreeEllipticEquiv N x : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ) =
      Quotient.mk'' (γ • ρ) :=
  quotientMk_eq_of_isRatio ρ (isRatio_lowerRep x.val) hγ

variable (N) in
/-- *The count $`\varepsilon_2(\Gamma_0(N))`*: the number of elliptic points of order two of
$`\Gamma_0(N)` is the number of square roots of $`-1` modulo {lean}`N`. -/
theorem card_orderTwoElliptic_Gamma0 :
    Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} = Nat.card {x : ZMod N // x ^ 2 + 1 = 0} :=
  (Nat.card_congr (gamma0OrderTwoEllipticEquiv N)).symm

variable (N) in
/-- *The count $`\varepsilon_3(\Gamma_0(N))`*: the number of elliptic points of order three of
$`\Gamma_0(N)` is the number of roots of $`x^2 - x + 1` modulo {lean}`N`. -/
theorem card_orderThreeElliptic_Gamma0 :
    Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} = Nat.card {x : ZMod N // x ^ 2 - x + 1 = 0} :=
  (Nat.card_congr (gamma0OrderThreeEllipticEquiv N)).symm

variable (N) in
/-- *The closed form of $`\varepsilon_2(\Gamma_0(N))`.* The number of elliptic points of order two
of $`\Gamma_0(N)` is $`0` if $`4 \mid N`, and otherwise $`\prod_{p \mid N} (1 + \chi_4(p))`, where
$`\chi_4(p) = (-1 | p)` for odd $`p` and $`\chi_4(2) = 0`. -/
theorem card_orderTwoElliptic_Gamma0_eq_prod :
    (Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} : ℤ) =
      if 4 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + ZMod.χ₄ p) := by
  rw [card_orderTwoElliptic_Gamma0, ZMod.natCard_sq_add_one_eq_zero]

variable (N) in
/-- *The closed form of $`\varepsilon_3(\Gamma_0(N))`.* The number of elliptic points of order three
of $`\Gamma_0(N)` is $`0` if $`9 \mid N`, and otherwise $`\prod_{p \mid N} (1 + (p | 3))`, where
$`(p | 3)` is the Kronecker symbol $`(-3 | p)` at every prime $`p`, including $`p = 2`. -/
theorem card_orderThreeElliptic_Gamma0_eq_prod :
    (Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} : ℤ) =
      if 9 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + legendreSym 3 p) := by
  rw [card_orderThreeElliptic_Gamma0, ZMod.natCard_sq_sub_self_add_one_eq_zero]

/-! At the prime level $`13 \equiv 1 (\operatorname{mod}(12))`, both $`-1` and $`-3` are squares, so
$`\Gamma_0(13)` has two elliptic points of each order. -/

example : (Nat.card {q : orbitRel.Quotient ((Gamma0 13).map sl2zToPSL2R) ℍ //
    cardStabilizerOnOrbit q = 2} : ℤ) = 2 := by
  rw [card_orderTwoElliptic_Gamma0_eq_prod, Nat.Prime.primeFactors (by decide)]
  decide

example : (Nat.card {q : orbitRel.Quotient ((Gamma0 13).map sl2zToPSL2R) ℍ //
    cardStabilizerOnOrbit q = 3} : ℤ) = 2 := by
  rw [card_orderThreeElliptic_Gamma0_eq_prod, Nat.Prime.primeFactors (by decide),
    Finset.prod_singleton, Nat.cast_ofNat, legendreSym.mod]
  norm_num

end TauCeti

namespace CongruenceSubgroup

/-- The closed form of the number $`\varepsilon_2` of elliptic points of order two of
$`\Gamma_0(N)`, as a rational number: $`0` if $`4 \mid N`, and $`\prod_{p \mid N} (1 + \chi_4(p))`
otherwise ({forward}`CongruenceSubgroup.gamma0EllipticTwo_eq_card`). -/
def gamma0EllipticTwo (N : ℕ) : ℚ :=
  if 4 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + ZMod.χ₄ p : ℚ)

theorem gamma0EllipticTwo_def (N : ℕ) :
    gamma0EllipticTwo N = if 4 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + ZMod.χ₄ p : ℚ) :=
  (rfl)

/-- The closed form of the number $`\varepsilon_3` of elliptic points of order three of
$`\Gamma_0(N)`, as a rational number: $`0` if $`9 \mid N`, and $`\prod_{p \mid N} (1 + (p | 3))`
otherwise ({forward}`CongruenceSubgroup.gamma0EllipticThree_eq_card`). -/
def gamma0EllipticThree (N : ℕ) : ℚ :=
  if 9 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + legendreSym 3 p : ℚ)

theorem gamma0EllipticThree_def (N : ℕ) :
    gamma0EllipticThree N = if 9 ∣ N then 0 else ∏ p ∈ N.primeFactors, (1 + legendreSym 3 p : ℚ) :=
  (rfl)

variable (N : ℕ)

/-- {lean}`gamma0EllipticTwo N` is the number $`\varepsilon_2` of elliptic points of order two of
$`\Gamma_0(N)`: the orbits of its image in $`\operatorname{PSL}(2, \mathbb{R})` on $`\mathbb{H}`
whose stabilizer has order two. -/
theorem gamma0EllipticTwo_eq_card :
    gamma0EllipticTwo N = Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 2} := by
  rw [gamma0EllipticTwo_def]
  exact_mod_cast (TauCeti.card_orderTwoElliptic_Gamma0_eq_prod N).symm

/-- {lean}`gamma0EllipticThree N` is the number $`\varepsilon_3` of elliptic points of order three
of $`\Gamma_0(N)`: the orbits of its image in $`\operatorname{PSL}(2, \mathbb{R})` on $`\mathbb{H}`
whose stabilizer has order three. -/
theorem gamma0EllipticThree_eq_card :
    gamma0EllipticThree N = Nat.card {q : orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ //
      TauCeti.cardStabilizerOnOrbit q = 3} := by
  rw [gamma0EllipticThree_def]
  exact_mod_cast (TauCeti.card_orderThreeElliptic_Gamma0_eq_prod N).symm

end CongruenceSubgroup
