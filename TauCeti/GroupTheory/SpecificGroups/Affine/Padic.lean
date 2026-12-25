/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`p`-adic affine groups $`P(\mathbb{Z}_p) \subseteq P(\mathbb{Q}_p)`

Write $`P(R)` for the affine group {name}`TauCeti.AffineGroup` $`R` of a ring $`R`, the mirabolic
group of matrices $`\begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix}`. This file studies
$`P(\mathbb{Z}_p)` inside $`P(\mathbb{Q}_p)`, through the element
$`\varphi = \operatorname{diag}(p, 1)`, the dilation $`x \mapsto p x` of $`\mathbb{Q}_p`.

An element of $`P(\mathbb{Q}_p)` comes from $`P(\mathbb{Z}_p)` exactly when its translation part is
integral and its linear part is a $`p`-adic unit. Conjugation by $`\varphi` multiplies translation
parts by $`p`, and every $`g \in P(\mathbb{Q}_p)` is brought into $`P(\mathbb{Z}_p)` by multiplying
by suitable powers of $`\varphi` on both sides.

## Main definitions

* {forward}`TauCeti.AffineGroup.padicPhi`: the element $`\varphi = \operatorname{diag}(p, 1)` of
  $`P(\mathbb{Q}_p)`.

## Main results

* {forward}`TauCeti.AffineGroup.exists_map_padicInt_eq_iff`: the integrality criterion for
  $`P(\mathbb{Z}_p)`.
* {forward}`TauCeti.AffineGroup.norm_map_smul_le_one_iff`: elements of $`P(\mathbb{Z}_p)` preserve
  $`\mathbb{Z}_p \subseteq \mathbb{Q}_p`.
* {forward}`TauCeti.AffineGroup.padicPhi_mul_map_mul_inv`:
  $`\varphi (b, a) \varphi^{-1} = (p b, a)`.
* {forward}`TauCeti.AffineGroup.exists_map_eq_padicPhi_pow_mul_mul_inv_pow`: for every
  $`g \in P(\mathbb{Q}_p)` and $`n`, some $`\varphi^m g \varphi^{-l}` with $`n \le m` lies in
  $`P(\mathbb{Z}_p)`.
* {forward}`TauCeti.AffineGroup.exists_eq_inl_mul_inr_mul_padicPhi_zpow`: every
  $`g \in P(\mathbb{Q}_p)` is $`u(b) \operatorname{diag}(a, 1) \varphi^j` with $`\|a\| = 1`.
-/

public noncomputable section

namespace TauCeti.AffineGroup

variable (p : ℕ) [hp : Fact p.Prime]

/-- The element $`\varphi = \operatorname{diag}(p, 1)` of $`P(\mathbb{Q}_p)`, the dilation
$`x \mapsto p x`. -/
def padicPhi : AffineGroup ℚ_[p] :=
  SemidirectProduct.inr (Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr hp.out.ne_zero))

/-- $`\varphi` has no translation part. -/
@[simp]
theorem padicPhi_left : (padicPhi p).left = 1 :=
  (rfl)

/-- $`\varphi` is the dilation by {lean}`p`. -/
@[simp]
theorem coe_padicPhi_right : ((padicPhi p).right : ℚ_[p]) = p :=
  (rfl)

/-- $`\varphi` acts on $`\mathbb{Q}_p` by $`x \mapsto p x`. -/
@[simp]
theorem padicPhi_smul (x : ℚ_[p]) : padicPhi p • x = (p : ℚ_[p]) * x := by
  simp [smul_def]

/-- $`\varphi^k` has no translation part. -/
theorem padicPhi_pow_left (k : ℕ) : (padicPhi p ^ k).left = 1 := by
  simp [padicPhi, ← map_pow]

/-- $`\varphi^k` is the dilation by $`p^k`. -/
theorem coe_padicPhi_pow_right (k : ℕ) : ((padicPhi p ^ k).right : ℚ_[p]) = (p : ℚ_[p]) ^ k := by
  simp [padicPhi, ← map_pow]

/-- $`\varphi^m` has no translation part, for every integer {lean}`m`. -/
@[simp]
theorem padicPhi_zpow_left (m : ℤ) : (padicPhi p ^ m).left = 1 := by
  simp [padicPhi, ← map_zpow]

/-- $`\varphi^m` is the dilation by $`p^m`, for every integer {lean}`m`. -/
@[simp]
theorem coe_padicPhi_zpow_right (m : ℤ) :
    ((padicPhi p ^ m).right : ℚ_[p]) = (p : ℚ_[p]) ^ m := by
  simp [padicPhi, ← map_zpow]

/-- $`\varphi^k` acts on $`\mathbb{Q}_p` by $`x \mapsto p^k x`. -/
@[simp]
theorem padicPhi_pow_smul (k : ℕ) (x : ℚ_[p]) : padicPhi p ^ k • x = (p : ℚ_[p]) ^ k * x := by
  simp [smul_def]

variable {p}

/-- The translation part of $`\varphi^m g \varphi^{-l}` is $`p^m` times that of {lean}`g`. -/
theorem toAdd_padicPhi_pow_mul_mul_inv_pow_left (m l : ℕ) (g : AffineGroup ℚ_[p]) :
    (padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹).left.toAdd = (p : ℚ_[p]) ^ m * g.left.toAdd := by
  simp [padicPhi, ← map_pow]

/-- The linear part of $`\varphi^m g \varphi^{-l}` is $`p^{m - l}` times that of {lean}`g`. -/
theorem coe_padicPhi_pow_mul_mul_inv_pow_right (m l : ℕ) (g : AffineGroup ℚ_[p]) :
    ((padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹).right : ℚ_[p]) =
      (p : ℚ_[p]) ^ m * g.right * ((p : ℚ_[p]) ^ l)⁻¹ := by
  simp [padicPhi, ← map_pow]

/-- The norm of the linear part of $`\varphi^m g \varphi^{-l}` is $`p^{l - m}` times that of
{lean}`g`. -/
theorem norm_coe_padicPhi_pow_mul_mul_inv_pow_right (m l : ℕ) (g : AffineGroup ℚ_[p]) :
    ‖((padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹).right : ℚ_[p])‖ =
      (p : ℝ) ^ ((l : ℤ) - m) * ‖(g.right : ℚ_[p])‖ := by
  rw [coe_padicPhi_pow_mul_mul_inv_pow_right]
  simp [zpow_sub₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℝ) ≠ 0)]
  ring

/-- An element of $`P(\mathbb{Q}_p)` comes from $`P(\mathbb{Z}_p)` exactly when its translation part
is integral and its linear part is a unit of $`\mathbb{Z}_p`. -/
theorem exists_map_padicInt_eq_iff (g : AffineGroup ℚ_[p]) :
    (∃ h : AffineGroup ℤ_[p], map PadicInt.Coe.ringHom h = g) ↔
      ‖g.left.toAdd‖ ≤ 1 ∧ ‖(g.right : ℚ_[p])‖ = 1 := by
  constructor
  · rintro ⟨h, rfl⟩
    simp only [toAdd_map_left, PadicInt.Coe.ringHom_apply, coe_map_right]
    exact ⟨PadicInt.norm_le_one _, PadicInt.isUnit_iff.mp h.right.isUnit⟩
  · rintro ⟨hb, ha⟩
    refine ⟨⟨.ofAdd (Padic.lift _ hb), PadicInt.mkUnits ha⟩, ?_⟩
    ext
    · rw [toAdd_map_left, toAdd_ofAdd, PadicInt.Coe.ringHom_apply, PadicInt.coe_lift]
    · rw [coe_map_right, PadicInt.Coe.ringHom_apply, PadicInt.mkUnits_eq]

/-- Elements of $`P(\mathbb{Z}_p)` preserve $`\mathbb{Z}_p \subseteq \mathbb{Q}_p` in both
directions. -/
theorem norm_map_smul_le_one_iff (h : AffineGroup ℤ_[p]) (y : ℚ_[p]) :
    ‖map PadicInt.Coe.ringHom h • y‖ ≤ 1 ↔ ‖y‖ ≤ 1 := by
  have key (h : AffineGroup ℤ_[p]) (y : ℚ_[p]) (hy : ‖y‖ ≤ 1) :
      ‖map PadicInt.Coe.ringHom h • y‖ ≤ 1 := by
    obtain ⟨y, rfl⟩ : ∃ z : ℤ_[p], (z : ℚ_[p]) = y := ⟨Padic.lift y hy, PadicInt.coe_lift hy⟩
    rw [← PadicInt.Coe.ringHom_apply, map_smul]
    exact PadicInt.norm_le_one _
  refine ⟨fun hy ↦ ?_, key h y⟩
  simpa [← mul_smul] using key h⁻¹ _ hy

/-- Conjugation by $`\varphi` multiplies translation parts by {lean}`p`:
$`\varphi (b, a) \varphi^{-1} = (p b, a)`. -/
theorem padicPhi_mul_map_mul_inv (b : ℤ_[p]) (a : ℤ_[p]ˣ) :
    padicPhi p * map PadicInt.Coe.ringHom ⟨.ofAdd b, a⟩ * (padicPhi p)⁻¹ =
      map PadicInt.Coe.ringHom ⟨.ofAdd ((p : ℤ_[p]) * b), a⟩ := by
  ext <;> simp

/-- A power $`\varphi^m \varphi^{-l}` comes from $`P(\mathbb{Z}_p)` only when $`m = l`. -/
theorem eq_of_map_eq_padicPhi_pow_mul_inv_pow {m l : ℕ} {h : AffineGroup ℤ_[p]}
    (hh : map PadicInt.Coe.ringHom h = padicPhi p ^ m * (padicPhi p ^ l)⁻¹) : m = l := by
  have hnorm := ((exists_map_padicInt_eq_iff (p := p) _).mp ⟨h, hh⟩).2
  rw [← mul_one (padicPhi p ^ m), norm_coe_padicPhi_pow_mul_mul_inv_pow_right] at hnorm
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have := (zpow_eq_one_iff_right₀ (by positivity) hp1.ne').mp (by simpa using hnorm)
  omega

/-- For every $`g \in P(\mathbb{Q}_p)` and {lean}`n`, some $`\varphi^m g \varphi^{-l}` with
$`n \le m` comes from $`P(\mathbb{Z}_p)`. -/
theorem exists_map_eq_padicPhi_pow_mul_mul_inv_pow (g : AffineGroup ℚ_[p]) (n : ℕ) :
    ∃ m l : ℕ, ∃ h : AffineGroup ℤ_[p], n ≤ m ∧
      map PadicInt.Coe.ringHom h = padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹ := by
  set e := Padic.valuation (g.right : ℚ_[p])
  set f := Padic.valuation g.left.toAdd
  set m := n + (-e).toNat + (-f).toNat
  set l := (m + e).toNat
  have hl : (l : ℤ) = m + e := Int.toNat_of_nonneg (by omega)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hleft : ‖(padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹).left.toAdd‖ ≤ 1 := by
    rw [toAdd_padicPhi_pow_mul_mul_inv_pow_left, norm_mul, Padic.norm_p_pow]
    by_cases hb : g.left.toAdd = 0
    · simp [hb]
    rw [Padic.norm_eq_zpow_neg_valuation hb, ← zpow_add₀ hp0]
    exact zpow_le_one_of_nonpos₀ hp1 (by omega)
  have hright : ‖((padicPhi p ^ m * g * (padicPhi p ^ l)⁻¹).right : ℚ_[p])‖ = 1 := by
    rw [norm_coe_padicPhi_pow_mul_mul_inv_pow_right,
      Padic.norm_eq_zpow_neg_valuation g.right.ne_zero, ← zpow_add₀ hp0, hl]
    convert zpow_zero (p : ℝ) using 2
    ring
  obtain ⟨h, hh⟩ := (exists_map_padicInt_eq_iff _).mpr ⟨hleft, hright⟩
  exact ⟨m, l, h, by omega, hh⟩

/-- Every $`g \in P(\mathbb{Q}_p)` is $`u(b) \operatorname{diag}(a, 1) \varphi^j` with $`u(b)` its
translation part, $`\|a\| = 1` and $`j` the valuation of its linear part. -/
theorem exists_eq_inl_mul_inr_mul_padicPhi_zpow (g : AffineGroup ℚ_[p]) :
    ∃ a : ℚ_[p]ˣ, ‖(a : ℚ_[p])‖ = 1 ∧
      g = SemidirectProduct.inl g.left * SemidirectProduct.inr a *
        padicPhi p ^ Padic.valuation (g.right : ℚ_[p]) := by
  refine ⟨g.right * (padicPhi p ^ Padic.valuation (g.right : ℚ_[p])).right⁻¹, ?_, ?_⟩
  · simpa [zpow_neg] using Padic.norm_mul_zpow_neg_valuation g.right.ne_zero
  · ext <;> simp

end TauCeti.AffineGroup
