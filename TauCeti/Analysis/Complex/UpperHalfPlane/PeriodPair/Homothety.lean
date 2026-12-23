/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.RingTheory.IntegralOrder.LeftOrder
import Mathlib.RingTheory.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Homothety classes and multiplier orders of period pairs

Two period pairs $`L` and $`L'` are homothetic ({forward}`PeriodPair.Homothetic`) when the lattice
of $`L'` is $`c \Lambda` for some $`c : \mathbb{C}^x`. Quotienting {name}`PeriodPair` by homothety
yields {forward}`TauCeti.PeriodPairHomothetyClass`, whose elements correspond to
$`\operatorname{SL}(2, \mathbb{Z})`-orbits in the upper half-plane $`\mathbb{H}`.

The complex scalar multiplier order ({name}`Submodule.leftOrder`) of a period lattice is invariant
under rescaling, homothety, and the $`\operatorname{SL}(2, \mathbb{Z})` action on $`\mathbb{H}`, so
it descends to {forward}`TauCeti.PeriodPairHomothetyClass.leftOrder`. Every multiplier $`\alpha`
satisfies the quadratic characteristic equation
$`\alpha^2 - (2 \operatorname{Re} \alpha) \alpha + |\alpha|^2 = 0` with integer trace and norm,
hence is an algebraic integer; the real multipliers are the integers, and the multiplier order is
$`\mathbb{Z}` exactly when all multipliers are real. Ring endomorphisms of $`\mathbb{C}` preserve
{forward (full := TauCeti.PeriodPairHomothetyClass.leftOrder)}`leftOrder`, and any ring endomorphism
fixing one non-real multiplier fixes the entire multiplier order.

## Main definitions

* {forward}`PeriodPair.Homothetic`: homothety the existence of $`c \in \mathbb{C}^\times` such that
  the lattice of $`L'` equals the lattice of $`c \cdot L` between period pairs.
* {forward}`TauCeti.PeriodPairHomothetyClass`: the quotient of {name}`PeriodPair` by homothety, with
  universal map {forward}`TauCeti.PeriodPairHomothetyClass.lift` and multiplier order
  {forward}`TauCeti.PeriodPairHomothetyClass.leftOrder`.

## Main results

* {forward}`UpperHalfPlane.homothetic_periodPair_iff`: $`\mathbb{Z} \tau + \mathbb{Z}` and
  $`\mathbb{Z} \tau' + \mathbb{Z}` are homothetic iff $`\tau'` lies in the
  $`\operatorname{SL}(2, \mathbb{Z})`-orbit of $`\tau`.
* {forward}`PeriodPair.leftOrder_lattice_smul`,
  {forward}`PeriodPair.Homothetic.leftOrder_lattice_eq`,
  {forward}`UpperHalfPlane.leftOrder_lattice_periodPair_smul`,
  {forward}`UpperHalfPlane.mem_leftOrder_lattice_periodPair_iff`: rescaling, homothety, and
  $`\operatorname{SL}(2, \mathbb{Z})` invariance and generator characterization of the complex
  scalar multiplier order {forward (full := TauCeti.PeriodPairHomothetyClass.leftOrder)}`leftOrder`.
* {forward}`PeriodPair.intCast_mul_sub_mul_eq_normSq`,
  {forward}`PeriodPair.exists_sq_sub_intCast_mul_add_intCast_eq_zero`: the integer matrix of a
  multiplier $`\alpha` has determinant $`|\alpha|^2`, and
  $`\alpha^2 - (2 \operatorname{Re} \alpha) \alpha + |\alpha|^2 = 0` with integer trace and norm.
* {forward}`PeriodPair.isIntegral_of_mem_leftOrder_lattice`: every multiplier is an algebraic
  integer.
* {forward}`PeriodPair.exists_intCast_eq_of_mem_leftOrder_lattice_of_im_eq_zero`,
  {forward}`PeriodPair.leftOrder_lattice_eq_bot_iff`: the real multipliers are the integers, and the
  multiplier order is $`\mathbb{Z}` exactly when all multipliers are real.
* {forward}`PeriodPair.map_mem_leftOrder_lattice`,
  {forward}`PeriodPair.exists_add_intCast_mul_mul_eq_intCast_mul_of_mem_leftOrder_lattice`,
  {forward}`PeriodPair.map_eq_self_of_mem_leftOrder_lattice`: ring endomorphisms of $`\mathbb{C}`
  preserve {forward (full := TauCeti.PeriodPairHomothetyClass.leftOrder)}`leftOrder`; a nonzero
  integer multiple of the lattice lies in $`(\mathbb{Z} + \mathbb{Z} \omega) \cdot \Omega`; fixing
  one non-real multiplier fixes all of them.
-/

public section

noncomputable section

open Complex PeriodPair UpperHalfPlane
open scoped MatrixGroups

namespace PeriodPair

/-- Two period pairs {lean}`L` and {lean}`L'` are *homothetic* when {lean}`L'.lattice` equals the
lattice of $`c \cdot L` for some nonzero complex number $`c \in \mathbb{C}^x`. -/
def Homothetic (L L' : PeriodPair) : Prop := ∃ c : ℂˣ, L'.lattice = (c • L).lattice

/-- Unfolding {name}`PeriodPair.Homothetic`. -/
theorem homothetic_def {L L' : PeriodPair} :
    L.Homothetic L' ↔ ∃ c : ℂˣ, L'.lattice = (c • L).lattice := Iff.rfl

/-- Period pairs with the same underlying lattice are homothetic. -/
theorem Homothetic.of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    L.Homothetic L' := ⟨1, by rw [one_smul, h]⟩

/-- Homothety of period pairs is reflexive. -/
@[refl, simp] theorem Homothetic.refl (L : PeriodPair) : L.Homothetic L := .of_lattice_eq rfl

/-- Homothety of period pairs is symmetric. -/
@[symm] theorem Homothetic.symm {L L' : PeriodPair} (h : L.Homothetic L') : L'.Homothetic L :=
  let ⟨c, hc⟩ := h; ⟨c⁻¹, by rw [lattice_smul_eq_of_lattice_eq c⁻¹ hc, inv_smul_smul]⟩

/-- Homothety of period pairs is transitive. -/
@[trans] theorem Homothetic.trans {L₁ L₂ L₃ : PeriodPair}
    (h₁ : L₁.Homothetic L₂) (h₂ : L₂.Homothetic L₃) : L₁.Homothetic L₃ :=
  let ⟨c₁, hc₁⟩ := h₁; let ⟨c₂, hc₂⟩ := h₂
  ⟨c₂ * c₁, by rw [hc₂, lattice_smul_eq_of_lattice_eq c₂ hc₁, mul_smul]⟩

/-- Every period pair is homothetic to any nonzero complex rescaling of itself. -/
@[simp] theorem homothetic_smul_right (c : ℂˣ) (L : PeriodPair) : L.Homothetic (c • L) := ⟨c, rfl⟩

/-- Any nonzero complex rescaling of a period pair is homothetic to the original pair. -/
@[simp] theorem homothetic_smul_left (c : ℂˣ) (L : PeriodPair) : (c • L).Homothetic L :=
  (L.homothetic_smul_right c).symm

open scoped Pointwise in
/-- Rescaling a period pair by $`c \in \mathbb{C}^x` does not change the left order of its lattice.
-/
@[simp]
theorem leftOrder_lattice_smul (c : ℂˣ) (L : PeriodPair) :
    (c • L).lattice.leftOrder = L.lattice.leftOrder := by
  rw [lattice_smul]
  exact L.lattice.leftOrder_smul c.isUnit.isRegular.left (by simp)

/-- Homothetic period pairs have the same complex multiplier order. -/
theorem Homothetic.leftOrder_lattice_eq {L L' : PeriodPair} (h : L.Homothetic L') :
    L.lattice.leftOrder = L'.lattice.leftOrder := by
  obtain ⟨c, hc⟩ := homothetic_def.mp h; rw [hc, leftOrder_lattice_smul]

section Multipliers

/-! ### Multipliers are algebraic integers of degree at most two

This follows J. H. Silverman, _The Arithmetic of Elliptic Curves_, 2nd ed., Graduate Texts in
Mathematics 106, Springer, 2009, §VI.5: write $`\alpha \omega_1 = a \omega_1 + b \omega_2` and
$`\alpha \omega_2 = e \omega_1 + f \omega_2` with integers $`a, b, e, f`; then $`\alpha` is a root
of the characteristic polynomial of this integer matrix, whose determinant is $`|\alpha|^2`, and a
real multiplier is an integer. -/

open ComplexConjugate

variable {L : PeriodPair}

/-- The integer matrix $`[[a, e], [b, f]]` of a multiplier {lean}`α` is the matrix of multiplication
by {lean}`α` in the $`\mathbb{R}`-basis $`\omega_1, \omega_2` of $`\mathbb{C}`. -/
private lemma leftMulMatrix_basis {α : ℂ} {a b e f : ℤ}
    (hab : (a : ℂ) * L.ω₁ + b * L.ω₂ = α * L.ω₁) (hef : (e : ℂ) * L.ω₁ + f * L.ω₂ = α * L.ω₂) :
    Algebra.leftMulMatrix L.basis α = !![(a : ℝ), e; b, f] := by
  have h₁ : α * L.basis 0 = (a : ℝ) • L.basis 0 + (b : ℝ) • L.basis 1 := by
    simp [Complex.real_smul, hab]
  have h₂ : α * L.basis 1 = (e : ℝ) • L.basis 0 + (f : ℝ) • L.basis 1 := by
    simp [Complex.real_smul, hef]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Algebra.leftMulMatrix_eq_repr_mul, Fin.zero_eta, Fin.mk_one, h₁, h₂, map_add,
      map_smul, Module.Basis.repr_self, add_apply, smul_apply] <;> simp

/-- *The determinant is the norm.* If $`\alpha \omega_1 = a \omega_1 + b \omega_2` and
$`\alpha \omega_2 = e \omega_1 + f \omega_2`, the determinant {lean}`a * f - b * e` of the integer
matrix of {lean}`α` is its norm $`|\alpha|^2` over $`\mathbb{R}`. -/
theorem intCast_mul_sub_mul_eq_normSq {α : ℂ} {a b e f : ℤ}
    (hab : (a : ℂ) * L.ω₁ + b * L.ω₂ = α * L.ω₁) (hef : (e : ℂ) * L.ω₁ + f * L.ω₂ = α * L.ω₂) :
    ((a * f - b * e : ℤ) : ℝ) = Complex.normSq α := by
  rw [← Algebra.norm_complex_apply, Algebra.norm_eq_matrix_det L.basis,
    leftMulMatrix_basis hab hef, Matrix.det_fin_two_of]
  push_cast
  ring

/-- The trace $`a + f` of the integer matrix of a multiplier {lean}`α` is its trace
$`2 \operatorname{Re} \alpha` over $`\mathbb{R}`. -/
private lemma intCast_add_eq_two_mul_re {α : ℂ} {a b e f : ℤ}
    (hab : (a : ℂ) * L.ω₁ + b * L.ω₂ = α * L.ω₁) (hef : (e : ℂ) * L.ω₁ + f * L.ω₂ = α * L.ω₂) :
    ((a + f : ℤ) : ℝ) = 2 * α.re := by
  rw [← Algebra.trace_complex_apply, Algebra.trace_eq_matrix_trace L.basis,
    leftMulMatrix_basis hab hef, Matrix.trace_fin_two_of]
  push_cast
  rfl

/-- A real multiplier is the integer $`a = f`, with $`b = e = 0`. -/
private lemma eq_intCast_of_im_eq_zero {α : ℂ} (him : α.im = 0) {a b e f : ℤ}
    (hab : (a : ℂ) * L.ω₁ + b * L.ω₂ = α * L.ω₁) (hef : (e : ℂ) * L.ω₁ + f * L.ω₂ = α * L.ω₂) :
    α = a ∧ b = 0 ∧ e = 0 ∧ α = f := by
  have hα : α = (α.re : ℂ) := Complex.ext rfl (by simp [him])
  have hind := LinearIndependent.pair_iff.mp L.indep
  obtain ⟨h₁, h₂⟩ := hind (α.re - a) (-b) (by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_intCast]
    rw [← hα]
    linear_combination -hab)
  obtain ⟨h₃, h₄⟩ := hind (-e) (α.re - f) (by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_intCast]
    rw [← hα]
    linear_combination -hef)
  refine ⟨?_, by exact_mod_cast neg_eq_zero.mp h₂, by exact_mod_cast neg_eq_zero.mp h₃, ?_⟩
  · rw [hα, sub_eq_zero.mp h₁, Complex.ofReal_intCast]
  · rw [hα, sub_eq_zero.mp h₄, Complex.ofReal_intCast]

/-- *The characteristic equation of a multiplier.* A multiplier {lean}`α` satisfies
$`\alpha^2 - t \alpha + n = 0` with integers $`t = 2 \operatorname{Re} \alpha` and
$`n = |\alpha|^2`. -/
theorem exists_sq_sub_intCast_mul_add_intCast_eq_zero {α : ℂ} (hα : α ∈ L.lattice.leftOrder) :
    ∃ t n : ℤ, α ^ 2 - t * α + n = 0 ∧ (t : ℝ) = 2 * α.re ∧ (n : ℝ) = Complex.normSq α := by
  obtain ⟨a, b, hab⟩ := mem_lattice.mp (Submodule.mem_leftOrder_iff.mp hα _ L.ω₁_mem_lattice)
  obtain ⟨e, f, hef⟩ := mem_lattice.mp (Submodule.mem_leftOrder_iff.mp hα _ L.ω₂_mem_lattice)
  have hn := intCast_mul_sub_mul_eq_normSq hab hef
  have ht := intCast_add_eq_two_mul_re hab hef
  have ht' : ((a + f : ℤ) : ℂ) = α + conj α := by
    rw [Complex.add_conj, ← ht]; norm_cast
  have hn' : ((a * f - b * e : ℤ) : ℂ) = α * conj α := by
    rw [Complex.mul_conj, ← hn]; norm_cast
  exact ⟨a + f, a * f - b * e, by linear_combination hn' - α * ht', ht, hn⟩

/-- Every multiplier is an algebraic integer. -/
theorem isIntegral_of_mem_leftOrder_lattice {α : ℂ} (hα : α ∈ L.lattice.leftOrder) :
    IsIntegral ℤ α :=
  isIntegral_of_smul_mem_submodule L.lattice
    (fun h ↦ L.ω₁_ne_zero ((Submodule.eq_bot_iff _).mp h _ L.ω₁_mem_lattice))
    (Submodule.fg_span (Set.toFinite _)) α (Submodule.mem_leftOrder_iff.mp hα)

variable (L) in
/-- Some half-period is moved out of the lattice by {lean}`α`, if
$`\alpha + \operatorname{conj}(\alpha) = 1`: otherwise $`\alpha / 2` would be a multiplier of the
lattice, hence an algebraic integer, and so would be
$`\alpha / 2 + \operatorname{conj}(\alpha) / 2 = 1 / 2`. -/
theorem exists_two_mul_mem_mul_notMem {α : ℂ} (hα : α + (starRingEnd ℂ) α = 1) :
    ∃ x : ℂ, 2 * x ∈ L.lattice ∧ α * x ∉ L.lattice := by
  by_contra! h
  have hmem : α / 2 ∈ L.lattice.leftOrder := by
    rw [Submodule.mem_leftOrder_iff]
    intro l hl
    have := h (l / 2) (by rwa [mul_div_cancel₀ _ two_ne_zero])
    rwa [mul_div_assoc', ← div_mul_eq_mul_div] at this
  have hint := L.isIntegral_of_mem_leftOrder_lattice hmem
  have hhalf : IsIntegral ℤ ((1 / 2 : ℚ) : ℂ) := by
    have heq : α / 2 + (starRingEnd ℂ).toIntAlgHom (α / 2) = ((1 / 2 : ℚ) : ℂ) := by
      rw [RingHom.toIntAlgHom_apply, map_div₀, map_ofNat, ← add_div, hα]
      push_cast
      ring
    exact heq ▸ hint.add (hint.map (starRingEnd ℂ).toIntAlgHom)
  rw [isIntegral_ratCast_iff, IsIntegrallyClosed.isIntegral_iff (R := ℤ)] at hhalf
  obtain ⟨n, hn⟩ := hhalf
  have : (2 * n : ℚ) = 1 := by simp only [eq_intCast] at hn; rw [hn]; norm_num
  norm_cast at this
  omega

/-- The real multipliers are the integers. -/
theorem exists_intCast_eq_of_mem_leftOrder_lattice_of_im_eq_zero {α : ℂ}
    (hα : α ∈ L.lattice.leftOrder) (him : α.im = 0) :
    ∃ m : ℤ, (m : ℂ) = α := by
  obtain ⟨a, b, hab⟩ := mem_lattice.mp (Submodule.mem_leftOrder_iff.mp hα _ L.ω₁_mem_lattice)
  obtain ⟨e, f, hef⟩ := mem_lattice.mp (Submodule.mem_leftOrder_iff.mp hα _ L.ω₂_mem_lattice)
  exact ⟨a, (eq_intCast_of_im_eq_zero him hab hef).1.symm⟩

variable (L) in
/-- *No complex multiplication.* The multiplier ring is $`\mathbb{Z}` exactly when every multiplier
is real. -/
theorem leftOrder_lattice_eq_bot_iff :
    L.lattice.leftOrder = ⊥ ↔ ∀ α ∈ L.lattice.leftOrder, α.im = 0 := by
  refine ⟨fun h α hα ↦ ?_, fun h ↦ ?_⟩
  · rw [h, Algebra.mem_bot] at hα
    obtain ⟨m, rfl⟩ := hα
    simp
  · refine le_antisymm (fun α hα ↦ ?_) bot_le
    obtain ⟨m, hm⟩ := exists_intCast_eq_of_mem_leftOrder_lattice_of_im_eq_zero hα (h α hα)
    exact Algebra.mem_bot.mpr ⟨m, by simpa using hm⟩

/-- Any ring endomorphism of $`\mathbb{C}` preserves the multiplier order
{lean}`L.lattice.leftOrder`. -/
theorem map_mem_leftOrder_lattice {σ : ℂ →+* ℂ} {a : ℂ} (ha : a ∈ L.lattice.leftOrder) :
    σ a ∈ L.lattice.leftOrder := by
  obtain ⟨T, N, hquad, -, -⟩ := L.exists_sq_sub_intCast_mul_add_intCast_eq_zero ha
  have hmap : σ a ^ 2 - (T : ℂ) * σ a + (N : ℂ) = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_intCast, map_zero] using congrArg σ hquad
  have hfac : (σ a - a) * (σ a - ((T : ℂ) - a)) = 0 := by linear_combination hmap - hquad
  rcases mul_eq_zero.mp hfac with h | h
  · rw [sub_eq_zero.mp h]; exact ha
  · rw [sub_eq_zero.mp h]; exact sub_mem (Subalgebra.intCast_mem _ T) ha

private theorem eq_zero_of_intCast_add_intCast_mul_eq_zero {x y : ℤ} {ω : ℂ}
    (hω : ω.im ≠ 0) (h : (x : ℂ) + (y : ℂ) * ω = 0) : y = 0 := by
  simpa [hω] using congrArg Complex.im h

/-- Given a non-real multiplier {lean}`ω ∈ L.lattice.leftOrder` and a nonzero period
{lean}`Ω ∈ L.lattice`, there is a nonzero integer $`m` such that every $`l` in {lean}`L.lattice`
satisfies
$`((x : \mathbb{C}) + (y : \mathbb{C}) \cdot \omega) \cdot \Omega = (m : \mathbb{C}) \cdot l` for
some integers $`x, y : \mathbb{Z}`. -/
theorem exists_add_intCast_mul_mul_eq_intCast_mul_of_mem_leftOrder_lattice {ω : ℂ}
    (hω : ω ∈ L.lattice.leftOrder) (hω_im : ω.im ≠ 0) {Ω : ℂ} (hΩ : Ω ∈ L.lattice)
    (hΩ_ne : Ω ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ l ∈ L.lattice,
      ∃ x y : ℤ, ((x : ℂ) + (y : ℂ) * ω) * Ω = (m : ℂ) * l := by
  obtain ⟨a, b, hab⟩ := L.mem_lattice.mp hΩ
  obtain ⟨c, e, hce⟩ := L.mem_lattice.mp (Submodule.mem_leftOrder_iff.mp hω _ hΩ)
  have hm_ne : a * e - b * c ≠ 0 := by
    intro h0
    have h1 : ((e : ℂ) + ((-b : ℤ) : ℂ) * ω) * Ω = 0 := by
      have : ((a * e - b * c : ℤ) : ℂ) * L.ω₁ = 0 := by simp [h0]
      push_cast at this ⊢
      linear_combination this - (e : ℂ) * hab + (b : ℂ) * hce
    have h2 : (((-c : ℤ) : ℂ) + (a : ℂ) * ω) * Ω = 0 := by
      have : ((a * e - b * c : ℤ) : ℂ) * L.ω₂ = 0 := by simp [h0]
      push_cast at this ⊢
      linear_combination this + (c : ℂ) * hab - (a : ℂ) * hce
    have hb0 : b = 0 := neg_eq_zero.mp <|
      eq_zero_of_intCast_add_intCast_mul_eq_zero hω_im ((mul_eq_zero.mp h1).resolve_right hΩ_ne)
    have ha0 : a = 0 :=
      eq_zero_of_intCast_add_intCast_mul_eq_zero hω_im ((mul_eq_zero.mp h2).resolve_right hΩ_ne)
    exact hΩ_ne (by simpa [ha0, hb0] using hab.symm)
  refine ⟨a * e - b * c, hm_ne, fun l hl ↦ ?_⟩
  obtain ⟨x, y, rfl⟩ := L.mem_lattice.mp hl
  refine ⟨x * e - y * c, y * a - x * b, ?_⟩
  push_cast
  linear_combination (x * e - y * c : ℂ) * hab.symm + (y * a - x * b : ℂ) * hce.symm

/-- A ring endomorphism {name}`σ` of $`\mathbb{C}` fixing one non-real multiplier
{lean}`ω ∈ L.lattice.leftOrder` fixes every multiplier in {lean}`L.lattice.leftOrder`. -/
theorem map_eq_self_of_mem_leftOrder_lattice {ω : ℂ} (hω : ω ∈ L.lattice.leftOrder)
    (hω_im : ω.im ≠ 0) {σ : ℂ →+* ℂ} (hσ : σ ω = ω) {a : ℂ} (ha : a ∈ L.lattice.leftOrder) :
    σ a = a := by
  obtain ⟨m, hm_ne, hm⟩ :=
    L.exists_add_intCast_mul_mul_eq_intCast_mul_of_mem_leftOrder_lattice hω hω_im
      L.ω₁_mem_lattice L.ω₁_ne_zero
  obtain ⟨x, y, hxy⟩ := hm _ (Submodule.mem_leftOrder_iff.mp ha _ L.ω₁_mem_lattice)
  have hrel : (m : ℂ) * a = (x : ℂ) + (y : ℂ) * ω := by
    refine mul_right_cancel₀ L.ω₁_ne_zero ?_
    linear_combination -hxy
  refine mul_left_cancel₀ (Int.cast_ne_zero.mpr hm_ne) ?_
  have hmap := congrArg σ hrel
  simp only [map_mul, map_add, map_intCast, hσ] at hmap
  exact hmap.trans hrel.symm

end Multipliers

end PeriodPair

namespace UpperHalfPlane

/-- *Two upper-half-plane lattices $`\mathbb{Z} \tau + \mathbb{Z}` and
$`\mathbb{Z} \tau' + \mathbb{Z}` are homothetic if and only if {lean}`τ'` lies in the
$`\operatorname{SL}(2, \mathbb{Z})`-orbit of {lean}`τ`.* -/
theorem homothetic_periodPair_iff {τ τ' : ℍ} :
    τ.periodPair.Homothetic τ'.periodPair ↔ ∃ γ : SL(2, ℤ), γ • τ = τ' := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨γ, hγ⟩ ↦ hγ ▸ ⟨(Units.mk0 _ (denom_ne_zero γ τ))⁻¹,
    lattice_periodPair_smul γ τ⟩⟩
  obtain ⟨γ, hγ, -⟩ := exists_smul_eq_and_denom_eq_of_lattice_periodPair_eq hc
  exact ⟨γ⁻¹, by rw [← hγ, inv_smul_smul]⟩

-- Not `@[simp]`: `ModularGroup.sl_moeb` simplifies its left side, so it fails `simpNF`.
/-- The complex multiplier order of $`\mathbb{Z} \tau + \mathbb{Z}` is invariant under the Möbius
action of $`\operatorname{SL}(2, \mathbb{Z})`. -/
theorem leftOrder_lattice_periodPair_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ • τ).periodPair.lattice.leftOrder = τ.periodPair.lattice.leftOrder := by
  rw [lattice_periodPair_smul, PeriodPair.leftOrder_lattice_smul]

/-- A complex number {lean}`x` preserves $`\mathbb{Z} \tau + \mathbb{Z}` under multiplication if and
only if {lean}`x` and $`x \tau` both lie in $`\mathbb{Z} \tau + \mathbb{Z}`. -/
theorem mem_leftOrder_lattice_periodPair_iff {τ : ℍ} {x : ℂ} :
    x ∈ τ.periodPair.lattice.leftOrder ↔
      x ∈ τ.periodPair.lattice ∧ x * (τ : ℂ) ∈ τ.periodPair.lattice := by
  rw [Submodule.mem_leftOrder_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 1 (periodPair_ω₂ τ ▸ τ.periodPair.ω₂_mem_lattice),
    h (τ : ℂ) (periodPair_ω₁ τ ▸ τ.periodPair.ω₁_mem_lattice)⟩, fun ⟨hx₁, hxτ⟩ m hm ↦ ?_⟩
  obtain ⟨r, s, rfl⟩ := PeriodPair.mem_lattice.mp hm
  simp only [periodPair_ω₁, periodPair_ω₂, mul_one]
  convert add_mem (τ.periodPair.lattice.smul_mem r hxτ) (τ.periodPair.lattice.smul_mem s hx₁)
    using 1
  simp only [zsmul_eq_mul]; ring

end UpperHalfPlane

namespace TauCeti

/-- The equivalence relation of homothety on {name}`PeriodPair`. -/
private def periodPairHomotheticSetoid : Setoid PeriodPair :=
  ⟨PeriodPair.Homothetic, PeriodPair.Homothetic.refl, PeriodPair.Homothetic.symm,
    PeriodPair.Homothetic.trans⟩

/-- A *homothety class* of complex period lattices: the quotient of {name}`PeriodPair` by
{name}`PeriodPair.Homothetic`. -/
def PeriodPairHomothetyClass : Type := Quotient periodPairHomotheticSetoid

namespace PeriodPairHomothetyClass

/-- The homothety class of a period pair {lean}`L`. -/
def mk (L : PeriodPair) : PeriodPairHomothetyClass := Quotient.mk periodPairHomotheticSetoid L

/-- Every homothety class is represented by a period pair. -/
theorem mk_surjective : Function.Surjective mk := Quotient.mk_surjective

/-- Induction principle for {name}`TauCeti.PeriodPairHomothetyClass`. -/
@[elab_as_elim] protected theorem ind {motive : PeriodPairHomothetyClass → Prop}
    (h : ∀ L, motive (mk L)) (x : PeriodPairHomothetyClass) : motive x := Quotient.ind h x

/-- Lift a homothety-invariant function on {name}`PeriodPair` to
{name}`TauCeti.PeriodPairHomothetyClass`. -/
def lift {α : Sort*} (f : PeriodPair → α) (hf : ∀ L L', L.Homothetic L' → f L = f L') :
    PeriodPairHomothetyClass → α := Quotient.lift f hf

/-- Evaluating {name}`PeriodPairHomothetyClass.lift` on {lean}`mk L` applies the underlying function
to {lean}`L`. -/
@[simp] theorem lift_mk {α : Sort*} (f : PeriodPair → α)
    (hf : ∀ L L', L.Homothetic L' → f L = f L') (L : PeriodPair) :
    lift f hf (mk L) = f L := (rfl)

/-- Two period pairs determine the same homothety class if and only if they are homothetic. -/
theorem mk_eq_mk_iff {L L' : PeriodPair} : mk L = mk L' ↔ L.Homothetic L' := Quotient.eq

/-- Rescaling a period pair does not change its homothety class. -/
@[simp] theorem mk_smul (c : ℂˣ) (L : PeriodPair) : mk (c • L) = mk L :=
  mk_eq_mk_iff.mpr (PeriodPair.homothetic_smul_left c L)

/-- Period pairs with the same lattice determine the same homothety class. -/
theorem mk_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    mk L = mk L' :=
  mk_eq_mk_iff.mpr (.of_lattice_eq h)

/-- Every homothety class is represented by $`\mathbb{Z} \tau + \mathbb{Z}` for some
$`\tau \in \mathbb{H}`. -/
theorem mk_periodPair_surjective : Function.Surjective fun τ : ℍ ↦ mk τ.periodPair := fun x ↦ by
  obtain ⟨L, rfl⟩ := mk_surjective x
  obtain ⟨c, τ, hL⟩ := L.exists_lattice_eq_smul_periodPair
  exact ⟨τ, (mk_smul c τ.periodPair).symm.trans (mk_eq_of_lattice_eq hL.symm)⟩

-- Not `@[simp]`: `ModularGroup.sl_moeb` simplifies its left side, so it fails `simpNF`.
/-- The Möbius action of $`\operatorname{SL}(2, \mathbb{Z})` preserves the homothety class of
$`\mathbb{Z} \tau + \mathbb{Z}`. -/
theorem mk_periodPair_smul (γ : SL(2, ℤ)) (τ : ℍ) : mk (γ • τ).periodPair = mk τ.periodPair :=
  mk_eq_mk_iff.mpr (UpperHalfPlane.homothetic_periodPair_iff.mpr ⟨γ⁻¹, inv_smul_smul γ τ⟩)

/-- Upper-half-plane points have the same lattice homothety class iff they lie in the same
$`\operatorname{SL}(2, \mathbb{Z})`-orbit. -/
theorem mk_periodPair_eq_mk_periodPair_iff {τ τ' : ℍ} :
    mk τ.periodPair = mk τ'.periodPair ↔ ∃ γ : SL(2, ℤ), γ • τ = τ' :=
  mk_eq_mk_iff.trans UpperHalfPlane.homothetic_periodPair_iff

/-- The complex multiplier order ({name}`Submodule.leftOrder`) of a homothety class of period
lattices. -/
def leftOrder : PeriodPairHomothetyClass → Subalgebra ℤ ℂ :=
  lift (fun L ↦ L.lattice.leftOrder) fun _ _ h ↦ h.leftOrder_lattice_eq

/-- On the homothety class of {lean}`L`, {name}`leftOrder` is the left order of {lean}`L.lattice`.
-/
@[simp] theorem leftOrder_mk (L : PeriodPair) : (mk L).leftOrder = L.lattice.leftOrder :=
  lift_mk _ _ L

end PeriodPairHomothetyClass

end TauCeti
