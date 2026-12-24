/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.AddChar.WeilIndex.GaussSum
public import TauCeti.NumberTheory.Padics.StandardAddChar
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.LinearAlgebra.Matrix.BilinearForm

set_option doc.verso true

/-!
# The Weil index of $`x^2` over $`\mathbb{Q}_2`

Check of the Weil index {name}`AddChar.weilIndex`: for the character
$`\psi_2(t) = \exp(-2\pi i \operatorname{frac}_2(t))` of $`\mathbb{Q}_2`, the Weil index of the
quadratic form $`x^2` is $`\gamma(x^2) = (1 - i)/\sqrt{2}`.

The character $`\psi_2` is the inverse of the standard character {lean}`TauCeti.padicAddChar 2`,
which is $`\exp(2\pi i \{x\})` for the class $`\{x\}` of $`x` in $`\mathbb{Q}_2/\mathbb{Z}_2`. It is
continuous and nontrivial, trivial on $`\mathbb{Z}_2`, and $`\psi_2(1/4) = \exp(-\pi i/2) = -i`.

For $`Q(x) = x^2` on $`\mathbb{Q}_2` the polar form is $`B_Q(x, y) = 2xy`. The form
$`\psi_2 \circ Q` is trivial on $`L = \mathbb{Z}_2`, whose dual lattice for $`\psi_2 \circ B_Q` is
$`L' = \tfrac{1}{2}\mathbb{Z}_2`. The quotient $`L'/L` has the two classes of $`0` and
$`\tfrac{1}{2}`, with $`\psi_2(0^2) = 1` and
$`\psi_2((\tfrac{1}{2} + z)^2) = \psi_2(\tfrac{1}{4}) = -i` for $`z \in \mathbb{Z}_2`. So the Gauss
sum is $`S = 1 - i`, and $`\gamma(x^2) = S/|S| = (1 - i)/\sqrt{2}`
({name}`AddChar.weilIndex_eq_finsum_div_norm`).
-/

public section

noncomputable section

open Complex

namespace TauCeti.WeilIndexDyadicExamples

/-- The character $`\psi_2(x) = \exp(-2\pi i \{x\})` of $`\mathbb{Q}_2`: the inverse of the standard
character.
-/
def ψ : AddChar ℚ_[2] Circle :=
  (padicAddChar 2)⁻¹

/-- $`\psi_2` is trivial on $`\mathbb{Z}_2`. -/
theorem ψ_apply_of_norm_le_one {x : ℚ_[2]} (hx : ‖x‖ ≤ 1) : ψ x = 1 := by
  rw [ψ, AddChar.inv_apply]
  exact padicAddChar_apply_of_norm_le_one (by rwa [norm_neg])

/-- $`\psi_2` is continuous. -/
theorem continuous_ψ : Continuous ψ :=
  continuous_padicAddChar.comp continuous_neg

/-- $`\psi_2` is nontrivial. -/
theorem ψ_ne_one : ψ ≠ 1 :=
  inv_ne_one.mpr padicAddChar_ne_one

/-- $`\psi_2(1/4) = \exp(-\pi i/2) = -i`. -/
theorem ψ_one_div_four : (ψ (1 / 4) : ℂ) = -I := by
  have h : (1 / 4 : ℚ_[2]) = ((1 : ℤ) : ℚ_[2]) / ((2 : ℕ) : ℚ_[2]) ^ 2 := by norm_num
  rw [ψ, AddChar.inv_apply', Circle.coe_inv, h, padicAddChar_intCast_div_pow,
    Real.fourierChar_apply, ← inv_I]
  congr 1
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-! ## The Weil index of $`x^2` over $`\mathbb{Q}_2` -/

/-- The quadratic form $`Q(x) = x^2` on $`\mathbb{Q}_2`, on vectors indexed by {lean}`Fin 1`. -/
abbrev Q : QuadraticForm ℚ_[2] (Fin 1 → ℚ_[2]) := QuadraticMap.proj (R := ℚ_[2]) (A := ℚ_[2]) 0 0

theorem Q_apply (x : Fin 1 → ℚ_[2]) : Q x = x 0 * x 0 :=
  QuadraticMap.proj_apply _ _ x

/-- The polar form of {name}`Q` is $`B_Q(u, x) = 2ux`. -/
theorem polarBilin_Q_apply (u x : Fin 1 → ℚ_[2]) :
    QuadraticMap.polarBilin Q u x = 2 * (u 0 * x 0) := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, Q_apply, Pi.add_apply]
  ring

/-- The polar form of {name}`Q` is nondegenerate. -/
theorem nondegenerate_polarBilin_Q : (QuadraticMap.polarBilin Q).Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr ?_
  rw [Matrix.det_unique, LinearMap.BilinForm.toMatrix'_apply, polarBilin_Q_apply]
  simp

/-- The lattice $`L = \mathbb{Z}_2`. -/
def L : AddSubgroup (Fin 1 → ℚ_[2]) :=
  (PadicInt.subring 2).toAddSubgroup.comap (Pi.evalAddMonoidHom (fun _ ↦ ℚ_[2]) 0)

theorem mem_L {x : Fin 1 → ℚ_[2]} : x ∈ L ↔ ‖x 0‖ ≤ 1 := by
  rw [L, AddSubgroup.mem_comap, Pi.evalAddMonoidHom_apply, Subring.mem_toAddSubgroup,
    PadicInt.mem_subring_iff]

theorem isOpen_L : IsOpen (L : Set (Fin 1 → ℚ_[2])) := by
  have : (L : Set (Fin 1 → ℚ_[2])) = (fun x ↦ x 0) ⁻¹' Metric.closedBall 0 1 := by
    ext x
    simp [mem_L]
  rw [this]
  exact (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage (continuous_apply 0)

/-- $`\mathbb{Z}_2` is closed under squaring. -/
private theorem norm_mul_self_le_one {z : ℚ_[2]} (h : ‖z‖ ≤ 1) : ‖z * z‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans h)

/-- $`\psi_2 \circ Q` is trivial on {name}`L`. -/
theorem ψ_Q_eq_one_of_mem_L {x : Fin 1 → ℚ_[2]} (hx : x ∈ L) : ψ (Q x) = 1 := by
  rw [Q_apply]
  have h := mem_L.mp hx
  exact ψ_apply_of_norm_le_one (norm_mul_self_le_one h)

/-- The dual lattice {name}`L'` of {name}`L` for $`\psi_2 \circ B_Q`. -/
abbrev L' : AddSubgroup (Fin 1 → ℚ_[2]) :=
  L.characterAnnihilator ψ (QuadraticMap.polarBilin Q)

/-- $`L' = \tfrac{1}{2}\mathbb{Z}_2`. -/
theorem mem_L' {x : Fin 1 → ℚ_[2]} : x ∈ L' ↔ ‖2 * x 0‖ ≤ 1 := by
  rw [AddSubgroup.mem_characterAnnihilator, ← forall_padicAddChar_mul_eq_one_iff]
  refine ⟨fun h t ht ↦ ?_, fun h u hu ↦ ?_⟩
  · have := h (fun _ ↦ -t) (mem_L.mpr (by rwa [norm_neg]))
    rwa [polarBilin_Q_apply, ψ, AddChar.inv_apply,
      show -(2 * (-t * x 0)) = t * (2 * x 0) by ring] at this
  · rw [polarBilin_Q_apply, ψ, AddChar.inv_apply,
      show -(2 * (u 0 * x 0)) = -u 0 * (2 * x 0) by ring]
    exact h _ (by rwa [norm_neg, ← mem_L])

/-- An element of $`\tfrac{1}{2}\mathbb{Z}_2` outside $`\mathbb{Z}_2` lies in
$`\tfrac{1}{2} + \mathbb{Z}_2`: the residue field of $`\mathbb{Z}_2` is $`\mathbb{F}_2`. -/
theorem norm_sub_half_le_one {y : ℚ_[2]} (h2 : ‖2 * y‖ ≤ 1) (hy : ¬‖y‖ ≤ 1) :
    ‖y - 1 / 2‖ ≤ 1 := by
  obtain ⟨n, hn, hw⟩ := PadicInt.exists_mem_range (⟨2 * y, h2⟩ : ℤ_[2])
  obtain ⟨z, hz⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp
    (PadicInt.mem_nonunits.mp (IsLocalRing.mem_maximalIdeal _ |>.mp hw))
  have hz' : 2 * y - n = 2 * (z : ℚ_[2]) := by
    have := congrArg ((↑) : ℤ_[2] → ℚ_[2]) hz
    push_cast at this
    exact this
  interval_cases n
  · refine absurd ?_ hy
    rw [show y = z by simpa using hz']
    exact z.norm_le_one
  · rw [show y - 1 / 2 = z by linear_combination hz' / 2]
    exact z.norm_le_one

/-- For $`x \in L' = \tfrac{1}{2}\mathbb{Z}_2` outside $`L = \mathbb{Z}_2`,
$`\psi_2(Q(x)) = \psi_2(\tfrac{1}{4}) = -i`. -/
theorem ψ_Q_eq_neg_I_of_mem_L'_of_notMem_L {x : Fin 1 → ℚ_[2]} (hx : x ∈ L') (hxL : x ∉ L) :
    (ψ (Q x) : ℂ) = -I := by
  have hz := norm_sub_half_le_one (mem_L'.mp hx) (mt mem_L.mpr hxL)
  set z := x 0 - 1 / 2
  have hQ : Q x = 1 / 4 + (z + z * z) := by
    rw [Q_apply]
    simp only [z]
    ring
  have hzz : ‖z + z * z‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hz (norm_mul_self_le_one hz))
  rw [hQ, AddChar.map_add_eq_mul, ψ_apply_of_norm_le_one hzz, mul_one, ψ_one_div_four]

/-- A class of $`L'/L` is zero exactly when its representative lies in {name}`L`. -/
theorem out_mem_L_iff (c : L' ⧸ L.addSubgroupOf L') :
    ((c.out : L') : Fin 1 → ℚ_[2]) ∈ L ↔ c = 0 := by
  conv_rhs => rw [← QuotientAddGroup.out_eq' c]
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

/-- The class of $`\tfrac{1}{2}` in $`L'/L`. -/
def halfClass : L' ⧸ L.addSubgroupOf L' :=
  QuotientAddGroup.mk ⟨fun _ ↦ 1 / 2, mem_L'.mpr (by norm_num)⟩

theorem halfClass_ne_zero : halfClass ≠ 0 := by
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)
  simp [halfClass, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, mem_L, h2]

/-- $`L'/L` has exactly the two classes $`0` and $`\tfrac{1}{2}`. -/
theorem eq_halfClass_of_ne_zero {c : L' ⧸ L.addSubgroupOf L'} (hc : c ≠ 0) : c = halfClass := by
  have hout : ((c.out : L') : Fin 1 → ℚ_[2]) ∉ L := mt (out_mem_L_iff c).mp hc
  have h := norm_sub_half_le_one (mem_L'.mp (c.out).property) (mt mem_L.mpr hout)
  rw [← QuotientAddGroup.out_eq' c, halfClass, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf,
    mem_L]
  simpa [neg_add_eq_sub, norm_sub_rev] using h

/-- *Check: the Weil index of $`x^2` over $`\mathbb{Q}_2`.* For
$`\psi_2(t) = \exp(-2\pi i \operatorname{frac}_2(t))` and the Borel σ-algebra on $`\mathbb{Q}_2`,
$`\gamma(x^2) = (1 - i)/\sqrt{2}`. -/
theorem weilIndex_sq {_ : MeasurableSpace ℚ_[2]} [BorelSpace ℚ_[2]] :
    ψ.weilIndex Q = (1 - I) / (Real.sqrt 2 : ℂ) := by
  classical
  have hf₀ : (ψ (Q (((0 : L' ⧸ L.addSubgroupOf L').out : L') : Fin 1 → ℚ_[2])) : ℂ) = 1 := by
    rw [ψ_Q_eq_one_of_mem_L ((out_mem_L_iff 0).mpr rfl), Circle.coe_one]
  have hf₁ : ∀ c : L' ⧸ L.addSubgroupOf L', c ≠ 0 →
      (ψ (Q ((c.out : L') : Fin 1 → ℚ_[2])) : ℂ) = -I := fun c hc ↦
    ψ_Q_eq_neg_I_of_mem_L'_of_notMem_L (c.out).property (mt (out_mem_L_iff c).mp hc)
  have hS : ∑ᶠ c : L' ⧸ L.addSubgroupOf L', (ψ (Q ((c.out : L') : Fin 1 → ℚ_[2])) : ℂ) =
      1 - I := by
    rw [finsum_eq_sum_of_support_subset (s := {0, halfClass}) _ fun c _ ↦ by
      by_cases hc : c = 0
      · simp [hc]
      · simp [eq_halfClass_of_ne_zero hc]]
    rw [Finset.sum_pair halfClass_ne_zero.symm, hf₀, hf₁ _ halfClass_ne_zero, sub_eq_add_neg]
  have hnorm : ‖(1 : ℂ) - I‖ = Real.sqrt 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
  rw [AddChar.weilIndex_eq_finsum_div_norm continuous_ψ ψ_ne_one
    nondegenerate_polarBilin_Q isOpen_L fun _ hx ↦ ψ_Q_eq_one_of_mem_L hx, hS, hnorm]

end TauCeti.WeilIndexDyadicExamples
