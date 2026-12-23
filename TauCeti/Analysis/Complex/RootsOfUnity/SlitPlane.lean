/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.RingTheory.RootsOfUnity.PowFiber
import scripts.DocRoles

set_option doc.verso true

/-!
# Preimages of the principal cut $`[1, \infty)` under $`z \mapsto z^m`

The principal domain $`\Omega = \mathbb{C} \setminus [1, \infty)` of functions with a branch cut
along $`[1, \infty)`—such as $`-\operatorname{Log}(1 - z)` and the principal polylogarithms—is
{lean}`{z : ℂ | 1 - z ∈ Complex.slitPlane}`. Under the $`m`-th power map $`z \mapsto z^m`
($`m \ge 1`), a point $`z` lands on the cut $`[1, \infty)` if and only if $`z^m = r` for some real
$`r \ge 1`; taking $`s = r^{1 / m} \ge 1`, the fibres of $`u \mapsto u^m`
({name}`TauCeti.pow_eq_pow_iff_exists_rootsOfUnity_smul`) show that this happens precisely when
$`\zeta \cdot z` lies on $`[1, \infty)` for some $`m`-th root of unity $`\zeta`.

Consequently, for $`m > 0`, {forward_lean}`1 - z ^ m ∈ Complex.slitPlane` is equivalent to requiring
{forward_lean}`1 - ζ * z ∈ Complex.slitPlane` for every $`m`-th root of unity $`\zeta`
(equivalently, for the $`m` rotates $`\zeta^j \cdot z` by a primitive $`m`-th root $`\zeta`, or
$`\exp (2 \cdot \pi \cdot I \cdot j / m) \cdot z` for $`j < m`). Thus the $`m`-ray star-slit domain
$`\Omega_m = \bigcap_{j < m} \zeta_j^{-1} \Omega` coincides with the pullback
$`(\cdot^m)^{-1}(\Omega)`.

## Main declarations

* {forward}`Complex.one_sub_pow_mem_slitPlane_iff`: for $`0 < m`,
  {forward_lean (ns := Complex)}`1 - z ^ m ∈ slitPlane` iff
  {forward_lean (ns := Complex)}`1 - ζ * z ∈ slitPlane` for all $`\zeta` with $`\zeta^m = 1`.
* {forward}`IsPrimitiveRoot.one_sub_pow_mem_slitPlane_iff`: primitive-root formulation over
  {forward_lean}`j ∈ Finset.range m`.
* {forward}`Complex.one_sub_pow_mem_slitPlane_iff_forall_exp`,
  {forward}`Complex.setOf_forall_one_sub_exp_mul_mem_slitPlane`: standard exponential-root
  formulation over {forward_lean}`j ∈ Finset.range m` and identification of the $`m`-ray domain with
  {forward_lean (ns := Complex)}`{z | 1 - z ^ m ∈ slitPlane}`.
-/

public section

namespace Complex

open scoped ComplexOrder in
/-- For $`0 < m`, $`1 - z^m` lies in the slit plane if and only if $`1 - \zeta \cdot z` lies in the
slit plane for every {lean}`m`-th root of unity $`\zeta`. Geometrically, the preimage of
$`[1, \infty)` under $`z \mapsto z^m` is the union of the {lean}`m` rays
$`\zeta^{-1} \cdot [1, \infty)`. -/
theorem one_sub_pow_mem_slitPlane_iff {m : ℕ} (hm : 0 < m) {z : ℂ} :
    1 - z ^ m ∈ slitPlane ↔ ∀ ζ : ℂ, ζ ^ m = 1 → 1 - ζ * z ∈ slitPlane := by
  simp_rw [mem_slitPlane_iff_not_le_zero, sub_nonpos]
  refine ⟨fun hz ζ hζ hle => hz (by simpa [mul_pow, hζ] using one_le_pow₀ (n := m) hle),
    fun hz hle => ?_⟩
  have h1 : ((1 : ℝ) : ℂ) ≤ z ^ m := by simpa using hle
  have hzm_eq : z ^ m = ((z ^ m).re : ℂ) := eq_re_of_ofReal_le h1
  have hzm_re : 1 ≤ (z ^ m).re := real_le_real.mp (hzm_eq ▸ h1)
  let s : ℝ := (z ^ m).re ^ (m⁻¹ : ℝ)
  have hs_ge : 1 ≤ s := Real.one_le_rpow hzm_re (by positivity)
  have hzm_pow : z ^ m = (s : ℂ) ^ m := by
    rw [hzm_eq, ← ofReal_pow, Real.rpow_inv_natCast_pow (zero_le_one.trans hzm_re) hm.ne']
  obtain ⟨ζ, hζz⟩ := (TauCeti.pow_eq_pow_iff_exists_rootsOfUnity_smul hm.ne').mp hzm_pow
  rw [rootsOfUnity.smul_eq_mul] at hζz
  exact hz _ ((mem_rootsOfUnity' m _).mp ζ.property) (hζz ▸ by exact_mod_cast hs_ge)

/-- If $`1 - \zeta \cdot z` lies in the slit plane for every {lean}`m`-th root of unity $`\zeta`
($`0 < m`), then $`1 - z^m` lies in the slit plane. -/
theorem one_sub_pow_mem_slitPlane {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : ∀ ζ : ℂ, ζ ^ m = 1 → 1 - ζ * z ∈ slitPlane) : 1 - z ^ m ∈ slitPlane :=
  (one_sub_pow_mem_slitPlane_iff hm).mpr hz

end Complex

namespace IsPrimitiveRoot

/-- For a primitive {lean}`m`-th root of unity {lean}`ζ` ($`0 < m`), $`1 - z^m` lies in the slit
plane iff all {lean}`m` rotates $`1 - \zeta^j \cdot z` ($`j < m`) lie in the slit plane. -/
theorem one_sub_pow_mem_slitPlane_iff {m : ℕ} {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) :
    1 - z ^ m ∈ Complex.slitPlane ↔
      ∀ j ∈ Finset.range m, 1 - ζ ^ j * z ∈ Complex.slitPlane := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [Complex.one_sub_pow_mem_slitPlane_iff hm]
  refine ⟨fun h j _ => h (ζ ^ j) (by rw [pow_right_comm, hζ.pow_eq_one, one_pow]),
    fun h ξ hξ => ?_⟩
  obtain ⟨j, hj, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  exact h j (Finset.mem_range.mpr hj)

/-- If all {lean}`m` rotates $`1 - \zeta^j \cdot z` ($`j < m`) by a primitive {lean}`m`-th root of
unity lie in the slit plane ($`0 < m`), then $`1 - z^m` lies in the slit plane. -/
theorem one_sub_pow_mem_slitPlane {m : ℕ} {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m)
    (hz : ∀ j ∈ Finset.range m, 1 - ζ ^ j * z ∈ Complex.slitPlane) :
    1 - z ^ m ∈ Complex.slitPlane :=
  (hζ.one_sub_pow_mem_slitPlane_iff hm).mpr hz

end IsPrimitiveRoot

namespace Complex

/-- For $`0 < m`, $`1 - z^m` lies in the slit plane iff
$`1 - \exp (2 \cdot \pi \cdot I \cdot j / m) \cdot z` lies in the slit plane for every $`j < m`. -/
theorem one_sub_pow_mem_slitPlane_iff_forall_exp {m : ℕ} (hm : 0 < m) {z : ℂ} :
    1 - z ^ m ∈ slitPlane ↔
      ∀ j ∈ Finset.range m, 1 - exp (2 * Real.pi * I * j / m) * z ∈ slitPlane := by
  rw [(isPrimitiveRoot_exp m hm.ne').one_sub_pow_mem_slitPlane_iff hm]
  refine forall₂_congr fun j _ => ?_
  have hexp : exp (2 * Real.pi * I / m) ^ j = exp (2 * Real.pi * I * j / m) := by
    rw [← exp_natCast_mul]
    congr 1
    ring
  rw [hexp]

/-- If $`1 - \exp (2 \cdot \pi \cdot I \cdot j / m) \cdot z` lies in the slit plane for every
$`j < m` ($`0 < m`), then $`1 - z^m` lies in the slit plane. -/
theorem one_sub_pow_mem_slitPlane_of_forall_exp {m : ℕ} (hm : 0 < m) {z : ℂ}
    (hz : ∀ j ∈ Finset.range m, 1 - exp (2 * Real.pi * I * j / m) * z ∈ slitPlane) :
    1 - z ^ m ∈ slitPlane :=
  (one_sub_pow_mem_slitPlane_iff_forall_exp hm).mpr hz

/-- For $`0 < m`, the {lean}`m`-ray star-slit domain cut out by the rotates
$`\exp (2 \cdot \pi \cdot I \cdot j / m) \cdot z` coincides with the pullback
{lean}`{z : ℂ | 1 - z ^ m ∈ slitPlane}`. -/
theorem setOf_forall_one_sub_exp_mul_mem_slitPlane {m : ℕ} (hm : 0 < m) :
    {z : ℂ | ∀ j ∈ Finset.range m, 1 - exp (2 * Real.pi * I * j / m) * z ∈ slitPlane} =
      {z : ℂ | 1 - z ^ m ∈ slitPlane} :=
  Set.ext fun _ => (one_sub_pow_mem_slitPlane_iff_forall_exp hm).symm

end Complex

-- At `m = 0` the positivity assumption `0 < m` cannot be dropped: `1 - 0 ^ 0 = 0 ∉ slitPlane`.
example : ¬ (1 - (0 : ℂ) ^ 0 ∈ Complex.slitPlane ↔
    ∀ ζ : ℂ, ζ ^ 0 = 1 → 1 - ζ * 0 ∈ Complex.slitPlane) := by
  simp [Complex.one_mem_slitPlane, Complex.zero_notMem_slitPlane]
