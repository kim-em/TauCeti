/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
public import TauCeti.Algebra.Module.ZLattice.Complex
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Series
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Covolume
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Legendre relation for the quasi-periods of $`\zeta`

For a pair of periods $`(\omega_1, \omega_2)` with lattice $`\Lambda`, the quasi-periods
$`\eta(l) = \zeta(z + l) - \zeta(z)` of the Weierstrass $`\zeta` function satisfy *Legendre's
relation*

  $`\eta(\omega_1) \omega_2 - \eta(\omega_2) \omega_1 = 2\pi i` when
  $`\operatorname{Im}(\omega_2 / \omega_1) > 0`,

and $`-2\pi i` for the opposite orientation ({forward}`PeriodPair.quasiPeriod_legendre`,
{forward}`PeriodPair.quasiPeriod_legendre_of_im_neg`). It is the input that turns the
quasi-periodicity of the Weierstrass $`\sigma` function into the explicit value $`e^{-2\pi i / N}`
of the Weil pairing on the $`N`-torsion of $`\mathbb{C} / \Lambda`.

For the lattice $`\mathbb{Z} z + \mathbb{Z}` of a point $`z` of the upper half-plane, the
quasi-period of $`1` is the Eisenstein series $`G_2(z) = \sum_m \sum_n (m z + n)^{-2}`
({forward}`UpperHalfPlane.quasiPeriod_ω₂_periodPair`): in the expansion of
$`\zeta(x; \mathbb{Z} z + \mathbb{Z})` along the rows of the lattice,
$`\zeta(x) = \sum_m \left(\pi \cot(\pi (x - m z)) + \pi \cot(\pi m z) + x \sum_n (m z + n)^{-2}\right)`,
translating $`x` by $`1` leaves the $`\pi`-periodic cotangents unchanged. Under $`z \mapsto -1 / z`
the lattice is rescaled by $`z^{-1}` and the quasi-periods by $`z`, which carries the
quasi-modularity $`G_2(-1 / z) = z^2 G_2(z) - 2\pi i z` of Mathlib's
{name}`EisensteinSeries.G2_S_transform` to the relation $`\eta(z) = z \eta(1) - 2\pi i`
({forward}`UpperHalfPlane.quasiPeriod_ω₁_periodPair`). Every lattice is a rescaling of some
$`\mathbb{Z} \tau + \mathbb{Z}`, and rescaling multiplies $`\omega_1`, $`\omega_2` by $`c` and
$`\eta` by $`c^{-1}`, which gives the general relation.

Legendre's relation also determines the unique complex-linear correction $`s_2` for which
$`\eta(l) - s_2 l = (\pi/A) \overline{l}`, where $`A` is the Lebesgue covolume of the lattice. The
coefficient {forward}`PeriodPair.sigmaCorrection` depends only on the lattice. It supplies the
quadratic exponential correction used to construct the reduced sigma function in
{module -checked}`TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.ReducedSigma`, without
requiring the sigma product here.

## Main results

* {forward}`UpperHalfPlane.hasSum_quasiPeriod_ω₂_periodPair`:
  $`\eta(1; \mathbb{Z} z + \mathbb{Z}) = \sum_m \sum_n (m z + n)^{-2}`, absolutely convergent in
  $`m`.
* {forward}`UpperHalfPlane.quasiPeriod_ω₂_periodPair`:
  $`\eta(1; \mathbb{Z} z + \mathbb{Z}) = G_2(z)`.
* {forward}`UpperHalfPlane.quasiPeriod_ω₁_periodPair`:
  $`\eta(z; \mathbb{Z} z + \mathbb{Z}) = z \eta(1; \mathbb{Z} z + \mathbb{Z}) - 2\pi i`.
* {forward}`PeriodPair.quasiPeriod_legendre_covolume`: the orientation-free relation using the
  lattice's Lebesgue covolume.
* {forward}`PeriodPair.quasiPeriod_legendre`:
  $`\eta(\omega_1) \omega_2 - \eta(\omega_2) \omega_1 = 2\pi i` when
  $`\operatorname{Im}(\omega_2 / \omega_1) > 0`.
* {forward}`PeriodPair.quasiPeriod_legendre_of_im_neg`:
  $`\eta(\omega_1) \omega_2 - \eta(\omega_2) \omega_1 = -2\pi i` when
  $`\operatorname{Im}(\omega_2 / \omega_1) < 0`.
* {forward}`PeriodPair.quasiPeriod_mul_sub_quasiPeriod_mul`: the Legendre form
  $`\eta(l) m - \eta(m) l` is $`a d - b c` times the Legendre determinant, and
  {forward}`PeriodPair.exp_quasiPeriod_mul_sub_quasiPeriod_mul`: its exponential is $`1`.
* {forward}`PeriodPair.sigmaCorrection`: the complex-linear coefficient $`s_2` of the quasi-period
  map.
* {forward}`PeriodPair.quasiPeriod_sub_sigmaCorrection_mul`:
  $`\eta(l) - s_2 l = (\pi/A) \overline{l}`.
* {forward}`PeriodPair.weierstrassZeta_eq_of_two_mul_mem`:
  $`\zeta(t) = s_2 t + (\pi/A) \overline{t}` when $`2 t \in \Lambda`.
* {forward}`PeriodPair.eq_sigmaCorrection_iff`: uniqueness of the correction coefficient.
* {forward}`PeriodPair.sigmaCorrection_eq_of_lattice_eq`: independence from the lattice generators.
* {forward}`PeriodPair.sigmaCorrection_smul`: $`s_2(c \cdot \Lambda) = c^{-2} s_2(\Lambda)` for
  $`c \in \mathbb{C}^x`.

## References

* _NIST Digital Library of Mathematical Functions_, §23.2, (23.2.14); its generators are the
  half-periods, so its $`\eta` is half of the quasi-period here.
* N. Koblitz, _Introduction to elliptic curves and modular forms_, §III.2, which identifies
  $`\eta(1)` with $`G_2` and derives the relation from the quasi-modularity of $`G_2`, as here.
-/

public section

noncomputable section

open Complex PeriodPair
open scoped Real UpperHalfPlane

namespace UpperHalfPlane

open TauCeti.UpperHalfPlane

variable (z : ℍ)

/-- *The quasi-period of $`1` in $`\mathbb{Z} z + \mathbb{Z}` as a sum over rows*:
$`\eta(1; \mathbb{Z} z + \mathbb{Z}) = \sum_m \sum_n (m z + n)^{-2}`, the outer sum over
$`m \in \mathbb{Z}` converging absolutely.
-/
theorem hasSum_quasiPeriod_ω₂_periodPair :
    HasSum (fun m : ℤ ↦ rowSum (m * z))
      (z.periodPair.quasiPeriod ⟨_, z.periodPair.ω₂_mem_lattice⟩) := by
  have hx := z.periodPair.ω₁_div_two_notMem_lattice
  have hx₁ : z.periodPair.ω₁ / 2 + z.periodPair.ω₂ ∉ z.periodPair.lattice := fun h ↦
    hx (by simpa using sub_mem h z.periodPair.ω₂_mem_lattice)
  have h := (hasSum_weierstrassZeta_periodPair_rows z hx₁).sub
    (hasSum_weierstrassZeta_periodPair_rows z hx)
  rw [weierstrassZeta_add_coe z.periodPair _ ⟨_, z.periodPair.ω₂_mem_lattice⟩,
    add_sub_cancel_left] at h
  refine h.congr_fun fun m ↦ ?_
  rw [periodPair_ω₂, show (π : ℂ) * (z.periodPair.ω₁ / 2 + 1 - m * z) =
    π * (z.periodPair.ω₁ / 2 - m * z) + π by ring, cot_add_pi]
  ring

/-- *The quasi-period of $`1` in $`\mathbb{Z} z + \mathbb{Z}` is the Eisenstein series $`G_2(z)`* of
Mathlib's {name}`EisensteinSeries.G2`. -/
theorem quasiPeriod_ω₂_periodPair :
    z.periodPair.quasiPeriod ⟨_, z.periodPair.ω₂_mem_lattice⟩ = EisensteinSeries.G2 z := by
  have h : HasSum (EisensteinSeries.e2Summand · z)
      (z.periodPair.quasiPeriod ⟨_, z.periodPair.ω₂_mem_lattice⟩) :=
    (hasSum_quasiPeriod_ω₂_periodPair z).congr_fun fun m ↦ by
      simp [EisensteinSeries.e2Summand, EisensteinSeries.eisSummand, rowSum_def, one_div]
  rw [EisensteinSeries.G2, tsum_eq_of_summable_unconditional h.summable, h.tsum_eq]

/-- *The Legendre relation for $`\mathbb{Z} z + \mathbb{Z}`*:
$`\eta(z; \mathbb{Z} z + \mathbb{Z}) = z \eta(1; \mathbb{Z} z + \mathbb{Z}) - 2\pi i`. -/
theorem quasiPeriod_ω₁_periodPair :
    z.periodPair.quasiPeriod ⟨_, z.periodPair.ω₁_mem_lattice⟩ =
      z * z.periodPair.quasiPeriod ⟨_, z.periodPair.ω₂_mem_lattice⟩ - 2 * π * Complex.I := by
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  -- `z ↦ -1 / z` carries `ℤ z + ℤ` to `z⁻¹ (ℤ z + ℤ)`, sending the period `z` to `1`
  have h := quasiPeriod_periodPair_smul ModularGroup.S z ⟨_, z.periodPair.ω₁_mem_lattice⟩
  have e : (⟨z.periodPair.ω₁ / denom ModularGroup.S z,
      (div_denom_mem_lattice_periodPair_smul_iff _ z _).mpr z.periodPair.ω₁_mem_lattice⟩ :
        (ModularGroup.S • z).periodPair.lattice) =
      ⟨_, (ModularGroup.S • z).periodPair.ω₂_mem_lattice⟩ :=
    Subtype.ext (by simp [hz])
  rw [e, quasiPeriod_ω₂_periodPair, ModularGroup.denom_S] at h
  have hG := EisensteinSeries.G2_S_transform z
  rw [quasiPeriod_ω₂_periodPair]
  apply mul_left_cancel₀ hz
  field_simp at hG
  linear_combination -h - hG

end UpperHalfPlane

namespace PeriodPair

/-- The Legendre determinant $`\eta(\omega_1) \omega_2 - \eta(\omega_2) \omega_1` is unchanged by
rescaling the periods. -/
private theorem quasiPeriod_legendre_smul (L : PeriodPair) (c : ℂˣ) :
    (c • L).quasiPeriod ⟨_, (c • L).ω₁_mem_lattice⟩ * (c • L).ω₂ -
        (c • L).quasiPeriod ⟨_, (c • L).ω₂_mem_lattice⟩ * (c • L).ω₁ =
      L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ * L.ω₂ - L.quasiPeriod ⟨_, L.ω₂_mem_lattice⟩ * L.ω₁ := by
  have h₁ : (⟨_, (c • L).ω₁_mem_lattice⟩ : (c • L).lattice) =
      L.latticeSMulEquiv c ⟨_, L.ω₁_mem_lattice⟩ := Subtype.ext (by simp)
  have h₂ : (⟨_, (c • L).ω₂_mem_lattice⟩ : (c • L).lattice) =
      L.latticeSMulEquiv c ⟨_, L.ω₂_mem_lattice⟩ := Subtype.ext (by simp)
  rw [h₁, h₂, quasiPeriod_smul, quasiPeriod_smul, smul_ω₁, smul_ω₂]
  field_simp

/-- *Legendre's relation*, negative orientation: if $`\operatorname{Im}(\omega_2 / \omega_1) < 0`,
then $`\eta(\omega_1) \omega_2 - \eta(\omega_2) \omega_1 = -2\pi i`. -/
theorem quasiPeriod_legendre_of_im_neg (L : PeriodPair) (h : (L.ω₂ / L.ω₁).im < 0) :
    L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ * L.ω₂ - L.quasiPeriod ⟨_, L.ω₂_mem_lattice⟩ * L.ω₁ =
      -(2 * π * I) := by
  have h' : 0 < (L.ω₁ / L.ω₂).im := by
    rw [← inv_div, inv_im]
    exact div_pos (neg_pos.mpr h) (normSq_pos.mpr (div_ne_zero L.ω₂_ne_zero L.ω₁_ne_zero))
  have hL : L = Units.mk0 L.ω₂ L.ω₂_ne_zero • (⟨_, h'⟩ : ℍ).periodPair := by
    ext
    · simp [mul_div_cancel₀ _ L.ω₂_ne_zero]
    · simp
  rw [hL, quasiPeriod_legendre_smul, UpperHalfPlane.quasiPeriod_ω₁_periodPair]
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
  ring

/-- *Legendre's relation*: if $`\operatorname{Im}(\omega_2 / \omega_1) > 0`, then
$`\eta(\omega_1) \omega_2 - \eta(\omega_2) \omega_1 = 2\pi i`. -/
theorem quasiPeriod_legendre (L : PeriodPair) (h : 0 < (L.ω₂ / L.ω₁).im) :
    L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ * L.ω₂ - L.quasiPeriod ⟨_, L.ω₂_mem_lattice⟩ * L.ω₁ =
      2 * π * I := by
  -- `L' = (ω₂, ω₁)` has the same lattice as `L` and the opposite orientation
  set L' := Units.mk0 L.ω₁ L.ω₁_ne_zero • (⟨_, h⟩ : ℍ).periodPair
  have hω₁ : L'.ω₁ = L.ω₂ := by simp [L', mul_div_cancel₀ _ L.ω₁_ne_zero]
  have hω₂ : L'.ω₂ = L.ω₁ := by simp [L']
  have hlat : L.lattice = L'.lattice := by
    simp only [lattice, hω₁, hω₂, Set.pair_comm]
  have h' : (L'.ω₂ / L'.ω₁).im < 0 := by
    rw [hω₁, hω₂, ← inv_div, inv_im]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos h)
      (normSq_pos.mpr (div_ne_zero L.ω₂_ne_zero L.ω₁_ne_zero))
  have key := L'.quasiPeriod_legendre_of_im_neg h'
  rw [quasiPeriod_eq_of_lattice_eq hlat ⟨_, L.ω₁_mem_lattice⟩,
    quasiPeriod_eq_of_lattice_eq hlat ⟨_, L.ω₂_mem_lattice⟩]
  have e₁ : (⟨L.ω₁, hlat ▸ L.ω₁_mem_lattice⟩ : L'.lattice) = ⟨_, L'.ω₂_mem_lattice⟩ :=
    Subtype.ext hω₂.symm
  have e₂ : (⟨L.ω₂, hlat ▸ L.ω₂_mem_lattice⟩ : L'.lattice) = ⟨_, L'.ω₁_mem_lattice⟩ :=
    Subtype.ext hω₁.symm
  rw [e₁, e₂, ← hω₁, ← hω₂]
  linear_combination -key

/-- *The Legendre form in coordinates*: if $`l = a \omega_1 + b \omega_2` and
$`m = c \omega_1 + d \omega_2`, then
$`\eta(l) m - \eta(m) l = (a d - b c) (\eta(\omega_1) \omega_2 - \eta(\omega_2) \omega_1)`. -/
theorem quasiPeriod_mul_sub_quasiPeriod_mul (L : PeriodPair) (l m : L.lattice) {a b c d : ℤ}
    (hl : a * L.ω₁ + b * L.ω₂ = l) (hm : c * L.ω₁ + d * L.ω₂ = m) :
    L.quasiPeriod l * m - L.quasiPeriod m * l =
      (a * d - b * c) * (L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ * L.ω₂ -
        L.quasiPeriod ⟨_, L.ω₂_mem_lattice⟩ * L.ω₁) := by
  rw [L.quasiPeriod_eq_intCast_mul_add l hl, L.quasiPeriod_eq_intCast_mul_add m hm, ← hl, ← hm]
  ring

/-- *The Legendre form takes values in $`2\pi i \mathbb{Z}`*: $`\exp(\eta(l) m - \eta(m) l) = 1` for
all $`l, m \in \Lambda`. -/
theorem exp_quasiPeriod_mul_sub_quasiPeriod_mul (L : PeriodPair) (l m : L.lattice) :
    cexp (L.quasiPeriod l * m - L.quasiPeriod m * l) = 1 := by
  obtain ⟨a, b, hl⟩ := mem_lattice.mp l.property
  obtain ⟨c, d, hm⟩ := mem_lattice.mp m.property
  rw [L.quasiPeriod_mul_sub_quasiPeriod_mul l m hl hm, exp_eq_one_iff]
  rcases L.im_ω₂_div_ω₁_ne_zero.lt_or_gt with h | h
  · exact ⟨-(a * d - b * c), by rw [L.quasiPeriod_legendre_of_im_neg h]; push_cast; ring⟩
  · exact ⟨a * d - b * c, by rw [L.quasiPeriod_legendre h]; push_cast; ring⟩

open scoped ComplexConjugate

/-- The orientation-free Legendre relation, with the area expressed as Lebesgue covolume. -/
theorem quasiPeriod_legendre_covolume (L : PeriodPair) :
    L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ * L.ω₂ -
        L.quasiPeriod ⟨_, L.ω₂_mem_lattice⟩ * L.ω₁ =
      (Real.pi / ZLattice.covolume L.lattice : ℝ) *
        (conj L.ω₁ * L.ω₂ - conj L.ω₂ * L.ω₁) := by
  have hδ : (conj L.ω₁ * L.ω₂).im ≠ 0 := by
    have := ZLattice.covolume_pos L.lattice MeasureTheory.volume
    rw [L.covolume_lattice] at this
    exact abs_pos.mp this
  have hdiv : (L.ω₂ / L.ω₁).im = (conj L.ω₁ * L.ω₂).im / normSq L.ω₁ := by
    simpa [mul_comm] using Complex.div_im_eq_im_mul_conj_div_normSq L.ω₂ L.ω₁
  have hdiff : conj L.ω₁ * L.ω₂ - conj L.ω₂ * L.ω₁ =
      2 * ((conj L.ω₁ * L.ω₂).im : ℂ) * I := by
    simpa [map_mul, mul_comm] using Complex.sub_conj (conj L.ω₁ * L.ω₂)
  have hnorm := normSq_pos.mpr L.ω₁_ne_zero
  have hδc : ((conj L.ω₁ * L.ω₂).im : ℂ) ≠ 0 := by exact_mod_cast hδ
  rcases hδ.lt_or_gt with hδ | hδ
  · rw [L.quasiPeriod_legendre_of_im_neg (hdiv ▸ div_neg_of_neg_of_pos hδ hnorm),
      L.covolume_lattice, abs_of_neg hδ, hdiff]
    push_cast
    field_simp [hδc]
  · rw [L.quasiPeriod_legendre (hdiv ▸ div_pos hδ hnorm), L.covolume_lattice, abs_of_pos hδ]
    rw [hdiff]
    push_cast
    field_simp [hδc]

variable (L : PeriodPair)

/-- The complex-linear correction to the quasi-period map of a lattice. Subtracting $`s_2 l`
from $`\eta(l)` leaves $`\pi \overline{l} / \operatorname{area}(\mathbb{C}/\Lambda)`. -/
def sigmaCorrection : ℂ :=
  (L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ -
    (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj L.ω₁) / L.ω₁

/-- The formula for the complex-linear sigma correction in a pair of periods. -/
theorem sigmaCorrection_def :
    L.sigmaCorrection = (L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ -
      (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj L.ω₁) / L.ω₁ := (rfl)

/-- The corrected quasi-period map is conjugate-linear, with coefficient
$`\pi / \operatorname{area}(\mathbb{C}/\Lambda)`. -/
theorem quasiPeriod_sub_sigmaCorrection_mul (l : L.lattice) :
    L.quasiPeriod l - L.sigmaCorrection * l =
      (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj (l : ℂ) := by
  have h₁ : L.quasiPeriod ⟨_, L.ω₁_mem_lattice⟩ - L.sigmaCorrection * L.ω₁ =
      (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj L.ω₁ := by
    rw [sigmaCorrection_def, div_mul_cancel₀ _ L.ω₁_ne_zero]
    ring
  have h₂ : L.quasiPeriod ⟨_, L.ω₂_mem_lattice⟩ - L.sigmaCorrection * L.ω₂ =
      (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj L.ω₂ := by
    apply mul_right_cancel₀ L.ω₁_ne_zero
    linear_combination L.ω₂ * h₁ - L.quasiPeriod_legendre_covolume
  obtain ⟨m, n, h⟩ := mem_lattice.mp l.property
  rw [L.quasiPeriod_eq_intCast_mul_add l h, ← h, map_add, map_mul, map_mul]
  simp only [map_intCast]
  linear_combination (m : ℂ) * h₁ + (n : ℂ) * h₂

/-- *$`\zeta(t) = s_2 t + (\pi / A) \overline{t}` at a half-period.* For $`2 t \in \Lambda`, where
$`A` is the area of $`\mathbb{C} / \Lambda`. -/
theorem weierstrassZeta_eq_of_two_mul_mem {t : ℂ} (h2t : 2 * t ∈ L.lattice) :
    L.weierstrassZeta t = L.sigmaCorrection * t +
      (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj t := by
  -- `ζ (t) = η (2 t) / 2` by `quasiPeriod_eq_two_mul_weierstrassZeta`
  have h := L.quasiPeriod_sub_sigmaCorrection_mul ⟨2 * t, h2t⟩
  rw [L.quasiPeriod_eq_two_mul_weierstrassZeta, mul_div_cancel_left₀ _ two_ne_zero] at h
  simp only [map_mul, map_ofNat] at h
  linear_combination h / 2

/-- The sigma correction is the unique coefficient making the corrected quasi-period map
conjugate-linear with coefficient $`\pi / \operatorname{area}(\mathbb{C}/\Lambda)`. -/
theorem eq_sigmaCorrection_iff (c : ℂ) :
    c = L.sigmaCorrection ↔ ∀ l : L.lattice,
      L.quasiPeriod l - c * l =
        (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj (l : ℂ) := by
  constructor
  · rintro rfl
    exact L.quasiPeriod_sub_sigmaCorrection_mul
  · intro h
    have h₁ := h ⟨_, L.ω₁_mem_lattice⟩
    have h₂ := L.quasiPeriod_sub_sigmaCorrection_mul ⟨_, L.ω₁_mem_lattice⟩
    apply mul_right_cancel₀ L.ω₁_ne_zero
    linear_combination h₂ - h₁

/-- The sigma correction is independent of the generators of the lattice. -/
theorem sigmaCorrection_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    L.sigmaCorrection = L'.sigmaCorrection := by
  apply Eq.symm
  refine (L.eq_sigmaCorrection_iff _).mpr fun l ↦ ?_
  rw [quasiPeriod_eq_of_lattice_eq h l]
  simpa only [h] using L'.quasiPeriod_sub_sigmaCorrection_mul ⟨l, h ▸ l.property⟩

/-- Rescaling the lattice by $`c \in \mathbb{C}^x` scales the sigma correction by $`c^{-2}`. -/
@[simp]
theorem sigmaCorrection_smul (c : ℂˣ) :
    (c • L).sigmaCorrection = (c : ℂ)⁻¹ ^ 2 * L.sigmaCorrection := by
  apply Eq.symm
  refine ((c • L).eq_sigmaCorrection_iff _).mpr fun l ↦ ?_
  set l' := (L.latticeSMulEquiv c).symm l
  have hl : l = L.latticeSMulEquiv c l' := ((L.latticeSMulEquiv c).apply_symm_apply l).symm
  have hcov_pos : (ZLattice.covolume L.lattice MeasureTheory.volume : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ZLattice.covolume_pos L.lattice MeasureTheory.volume).ne'
  have hc : (c : ℂ) ≠ 0 := c.ne_zero
  have hconj : conj (c : ℂ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hc
  rw [hl, quasiPeriod_smul, coe_latticeSMulEquiv, map_mul, covolume_lattice_smul]
  have hL := L.quasiPeriod_sub_sigmaCorrection_mul l'
  push_cast at hL ⊢
  rw [← Complex.mul_conj']
  field_simp [hc, hconj, hcov_pos] at hL ⊢
  linear_combination hL

end PeriodPair
