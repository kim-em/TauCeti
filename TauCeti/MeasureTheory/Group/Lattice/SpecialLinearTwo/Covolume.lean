/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Lattice.SpecialLinearTwo.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The covolume of $`\operatorname{SL}(2, \mathbb{Z})` in $`\operatorname{SL}(2, \mathbb{R})`

Normalize the Haar measure of $`\operatorname{SL}(2, \mathbb{R})` as in
{name}`Matrix.SpecialLinearGroup.instMeasureSpaceSL2R`: the orbit map $`g \mapsto g \cdot i` pushes
it forward to the hyperbolic area $`dx dy / y^2` of $`\mathbb{H}`, and the stabilizer $`K` of $`i`
has mass one. In this normalization $`\operatorname{SL}(2, \mathbb{Z})` has covolume $`\pi / 6`,
half the area $`\pi / 3` of the modular fundamental domain $`\mathcal{D}^o`: the central element
$`-1 \in \operatorname{SL}(2, \mathbb{Z})` acts trivially on $`\mathbb{H}` but freely on
$`\operatorname{SL}(2, \mathbb{R})`.

The proof counts. Let $`D` be a fundamental domain for $`\operatorname{SL}(2, \mathbb{Z})` acting on
$`\operatorname{SL}(2, \mathbb{R})` by left multiplication, and $`A` the preimage of
$`\mathcal{D}^o` under the orbit map, of measure $`\pi / 3`. Unfolding over $`D`,
$`\mu(A) = \int_D \#\{\gamma : \gamma^{-1} g \cdot i \in \mathcal{D}^o\} \, dg`. For almost every
$`g` the orbit of $`g \cdot i` meets $`\mathcal{D}^o`, and then exactly two elements $`\gamma`
qualify, $`\gamma_0` and $`-\gamma_0` ({name}`ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo`).
So $`\mu(A) = 2 \mu(D)`.

## Main results

* {forward}`Matrix.SpecialLinearGroup.two_mul_volume_of_isFundamentalDomain`: every fundamental
  domain $`D` of the left action of $`\operatorname{SL}(2, \mathbb{Z})` on
  $`\operatorname{SL}(2, \mathbb{R})` has $`2 \mu(D) = \pi / 3`.
* {forward}`Matrix.SpecialLinearGroup.covolume_range_map_intCast`: the covolume of the left action
  is $`\pi / 6`.
* {forward}`Matrix.SpecialLinearGroup.covolume_op_range_map_intCast`: so is the covolume of the
  right action $`g \mapsto g \gamma`, the covolume of the lattice
  $`\operatorname{SL}(2, \mathbb{Z})` ({name}`Subgroup.IsLattice`).

## References

* Frederick M. Goodman, Pierre de la Harpe, Vaughan F. R. Jones, *Coxeter Graphs and Towers of
  Algebras*, Springer, 1989, §3.3.
-/

public section

open MeasureTheory Measure Set UpperHalfPlane
open _root_.UpperHalfPlane (I)
open scoped MatrixGroups ENNReal Pointwise Real

namespace Matrix.SpecialLinearGroup

/-- *Two elements bring a point into $`\mathcal{D}^o`.* If $`\gamma_0 \cdot w \in \mathcal{D}^o`,
then exactly two elements $`\gamma` of the image of $`\operatorname{SL}(2, \mathbb{Z})` in
$`\operatorname{SL}(2, \mathbb{R})` have $`\gamma^{-1} \cdot w \in \mathcal{D}^o`, namely
$`\gamma_0^{-1}` and $`-\gamma_0^{-1}`. -/
private theorem tsum_indicator_eq_two {w : ℍ} {γ₀ : SL(2, ℤ)} (h : γ₀ • w ∈ ModularGroup.fdo) :
    ∑' γ : (map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range,
      (ModularGroup.fdo : Set ℍ).indicator (1 : ℍ → ℝ≥0∞) ((γ : SL(2, ℝ))⁻¹ • w) = 2 := by
  classical
  set ι := (map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ))
  have hsmul (δ : SL(2, ℤ)) (z : ℍ) : (ι δ)⁻¹ • z = δ⁻¹ • z := by simp [ι, ← map_inv]
  set a : ι.range := ⟨ι γ₀⁻¹, γ₀⁻¹, rfl⟩
  set b : ι.range := ⟨ι (-γ₀⁻¹), -γ₀⁻¹, rfl⟩
  have hab : a ≠ b := by
    intro hab
    have h1 : γ₀⁻¹ = -γ₀⁻¹ := map_intCast_injective (R := ℝ) (congrArg Subtype.val hab)
    have h2 : (1 : SL(2, ℤ)) = -1 := by simpa using congrArg (γ₀ * ·) h1
    have h3 := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h2
    norm_num at h3
  have hga : (ModularGroup.fdo : Set ℍ).indicator (1 : ℍ → ℝ≥0∞) ((a : SL(2, ℝ))⁻¹ • w) = 1 :=
    indicator_of_mem (by simpa [a, hsmul] using h) _
  have hgb : (ModularGroup.fdo : Set ℍ).indicator (1 : ℍ → ℝ≥0∞) ((b : SL(2, ℝ))⁻¹ • w) = 1 :=
    indicator_of_mem (by simpa [b, hsmul, ModularGroup.SL_neg_smul] using h) _
  rw [tsum_eq_sum (s := {a, b}) fun γ hγ ↦ ?_, Finset.sum_pair hab, hga, hgb, one_add_one_eq_two]
  refine indicator_of_notMem (fun hδ ↦ ?_) _
  obtain ⟨_, δ, rfl⟩ := γ
  rw [hsmul] at hδ
  have hδ' : (δ⁻¹ * γ₀⁻¹) • (γ₀ • w) ∈ ModularGroup.fdo := by
    rwa [mul_smul, inv_smul_smul]
  -- so `δ⁻¹ γ₀⁻¹ = ±1`, that is `δ = γ₀⁻¹` or `δ = -γ₀⁻¹`
  have hδ'' : δ = γ₀⁻¹ ∨ δ = -γ₀⁻¹ := by
    rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo h hδ' with h1 | h1
    · exact Or.inl (by simpa using mul_eq_one_iff_inv_eq.mp h1)
    · have : (-δ)⁻¹ * γ₀⁻¹ = 1 := by rw [inv_neg, neg_mul, h1, neg_neg]
      exact Or.inr (by simpa [neg_eq_iff_eq_neg] using mul_eq_one_iff_inv_eq.mp this)
  rcases hδ'' with rfl | rfl <;> simp [a, b] at hγ

/-- *Every fundamental domain of $`\operatorname{SL}(2, \mathbb{Z})` has measure $`\pi / 6`.* If
{lean}`D` is a fundamental domain for $`\operatorname{SL}(2, \mathbb{Z})` acting on
$`\operatorname{SL}(2, \mathbb{R})` by left multiplication, then $`2 \mu(D) = \pi / 3`, the area of
the modular fundamental domain. -/
theorem two_mul_volume_of_isFundamentalDomain {D : Set SL(2, ℝ)}
    (hD : IsFundamentalDomain (map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range D volume) :
    2 * volume D = ENNReal.ofReal (π / 3) := by
  set A : Set SL(2, ℝ) := (· • I) ⁻¹' ModularGroup.fdo
  have hcont : Continuous fun g : SL(2, ℝ) ↦ g • I := continuous_id.smul continuous_const
  have hA : MeasurableSet A := ModularGroup.isOpen_fdo.measurableSet.preimage hcont.measurable
  have hvolA : volume A = ENNReal.ofReal (π / 3) := by
    rw [volume_preimage_smul_I, ← measure_congr ModularGroup.fd_ae_eq_fdo, ModularGroup.volume_fd]
  rw [← hvolA, ← lintegral_indicator_one hA, hD.lintegral_eq_tsum',
    ← lintegral_tsum (f := fun γ (x : SL(2, ℝ)) ↦ A.indicator 1 (γ⁻¹ • x)) fun γ ↦
      ((measurable_one.indicator hA).comp (measurable_const_smul γ⁻¹)).aemeasurable,
    ← setLIntegral_const]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [measurePreserving_smul_I.quasiMeasurePreserving.ae
    ModularGroup.ae_exists_smul_mem_fdo] with g ⟨γ₀, hγ₀⟩
  rw [← tsum_indicator_eq_two hγ₀]
  refine tsum_congr fun γ ↦ ?_
  rw [Subgroup.smul_def, Subgroup.coe_inv, smul_eq_mul, ← mul_smul]
  -- `A.indicator 1` is `𝒟ᵒ.indicator 1` composed with the orbit map
  exact (indicator_comp_right (· • I)).symm

/-- *The covolume of $`\operatorname{SL}(2, \mathbb{Z})` acting on
$`\operatorname{SL}(2, \mathbb{R})` by left multiplication* is $`\pi / 6`. -/
theorem covolume_range_map_intCast :
    covolume (map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range SL(2, ℝ) =
      ENNReal.ofReal (π / 6) := by
  obtain ⟨D, -, hD⟩ := Subgroup.exists_isFundamentalDomain_mul_left
    (map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range volume
  rw [hD.covolume_eq_volume]
  have h := two_mul_volume_of_isFundamentalDomain hD
  have h6 : ENNReal.ofReal (π / 3) = 2 * ENNReal.ofReal (π / 6) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    ring_nf
  rw [h6] at h
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 h

/-- *The covolume of the lattice $`\operatorname{SL}(2, \mathbb{Z})` in
$`\operatorname{SL}(2, \mathbb{R})`* is $`\pi / 6`: the covolume of its right action
$`g \mapsto g \gamma`, in the normalization of the Haar measure for which the orbit map
$`g \mapsto g \cdot i` pushes it forward to the hyperbolic area. -/
theorem covolume_op_range_map_intCast :
    covolume (map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range.op SL(2, ℝ) =
      ENNReal.ofReal (π / 6) := by
  obtain ⟨_, -, hD⟩ := Subgroup.exists_isFundamentalDomain_mul_left
    (map (Int.castRingHom ℝ) : SL(2, ℤ) →* SL(2, ℝ)).range volume
  exact (Subgroup.covolume_op_eq_covolume (hD.hasFundamentalDomain _)).trans
    covolume_range_map_intCast

end Matrix.SpecialLinearGroup
