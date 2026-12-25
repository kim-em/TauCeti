/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.GeometricLevel
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.StrictLevel
public import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.Cusps.LevelRaise
import TauCeti.NumberTheory.ModularForms.WithCenter
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugates of subgroups of $`\operatorname{SL}(2, \mathbb{Z})` by rational matrices, and the level
after scaling

For $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` and $`g \in \operatorname{GL}(2, \mathbb{R})`,
Mathlib's {forward_lean}`CongruenceSubgroup.conjGL Γ g` is the subgroup
$`g^{-1} \Gamma g \cap \operatorname{SL}(2, \mathbb{Z})` of the
$`x \in \operatorname{SL}(2, \mathbb{Z})` with $`g x g^{-1} \in \Gamma`. This file records how it
interacts with $`-I` and with adjoining $`\pm I`, that it has finite index whenever $`\Gamma` does
and $`g` is rational, and then studies the case $`g = A = \operatorname{diag}(d, 1)`
({name}`TauCeti.scaleGL` of $`d`), the _scaling_ of $`\Gamma`:
$`\Gamma_A = A^{-1} \Gamma A \cap \operatorname{SL}(2, \mathbb{Z})`. If a weight-zero function $`f`
on $`\mathbb{H}` is invariant under $`\Gamma`, then $`\tau \mapsto f(d \tau) = f(A \tau)` is
invariant under $`\Gamma_A`, so the scaling of subgroups accompanies the scaling
$`f \mapsto f (d \cdot)` of functions.

The main result bounds the level of $`\Gamma_A`: if every
$`\operatorname{SL}(2, \mathbb{Z})`-conjugate of $`T^N` lies in $`\Gamma`, then every conjugate of
$`T^{d N}` lies in $`\Gamma_A`, so the strict level of $`\Gamma_A` divides $`d` times that of
$`\Gamma` ({forward}`Subgroup.strictLevel_conjGL_scaleGL_dvd`), and the same holds for the signed
(geometric) level ({forward}`Subgroup.geometricLevel_conjGL_scaleGL_dvd`). Neither $`d` prime nor
$`\Gamma` of finite index is needed.

## Main results

* {forward}`CongruenceSubgroup.neg_one_mem_conjGL_iff`:
  {forward_lean (ns := CongruenceSubgroup)}`-I ∈ conjGL Γ g ↔ -I ∈ Γ`.
* {forward}`CongruenceSubgroup.conjGL_withCenter`: {forward_lean (ns := CongruenceSubgroup)}`conjGL`
  commutes with adjoining $`\pm I`.
* {forward}`CongruenceSubgroup.finiteIndex_conjGL_of_finiteIndex`: for $`g` rational,
  {forward_lean (ns := CongruenceSubgroup)}`conjGL Γ g` has finite index when $`\Gamma` does; in
  particular $`\Gamma_A` has finite index.
* {forward}`CongruenceSubgroup.mem_conjGL_scaleGL_iff`,
  {forward}`CongruenceSubgroup.conjGL_scaleGL_le_Gamma0`: the elements of $`\Gamma_A` are the
  $`(a, b; d c, e)` with $`(a, d b; c, e) \in \Gamma`; hence $`\Gamma_A \le \Gamma_0(d)`.
* {forward}`Subgroup.strictLevel_conjGL_scaleGL_dvd`,
  {forward}`Subgroup.geometricLevel_conjGL_scaleGL_dvd`: the strict and geometric levels of
  $`\Gamma_A` divide $`d` times those of $`\Gamma`.

## Implementation notes

The level bound writes $`A \sigma = \delta \beta` with
$`\delta \in \operatorname{SL}(2, \mathbb{Z})` and $`\beta` upper triangular with diagonal
$`(e, d / e)`, $`e = \gcd(c, d)` for $`c` the lower-left entry of $`\sigma`
({name}`Matrix.SpecialLinearGroup.exists_scaled_cusp_reduction`), so that
$`A (\sigma T^{d N} \sigma^{-1}) A^{-1} = \delta T^{N e^2} \delta^{-1}`. This replaces the case
distinction of Calegari, Dimitrov and Tang according to whether $`d` divides the upper-left entry of
$`\sigma`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, _The unbounded denominators conjecture_,
  J. Amer. Math. Soc. 38 (2025), 627–702, Notation 4.1.5 and Lemma 4.1.7.
-/

public section

open Matrix Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace CongruenceSubgroup

variable {Γ : Subgroup SL(2, ℤ)}

/-- Conjugation fixes the central element $`-I`, so it lies in
$`g^{-1} \Gamma g \cap \operatorname{SL}(2, \mathbb{Z})` exactly when it lies in {lean}`Γ`. High
priority, so that it fires before Mathlib's {name}`mem_conjGL` unfolds the membership into an
existential. -/
@[simp high]
theorem neg_one_mem_conjGL_iff {g : GL (Fin 2) ℝ} : -1 ∈ conjGL Γ g ↔ -1 ∈ Γ := by
  have hg : g * mapGL ℝ (-1 : SL(2, ℤ)) * g⁻¹ = mapGL ℝ (-1 : SL(2, ℤ)) := by
    rw [mapGL_neg_one, mul_neg, mul_one, neg_mul, mul_inv_cancel]
  simp only [mem_conjGL, coe_GL_eq_mapGL, hg, mapGL_injective.eq_iff, exists_eq_right]

/-- Adjoining $`\pm I` commutes with conjugation:
$`g^{-1} (\pm\Gamma) g \cap \operatorname{SL}(2, \mathbb{Z}) = \pm(g^{-1} \Gamma g \cap \operatorname{SL}(2, \mathbb{Z}))`.
-/
theorem conjGL_withCenter (Γ : Subgroup SL(2, ℤ)) (g : GL (Fin 2) ℝ) :
    conjGL Γ.withCenter g = (conjGL Γ g).withCenter := by
  ext x
  simp only [mem_conjGL, Subgroup.mem_withCenter_iff_exists_eq_or_eq_neg, coe_GL_eq_mapGL]
  constructor
  · rintro ⟨y, ⟨y', hy', rfl | rfl⟩, hx⟩
    · exact ⟨x, ⟨_, hy', hx⟩, Or.inl rfl⟩
    · refine ⟨-x, ⟨y', hy', ?_⟩, Or.inr (neg_neg x).symm⟩
      rw [mapGL_neg, mul_neg, neg_mul, ← hx, mapGL_neg, neg_neg]
  · rintro ⟨x', ⟨y, hy, hx'⟩, rfl | rfl⟩
    · exact ⟨y, ⟨y, hy, Or.inl rfl⟩, hx'⟩
    · exact ⟨-y, ⟨y, hy, Or.inr rfl⟩, by rw [mapGL_neg, mapGL_neg, hx', mul_neg, neg_mul]⟩

/-- If {lean}`Γ` has finite index in $`\operatorname{SL}(2, \mathbb{Z})`, then so does
$`g^{-1} \Gamma g \cap \operatorname{SL}(2, \mathbb{Z})` for every rational {lean}`g`. This extends
Mathlib's {name}`CongruenceSubgroup.finiteIndex_conjGL`, the case $`\Gamma = \top`. -/
theorem finiteIndex_conjGL_of_finiteIndex (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (g : GL (Fin 2) ℚ) : (conjGL Γ (g.map (Rat.castHom ℝ))).FiniteIndex := by
  have := Subgroup.IsArithmetic.conj (Γ.map (mapGL ℝ)) g⁻¹
  rw [map_inv] at this
  unfold conjGL
  exact Subgroup.IsArithmetic.finiteIndex_comap _

/-- The scaling
$`\operatorname{diag}(d, 1)^{-1} \Gamma \operatorname{diag}(d, 1) \cap \operatorname{SL}(2, \mathbb{Z})`
of a finite-index subgroup has finite index. -/
instance finiteIndex_conjGL_scaleGL (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (d : ℕ) [NeZero d] :
    (conjGL Γ (scaleGL d)).FiniteIndex := by
  rw [← map_natDiagGL_d_one_eq_scaleGL,
    show algebraMap ℚ ℝ = Rat.castHom ℝ from Subsingleton.elim _ _]
  exact finiteIndex_conjGL_of_finiteIndex Γ _

/-- The elements of the scaling
$`\operatorname{diag}(d, 1)^{-1} \Gamma \operatorname{diag}(d, 1) \cap \operatorname{SL}(2, \mathbb{Z})`
are the matrices $`(a, b; d c, e)` whose $`\operatorname{diag}(d, 1)`-conjugate $`(a, d b; c, e)`
lies in {lean}`Γ`. -/
theorem mem_conjGL_scaleGL_iff {d : ℕ} [NeZero d] {γ : SL(2, ℤ)} :
    γ ∈ conjGL Γ (scaleGL d) ↔ ∃ (c : ℤ) (hc : γ 1 0 = d * c), conjScale d γ c hc ∈ Γ := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, h⟩ ↦ mem_conjGL.mpr ⟨_, h, (mapGL_conjScale γ c hc).symm⟩⟩
  obtain ⟨y, hy, h⟩ := mem_conjGL.mp h
  rw [coe_GL_eq_mapGL, coe_GL_eq_mapGL] at h
  have hc : γ 1 0 = d * y 1 0 :=
    apply_one_zero_eq_of_scaleGL_mul_eq (eq_mul_inv_iff_mul_eq.mp h).symm
  refine ⟨y 1 0, hc, ?_⟩
  rwa [mapGL_injective (R := ℤ) (S := ℝ) ((mapGL_conjScale γ _ hc).symm.trans h.symm)]

/-- The scaling
$`\operatorname{diag}(d, 1)^{-1} \Gamma \operatorname{diag}(d, 1) \cap \operatorname{SL}(2, \mathbb{Z})`
lies in $`\Gamma_0(d)`. -/
theorem conjGL_scaleGL_le_Gamma0 (Γ : Subgroup SL(2, ℤ)) (d : ℕ) [NeZero d] :
    conjGL Γ (scaleGL d) ≤ Gamma0 d := fun γ hγ ↦ by
  obtain ⟨c, hc, -⟩ := mem_conjGL_scaleGL_iff.mp hγ
  simp [Gamma0_mem, hc]

/-- At `d = 2`, the scaling of `Γ(2)` contains `T`, whose conjugate `diag(2, 1) T diag(2, 1)⁻¹` is
`T ^ 2`. -/
example : ModularGroup.T ∈ conjGL (Gamma 2) (scaleGL 2) :=
  mem_conjGL_scaleGL_iff.mpr ⟨0, by simp [ModularGroup.T], by
    simpa [Gamma_mem, ModularGroup.T] using ZMod.natCast_self 2⟩

end CongruenceSubgroup

namespace Subgroup

open CongruenceSubgroup

/-- *The strict level after scaling.* If every $`\operatorname{SL}(2, \mathbb{Z})`-conjugate of
$`T^N` lies in {lean}`Γ`, then every conjugate of $`T^{d N}` lies in the scaling
$`\operatorname{diag}(d, 1)^{-1} \Gamma \operatorname{diag}(d, 1) \cap \operatorname{SL}(2, \mathbb{Z})`:
the strict level of the scaling divides {lean}`d` times the strict level of {lean}`Γ`. -/
theorem strictLevel_conjGL_scaleGL_dvd (Γ : Subgroup SL(2, ℤ)) (d : ℕ) [NeZero d] :
    (conjGL Γ (scaleGL d)).strictLevel ∣ d * Γ.strictLevel := by
  refine strictLevel_dvd_iff.mpr fun σ ↦ mem_conjGL.mpr ?_
  -- write `diag(d, 1) σ = δ β` with `β` upper triangular with diagonal `(e, d / e)`
  obtain ⟨δ, ha, hc⟩ := σ.exists_scaled_cusp_reduction (t := d)
  obtain ⟨h00, h10, h11⟩ := σ.scaled_cusp_upperTriangular δ ha hc
  set e := Int.gcd (σ 1 0) d
  set β := (mapGL ℝ δ)⁻¹ * (scaleGL d * mapGL ℝ σ) with hβ
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  -- then `diag(d, 1) σ T^(d N) σ⁻¹ diag(d, 1)⁻¹ = δ T^(N e²) δ⁻¹`, and `N ∣ N e²`
  refine ⟨δ * ModularGroup.T ^ (Γ.strictLevel * e ^ 2) * δ⁻¹,
    strictLevel_dvd_iff.mp (dvd_mul_right _ _) δ, ?_⟩
  have hσ : scaleGL d * mapGL ℝ σ = mapGL ℝ δ * β := by rw [hβ, mul_inv_cancel_left]
  simp only [coe_GL_eq_mapGL, map_mul, map_inv, ModularGroup.mapGL_T_pow_eq_upperRightHom]
  calc mapGL ℝ δ * GeneralLinearGroup.upperRightHom ((Γ.strictLevel * e ^ 2 : ℕ) : ℝ) *
        (mapGL ℝ δ)⁻¹
      = mapGL ℝ δ * (β * GeneralLinearGroup.upperRightHom ((d * Γ.strictLevel : ℕ) : ℝ) * β⁻¹) *
        (mapGL ℝ δ)⁻¹ := by
        rw [GeneralLinearGroup.upperRightHom_conj_of_upperTriangular h10, h00, h11]
        congr 3
        push_cast
        field_simp
    _ = (scaleGL d * mapGL ℝ σ) * GeneralLinearGroup.upperRightHom ((d * Γ.strictLevel : ℕ) : ℝ) *
        (scaleGL d * mapGL ℝ σ)⁻¹ := by rw [hσ]; group
    _ = _ := by group

/-- *The signed level after scaling* (Calegari–Dimitrov–Tang, Lemma 4.1.7). If every
$`\operatorname{SL}(2, \mathbb{Z})`-conjugate of $`T^N` lies in $`\pm\Gamma`, then every conjugate
of $`T^{d N}` lies in $`\pm\Gamma_A` for the scaling
$`\Gamma_A = \operatorname{diag}(d, 1)^{-1} \Gamma \operatorname{diag}(d, 1) \cap \operatorname{SL}(2, \mathbb{Z})`:
the geometric level of $`\Gamma_A` divides {lean}`d` times that of {lean}`Γ`. -/
theorem geometricLevel_conjGL_scaleGL_dvd (Γ : Subgroup SL(2, ℤ)) (d : ℕ) [NeZero d] :
    (conjGL Γ (scaleGL d)).geometricLevel ∣ d * Γ.geometricLevel := by
  rw [geometricLevel_eq_strictLevel_withCenter, geometricLevel_eq_strictLevel_withCenter,
    ← conjGL_withCenter]
  exact strictLevel_conjGL_scaleGL_dvd _ d

end Subgroup
