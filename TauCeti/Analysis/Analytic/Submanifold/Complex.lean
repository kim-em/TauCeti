/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Analytic.Submanifold.Transport
public import TauCeti.Analysis.Complex.CoordinateRealification
import scripts.DocRoles

set_option doc.verso true

/-!
# Realification of complex analytic submanifolds in coordinate spaces

Under any continuous $`\mathbb{R}`-linear equivalence {forward_lean}`(Fin n → ℂ) ≃L[ℝ] Fin m → ℝ`
(forcing $`m = 2 \cdot n`), a $`d`-dimensional complex analytic submanifold of $`\mathbb{C}^n`
becomes a $`(2 \cdot d)`-dimensional real analytic submanifold of $`\mathbb{R}^m`, and a complex
analytic function on it becomes real analytic on the image. Only the forward implication holds: an
even-dimensional real analytic submanifold of $`\mathbb{C}^n` need not be complex analytic. In
addition, the conjugation-fixed locus {forward_lean}`{z : Fin n → ℂ | star z = z}` (the standard
copy of $`\mathbb{R}^n` in $`\mathbb{C}^n`) maps to an $`n`-dimensional real analytic submanifold.

{name}`TauCeti.complexPiEquivRealPi` (the sup-norm {forward_lean}`Fin n → ℂ` counterpart of
{name (scope := "TauCeti.Analysis.InnerProductSpace.Euclidean.Complex")}`TauCeti.complexEuclideanRealLinearIsometryEquiv`)
interleaves real and imaginary parts so that the subspace of the first $`d` complex coordinates
corresponds directly to the subspace of the first $`2 \cdot d` real coordinates; arbitrary
continuous $`\mathbb{R}`-linear coordinate equivalences relate to it via
{name}`TauCeti.IsAnalyticSubmanifold.image_continuousLinearEquiv`.

## Main declarations

* {forward}`TauCeti.complexPiEquivRealPi_firstCoords`: {name}`TauCeti.complexPiEquivRealPi` commutes
  with {name}`TauCeti.firstCoords` in both directions.
* {forward}`TauCeti.IsAnalyticChart.realImage_complexPiEquivRealPi`: a complex analytic chart in
  dimension $`d` induces a real analytic chart in dimension $`2 \cdot d`.
* {forward}`TauCeti.IsAnalyticSubmanifold.image_realContinuousLinearEquiv`: a $`d`-dimensional
  complex analytic submanifold maps to a $`(2 \cdot d)`-dimensional real analytic submanifold under
  any {forward_lean}`(Fin n → ℂ) ≃L[ℝ] Fin m → ℝ`.
* {forward}`TauCeti.AnalyticOnSubmanifold.comp_symm_realContinuousLinearEquiv`: complex analytic
  functions on a submanifold become real analytic in dimension $`2 \cdot d`.
* {forward}`TauCeti.isAnalyticSubmanifold_image_setOf_star_eq`,
  {forward}`IsOpen.isAnalyticSubmanifold_image_inter_setOf_star_eq`:
  {forward_lean}`{z : Fin n → ℂ | star z = z}` (and its nonempty intersections with open subsets)
  maps to an $`n`-dimensional real analytic submanifold under any
  {forward_lean}`(Fin n → ℂ) ≃L[ℝ] Fin m → ℝ`.

## References

* D. Huybrechts, _Complex Geometry: An Introduction_, Springer, 2005, §1.1–1.2.
* S. G. Krantz and H. R. Parks, _A Primer of Real Analytic Functions_, second edition,
  Birkhäuser, 2002, Chapter 2.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti

/-! ### Interleaved real coordinates and {name}`firstCoords` -/

/-- Interleaved real coordinates commute with {name}`TauCeti.firstCoords` in both directions
(inclusion and projection). -/
theorem complexPiEquivRealPi_firstCoords (m k : ℕ) (u : Fin m → ℂ) :
    complexPiEquivRealPi k (firstCoords ℂ m k u) =
      firstCoords ℝ (2 * m) (2 * k) (complexPiEquivRealPi m u) := by
  ext ⟨j, hj⟩
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · have hi : i < k := by omega
    by_cases him : i < m
    · have hj' : 2 * i < 2 * m := by omega
      have hL := complexPiEquivRealPi_apply_two_mul (firstCoords ℂ m k u) ⟨i, hi⟩
      have hR := complexPiEquivRealPi_apply_two_mul u ⟨i, him⟩
      simpa [firstCoords_apply, him, hj', hR] using hL
    · have hj' : ¬ 2 * i < 2 * m := by omega
      simpa [firstCoords_apply, him, hj'] using
        complexPiEquivRealPi_apply_two_mul (firstCoords ℂ m k u) ⟨i, hi⟩
  · have hi : i < k := by omega
    by_cases him : i < m
    · have hj' : 2 * i + 1 < 2 * m := by omega
      have hL := complexPiEquivRealPi_apply_two_mul_add_one (firstCoords ℂ m k u) ⟨i, hi⟩
      have hR := complexPiEquivRealPi_apply_two_mul_add_one u ⟨i, him⟩
      simpa [firstCoords_apply, him, hj', hR] using hL
    · have hj' : ¬ 2 * i + 1 < 2 * m := by omega
      simpa [firstCoords_apply, him, hj'] using
        complexPiEquivRealPi_apply_two_mul_add_one (firstCoords ℂ m k u) ⟨i, hi⟩

/-! ### Realification of complex analytic submanifolds -/

/-- Conjugating a {lean}`d`-dimensional complex analytic chart of $`S \subseteq \mathbb{C}^n` by
{name}`TauCeti.complexPiEquivRealPi` produces a $`(2 \cdot d)`-dimensional real analytic chart of
the image of {lean}`S` in $`\mathbb{R}^{2n}`. -/
theorem IsAnalyticChart.realImage_complexPiEquivRealPi {n d : ℕ} {S : Set (Fin n → ℂ)}
    {c : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ)} (hc : IsAnalyticChart d S c) :
    IsAnalyticChart (2 * d) (complexPiEquivRealPi n '' S)
      ((complexPiEquivRealPi n).symm.toHomeomorph.toOpenPartialHomeomorph.trans
        (c.trans (complexPiEquivRealPi n).toHomeomorph.toOpenPartialHomeomorph)) := by
  let L := complexPiEquivRealPi n
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hx' : L.symm x ∈ c.source := by
      simpa [L, OpenPartialHomeomorph.trans_source] using hx
    simpa only [OpenPartialHomeomorph.coe_trans, Homeomorph.toOpenPartialHomeomorph_apply,
      ContinuousLinearEquiv.coe_toHomeomorph, Function.comp_def] using
      (L.analyticAt _).comp (((hc.analyticOnNhd _ hx').restrictScalars (𝕜 := ℝ)).comp
        (L.symm.analyticAt x))
  · intro y hy
    have hy' : L.symm y ∈ c.target := by
      simpa [L, OpenPartialHomeomorph.trans_target] using hy
    simpa only [OpenPartialHomeomorph.coe_trans_symm,
      Homeomorph.toOpenPartialHomeomorph_symm_apply,
      ContinuousLinearEquiv.coe_symm_toHomeomorph, ContinuousLinearEquiv.symm_symm,
      Function.comp_def] using
      (L.analyticAt _).comp (((hc.analyticOnNhd_symm _ hy').restrictScalars (𝕜 := ℝ)).comp
        (L.symm.analyticAt y))
  · intro x hx
    have hx' : L.symm x ∈ c.source := by
      simpa [L, OpenPartialHomeomorph.trans_source] using hx
    simp only [OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
      ContinuousLinearEquiv.coe_toHomeomorph, mem_ofPred_eq,
      forall_two_mul_le_complexPiEquivRealPi_eq_zero_iff]
    rw [← hc.mem_iff hx']
    exact ⟨fun h ↦ ⟨L.symm x, h, L.apply_symm_apply x⟩,
      by rintro ⟨z, hz, rfl⟩; rwa [L.symm_apply_apply]⟩

/-- A {lean}`d`-dimensional complex analytic submanifold of $`\mathbb{C}^n` maps under any
continuous $`\mathbb{R}`-linear equivalence {lean}`(Fin n → ℂ) ≃L[ℝ] Fin m → ℝ` to a
$`(2 \cdot d)`-dimensional real analytic submanifold of $`\mathbb{R}^m`. -/
theorem IsAnalyticSubmanifold.image_realContinuousLinearEquiv {n m d : ℕ} {S : Set (Fin n → ℂ)}
    (hS : IsAnalyticSubmanifold d S) (e : (Fin n → ℂ) ≃L[ℝ] Fin m → ℝ) :
    IsAnalyticSubmanifold (2 * d) (e '' S) := by
  have hbase : IsAnalyticSubmanifold (2 * d) (complexPiEquivRealPi n '' S) := by
    refine ⟨hS.nonempty.image _, Nat.mul_le_mul_left 2 hS.le, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, hzc, hc⟩ := hS.exists_isAnalyticChart z hz
    exact ⟨_, by simpa [OpenPartialHomeomorph.trans_source] using hzc,
      hc.realImage_complexPiEquivRealPi⟩
  have heq : e '' S = ((complexPiEquivRealPi n).symm.trans e) '' (complexPiEquivRealPi n '' S) := by
    rw [← image_comp]
    ext y
    simp
  rw [heq]
  exact hbase.image_continuousLinearEquiv ((complexPiEquivRealPi n).symm.trans e)

/-- A complex analytic function on a {lean}`d`-dimensional complex analytic submanifold of
$`\mathbb{C}^n` becomes real analytic in dimension $`2 \cdot d` after transporting coordinates by
any {lean}`(Fin n → ℂ) ≃L[ℝ] Fin m → ℝ`. -/
theorem AnalyticOnSubmanifold.comp_symm_realContinuousLinearEquiv {n m d : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {S : Set (Fin n → ℂ)} {f : (Fin n → ℂ) → F} (hf : AnalyticOnSubmanifold d f S)
    (e : (Fin n → ℂ) ≃L[ℝ] Fin m → ℝ) :
    AnalyticOnSubmanifold (2 * d) (f ∘ e.symm) (e '' S) := by
  have hbase : AnalyticOnSubmanifold (2 * d) (f ∘ (complexPiEquivRealPi n).symm)
      (complexPiEquivRealPi n '' S) := by
    rw [analyticOnSubmanifold_iff] at hf ⊢
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, hzc, hc, hf'⟩ := hf z hz
    refine ⟨_, by simpa [OpenPartialHomeomorph.trans_source] using hzc,
      hc.realImage_complexPiEquivRealPi, ?_⟩
    have hpt : firstCoords ℝ (2 * n) (2 * d) (complexPiEquivRealPi n (c z)) =
        complexPiEquivRealPi d (firstCoords ℂ n d (c z)) :=
      (complexPiEquivRealPi_firstCoords n d (c z)).symm
    have han : AnalyticAt ℝ
        (fun v : Fin (2 * d) → ℝ ↦
          f (c.symm (firstCoords ℂ d n ((complexPiEquivRealPi d).symm v))))
        (complexPiEquivRealPi d (firstCoords ℂ n d (c z))) :=
      (hf'.restrictScalars (𝕜 := ℝ)).comp_of_eq ((complexPiEquivRealPi d).symm.analyticAt _)
        (by simp)
    have hfun : (fun v : Fin (2 * d) → ℝ ↦
          (f ∘ (complexPiEquivRealPi n).symm)
            (((complexPiEquivRealPi n).symm.toHomeomorph.toOpenPartialHomeomorph.trans
              (c.trans (complexPiEquivRealPi n).toHomeomorph.toOpenPartialHomeomorph)).symm
              (firstCoords ℝ (2 * d) (2 * n) v))) =
        fun v ↦ f (c.symm (firstCoords ℂ d n ((complexPiEquivRealPi d).symm v))) := by
      ext v
      have hv : (complexPiEquivRealPi n).symm (firstCoords ℝ (2 * d) (2 * n) v) =
          firstCoords ℂ d n ((complexPiEquivRealPi d).symm v) := by
        rw [ContinuousLinearEquiv.symm_apply_eq, complexPiEquivRealPi_firstCoords,
          ContinuousLinearEquiv.apply_symm_apply]
      simp [OpenPartialHomeomorph.coe_trans_symm, hv]
    rw [hfun]
    simpa [OpenPartialHomeomorph.trans_apply, hpt] using han
  have heq : e '' S = ((complexPiEquivRealPi n).symm.trans e) '' (complexPiEquivRealPi n '' S) := by
    rw [← image_comp]
    ext y
    simp
  rw [heq]
  simpa [Function.comp_def] using
    hbase.comp_symm_continuousLinearEquiv ((complexPiEquivRealPi n).symm.trans e)

/-! ### The conjugation-fixed real locus in $`\mathbb{C}^n` -/

/-- The conjugation-fixed locus {lean}`{z : Fin n → ℂ | star z = z}` maps under any continuous
$`\mathbb{R}`-linear equivalence {lean}`(Fin n → ℂ) ≃L[ℝ] Fin m → ℝ` to an {lean}`n`-dimensional
real analytic submanifold. -/
theorem isAnalyticSubmanifold_image_setOf_star_eq {n m : ℕ}
    (e : (Fin n → ℂ) ≃L[ℝ] Fin m → ℝ) :
    IsAnalyticSubmanifold n (e '' {z : Fin n → ℂ | star z = z}) := by
  obtain ⟨τ, hperm⟩ := image_complexPiEquivRealPi_setOf_star_eq n
  have hbase :
      IsAnalyticSubmanifold n (complexPiEquivRealPi n '' {z : Fin n → ℂ | star z = z}) := by
    rw [hperm]
    exact (isAnalyticSubmanifold_coordSubspace (by omega)).preimage_comp_equiv τ
  have heq : e '' {z : Fin n → ℂ | star z = z} =
      ((complexPiEquivRealPi n).symm.trans e) ''
        (complexPiEquivRealPi n '' {z : Fin n → ℂ | star z = z}) := by
    rw [← image_comp]
    ext y
    simp
  rw [heq]
  exact hbase.image_continuousLinearEquiv ((complexPiEquivRealPi n).symm.trans e)

/-- On any open subset $`W \subseteq \mathbb{C}^n` meeting {lean}`{z : Fin n → ℂ | star z = z}`, the
real locus {lean}`{z ∈ W | star z = z}` maps under any {lean}`(Fin n → ℂ) ≃L[ℝ] Fin m → ℝ` to an
{lean}`n`-dimensional real analytic submanifold. -/
theorem _root_.IsOpen.isAnalyticSubmanifold_image_inter_setOf_star_eq {n m : ℕ}
    {W : Set (Fin n → ℂ)} (hW : IsOpen W) (hne : (W ∩ {z : Fin n → ℂ | star z = z}).Nonempty)
    (e : (Fin n → ℂ) ≃L[ℝ] Fin m → ℝ) :
    IsAnalyticSubmanifold n (e '' (W ∩ {z : Fin n → ℂ | star z = z})) := by
  have heq : e '' (W ∩ {z : Fin n → ℂ | star z = z}) =
      (e '' {z : Fin n → ℂ | star z = z}) ∩ (e '' W) := by
    rw [inter_comm, Set.image_inter e.injective]
  rw [heq]
  refine (isAnalyticSubmanifold_image_setOf_star_eq e).inter (e.toHomeomorph.isOpenMap W hW) ?_
  rw [← heq]
  exact hne.image e

end TauCeti

end
