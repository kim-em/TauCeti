/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Glued.GluingMap

import TauCeti.LinearAlgebra.FiniteDimensional.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The stabilized kernel of glued operators over the strip

Let $`S` be a space of sections $`\xi : \mathbb{R} \times \mathbb{R} \to V` over the strip
$`\mathbb{R} \times [0, 1]` with jets in $`L^p`, $`1 \le p < \infty`, invariant under translation in
$`s` and under multiplication by $`C^2` functions of $`s`, and let
$`\operatorname{jetClosure}(p, S)` be the closure of its jets, a Sobolev space $`W^{1,p}`. Let
$`D_1` and $`D_2` be first-order operators $`D \xi = M(\xi, \partial_s \xi, \partial_t \xi)` from
$`\operatorname{jetClosure}(p, S)` to $`L^p(\mathbb{R} \times [0, 1], W)`, with essentially bounded
coefficient fields $`M_1` and $`M_2` whose ends match: $`M_1(s, t) \to M(t)` as $`s \to +\infty` and
$`M_2(s, t) \to M(t)` as $`s \to -\infty`, uniformly in $`t`. Let $`D_R` be the operator of the
glued coefficient field $`M_R = \operatorname{gluedCoeff}(M_1, M_2, R)` along a neck of length
$`2 R`.

Let $`\iota_i : S_i \to L^p` be stabilizers whose sections vanish near the glued ends
($`\iota_1 \sigma_1` for $`s > T` and $`\iota_2 \sigma_2` for $`s < -T`) and such that the
stabilized operators $`A_i (\xi, \sigma) = D_i \xi + \iota_i \sigma` have bounded linear right
inverses $`Q_i` and finite-dimensional kernels $`E_i`. Let
$`A_R (\xi, \sigma_1, \sigma_2) = D_R \xi + j_R (\sigma_1, \sigma_2)` be the stabilized glued
operator with the translated stabilizers
$`j_R = \operatorname{gluedStabilizer}(\iota_1, \iota_2, R)`, and let $`E_R` be its kernel. This
file compares $`E_R` with $`E_1 \times E_2` for long necks:

* *Cutting.* Write {forward_lean (ns := TauCeti.StripSobolev)}`β = neckCutoff (-(2 / R))` for the
  cutoff equal to $`1` on $`s \le 0` and to $`0` on $`s \ge R / 2`. An element
  $`(\xi, \sigma_1, \sigma_2)` of $`E_R` is cut into $`((\beta \xi)(\cdot - R, \cdot), \sigma_1)`
  and $`(((1 - \beta) \xi)(\cdot + R, \cdot), \sigma_2)`, which nearly lie in $`E_1` and $`E_2`
  ({forward}`TauCeti.StripSobolev.norm_coprod_translate_cutoffL_le`): on the support of $`\beta` the
  glued field is close to the translate of $`M_1`, the derivative of $`\beta` is $`O(1 / R)`, and
  the stabilizers are supported where $`\beta` is $`1` or $`0`. Projecting the cut pieces to $`E_i`
  along the ranges of $`Q_i` is injective on $`E_R`, yielding $`\dim_{\mathbb{R}} E_R < \infty` and
  $`\dim E_R \le \dim E_1 + \dim E_2`.
* *Pregluing.* Two elements $`(\xi_i, \sigma_i)` of $`E_1` and $`E_2` are preglued to
  $`(\beta \xi_1(\cdot + R, \cdot) + (1 - \beta) \xi_2(\cdot - R, \cdot), \sigma_1, \sigma_2)`
  ({name}`TauCeti.StripSobolev.neckPreglue`), which nearly lies in $`E_R`
  ({forward}`TauCeti.StripSobolev.norm_jetOperator_cutoffL_translate_add_le`), and corrected into
  $`E_R` along the range of a right inverse $`Q` of $`A_R`
  ({name}`TauCeti.StripSobolev.gluingKerMap`). Because the pregluing agrees with
  $`\xi_1(\cdot + R, \cdot)` on $`s < 0` and with $`\xi_2(\cdot - R, \cdot)` on $`s > R / 2`, and
  the tails of $`E_i` beyond the neck are uniformly small for $`p \ne \infty`
  ({name}`TauCeti.StripSobolev.eventually_forall_norm_indicatorMultiplication_le`), the gluing map
  is injective for long necks and any right inverse $`Q` with $`\|Q\| \le C`.
* *Dimension additivity and the gluing isomorphism.* Combining the two inequalities gives
  $`\dim E_R = \dim E_1 + \dim E_2`
  ({forward (full := TauCeti.StripSobolev.exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq)}`exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq`),
  and hence {name (full := TauCeti.StripSobolev.gluingKerMap)}`gluingKerMap` is a linear isomorphism
  $`E_1 \times E_2 \simeq E_R` for long necks and every right inverse $`Q` of norm at most a given
  bound $`C` ({forward}`TauCeti.StripSobolev.exists_forall_ge_forall_gluingKerMap_bijective`); right
  inverses with $`\|Q\| \le 4 (\|Q_1\| + \|Q_2\|)` exist by
  {name}`TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff`.

## Main results

* {forward}`TauCeti.StripSobolev.norm_coprod_translate_cutoffL_le`: cutting one piece off a section.
* {forward}`TauCeti.StripSobolev.norm_jetOperator_cutoffL_translate_add_le`: pregluing one piece
  from a stabilized kernel.
* {forward (full := TauCeti.StripSobolev.exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq)}`exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq`:
  the kernel of the stabilized glued operator has dimension $`\dim E_1 + \dim E_2` for long necks.
* {forward}`TauCeti.StripSobolev.exists_forall_ge_forall_gluingKerMap_bijective`: for every bound
  $`C` and long necks the gluing map along any right inverse of norm at most $`C` is a linear
  isomorphism $`E_1 \times E_2 \simeq E_R`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (linear gluing, and the kernel of the glued
  operator through pregluing and cutting).
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lectures 2 and 3 (the Fredholm index of the linearized Floer operator and
  its behaviour under gluing).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Module
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] [IsTranslationInvariant S] [IsCutoffInvariant S]

section PieceEstimates

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- *Cutting one piece off.* Let $`\xi \in W^{1,p}` and $`\sigma \in U`, let {lean}`N` be a
coefficient field and {lean}`β` a cutoff, and suppose that $`-(\iota \sigma)(\cdot + a, \cdot)` is
$`\beta D_N \xi`. If $`M(\cdot + a, \cdot)` is within {lean}`ε` of {lean}`N` wherever
$`\beta \ne 0`, with $`\|M\| \le B` and $`|\beta'| \le d`, then the cut piece $`\beta \xi`,
translated by $`-a`, with {lean}`σ` nearly lies in the kernel of the stabilized operator
$`(\xi, \sigma) \mapsto D_M \xi + \iota \sigma`: its image has norm at most
$`(\varepsilon + d B) \|\xi\|`. -/
theorem norm_coprod_translate_cutoffL_le {M N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ stripMeasure) (hN : MemLp N ∞ stripMeasure)
    {ι : U →L[ℝ] Lp W p stripMeasure} (a : ℝ) {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1) {B d ε : ℝ}
    (hB : ∀ᵐ z ∂stripMeasure, ‖M (z + (a, 0))‖ ≤ B) (hd : ∀ s, |deriv β s| ≤ d) (hε : 0 ≤ ε)
    (hMN : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖M (z + (a, 0)) - N z‖ ≤ ε) {ξ : jetClosure p S} {σ : U}
    (hζ : ∀ᵐ z ∂stripMeasure, (-translateLp a (ι σ)) z =
      β z.1 • jetOperator p stripMeasure N (ξ : Lp (V × V × V) p stripMeasure) z) :
    ‖(((jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL).coprod ι)
        (translate p S (-a) (cutoffL p hβ hβ1 hβ'1 ξ), σ)‖ ≤ (ε + d * B) * ‖ξ‖ := by
  have hG := hM.comp_measurePreserving (measurePreserving_add_strip a)
  rw [← (translateLp (E := W) (p := p) a).norm_map]
  have key : translateLp a
      ((((jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL).coprod ι)
        (translate p S (-a) (cutoffL p hβ hβ1 hβ'1 ξ), σ)) =
      jetOperator p stripMeasure (fun z ↦ M (z + (a, 0)))
        (cutoffL p hβ hβ1 hβ'1 ξ : Lp (V × V × V) p stripMeasure) - -translateLp a (ι σ) := by
    simp [translateLp_jetOperator (M := M), translateLp_translateLp]
  rw [key]
  exact norm_jetOperator_cutoffL_sub_le hG hN hβ hβ1 hβ'1 hB hd hε hMN hζ

/-- *Pregluing one piece.* Let $`(\xi, \sigma)` lie in the kernel of the stabilized operator
$`(\xi, \sigma) \mapsto D_M \xi + \iota \sigma`, and let {lean}`β` be a cutoff equal to $`1`
wherever the translated stabilizer $`(\iota \sigma)(\cdot + a, \cdot)` does not vanish. If {lean}`N`
is within {lean}`ε` of $`M(\cdot + a, \cdot)` wherever $`\beta \ne 0`, with $`\|N\| \le B` and
$`|\beta'| \le d`, then $`D_N` of the translated cut-off piece $`\beta \xi(\cdot + a, \cdot)` plus
$`(\iota \sigma)(\cdot + a, \cdot)` has norm at most $`(\varepsilon + d B) \|\xi\|`. -/
theorem norm_jetOperator_cutoffL_translate_add_le {M N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ stripMeasure) (hN : MemLp N ∞ stripMeasure)
    {ι : U →L[ℝ] Lp W p stripMeasure} (a : ℝ) {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1) {B d ε : ℝ}
    (hB : ∀ᵐ z ∂stripMeasure, ‖N z‖ ≤ B) (hd : ∀ s, |deriv β s| ≤ d) (hε : 0 ≤ ε)
    (hNM : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖N z - M (z + (a, 0))‖ ≤ ε) {ξ : jetClosure p S} {σ : U}
    (hξ : (((jetOperator p stripMeasure M).comp (jetClosure p S).subtypeL).coprod ι) (ξ, σ) = 0)
    (hβι : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 1 → translateLp a (ι σ) z = 0) :
    ‖jetOperator p stripMeasure N
        (cutoffL p hβ hβ1 hβ'1 (translate p S a ξ) : Lp (V × V × V) p stripMeasure) +
      translateLp a (ι σ)‖ ≤ (ε + d * B) * ‖ξ‖ := by
  have hG := hM.comp_measurePreserving (measurePreserving_add_strip a)
  -- `D_{M(· + a)}` of the translate of `ξ` is the translate of `D_M ξ = -ι σ`.
  have hD : jetOperator p stripMeasure (fun z ↦ M (z + (a, 0)))
      (translate p S a ξ : Lp (V × V × V) p stripMeasure) = -translateLp a (ι σ) := by
    have h : jetOperator p stripMeasure M (ξ : Lp (V × V × V) p stripMeasure) = -ι σ :=
      eq_neg_of_add_eq_zero_left (by simpa using hξ)
    rw [coe_translate, ← translateLp_jetOperator (M := M), h, map_neg]
  have hζ : ∀ᵐ z ∂stripMeasure, (-translateLp a (ι σ)) z = β z.1 • jetOperator p stripMeasure
      (fun z ↦ M (z + (a, 0))) (translate p S a ξ : Lp (V × V × V) p stripMeasure)
        z := by
    rw [hD]
    filter_upwards [Lp.coeFn_neg (translateLp a (ι σ)), hβι] with z h₁ h₂
    by_cases hz : β z.1 = 1
    · rw [hz, one_smul]
    · rw [h₁, Pi.neg_apply, h₂ hz, neg_zero, smul_zero]
  have h := norm_jetOperator_cutoffL_sub_le hN hG hβ hβ1 hβ'1 hB hd hε hNM hζ
  rwa [sub_neg_eq_add, LinearIsometryEquiv.norm_map] at h

end PieceEstimates

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- The two pieces cut off an element $`(\xi, \sigma_1, \sigma_2)` of the kernel of the stabilized
glued operator, translated back to the pieces, nearly lie in the kernels of the stabilized pieces.
-/
private theorem norm_coprod_cut_le {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T R : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0) (hTR : T < R) (h2TR : 2 * T ≤ R)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1)
    (hγ : ContDiff ℝ 2 fun s ↦ 1 - β s) (hγ1 : ∀ s, |1 - β s| ≤ 1)
    (hγ'1 : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ 1)
    (hβ0 : ∀ s ≤ 0, β s = 1) (hβR : ∀ s, R / 2 ≤ s → β s = 0)
    {B d ε : ℝ} (hB₁ : ∀ᵐ z ∂stripMeasure, ‖M₁ z‖ ≤ B) (hB₂ : ∀ᵐ z ∂stripMeasure, ‖M₂ z‖ ≤ B)
    (hβd : ∀ s, |deriv β s| ≤ d) (hγd : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ d) (hε : 0 ≤ ε)
    (hn₁ : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₁ (z + (R, 0))‖ ≤ ε)
    (hn₂ : ∀ᵐ z ∂stripMeasure, 1 - β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₂ (z + (-R, 0))‖ ≤ ε)
    {ξ : jetClosure p S} {σ : S₁ × S₂}
    (hx : (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)) (ξ, σ) = 0) :
    ‖(((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁)
        (translate p S (-R) (cutoffL p hβ hβ1 hβ'1 ξ), σ.1)‖ ≤ (ε + d * B) * ‖ξ‖ ∧
      ‖(((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂)
        (translate p S R (cutoffL p hγ hγ1 hγ'1 ξ), σ.2)‖ ≤ (ε + d * B) * ‖ξ‖ := by
  set G := Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R)
  have hG := (memLp_uncurry_gluedCoeff hM₁ hM₂ R).1
  -- `D_G ξ = -j_R σ`.
  have hD : jetOperator p stripMeasure G (ξ : Lp (V × V × V) p stripMeasure) =
      -(translateLp R (ι₁ σ.1) + translateLp (-R) (ι₂ σ.2)) :=
    eq_neg_of_add_eq_zero_left (by simpa using hx)
  have hv₁ := ae_translateLp_eq_zero_of_sub_lt hι₁ R σ.1
  have hv₂ := ae_translateLp_eq_zero_of_lt_neg_sub hι₂ (-R) σ.2
  have hζ₁ : ∀ᵐ z ∂stripMeasure, (-translateLp R (ι₁ σ.1)) z =
      β z.1 • jetOperator p stripMeasure G (ξ : Lp (V × V × V) p stripMeasure) z := by
    rw [hD]
    filter_upwards [Lp.coeFn_neg (translateLp R (ι₁ σ.1)),
      Lp.coeFn_neg (translateLp R (ι₁ σ.1) + translateLp (-R) (ι₂ σ.2)),
      Lp.coeFn_add (translateLp R (ι₁ σ.1)) (translateLp (-R) (ι₂ σ.2)), hv₁, hv₂]
      with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.neg_apply, Pi.neg_apply, h₃, Pi.add_apply]
    rcases le_or_gt z.1 (T - R) with hz | hz
    · rw [hβ0 _ (by linarith), one_smul, h₅ (by linarith), add_zero]
    rw [h₄ hz, neg_zero, zero_add]
    rcases lt_or_ge z.1 (-T - -R) with hz' | hz'
    · rw [h₅ hz', neg_zero, smul_zero]
    · rw [hβR _ (by linarith), zero_smul]
  have hζ₂ : ∀ᵐ z ∂stripMeasure, (-translateLp (-R) (ι₂ σ.2)) z =
      (1 - β z.1) • jetOperator p stripMeasure G (ξ : Lp (V × V × V) p stripMeasure) z := by
    rw [hD]
    filter_upwards [Lp.coeFn_neg (translateLp (-R) (ι₂ σ.2)),
      Lp.coeFn_neg (translateLp R (ι₁ σ.1) + translateLp (-R) (ι₂ σ.2)),
      Lp.coeFn_add (translateLp R (ι₁ σ.1)) (translateLp (-R) (ι₂ σ.2)), hv₁, hv₂]
      with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.neg_apply, Pi.neg_apply, h₃, Pi.add_apply]
    rcases le_or_gt (-T - -R) z.1 with hz | hz
    · rw [hβR _ (by linarith), sub_zero, one_smul, h₄ (by linarith), zero_add]
    rw [h₅ hz, neg_zero, add_zero]
    rcases lt_or_ge (T - R) z.1 with hz' | hz'
    · rw [h₄ hz', neg_zero, smul_zero]
    · rw [hβ0 _ (by linarith), sub_self, zero_smul]
  refine ⟨norm_coprod_translate_cutoffL_le hM₁ hG R hβ hβ1 hβ'1
    ((measurePreserving_add_strip R).quasiMeasurePreserving.ae hB₁) hβd hε
    (hn₁.mono fun z h hz ↦ (norm_sub_rev _ _).trans_le (h hz)) hζ₁, ?_⟩
  have h := norm_coprod_translate_cutoffL_le hM₂ hG (-R) hγ hγ1 hγ'1
    ((measurePreserving_add_strip (-R)).quasiMeasurePreserving.ae hB₂) hγd hε
    (hn₂.mono fun z h hz ↦ (norm_sub_rev _ _).trans_le (h hz)) hζ₂
  rwa [neg_neg] at h

/-- Pregluing two elements of the kernels of the stabilized pieces gives an element nearly in the
kernel of the stabilized glued operator. -/
private theorem norm_coprod_preglue_le {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T R : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0) (hTR : T < R) (h2TR : 2 * T ≤ R)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1)
    (hγ : ContDiff ℝ 2 fun s ↦ 1 - β s) (hγ1 : ∀ s, |1 - β s| ≤ 1)
    (hγ'1 : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ 1)
    (hβ0 : ∀ s ≤ 0, β s = 1) (hβR : ∀ s, R / 2 ≤ s → β s = 0)
    {B d ε : ℝ} (hB : ∀ᵐ z ∂stripMeasure,
      ‖Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z‖ ≤ B)
    (hβd : ∀ s, |deriv β s| ≤ d) (hγd : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ d) (hε : 0 ≤ ε)
    (hn₁ : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₁ (z + (R, 0))‖ ≤ ε)
    (hn₂ : ∀ᵐ z ∂stripMeasure, 1 - β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₂ (z + (-R, 0))‖ ≤ ε)
    {ξ₁ ξ₂ : jetClosure p S} {σ₁ : S₁} {σ₂ : S₂}
    (hk₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁)
      (ξ₁, σ₁) = 0)
    (hk₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂)
      (ξ₂, σ₂) = 0) :
    ‖(((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))
        (cutoffL p hβ hβ1 hβ'1 (translate p S R ξ₁) +
          cutoffL p hγ hγ1 hγ'1 (translate p S (-R) ξ₂), (σ₁, σ₂))‖ ≤
      (ε + d * B) * (‖ξ₁‖ + ‖ξ₂‖) := by
  set G := Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R)
  have hG := (memLp_uncurry_gluedCoeff hM₁ hM₂ R).1
  have hv₁ := ae_translateLp_eq_zero_of_sub_lt hι₁ R σ₁
  have hv₂ := ae_translateLp_eq_zero_of_lt_neg_sub hι₂ (-R) σ₂
  have e₁ := norm_jetOperator_cutoffL_translate_add_le hM₁ hG R hβ hβ1 hβ'1 hB hβd hε hn₁ hk₁
    (hv₁.mono fun z h hz ↦ h (by
      by_contra hz'
      exact hz (hβ0 _ (by linarith))))
  have e₂ := norm_jetOperator_cutoffL_translate_add_le hM₂ hG (-R) hγ hγ1 hγ'1 hB hγd hε hn₂ hk₂
    (hv₂.mono fun z h hz ↦ h (by
      by_contra hz'
      exact hz (by simp only [hβR z.1 (by linarith), sub_zero])))
  calc _ = ‖(jetOperator p stripMeasure G
          (cutoffL p hβ hβ1 hβ'1 (translate p S R ξ₁) :
            Lp (V × V × V) p stripMeasure) + translateLp R (ι₁ σ₁)) + (jetOperator p stripMeasure G
          (cutoffL p hγ hγ1 hγ'1 (translate p S (-R) ξ₂) :
            Lp (V × V × V) p stripMeasure) + translateLp (-R) (ι₂ σ₂))‖ := by
        simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
          Submodule.subtypeL_apply, map_add, gluedStabilizer_apply]
        abel_nf
    _ ≤ (ε + d * B) * ‖ξ₁‖ + (ε + d * B) * ‖ξ₂‖ := (norm_add_le _ _).trans (add_le_add e₁ e₂)
    _ = _ := by ring

omit [IsTranslationInvariant S] in
/-- The pregluing $`\beta f_1 + \gamma f_2` of two sections with complementary cutoffs, $`\beta = 1`
and $`\gamma = 0` on $`s < 0` and $`\beta = 0` and $`\gamma = 1` on $`s > R / 2`, is {lean}`f₁` on
$`s < 0` and {lean}`f₂` on $`s > R / 2`; so it controls {lean}`f₁` and {lean}`f₂` up to their parts
on $`s \ge 0` and $`s \le R / 2`. -/
private theorem norm_le_norm_cutoffL_add_cutoffL {R : ℝ} {β γ : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1) (hγ : ContDiff ℝ 2 γ)
    (hγ1 : ∀ s, |γ s| ≤ 1) (hγ'1 : ∀ s, |deriv γ s| ≤ 1)
    (hβ₀ : ∀ s < 0, β =ᶠ[𝓝 s] fun _ ↦ 1) (hγ₀ : ∀ s < 0, γ =ᶠ[𝓝 s] fun _ ↦ 0)
    (hβR : ∀ s, R / 2 < s → β =ᶠ[𝓝 s] fun _ ↦ 0) (hγR : ∀ s, R / 2 < s → γ =ᶠ[𝓝 s] fun _ ↦ 1)
    (f₁ f₂ : jetClosure p S) :
    ‖f₁‖ ≤ ‖cutoffL p hβ hβ1 hβ'1 f₁ + cutoffL p hγ hγ1 hγ'1 f₂‖ +
        ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | z.1 < 0}ᶜ)
          (measurableSet_lt measurable_fst measurable_const).compl
          (f₁ : Lp (V × V × V) p stripMeasure)‖ ∧
      ‖f₂‖ ≤ ‖cutoffL p hβ hβ1 hβ'1 f₁ + cutoffL p hγ hγ1 hγ'1 f₂‖ +
        ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | R / 2 < z.1}ᶜ)
          (measurableSet_lt measurable_const measurable_fst).compl
          (f₂ : Lp (V × V × V) p stripMeasure)‖ := by
  set g := cutoffL p hβ hβ1 hβ'1 f₁ + cutoffL p hγ hγ1 hγ'1 f₂
  have key {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (f : jetClosure p S)
      (hg : Lp.indicatorMultiplication ℝ p hA (g : Lp (V × V × V) p stripMeasure) =
        Lp.indicatorMultiplication ℝ p hA (f : Lp (V × V × V) p stripMeasure)) :
      ‖f‖ ≤ ‖g‖ + ‖Lp.indicatorMultiplication ℝ p hA.compl
        (f : Lp (V × V × V) p stripMeasure)‖ := by
    set m := Lp.indicatorMultiplication ℝ p hA.compl (f : Lp (V × V × V) p stripMeasure)
    calc ‖f‖ = ‖Lp.indicatorMultiplication ℝ p hA (g : Lp (V × V × V) p stripMeasure) + m‖ := by
          rw [hg, Lp.indicatorMultiplication_add_compl, Submodule.norm_coe]
      _ ≤ ‖g‖ + ‖m‖ := (norm_add_le _ _).trans (add_le_add_left
          ((Lp.norm_indicatorMultiplication_apply_le hA _).trans_eq (Submodule.norm_coe g)) _)
  refine ⟨key (measurableSet_lt measurable_fst measurable_const) f₁ ?_,
    key (measurableSet_lt measurable_const measurable_fst) f₂ ?_⟩
  · rw [Submodule.coe_add, map_add,
      indicatorMultiplication_cutoffL hβ hβ1 hβ'1 _ (fun z hz ↦ hβ₀ z.1 hz),
      indicatorMultiplication_cutoffL hγ hγ1 hγ'1 _ (fun z hz ↦ hγ₀ z.1 hz),
      one_smul, zero_smul, add_zero]
  · rw [Submodule.coe_add, map_add,
      indicatorMultiplication_cutoffL hβ hβ1 hβ'1 _ (fun z hz ↦ hβR z.1 hz),
      indicatorMultiplication_cutoffL hγ hγ1 hγ'1 _ (fun z hz ↦ hγR z.1 hz),
      one_smul, zero_smul, zero_add]

omit [IsTranslationInvariant S] [IsCutoffInvariant S] in
/-- The kernel of an operator on $`W^{1,p} \times U` is a free module. (The instance is found
through its image in $`L^p \times U`, where instance search identifies the additive structures
directly.) -/
private theorem free_ker {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : jetClosure p S × U →L[ℝ] Y) :
    Module.Free ℝ A.ker :=
  Module.Free.of_equiv (Submodule.equivMapOfInjective
    (((jetClosure p S).subtype.prodMap LinearMap.id : jetClosure p S × U →ₗ[ℝ] _ × U))
    ((jetClosure p S).injective_subtype.prodMap Function.injective_id) A.ker).symm

/-- If $`x \le c x` with $`c < 1`, then $`x \le 0`. -/
private theorem nonpos_of_le_mul_of_lt_one {x c : ℝ} (h : x ≤ c * x) (hc : c < 1) : x ≤ 0 := by
  nlinarith

/-- A bound $`\|x\| \le \|a\| + \|b\|` on the first components bounds $`(x, s_1, s_2)` by
$`(a, s_1)` and $`(b, s_2)`. -/
private theorem norm_mk_mk_le {X Y₁ Y₂ : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y₁] [SeminormedAddCommGroup Y₂] {x a b : X} (s₁ : Y₁) (s₂ : Y₂)
    (h : ‖x‖ ≤ ‖a‖ + ‖b‖) : ‖(x, (s₁, s₂))‖ ≤ ‖(a, s₁)‖ + ‖(b, s₂)‖ :=
  norm_prod_le_iff.2 ⟨h.trans (add_le_add (norm_fst_le (a, s₁)) (norm_fst_le (b, s₂))),
    norm_prod_le_iff.2 ⟨(norm_snd_le (a, s₁)).trans (le_add_of_nonneg_right (norm_nonneg _)),
      (norm_snd_le (b, s₂)).trans (le_add_of_nonneg_left (norm_nonneg _))⟩⟩

/-- An element of the kernel of the stabilized glued operator whose two cut pieces are fixed by the
projections $`id - Q_i A_i` vanishes, once the pieces' errors are small compared with
$`\|Q_1\| + \|Q_2\|`: each piece is then bounded by $`\|Q_i\|` times its small error, and the pieces
add up to the element. -/
private theorem eq_zero_of_cut {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T R : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0) (hTR : T < R) (h2TR : 2 * T ≤ R)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1)
    (hγ : ContDiff ℝ 2 fun s ↦ 1 - β s) (hγ1 : ∀ s, |1 - β s| ≤ 1)
    (hγ'1 : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ 1)
    (hβ0 : ∀ s ≤ 0, β s = 1) (hβR : ∀ s, R / 2 ≤ s → β s = 0)
    {B d ε : ℝ} (hB0 : 0 ≤ B) (hB₁ : ∀ᵐ z ∂stripMeasure, ‖M₁ z‖ ≤ B)
    (hB₂ : ∀ᵐ z ∂stripMeasure, ‖M₂ z‖ ≤ B) (hβd : ∀ s, |deriv β s| ≤ d)
    (hγd : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ d) (hε : 0 ≤ ε)
    (hn₁ : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₁ (z + (R, 0))‖ ≤ ε)
    (hn₂ : ∀ᵐ z ∂stripMeasure, 1 - β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₂ (z + (-R, 0))‖ ≤ ε)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hsmall : (‖Q₁‖ + ‖Q₂‖) * (ε + d * B) < 1) {v : jetClosure p S × (S₁ × S₂)}
    (hv : (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)) v = 0)
    (h₁ : ((translate p S (-R) (cutoffL p hβ hβ1 hβ'1 v.1), v.2.1) : jetClosure p S × S₁) =
      Q₁ ((((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁)
        (translate p S (-R) (cutoffL p hβ hβ1 hβ'1 v.1), v.2.1)))
    (h₂ : ((translate p S R (cutoffL p hγ hγ1 hγ'1 v.1), v.2.2) : jetClosure p S × S₂) =
      Q₂ ((((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂)
        (translate p S R (cutoffL p hγ hγ1 hγ'1 v.1), v.2.2))) :
    v = 0 := by
  obtain ⟨e₁, e₂⟩ := norm_coprod_cut_le hM₁ hM₂ hι₁ hι₂ hTR h2TR hβ hβ1 hβ'1 hγ hγ1 hγ'1
    hβ0 hβR hB₁ hB₂ hβd hγd hε hn₁ hn₂ (ξ := v.1) (σ := v.2) (by simpa using hv)
  have hδ : 0 ≤ ε + d * B := add_nonneg hε (mul_nonneg ((abs_nonneg _).trans (hβd 0)) hB0)
  -- The cutoffs add up to `1` and the translations are isometries, so `v` is bounded by the pieces.
  have hξ : ‖v.1‖ ≤ ‖translate p S (-R) (cutoffL p hβ hβ1 hβ'1 v.1)‖ +
      ‖translate p S R (cutoffL p hγ hγ1 hγ'1 v.1)‖ := by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    conv_lhs => rw [← cutoffL_add_cutoffL hβ hβ1 hβ'1 hγ hγ1 hγ'1 (funext fun s ↦ by simp) v.1]
    exact norm_add_le _ _
  set p₁ : jetClosure p S × S₁ := (translate p S (-R) (cutoffL p hβ hβ1 hβ'1 v.1), v.2.1)
  set p₂ : jetClosure p S × S₂ := (translate p S R (cutoffL p hγ hγ1 hγ'1 v.1), v.2.2)
  have key : ‖v‖ ≤ (‖Q₁‖ + ‖Q₂‖) * (ε + d * B) * ‖v‖ :=
    calc ‖v‖ ≤ ‖p₁‖ + ‖p₂‖ := norm_mk_mk_le v.2.1 v.2.2 hξ
      _ ≤ ‖Q₁‖ * ((ε + d * B) * ‖v.1‖) + ‖Q₂‖ * ((ε + d * B) * ‖v.1‖) :=
        add_le_add (((congrArg norm h₁).trans_le (Q₁.le_opNorm _)).trans
          (mul_le_mul_of_nonneg_left e₁ (norm_nonneg _)))
          (((congrArg norm h₂).trans_le (Q₂.le_opNorm _)).trans
            (mul_le_mul_of_nonneg_left e₂ (norm_nonneg _)))
      _ = (‖Q₁‖ + ‖Q₂‖) * (ε + d * B) * ‖v.1‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_fst_le v) (by positivity)
  exact norm_le_zero_iff.1 (nonpos_of_le_mul_of_lt_one key hsmall)

/-- *The kernel of the glued operator is at most as large as those of the pieces.* Cutting an
element of the kernel of $`D_R \oplus j_R` along the neck and projecting the two pieces to the
kernels of $`D_i \oplus \iota_i` along the ranges of the right inverses $`Q_i` is injective once the
pieces' errors are small compared with $`\|Q_1\| + \|Q_2\|`. -/
private theorem finiteDimensional_and_finrank_ker_le {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T R : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0) (hTR : T < R) (h2TR : 2 * T ≤ R)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1)
    (hγ : ContDiff ℝ 2 fun s ↦ 1 - β s) (hγ1 : ∀ s, |1 - β s| ≤ 1)
    (hγ'1 : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ 1)
    (hβ0 : ∀ s ≤ 0, β s = 1) (hβR : ∀ s, R / 2 ≤ s → β s = 0)
    {B d ε : ℝ} (hB0 : 0 ≤ B) (hB₁ : ∀ᵐ z ∂stripMeasure, ‖M₁ z‖ ≤ B)
    (hB₂ : ∀ᵐ z ∂stripMeasure, ‖M₂ z‖ ≤ B) (hβd : ∀ s, |deriv β s| ≤ d)
    (hγd : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ d) (hε : 0 ≤ ε)
    (hn₁ : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₁ (z + (R, 0))‖ ≤ ε)
    (hn₂ : ∀ᵐ z ∂stripMeasure, 1 - β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₂ (z + (-R, 0))‖ ≤ ε)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker]
    (hsmall : (‖Q₁‖ + ‖Q₂‖) * (ε + d * B) < 1) :
    FiniteDimensional ℝ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker ∧
    finrank ℝ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker ≤
      finrank ℝ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker +
        finrank ℝ
          (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker := by
  have hzero (v) := eq_zero_of_cut hM₁ hM₂ hι₁ hι₂ hTR h2TR hβ hβ1 hβ'1 hγ hγ1 hγ'1 hβ0 hβR hB0
    hB₁ hB₂ hβd hγd hε hn₁ hn₂ hsmall (v := v)
  set A₁ := ((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁
  set A₂ := ((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂
  set A := ((jetOperator p stripMeasure
    (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
      (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)
  -- The cut pieces, translated back to the pieces.
  set c₁ : jetClosure p S × (S₁ × S₂) →L[ℝ] jetClosure p S × S₁ :=
    ((translate p S (-R)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((cutoffL p hβ hβ1 hβ'1).comp (ContinuousLinearMap.fst ℝ _ _))).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) with hc₁def
  set c₂ : jetClosure p S × (S₁ × S₂) →L[ℝ] jetClosure p S × S₂ :=
    ((translate p S R).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((cutoffL p hγ hγ1 hγ'1).comp (ContinuousLinearMap.fst ℝ _ _))).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) with hc₂def
  have hc₁ (v : jetClosure p S × (S₁ × S₂)) :
      c₁ v = (translate p S (-R) (cutoffL p hβ hβ1 hβ'1 v.1), v.2.1) := by
    simp [hc₁def]
  have hc₂ (v : jetClosure p S × (S₁ × S₂)) :
      c₂ v = (translate p S R (cutoffL p hγ hγ1 hγ'1 v.1), v.2.2) := by
    simp [hc₂def]
  have hr₁ := ContinuousLinearMap.rightInverse_of_comp hQ₁
  have hr₂ := ContinuousLinearMap.rightInverse_of_comp hQ₂
  clear_value A₁ A₂ A c₁ c₂
  -- Projecting the cut pieces to the kernels of the pieces is injective on the kernel of `A`.
  refine LinearMap.finiteDimensional_and_finrank_ker_le_of_cut A.toLinearMap A₁.toLinearMap
    A₂.toLinearMap c₁ c₂ (Q₁ := Q₁) (Q₂ := Q₂) hr₁ hr₂ fun v hv h₁ h₂ ↦ hzero v hv ?_ ?_
  · rwa [ContinuousLinearMap.coe_coe, hc₁] at h₁
  · rwa [ContinuousLinearMap.coe_coe, hc₂] at h₂

/-- The pregluing $`\beta f_1(\cdot + R, \cdot) + (1 - \beta) f_2(\cdot - R, \cdot)` controls
{lean}`f₁` up to its part on $`s \ge R` and {lean}`f₂` up to its part on $`s \le -R / 2`, the parts
that the cutoffs move beyond the neck. -/
private theorem norm_le_norm_preglue_add {R : ℝ} {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1) (hγ : ContDiff ℝ 2 fun s ↦ 1 - β s)
    (hγ1 : ∀ s, |1 - β s| ≤ 1) (hγ'1 : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ 1)
    (hβ0 : ∀ s ≤ 0, β s = 1) (hβR : ∀ s, R / 2 ≤ s → β s = 0) (f₁ f₂ : jetClosure p S) :
    ‖f₁‖ ≤ ‖cutoffL p hβ hβ1 hβ'1 (translate p S R f₁) +
        cutoffL p hγ hγ1 hγ'1 (translate p S (-R) f₂)‖ +
        ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | R ≤ z.1})
          (measurableSet_le measurable_const measurable_fst)
          (f₁ : Lp (V × V × V) p stripMeasure)‖ ∧
      ‖f₂‖ ≤ ‖cutoffL p hβ hβ1 hβ'1 (translate p S R f₁) +
        cutoffL p hγ hγ1 hγ'1 (translate p S (-R) f₂)‖ +
        ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | z.1 ≤ -(R / 2)})
          (measurableSet_le measurable_fst measurable_const)
          (f₂ : Lp (V × V × V) p stripMeasure)‖ := by
  have hβ₀ (s : ℝ) (hs : s < 0) : β =ᶠ[𝓝 s] fun _ ↦ 1 :=
    (eventually_lt_nhds hs).mono fun t ht ↦ hβ0 t ht.le
  have hβR' (s : ℝ) (hs : R / 2 < s) : β =ᶠ[𝓝 s] fun _ ↦ 0 :=
    (eventually_gt_nhds hs).mono fun t ht ↦ hβR t ht.le
  obtain ⟨l₁, l₂⟩ := norm_le_norm_cutoffL_add_cutoffL (V := V) hβ hβ1 hβ'1 hγ hγ1 hγ'1 hβ₀
    (fun s hs ↦ (hβ₀ s hs).mono fun t ht ↦ by simp [ht]) hβR'
    (fun s hs ↦ (hβR' s hs).mono fun t ht ↦ by simp [ht]) (translate p S R f₁)
    (translate p S (-R) f₂)
  -- The parts of the translates beyond the neck are the tails of the original sections.
  rw [LinearIsometryEquiv.norm_map, coe_translate,
    ← translateLp_indicatorMultiplication (A := {z : ℝ × ℝ | R ≤ z.1})
      (measurableSet_le measurable_const measurable_fst) _ R (fun z ↦ by simp),
    LinearIsometryEquiv.norm_map] at l₁
  rw [LinearIsometryEquiv.norm_map, coe_translate,
    ← translateLp_indicatorMultiplication (A := {z : ℝ × ℝ | z.1 ≤ -(R / 2)})
      (measurableSet_le measurable_fst measurable_const) _ (-R) (fun z ↦ by
        simp only [mem_compl_iff, mem_ofPred_eq, Prod.fst_add, not_lt]
        constructor <;> intro h <;> linarith), LinearIsometryEquiv.norm_map] at l₂
  exact ⟨l₁, l₂⟩

/-- Two elements of the kernels of the stabilized pieces whose pregluing is fixed by the projection
$`\operatorname{id} - Q A` onto the kernel of the stabilized glued operator vanish, once the
pregluing error is small compared with $`\|Q\|` and their tails beyond the neck are small: the
pregluing is then bounded by $`\|Q\|` times its small error, and it controls both elements up to
their tails. -/
private theorem eq_zero_of_preglue {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T R : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0) (hTR : T < R) (h2TR : 2 * T ≤ R)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) (hβ1 : ∀ s, |β s| ≤ 1) (hβ'1 : ∀ s, |deriv β s| ≤ 1)
    (hγ : ContDiff ℝ 2 fun s ↦ 1 - β s) (hγ1 : ∀ s, |1 - β s| ≤ 1)
    (hγ'1 : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ 1)
    (hβ0 : ∀ s ≤ 0, β s = 1) (hβR : ∀ s, R / 2 ≤ s → β s = 0)
    {B d ε : ℝ} (hB0 : 0 ≤ B) (hB : ∀ᵐ z ∂stripMeasure,
      ‖Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z‖ ≤ B)
    (hβd : ∀ s, |deriv β s| ≤ d) (hγd : ∀ s, |deriv (fun s ↦ 1 - β s) s| ≤ d) (hε : 0 ≤ ε)
    (hn₁ : ∀ᵐ z ∂stripMeasure, β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₁ (z + (R, 0))‖ ≤ ε)
    (hn₂ : ∀ᵐ z ∂stripMeasure, 1 - β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₂ (z + (-R, 0))‖ ≤ ε)
    {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    {θ : ℝ} (hθ : 0 ≤ θ)
    (ht₁ : ∀ k ∈ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker,
      ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | R ≤ z.1})
        (measurableSet_le measurable_const measurable_fst)
        ((k : jetClosure p S × S₁).1 : Lp (V × V × V) p stripMeasure)‖ ≤ θ * ‖k‖)
    (ht₂ : ∀ k ∈ (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker,
      ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | z.1 ≤ -(R / 2)})
        (measurableSet_le measurable_fst measurable_const)
        ((k : jetClosure p S × S₂).1 : Lp (V × V × V) p stripMeasure)‖ ≤ θ * ‖k‖)
    (hsmall : 2 * ‖Q‖ * (ε + d * B) + θ < 1) {k₁ : jetClosure p S × S₁} {k₂ : jetClosure p S × S₂}
    (hk₁ : k₁ ∈ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker)
    (hk₂ : k₂ ∈ (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker)
    (h : ((cutoffL p hβ hβ1 hβ'1 (translate p S R k₁.1) +
        cutoffL p hγ hγ1 hγ'1 (translate p S (-R) k₂.1), (k₁.2, k₂.2)) :
          jetClosure p S × (S₁ × S₂)) = Q ((((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))
          (cutoffL p hβ hβ1 hβ'1 (translate p S R k₁.1) +
            cutoffL p hγ hγ1 hγ'1 (translate p S (-R) k₂.1), (k₁.2, k₂.2)))) :
    k₁ = 0 ∧ k₂ = 0 := by
  set g := cutoffL p hβ hβ1 hβ'1 (translate p S R k₁.1) +
    cutoffL p hγ hγ1 hγ'1 (translate p S (-R) k₂.1)
  have eA := norm_coprod_preglue_le hM₁ hM₂ hι₁ hι₂ hTR h2TR hβ hβ1 hβ'1 hγ hγ1 hγ'1
    hβ0 hβR hB hβd hγd hε hn₁ hn₂ (ξ₁ := k₁.1) (σ₁ := k₁.2) (ξ₂ := k₂.1)
    (σ₂ := k₂.2) (by simpa using hk₁) (by simpa using hk₂)
  have eP := ((congrArg norm h).trans_le (Q.le_opNorm _)).trans
    (mul_le_mul_of_nonneg_left eA (norm_nonneg Q))
  obtain ⟨l₁, l₂⟩ := norm_le_norm_preglue_add hβ hβ1 hβ'1 hγ hγ1 hγ'1 hβ0 hβR k₁.1 k₂.1
  -- With `N = ‖(k₁, k₂)‖`, both elements are at most `(2 ‖Q‖ δ + θ) N`, so `N = 0`.
  set N := ‖((k₁, k₂) : (jetClosure p S × S₁) × (jetClosure p S × S₂))‖
  have hδ : 0 ≤ ε + d * B := add_nonneg hε (mul_nonneg ((abs_nonneg _).trans (hβd 0)) hB0)
  have hg := norm_fst_le ((g, (k₁.2, k₂.2)) : jetClosure p S × (S₁ × S₂))
  have hs₁ := (norm_fst_le (k₁.2, k₂.2)).trans (norm_snd_le ((g, (k₁.2, k₂.2)) :
    jetClosure p S × (S₁ × S₂)))
  have hs₂ := (norm_snd_le (k₁.2, k₂.2)).trans (norm_snd_le ((g, (k₁.2, k₂.2)) :
    jetClosure p S × (S₁ × S₂)))
  have hN₁ : ‖k₁‖ ≤ N := norm_fst_le (k₁, k₂)
  have hN₂ : ‖k₂‖ ≤ N := norm_snd_le (k₁, k₂)
  have hpreN : ‖((g, (k₁.2, k₂.2)) : jetClosure p S × (S₁ × S₂))‖ ≤ 2 * ‖Q‖ * (ε + d * B) * N :=
    calc _ ≤ ‖Q‖ * ((ε + d * B) * (2 * N)) := eP.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith [norm_fst_le k₁, norm_fst_le k₂]) hδ)
          (norm_nonneg _))
      _ = _ := by ring
  have hθ₁ : θ * ‖k₁‖ ≤ θ * N := mul_le_mul_of_nonneg_left hN₁ hθ
  have hθ₂ : θ * ‖k₂‖ ≤ θ * N := mul_le_mul_of_nonneg_left hN₂ hθ
  have hθN : 0 ≤ θ * N := mul_nonneg hθ (norm_nonneg _)
  have key : N ≤ (2 * ‖Q‖ * (ε + d * B) + θ) * N := norm_prod_le_iff.2
    ⟨norm_prod_le_iff.2 ⟨by linarith [ht₁ k₁ hk₁], by linarith⟩,
      norm_prod_le_iff.2 ⟨by linarith [ht₂ k₂ hk₂], by linarith⟩⟩
  have hN0 := nonpos_of_le_mul_of_lt_one key hsmall
  exact ⟨norm_le_zero_iff.1 (hN₁.trans hN0), norm_le_zero_iff.1 (hN₂.trans hN0)⟩

/-- The gluing map is injective as soon as the pairs of elements of the kernels of the pieces
whose pregluing {lean}`p` satisfies $`p = Q(A_R(p))` all vanish. -/
private theorem gluingKerMap_injective_of_forall {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {R : ℝ}
    {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    (h : ∀ k₁ ∈ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker,
      ∀ k₂ ∈ (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker,
        neckPreglue R (k₁, k₂) = Q ((((jetOperator p stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
            (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)) (neckPreglue R (k₁, k₂))) →
          k₁ = 0 ∧ k₂ = 0) :
    Function.Injective (gluingKerMap hQ) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ hk ↦ ?_
  have h' := congrArg Subtype.val hk
  rw [coe_gluingKerMap_apply, ZeroMemClass.coe_zero, sub_eq_zero] at h'
  obtain ⟨rfl, rfl⟩ := h k₁ hk₁ k₂ hk₂ h'
  rfl

/-- The first components of a space of elements of $`W^{1,p} \times U`, as $`L^p` jets. -/
private abbrev jetComponents {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (K : Submodule ℝ (jetClosure p S × U)) : Submodule ℝ (Lp (V × V × V) p stripMeasure) :=
  K.map ((jetClosure p S).subtype ∘ₗ LinearMap.fst ℝ (jetClosure p S) U)

omit [IsTranslationInvariant S] [IsCutoffInvariant S] in
/-- A bound on the tails of the $`L^p` jets of a space of elements of $`W^{1,p} \times U` bounds the
tails of its elements. -/
private theorem norm_indicatorMultiplication_fst_le {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {K : Submodule ℝ (jetClosure p S × U)} {A : Set (ℝ × ℝ)} (hA : MeasurableSet
      A)
    (ht : ∀ f ∈ jetComponents K, ‖Lp.indicatorMultiplication ℝ p hA f‖ ≤ 1 / 2 * ‖f‖)
    {k : jetClosure p S × U} (hk : k ∈ K) :
    ‖Lp.indicatorMultiplication ℝ p hA (k.1 : Lp (V × V × V) p stripMeasure)‖ ≤ 1 / 2 * ‖k‖ :=
  (ht _ (Submodule.mem_map_of_mem hk)).trans (mul_le_mul_of_nonneg_left
    ((Submodule.norm_coe _).trans_le (norm_fst_le k)) (by norm_num))

omit [IsTranslationInvariant S] [IsCutoffInvariant S] in
/-- For $`p < \infty`, the $`L^p` jets of a finite-dimensional space of elements of
$`W^{1,p} \times U` have uniformly small parts on $`s \ge R` and on $`s \le -R` for large $`R`. -/
private theorem eventually_forall_norm_indicatorMultiplication_jetComponents_le (hp : p ≠ ∞)
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (K : Submodule ℝ (jetClosure p S × U))
    [FiniteDimensional ℝ K] :
    (∀ᶠ R in atTop, ∀ f ∈ jetComponents K,
      ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | R ≤ z.1})
        (measurableSet_le measurable_const measurable_fst) f‖ ≤ 1 / 2 * ‖f‖) ∧
      ∀ᶠ R in atTop, ∀ f ∈ jetComponents K,
        ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | z.1 ≤ -R})
          (measurableSet_le measurable_fst measurable_const) f‖ ≤ 1 / 2 * ‖f‖ :=
  -- Instance search times out on `FiniteDimensional` of the jet components of a kernel (the
  -- instance mismatch of `free_ker`), so it is passed explicitly.
  @eventually_forall_norm_indicatorMultiplication_le p _ (V × V × V) _ _ hp _
    (Module.Finite.map _ _) (1 / 2) (by norm_num)

/-- *The kernels for one neck length.* For a neck length {lean}`R` at which the cutting and
pregluing errors are small, the kernel of $`D_R \oplus j_R` has the dimension of the kernels of the
pieces, and the gluing map into it is injective. -/
private theorem finiteDimensional_and_finrank_ker_eq {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T R : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0) (hTR : T < R) (h2TR : 2 * T ≤ R)
    (hR : 0 < R) {L : ℝ} (hL : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ L) (hRL : 2 / R * L ≤ 1)
    {B ε : ℝ} (hB0 : 0 ≤ B) (hB₁ : ∀ᵐ z ∂stripMeasure, ‖M₁ z‖ ≤ B)
    (hB₂ : ∀ᵐ z ∂stripMeasure, ‖M₂ z‖ ≤ B) (hB : ∀ᵐ z ∂stripMeasure,
      ‖Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z‖ ≤ B)
    (hε : 0 ≤ ε) (hn : ∀ᵐ z ∂stripMeasure, neckCutoff (-(2 / R)) z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₁ (z + (R, 0))‖ ≤ ε)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    {Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker]
    (ht₁ : ∀ f ∈
      jetComponents (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod
        ι₁).ker,
      ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | R ≤ z.1})
        (measurableSet_le measurable_const measurable_fst) f‖ ≤ 1 / 2 * ‖f‖)
    (ht₂ : ∀ f ∈
      jetComponents (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod
        ι₂).ker,
      ‖Lp.indicatorMultiplication ℝ p (s := {z : ℝ × ℝ | z.1 ≤ -(R / 2)})
        (measurableSet_le measurable_fst measurable_const) f‖ ≤ 1 / 2 * ‖f‖)
    (hsmall₁ : (‖Q₁‖ + ‖Q₂‖) * (ε + 2 / R * L * B) < 1)
    (hsmall₂ : 2 * ‖Q‖ * (ε + 2 / R * L * B) + 1 / 2 < 1) :
    FiniteDimensional ℝ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker ∧
    finrank ℝ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker =
      finrank ℝ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker +
        finrank ℝ (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker ∧
    Function.Injective (gluingKerMap hQ) := by
  -- The cutoff `β = neckCutoff (-(2 / R))`, equal to `1` on `s ≤ 0` and `0` on `s ≥ R / 2`.
  set β := neckCutoff (-(2 / R))
  have hβ : ContDiff ℝ 2 β := contDiff_neckCutoff _
  have hβ1 (s : ℝ) : |β s| ≤ 1 := abs_neckCutoff_le_one _ s
  have hβd (s : ℝ) : |deriv β s| ≤ 2 / R * L :=
    (abs_deriv_neckCutoff_le hL _ s).trans_eq (by rw [abs_neg, abs_of_pos (by positivity)])
  have hβ'1 (s : ℝ) : |deriv β s| ≤ 1 := (hβd s).trans hRL
  have hγ : ContDiff ℝ 2 fun s ↦ 1 - β s := contDiff_const.sub hβ
  have hγ1 (s : ℝ) : |1 - β s| ≤ 1 := abs_one_sub_neckCutoff_le_one _ s
  have hγd (s : ℝ) : |deriv (fun s ↦ 1 - β s) s| ≤ 2 / R * L :=
    (abs_deriv_one_sub_neckCutoff _ s).trans_le (hβd s)
  have hγ'1 (s : ℝ) : |deriv (fun s ↦ 1 - β s) s| ≤ 1 := (hγd s).trans hRL
  have hβ0 (s : ℝ) (hs : s ≤ 0) : β s = 1 := neckCutoff_neg_two_div_eq_one hR.le hs
  have hβR (s : ℝ) (hs : R / 2 ≤ s) : β s = 0 := neckCutoff_neg_two_div_eq_zero hR hs
  -- On the support of `1 - β`, where `s > 0`, the glued field is `M₂(· - R, ·)`.
  have hn₂ : ∀ᵐ z ∂stripMeasure, 1 - β z.1 ≠ 0 → ‖Function.uncurry
      (gluedCoeff (Function.curry M₁) (Function.curry M₂) R) z - M₂ (z + (-R, 0))‖ ≤ ε :=
    ae_of_all _ fun z hz ↦ by
      have h0 : 0 ≤ z.1 := by
        by_contra h
        exact hz (by rw [hβ0 _ (not_le.1 h).le, sub_self])
      rw [uncurry_gluedCoeff_of_nonneg _ _ _ h0, sub_self, norm_zero]
      exact hε
  obtain ⟨hfin, hle⟩ := finiteDimensional_and_finrank_ker_le hM₁ hM₂ hι₁ hι₂ hTR h2TR hβ hβ1 hβ'1
    hγ hγ1 hγ'1 hβ0 hβR hB0 hB₁ hB₂ hβd hγd hε hn hn₂ hQ₁ hQ₂ hsmall₁
  -- The gluing map is injective: an element of its kernel has a pregluing fixed by `Q A_R`.
  have hinj := gluingKerMap_injective_of_forall hQ fun k₁ hk₁ k₂ hk₂ h ↦ eq_zero_of_preglue hM₁
    hM₂ hι₁ hι₂ hTR h2TR hβ hβ1 hβ'1 hγ hγ1 hγ'1 hβ0 hβR hB0 hB hβd hγd hε hn hn₂ (by norm_num)
    (fun _ hk ↦ norm_indicatorMultiplication_fst_le _ ht₁ hk)
    (fun _ hk ↦ norm_indicatorMultiplication_fst_le _ ht₂ hk) hsmall₂ hk₁ hk₂
    (by rwa [neckPreglue_apply hβ hβ1 hβ'1 hγ hγ1 hγ'1] at h)
  have := free_ker (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁)
  have := free_ker (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂)
  exact ⟨hfin, le_antisymm hle (Module.finrank_prod.symm.trans_le
    (LinearMap.finrank_le_finrank_of_injective (f := (gluingKerMap hQ).toLinearMap) hinj)), hinj⟩

/-- The choice of {lean}`ε` and of the neck length making the cutting and the pregluing errors
$`2 \varepsilon + 2 L B / R` small: with $`\varepsilon = 1 / (64 (K + 1))` and
$`R \ge 128 L B (K + 1)`, they are at most $`3 / (64 (K + 1))`. -/
private theorem small_errors {K L B ε R q : ℝ} (hK0 : 0 ≤ K) (hL0 : 0 ≤ L) (hB0 : 0 ≤ B)
    (hε : ε = 1 / (64 * (K + 1))) (hR : 0 < R) (hRLB : 128 * L * B * (K + 1) ≤ R)
    (hq : q ≤ 4 * K) :
    K * (2 * ε + 2 / R * L * B) < 1 ∧ 2 * q * (2 * ε + 2 / R * L * B) + 1 / 2 < 1 := by
  have hδ0 : 0 ≤ 2 * ε + 2 / R * L * B := by rw [hε]; positivity
  have hδ : (K + 1) * (2 * ε + 2 / R * L * B) ≤ 3 / 64 := by
    have h₁ : (K + 1) * (2 * ε) = 1 / 32 := by rw [hε]; field_simp; ring
    have h₂ : (K + 1) * (2 / R * L * B) ≤ 1 / 64 := by
      rw [show (K + 1) * (2 / R * L * B) = 2 * L * B * (K + 1) / R by ring, div_le_iff₀ hR]
      linarith
    linarith [mul_add (K + 1) (2 * ε) (2 / R * L * B)]
  constructor <;> nlinarith [hq]

variable [CompleteSpace W] in
/-- The kernels of glued stabilized operators for long necks: the stabilized glued operator has
uniformly bounded right inverses, and for each right inverse of norm at most a given bound {lean}`C`
the kernel $`E_R` has dimension $`\dim E_1 + \dim E_2` and the gluing map $`E_1 \times E_2 \to E_R`
is injective. -/
private theorem exists_forall_ge_forall_rightInverse
    (hp : p ≠ ∞) {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker]
    (C : ℝ) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, (∃ Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂),
      Function.RightInverse Q (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)) ∧ ‖Q‖ ≤ 4 * (‖Q₁‖ + ‖Q₂‖)) ∧
      ∀ (Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
            (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C →
        FiniteDimensional ℝ (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker ∧
        finrank ℝ (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker =
          finrank ℝ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker
            +
            finrank ℝ (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod
              ι₂).ker ∧
        Function.Injective (gluingKerMap hQ) := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  -- Opaque names for the constants keep the arithmetic below away from the operator norms. The
  -- constant `K` bounds both the right inverses of the pieces and the given bound `C`.
  obtain ⟨K, hK⟩ : ∃ K, K = max (‖Q₁‖ + ‖Q₂‖) C := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; exact le_max_of_le_left (by positivity)
  obtain ⟨B, hB⟩ : ∃ B, B = lpNorm M₁ ∞ stripMeasure + lpNorm M₂ ∞ stripMeasure := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact add_nonneg lpNorm_nonneg lpNorm_nonneg
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (64 * (K + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 h₁ ε hε0)
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (Metric.tendstoUniformlyOn_iff.1 h₂ ε hε0)
  obtain ⟨R₁, hR₁⟩ := exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff hM₁ hM₂
    h₁ h₂ hι₁ hι₂ hQ₁ hQ₂
  -- The kernels of the pieces have uniformly small tails beyond the neck.
  obtain ⟨ht₁, -⟩ := eventually_forall_norm_indicatorMultiplication_jetComponents_le hp
    (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker
  obtain ⟨-, ht₂⟩ := eventually_forall_norm_indicatorMultiplication_jetComponents_le hp
    (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker
  obtain ⟨R₂, hR₂⟩ :=
    eventually_atTop.1 (ht₁.and ((tendsto_id.atTop_div_const two_pos).eventually ht₂))
  refine ⟨max (max R₁ R₂) (max (max (2 * T₁) (-2 * T₂))
    (max (max (T + 1) (2 * T)) (max 1 (max (2 * L) (128 * L * B * (K + 1)))))), fun R hR ↦ ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  obtain ⟨⟨hRR₁, hRR₂⟩, ⟨hRT₁, hRT₂⟩, ⟨hRT, h2TR⟩, hR1, hR2L, hRLB⟩ := hR
  have hRpos : 0 < R := by linarith
  refine ⟨?_, fun Q hQ hQn ↦ ?_⟩
  · obtain ⟨Q, hQ, hQn⟩ := hR₁ R hRR₁
    exact ⟨Q, ContinuousLinearMap.rightInverse_of_comp hQ, hQn⟩
  obtain ⟨hR₂₁, hR₂₂⟩ := hR₂ R hRR₂
  have hB₁ : ∀ᵐ z ∂stripMeasure, ‖M₁ z‖ ≤ B := (ae_le_lpNorm_exponent_top hM₁).mono fun z h ↦
    h.trans (by rw [hB]; exact le_add_of_nonneg_right lpNorm_nonneg)
  have hB₂ : ∀ᵐ z ∂stripMeasure, ‖M₂ z‖ ≤ B := (ae_le_lpNorm_exponent_top hM₂).mono fun z h ↦
    h.trans (by rw [hB]; exact le_add_of_nonneg_left lpNorm_nonneg)
  have hRL : 2 / R * L ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one hRpos]; linarith
  have hQK : ‖Q‖ ≤ 4 * K := by
    have : C ≤ K := hK ▸ le_max_right _ _
    linarith [norm_nonneg Q]
  obtain ⟨hsmall₁, hsmall₂⟩ := small_errors hK0 hL0 hB0 hε hRpos hRLB hQK
  have hsmall₁ : (‖Q₁‖ + ‖Q₂‖) * (2 * ε + 2 / R * L * B) < 1 :=
    (mul_le_mul_of_nonneg_right (hK ▸ le_max_left _ _) (by positivity)).trans_lt hsmall₁
  exact finiteDimensional_and_finrank_ker_eq hM₁ hM₂ hι₁ hι₂ (by linarith) h2TR hRpos hL hRL hB0
    hB₁ hB₂ ((memLp_uncurry_gluedCoeff hM₁ hM₂ R).2.mono fun z h ↦ hB ▸ h) (by positivity)
    (ae_norm_uncurry_gluedCoeff_sub_le_left hT₁ hT₂ hε0.le hRpos hRT₁ hRT₂) hQ₁ hQ₂ hQ hR₂₁ hR₂₂
    hsmall₁ hsmall₂

variable [CompleteSpace W] in
/-- *The kernels of glued stabilized operators.* Let $`D_1` and $`D_2` be first-order operators over
the strip with essentially bounded coefficient fields {lean}`M₁` and {lean}`M₂` whose ends match,
$`M_1(s, t) \to M(t)` as $`s \to +\infty` and $`M_2(s, t) \to M(t)` as $`s \to -\infty` uniformly in
$`t`. Let $`\iota_i : S_i \to L^p` be stabilizers, the sections $`\iota_1 \sigma_1` vanishing for
$`s > T` and $`\iota_2 \sigma_2` for $`s < -T`, such that the stabilized operators
$`(\xi, \sigma) \mapsto D_i \xi + \iota_i \sigma` have bounded linear right inverses and
finite-dimensional kernels $`E_i`. Then for every sufficiently long neck the kernel $`E_R` of the
stabilized glued operator $`(\xi, \sigma_1, \sigma_2) \mapsto D_R \xi + j_R (\sigma_1, \sigma_2)`
({name}`TauCeti.StripSobolev.gluedStabilizer`) is finite-dimensional, of dimension
$`\dim E_1 + \dim E_2`. -/
theorem exists_forall_ge_finiteDimensional_and_finrank_ker_coprod_jetOperator_gluedCoeff_eq
    (hp : p ≠ ∞) {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker] :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, FiniteDimensional ℝ (((jetOperator p stripMeasure
      (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
        (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker ∧
      finrank ℝ (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)).ker =
        finrank ℝ (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker +
          finrank ℝ
            (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker := by
  obtain ⟨R₀, hR₀⟩ := exists_forall_ge_forall_rightInverse hp hM₁ hM₂ h₁ h₂ hι₁ hι₂ hQ₁ hQ₂
    (4 * (‖Q₁‖ + ‖Q₂‖))
  refine ⟨R₀, fun R hR ↦ ?_⟩
  obtain ⟨⟨Q, hQ, hQn⟩, h⟩ := hR₀ R hR
  obtain ⟨hfin, hrank, -⟩ := h Q hQ hQn
  exact ⟨hfin, hrank⟩

variable [CompleteSpace W] in
/-- *The gluing isomorphism of the stabilized kernels.* Let $`D_1` and $`D_2` be first-order
operators over the strip with essentially bounded coefficient fields {lean}`M₁` and {lean}`M₂` whose
ends match, $`M_1(s, t) \to M(t)` as $`s \to +\infty` and $`M_2(s, t) \to M(t)` as $`s \to -\infty`
uniformly in $`t`. Let $`\iota_i : S_i \to L^p` be stabilizers, the sections $`\iota_1 \sigma_1`
vanishing for $`s > T` and $`\iota_2 \sigma_2` for $`s < -T`, such that the stabilized operators
$`A_i (\xi, \sigma) = D_i \xi + \iota_i \sigma` have bounded linear right inverses $`Q_i` and
finite-dimensional kernels $`E_i`. Then for every sufficiently long neck the stabilized glued
operator $`A_R (\xi, \sigma_1, \sigma_2) = D_R \xi + j_R (\sigma_1, \sigma_2)` has right inverses
$`Q` with $`\|Q\| \le 4 (\|Q_1\| + \|Q_2\|)`, and, for any given bound {lean}`C`, for every right
inverse $`Q` with $`\|Q\| \le C` the gluing map ({name}`TauCeti.StripSobolev.gluingKerMap`), which
preglues and corrects along the range of $`Q`, is a linear isomorphism $`E_1 \times E_2 \simeq E_R`.
-/
theorem exists_forall_ge_forall_gluingKerMap_bijective
    (hp : p ≠ ∞) {M₁ M₂ : ℝ × ℝ → V × V × V →L[ℝ] W}
    {M : ℝ → V × V × V →L[ℝ] W} (hM₁ : MemLp M₁ ∞ stripMeasure) (hM₂ : MemLp M₂ ∞ stripMeasure)
    (h₁ : TendstoUniformlyOn (Function.curry M₁) M atTop (Icc 0 1))
    (h₂ : TendstoUniformlyOn (Function.curry M₂) M atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W p stripMeasure} {ι₂ : S₂ →L[ℝ] Lp W p stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₁}
    {Q₂ : Lp W p stripMeasure →L[ℝ] jetClosure p S × S₂}
    (hQ₁ : (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁).ker]
    [FiniteDimensional ℝ
      (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂).ker]
    (C : ℝ) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, (∃ Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂),
      Function.RightInverse Q (((jetOperator p stripMeasure
        (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
          (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)) ∧ ‖Q‖ ≤ 4 * (‖Q₁‖ + ‖Q₂‖)) ∧
      ∀ (Q : Lp W p stripMeasure →L[ℝ] jetClosure p S × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator p stripMeasure
          (Function.uncurry (gluedCoeff (Function.curry M₁) (Function.curry M₂) R))).comp
            (jetClosure p S).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → Function.Bijective (gluingKerMap hQ) := by
  obtain ⟨R₀, hR₀⟩ := exists_forall_ge_forall_rightInverse hp hM₁ hM₂ h₁ h₂ hι₁ hι₂ hQ₁ hQ₂ C
  refine ⟨R₀, fun R hR ↦ ⟨(hR₀ R hR).1, fun Q hQ hQn ↦ ?_⟩⟩
  obtain ⟨hfin, hrank, hinj⟩ := (hR₀ R hR).2 Q hQ hQn
  have := free_ker (((jetOperator p stripMeasure M₁).comp (jetClosure p S).subtypeL).coprod ι₁)
  have := free_ker (((jetOperator p stripMeasure M₂).comp (jetClosure p S).subtypeL).coprod ι₂)
  -- An injective linear map between spaces of the same finite dimension is onto.
  have hr := LinearMap.finrank_range_of_inj (f := (gluingKerMap hQ).toLinearMap) hinj
  -- `hfin` is passed explicitly: instance search for it times out.
  exact ⟨hinj, LinearMap.range_eq_top.1 (@Submodule.eq_top_of_finrank_eq _ _ _ _ _ hfin _
    (hr.trans (Module.finrank_prod.trans hrank.symm)))⟩

end TauCeti.StripSobolev
