/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Basic
public import TauCeti.Analysis.PDE.Regularity.Hessian.IntegrabilityGain
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.Sobolev.Trace.OddReflection
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Linear
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrability gain on a half-space

Let $`E` be a finite-dimensional real inner product space, $`1 < p, r < \infty`, and let
$`H = \{x \mid a < x_1\}` be a half-space of $`\mathbb{R} \times E`. This file proves the half-space
form of the core step of Gilbarg–Trudinger, Lemma 9.16: a strong solution $`u \in W^{2,p}(H)` of

$`\operatorname{tr}(b\, D^2u) = f` in $`H`, $`u = 0` on $`\partial H`,

whose first-order part lies in $`W^{1,p}_0(H)`, and with $`u, f \in L^r(H)`, lies in $`W^{2,r}(H)`,
as soon as the coefficient field $`b` is uniformly close to a constant elliptic operator $`A`: there
is $`\delta > 0`, depending only on $`E`, $`p` and $`r`, such that
$`\|b(x) - A\| \le \delta \lambda` almost everywhere on $`H` suffices, where
$`\lambda \|\xi\|^2 \le \langle A \xi, \xi \rangle`
({forward}`TauCeti.exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_norm_sub_le_of_normalHalfSpace`).
The case $`A = 1` is
{forward}`TauCeti.exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_norm_sub_id_le_of_normalHalfSpace`.
No smoothness of $`b` is needed, only measurability, and the exponents $`p` and $`r` are unrelated.
This is the boundary counterpart of the whole-space integrability gain
{name}`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_le`: after a
cutoff near a point of a flat boundary portion and freezing a continuous coefficient there, it
upgrades the integrability of strong solutions that vanish on the boundary.

## The argument

* *Coefficients close to the identity.* The odd reflection $`w` of $`u` across the boundary
  hyperplane lies in $`W^{2,p}(\mathbb{R} \times E)`, with weak Hessian $`D^2u` on $`H` and
  $`-R \circ D^2u(\rho x) \circ R` on the other side, where $`\rho` is the reflection in the
  hyperplane and $`R` its linear part
  ({name}`TauCeti.Wkp.exists_value_ae_eq_sub_comp_normalReflection`). Reflect the coefficient in the
  same way, $`b'(x) = R \circ b(\rho x) \circ R` below the hyperplane. Since $`R` is an isometric
  involution, $`b'` stays within $`\delta` of $`1`, and since $`tr (R \circ M \circ R) = tr M`, $`w`
  solves $`tr (b' D^2w) = f'` for the odd reflection $`f'` of $`f`. The value of $`w` and $`f'` lie
  in $`L^r(\mathbb{R} \times E)`, as $`\rho` preserves volume. The whole-space integrability gain
  places $`w` in $`W^{2,r}(\mathbb{R} \times E)`, and $`w = u` on $`H`.
* *A general frozen coefficient.* Only the symmetric part $`S = (A + A^\dagger) / 2` of $`A`
  matters, since $`D^2u` is self-adjoint. Write $`S = e e^\dagger` for a linear automorphism $`e`
  whose adjoint maps the normal $`(1, 0)` to a positive multiple of itself
  ({name}`TauCeti.exists_continuousLinearEquiv_preimage_normalHalfSpace`). Then $`e` maps a
  half-space $`H'` onto $`H`, and $`v = u \circ e` solves on $`H'` an equation whose coefficient
  $`e^{-1} \left(\frac{b + b^\dagger}{2}\right)(e\, \cdot)\, e^{-\dagger}` lies within $`\delta` of
  the identity ({name}`ContinuousLinearMap.norm_conj_symmPart_sub_id_le`), with zero boundary
  values. The first case applies to $`v`, and composing with $`e^{-1}` returns to $`u`.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Lemma 9.16, §9.5 (reflection across a flat boundary portion, Lemma 9.12) and Section 6.1
  (reduction of a constant-coefficient operator to the Laplacian by a linear change of variables).
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

/-! ### Coefficients close to the identity -/

section Reflection

/-- The odd reflection of a coefficient field on the half-space $`H`: it is {lean}`b` on $`H`,
$`R \circ b(\rho x) \circ R` below the boundary hyperplane, and $`1` on it, where $`\rho` is the
reflection in the hyperplane and $`R` its linear part. It is written as
$`1 + c x + R \circ c(\rho x) \circ R` with $`c` the deviation $`b - 1` on $`H`, extended by zero.
-/
private def reflectCoeff (a : ℝ)
    (b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) (x : WithLp 2 (ℝ × E)) :
    WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
  ContinuousLinearMap.id ℝ _ +
    (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator
      (fun y => b y - ContinuousLinearMap.id ℝ _) x +
    (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator
        (fun y => b y - ContinuousLinearMap.id ℝ _) (normalReflection E a x) ∘L
      (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The trace pairing is invariant under conjugating both factors by the linear normal
reflection: $`tr ((R \circ B \circ R) \circ (R \circ D \circ R)) = tr (B \circ D)`. -/
private theorem traceCLM_normalLinearReflection_conj_comp
    (B D : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
    traceCLM ℝ (WithLp 2 (ℝ × E))
        (((normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L B ∘L
            (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))) ∘L
          ((normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L D ∘L
            (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)))) =
      traceCLM ℝ (WithLp 2 (ℝ × E)) (B ∘L D) := by
  have hRR : ((normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L B ∘L
          (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))) ∘L
        ((normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L D ∘L
          (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))) =
      (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L (B ∘L D) ∘L
        (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) := by
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc
      (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))
      (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)),
      normalLinearReflection_comp_normalLinearReflection, ContinuousLinearMap.id_comp]
  rw [hRR, ContinuousLinearMap.traceCLM_comp_comp_of_comp_eq_id
    normalLinearReflection_comp_normalLinearReflection]

omit [MeasurableSpace E] [BorelSpace E] in
/-- On the half-space the reflected coefficient is the coefficient itself. -/
private theorem reflectCoeff_of_mem {a : ℝ}
    (b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) {x : WithLp 2 (ℝ × E)}
    (hx : x ∈ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))) :
    reflectCoeff a b x = b x := by
  rw [reflectCoeff, indicator_of_mem hx,
    indicator_of_notMem (normalReflection_notMem_normalHalfSpace hx), ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero, add_zero, add_sub_cancel]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Below the boundary hyperplane the reflected coefficient is $`R \circ b(\rho x) \circ R`. -/
private theorem reflectCoeff_of_mem_normalReflection {a : ℝ}
    (b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) {x : WithLp 2 (ℝ × E)}
    (hx : x ∉ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))
    (hρx : normalReflection E a x ∈ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))) :
    reflectCoeff a b x =
      (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L
        b (normalReflection E a x) ∘L
        (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) := by
  rw [reflectCoeff, indicator_of_notMem hx, indicator_of_mem hρx, add_zero,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.id_comp,
    normalLinearReflection_comp_normalLinearReflection, add_sub_cancel]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Off the half-space and its reflection, the reflected coefficient is the identity. -/
private theorem reflectCoeff_of_notMem {a : ℝ}
    (b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) {x : WithLp 2 (ℝ × E)}
    (hx : x ∉ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))
    (hρx : normalReflection E a x ∉ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))) :
    reflectCoeff a b x = ContinuousLinearMap.id ℝ _ := by
  rw [reflectCoeff, indicator_of_notMem hx, indicator_of_notMem hρx,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero, add_zero]

/-- The reflected coefficient is measurable when {lean}`b` is measurable on the half-space. -/
private theorem aestronglyMeasurable_reflectCoeff {a : ℝ}
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hb : AEStronglyMeasurable b
      ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    AEStronglyMeasurable (reflectCoeff a b) volume := by
  have hc : AEStronglyMeasurable ((normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator
      fun y => b y - ContinuousLinearMap.id ℝ _) volume :=
    (aestronglyMeasurable_indicator_iff (normalHalfSpace (E := E) a).isOpen.measurableSet).2
      (hb.sub aestronglyMeasurable_const)
  have hconj : Continuous fun M : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) =>
      (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L M ∘L
        (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  exact (aestronglyMeasurable_const.add hc).add (hconj.comp_aestronglyMeasurable
    (hc.comp_measurePreserving (measurePreserving_normalReflection a)))

/-- If {lean}`b` is within {lean}`δ` of the identity almost everywhere on the half-space, so is its
odd reflection almost everywhere on the whole space. -/
private theorem ae_norm_reflectCoeff_sub_id_le {a δ : ℝ} (hδ : 0 ≤ δ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hbδ : ∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
      ‖b x - ContinuousLinearMap.id ℝ _‖ ≤ δ) :
    ∀ᵐ x ∂volume, ‖reflectCoeff a b x - ContinuousLinearMap.id ℝ _‖ ≤ δ := by
  have hS := (normalHalfSpace (E := E) a).isOpen.measurableSet
  have hb := (ae_restrict_iff' hS).1 hbδ
  filter_upwards [hb, (measurePreserving_normalReflection a).quasiMeasurePreserving.ae hb]
    with x h₁ h₂
  by_cases hx : x ∈ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  · rw [reflectCoeff_of_mem b hx]
    exact h₁ hx
  · by_cases hρx : normalReflection E a x ∈ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
    · have h := (normalLinearReflection E).norm_comp_comp_symm_sub_id (b (normalReflection E a x))
      rw [normalLinearReflection_symm] at h
      rw [reflectCoeff_of_mem_normalReflection b hx hρx, h]
      exact h₂ hρx
    · rw [reflectCoeff_of_notMem b hx hρx, sub_self, ContinuousLinearMap.opNorm_zero]
      exact hδ

/-- *The reflected equation.* If $`\operatorname{tr}(b\, D^2u) = f` almost everywhere on the
half-space and {lean}`D` is the odd reflection $`D^2u(x) - R \circ D^2u(\rho x) \circ R` of the weak
Hessian of $`u`, then $`\operatorname{tr}(b'(D)) = f'` almost everywhere, where $`b'` is the
reflected coefficient and $`f'` is the odd reflection $`f(x) - f(\rho x)` of {lean}`f`, both
extended by zero off the half-space. -/
private theorem ae_traceCLM_reflectCoeff_comp_eq {a : ℝ}
    {b D G : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)} {f : WithLp 2 (ℝ × E) → ℝ}
    (htr : ∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (b x ∘L G x) = f x)
    (hD : D =ᵐ[volume] fun x =>
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator G x -
        (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L
          (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator G
            (normalReflection E a x) ∘L
          (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))) :
    ∀ᵐ x ∂volume, traceCLM ℝ (WithLp 2 (ℝ × E)) (reflectCoeff a b x ∘L D x) =
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x -
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
          (normalReflection E a x) := by
  set S : Set (WithLp 2 (ℝ × E)) := (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  have ht := (ae_restrict_iff' (normalHalfSpace (E := E) a).isOpen.measurableSet).1 htr
  filter_upwards [hD, ht, (measurePreserving_normalReflection a).quasiMeasurePreserving.ae ht]
    with x hDx h₁ h₂
  rw [hDx]
  by_cases hx : x ∈ S
  · -- `ρ` maps `H` off itself.
    have hρx : normalReflection E a x ∉ S := normalReflection_notMem_normalHalfSpace hx
    simp only [reflectCoeff_of_mem b hx, indicator_of_mem hx, indicator_of_notMem hρx,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, sub_zero, h₁ hx]
  · by_cases hρx : normalReflection E a x ∈ S
    · simp only [reflectCoeff_of_mem_normalReflection b hx hρx, indicator_of_notMem hx,
        indicator_of_mem hρx, zero_sub, ContinuousLinearMap.comp_neg, map_neg,
        traceCLM_normalLinearReflection_conj_comp, h₂ hρx]
    · simp only [reflectCoeff_of_notMem b hx hρx, indicator_of_notMem hx, indicator_of_notMem hρx,
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, sub_zero, map_zero]

/-- *Integrability gain on a half-space for coefficients close to the identity.* Let
$`1 < p, r < \infty`. There is $`\delta > 0`, depending only on {lean}`E`, {lean}`p` and {lean}`r`,
with the following property. Let $`H = \{x \mid a < x_1\}` be a half-space of
$`\mathbb{R} \times E`, and let $`b` be a field of endomorphisms of $`\mathbb{R} \times E`,
measurable on $`H`, with $`\|b(x) - 1\| \le \delta` for almost every $`x \in H`. Let
$`u \in W^{2,p}(H)`, whose first-order part lies in $`W^{1,p}_0(H)`, solve
$`\operatorname{tr}(b\, D^2u) = f` almost everywhere on $`H`, where $`u, f \in L^r(H)`. Then
$`u \in W^{2,r}(H)`: its value is the value of an element $`v` of $`W^{2,r}(H)`, and the weak
Hessians of $`u` and $`v` agree almost everywhere on $`H`. -/
theorem exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_norm_sub_id_le_of_normalHalfSpace
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hr : 1 < r) (hr_top : r ≠ ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℝ) {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)},
      AEStronglyMeasurable b
        ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →
      (∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
        ‖b x - ContinuousLinearMap.id ℝ _‖ ≤ δ) →
      ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2)
        {f : WithLp 2 (ℝ × E) → ℝ},
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace a) p →
        MemLp f r ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →
        MemLp (Wkp.value 2 u : WithLp 2 (ℝ × E) → ℝ) r
          ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →
        (∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
          traceCLM ℝ (WithLp 2 (ℝ × E)) (b x ∘L Wkp.iteratedGradient 1 u x) = f x) →
        ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) r 2,
          (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ)
              =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
            Wkp.value 2 u ∧
          (Wkp.iteratedGradient 1 v : WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1)
              =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
            Wkp.iteratedGradient 1 u := by
  obtain ⟨δ, hδ, hgain⟩ :=
    exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_id_le
      (E := WithLp 2 (ℝ × E)) hp hp_top hr hr_top
  refine ⟨δ, hδ, fun a {b} hb hbδ u {f} hu hf hur htr => ?_⟩
  set S : Set (WithLp 2 (ℝ × E)) := (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  have hS : MeasurableSet S := (normalHalfSpace (E := E) a).isOpen.measurableSet
  have hρ := measurePreserving_normalReflection (E := E) a
  -- The odd reflection `w` of `u` lies in `W^{2,p}(ℝ × E)` and solves the reflected equation,
  -- whose coefficient stays within `δ` of the identity and whose data lie in `Lʳ`.
  obtain ⟨w, hwv, hwD⟩ := Wkp.exists_value_ae_eq_sub_comp_normalReflection u hu
  have hfS : MemLp (S.indicator f) r volume :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hf
  have huS : MemLp (S.indicator (Wkp.value 2 u : WithLp 2 (ℝ × E) → ℝ)) r volume :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hur
  obtain ⟨v₀, hv₀, -⟩ := hgain (reflectCoeff a b) (aestronglyMeasurable_reflectCoeff hb)
    (ae_norm_reflectCoeff_sub_id_le hδ.le hbδ) w _ (hfS.sub (hfS.comp_measurePreserving hρ))
    ((huS.sub (huS.comp_measurePreserving hρ)).ae_eq hwv.symm)
    ((ae_traceCLM_reflectCoeff_comp_eq htr hwD).mono fun x hx => by rwa [← traceCLM_apply])
  -- On `H` the value of `w` is that of `u`, since `ρ` maps `H` off itself.
  have hle : normalHalfSpace (E := E) a ≤ ⊤ := le_top
  have hv : (Wkp.value 2 (Wkp.restrictL hle 2 v₀) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict S] Wkp.value 2 u := by
    filter_upwards [Wkp.value_restrictL_ae hle 2 v₀, ae_restrict_of_ae hv₀,
      ae_restrict_of_ae hwv, ae_restrict_mem hS] with x h₁ h₂ h₃ hx
    rw [h₁, h₂, h₃, indicator_of_mem hx,
      indicator_of_notMem (normalReflection_notMem_normalHalfSpace hx), sub_zero]
  exact ⟨Wkp.restrictL hle 2 v₀, hv, Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hv⟩

end Reflection

/-! ### A general frozen coefficient -/

/-- *Integrability gain on a half-space for coefficients close to a frozen elliptic operator.* Let
$`1 < p, r < \infty`. There is $`\delta > 0`, depending only on {lean}`E`, {lean}`p` and {lean}`r`,
with the following property. Let $`H = \{x \mid a < x_1\}` be a half-space of
$`\mathbb{R} \times E`, let $`A` be an operator on $`\mathbb{R} \times E` with
$`\lambda \|\xi\|^2 \le \langle A \xi, \xi \rangle` and $`0 < \lambda`, and let $`b` be a field of
endomorphisms of $`\mathbb{R} \times E`, measurable on $`H`, with $`\|b(x) - A\| \le \delta \lambda`
for almost every $`x \in H`. Let $`u \in W^{2,p}(H)`, whose first-order part lies in
$`W^{1,p}_0(H)`, solve $`\operatorname{tr}(b\, D^2u) = f` almost everywhere on $`H`, where
$`u, f \in L^r(H)`. Then $`u \in W^{2,r}(H)`: its value is the value of an element $`v` of
$`W^{2,r}(H)`, and the weak Hessians of $`u` and $`v` agree almost everywhere on $`H`.

Neither $`A` nor $`b` need be symmetric. -/
theorem exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_norm_sub_le_of_normalHalfSpace
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hr : 1 < r) (hr_top : r ≠ ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℝ) {A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)} {lam : ℝ},
      0 < lam → (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ) →
      ∀ {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)},
      AEStronglyMeasurable b
        ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →
      (∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
        ‖b x - A‖ ≤ δ * lam) →
      ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2)
        {f : WithLp 2 (ℝ × E) → ℝ},
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace a) p →
        MemLp f r ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →
        MemLp (Wkp.value 2 u : WithLp 2 (ℝ × E) → ℝ) r
          ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →
        (∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
          traceCLM ℝ (WithLp 2 (ℝ × E)) (b x ∘L Wkp.iteratedGradient 1 u x) = f x) →
        ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) r 2,
          (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ)
              =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
            Wkp.value 2 u ∧
          (Wkp.iteratedGradient 1 v : WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1)
              =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
            Wkp.iteratedGradient 1 u := by
  obtain ⟨δ, hδ, hid⟩ :=
    exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_norm_sub_id_le_of_normalHalfSpace (E := E) hp
      hp_top hr hr_top
  refine ⟨δ, hδ, fun a {A lam} hlam hA {b} hb hbA u {f} hu hf hur htr => ?_⟩
  -- A linear change of variables `e` with `e e† = (A + A†) / 2` maps the half-space
  -- `H' = {a / c < x.fst}` onto `H = {a < x.fst}`.
  obtain ⟨e, c, hee, he, hH⟩ := exists_continuousLinearEquiv_preimage_normalHalfSpace hlam hA
  have hq := e.quasiMeasurePreserving_restrict (volume : Measure (WithLp 2 (ℝ × E)))
    ((mapsTo_preimage e _).mono_left (hH a).subset)
  have hMN : (e : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L
      (e.symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) = ContinuousLinearMap.id ℝ _ := by
    ext x; simp
  -- `w = u ∘ e ∈ W^{2,p}(H')` has zero boundary values and weak Hessian `e† D²u(e ·) e`.
  obtain ⟨w, hwv, hwD, hw0⟩ := Wkp.exists_value_ae_eq_comp_continuousLinearEquiv e (hH a) u
  -- It solves `tr (B D²w) = f ∘ e` with `B(y) = e⁻¹ ((b + b†) / 2)(e y) e⁻†` close to `1`.
  obtain ⟨v', hv', -⟩ := hid (a / c)
    (b := fun y => (e.symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L
      ((2⁻¹ : ℝ) • (b (e y) + (b (e y)).adjoint)) ∘L
        (e.symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).adjoint)
    ((ContinuousLinearMap.continuous_conj_symmPart _).comp_aestronglyMeasurable
      (hb.comp_quasiMeasurePreserving hq))
    (by
      filter_upwards [hq.ae hbA] with y hy
      exact ContinuousLinearMap.norm_conj_symmPart_sub_id_le_of_norm_sub_le hlam e hee he hy)
    w (hw0 hu) (hH a ▸ hf.comp_continuousLinearEquiv_restrict_preimage e)
    ((hH a ▸ hur.comp_continuousLinearEquiv_restrict_preimage e).ae_eq hwv.symm)
    (by
      filter_upwards [hwD, hq.ae (Wkp.adjoint_iteratedGradient_one_ae_eq u), hq.ae htr]
        with y h₁ h₂ h₃
      rw [h₁, ContinuousLinearMap.traceCLM_conj_symmPart_comp_of_comp_eq_id hMN _ _ h₂, h₃])
  -- Composing back with `e⁻¹` returns to `u`.
  obtain ⟨v, hvu⟩ := Wkp.exists_value_ae_eq_of_value_ae_eq_comp_continuousLinearEquiv e
    (hH a) (hv'.trans hwv)
  exact ⟨v, hvu, Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hvu⟩

end TauCeti
