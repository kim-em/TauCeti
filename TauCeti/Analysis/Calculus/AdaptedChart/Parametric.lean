/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.AdaptedChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Adapted charts depending on a parameter

Let $`\gamma : V \to W` parametrize a submanifold of a normed space $`W` and let $`J (z, \cdot)` be
a field of endomorphisms of $`W` depending on a parameter $`z \in P`, with $`J (z, \cdot)^2 = -1`
along $`\gamma`. The parametric adapted extension
$`\Phi((z, x), y) = (z, \gamma(x) + J(z, \gamma(x))(D\gamma(x)(y)))` is the adapted normal extension
of {name}`TauCeti.adaptedNormalExtension` for $`J (z, \cdot)`, carried along with the parameter. It
is itself a normal extension, of the parametrization $`(z, x) \mapsto (z, \gamma x)` of
$`P \times \gamma (V)` by the frame $`y \mapsto (0, J(z, \gamma(x))(D\gamma(x)(y)))`. When $`J` is
$`C^{\mathcal{l}}` jointly in $`(z, w)` and the image of $`D\gamma(x_0)` is maximal totally real for
$`J(z_0, \gamma(x_0))`, the inverse function theorem inverts $`\Phi` near $`((z_0, x_0), 0)` with a
$`C^{\mathcal{l}}` inverse, jointly in the parameter
({forward}`TauCeti.exists_parametricAdaptedChart`). This is McDuff–Salamon Exercise B.4.10 with
parameters: a family of adapted charts $`\psi_z` depending $`C^{\mathcal{l}}` on $`z`, each adapted
to $`J (z, \cdot)`.

The chart preserves the parameter, in both directions
({forward}`OpenPartialHomeomorph.fst_fst_symm_of_coe_eq_parametricAdaptedNormalExtension`).
Flattening is {name}`OpenPartialHomeomorph.isImage_of_coe_eq_normalExtension` for the normal
extension above. The structure is carried along by the endomorphism field
$`(z, w) \mapsto id \times J (z, w)` ({name}`ContinuousLinearMap.prodMap`), acting as the identity
on the parameter and as $`J(z, w)` on $`W`; pulled back by the chart, it is the identity on the
parameter and the standard structure $`(v, w) \mapsto (-w, v)` on $`V \times V`, along the zero
section
({forward}`OpenPartialHomeomorph.pullbackEnd_prodMap_of_coe_eq_parametricAdaptedNormalExtension`),
and it is $`C^{\mathcal{l}-1}` by {name}`OpenPartialHomeomorph.contDiffOn_pullbackEnd`.

## Main declarations

* {forward}`TauCeti.parametricAdaptedNormalExtension`: the adapted extension carried along a
  parameter.
* {forward}`TauCeti.exists_parametricAdaptedChart`: the inverse function theorem for it.
* {forward}`TauCeti.parametricAdaptedNormalExtension_inl`: in the flat model with the standard
  structure it is the identity, up to the grouping of the coordinates.
* {forward}`OpenPartialHomeomorph.pullbackEnd_prodMap_of_coe_eq_parametricAdaptedNormalExtension`:
  along the zero section the pulled-back structure is standard.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Exercise B.4.10.
-/

public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace TauCeti

section Extension

variable {𝕜 P V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The adapted normal extension carried along a parameter:
$`((z, x), y) \mapsto (z, \gamma(x) + J(z, \gamma(x))(D\gamma(x)(y)))`. It is the normal extension
of the parametrization $`(z, x) \mapsto (z, \gamma x)` by the frame
$`y \mapsto (0, J(z, \gamma(x))(D\gamma(x)(y)))`. -/
def parametricAdaptedNormalExtension (γ : V → W) (J : P × W → W →L[𝕜] W) :
    (P × V) × V → P × W :=
  normalExtension (Prod.map id γ)
    (fun q ↦ (ContinuousLinearMap.inr 𝕜 P W).comp ((J (Prod.map id γ q)).comp (fderiv 𝕜 γ q.2)))

/-- Express the parametric adapted extension as a normal extension. -/
theorem parametricAdaptedNormalExtension_eq_normalExtension (γ : V → W)
    (J : P × W → W →L[𝕜] W) :
    parametricAdaptedNormalExtension γ J = normalExtension (Prod.map id γ)
      (fun q ↦ (ContinuousLinearMap.inr 𝕜 P W).comp
        ((J (Prod.map id γ q)).comp (fderiv 𝕜 γ q.2))) := by
  rw [parametricAdaptedNormalExtension]

/-- The parametric adapted extension is the adapted extension for $`J (z, \cdot)` in the second
component, and keeps the parameter in the first. -/
@[simp]
theorem parametricAdaptedNormalExtension_apply (γ : V → W) (J : P × W → W →L[𝕜] W)
    (p : (P × V) × V) :
    parametricAdaptedNormalExtension γ J p =
      (p.1.1, adaptedNormalExtension γ (fun w ↦ J (p.1.1, w)) (p.1.2, p.2)) := by
  obtain ⟨⟨z, x⟩, y⟩ := p
  simp [parametricAdaptedNormalExtension_eq_normalExtension, normalExtension_apply,
    adaptedNormalExtension_apply]

/-- In the flat model $`V \subseteq V \times V` with the standard structure at every parameter, the
parametric adapted extension forgets nothing: it is $`((z, x), y) \mapsto (z, (x, y))`. -/
@[simp]
theorem parametricAdaptedNormalExtension_inl :
    parametricAdaptedNormalExtension (ContinuousLinearMap.inl 𝕜 V V)
      (fun _ : P × (V × V) ↦ (-ContinuousLinearMap.snd 𝕜 V V).prod
        (ContinuousLinearMap.fst 𝕜 V V)) = fun p ↦ (p.1.1, (p.1.2, p.2)) := by
  funext p
  rw [parametricAdaptedNormalExtension_apply, adaptedNormalExtension_inl, id]

end Extension

section Chart

variable {𝕜 P V W : Type*} [RCLike 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {γ : V → W} {J : P × W → W →L[𝕜] W}

/-- *Parametric adapted charts exist.* Let {lean}`γ` be $`C^{\mathcal{l}+1}` on an open {lean}`U`
and {lean}`J` be $`C^{\mathcal{l}}` jointly in $`(z, w)` on an open $`\Omega \subseteq P \times W`
containing $`(z, \gamma x)` for $`z` in an open {lean}`Z` and $`x \in U`, with $`1 \le \mathcal{l}`.
If at $`x_0 \in U` the tangent map $`D\gamma(x_0)` is injective with image maximal totally real for
{lean}`J (z₀, γ x₀)`, $`z_0 \in Z`, and $`J (z_0, \gamma x_0)^2 = -1`, then the parametric adapted
extension restricts to a partial homeomorphism around $`((z_0, x_0), 0)` with source in
$`(Z \times U) \times V`, target in {lean}`Ω`, and which is $`C^{\mathcal{l}}` with
$`C^{\mathcal{l}}` inverse. -/
theorem exists_parametricAdaptedChart [CompleteSpace P] [CompleteSpace V] [CompleteSpace W]
    {Z : Set P} {U : Set V} {Ω : Set (P × W)} {z₀ : P} {x₀ : V} {ℓ : ℕ∞ω} (hZ : IsOpen Z)
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hz₀ : z₀ ∈ Z) (hx₀ : x₀ ∈ U) (hℓ : 1 ≤ ℓ)
    (hγ : ContDiffOn 𝕜 (ℓ + 1) γ U) (hJ : ContDiffOn 𝕜 ℓ J Ω)
    (hγΩ : ∀ z ∈ Z, ∀ x ∈ U, (z, γ x) ∈ Ω)
    (hsq : ∀ v, J (z₀, γ x₀) (J (z₀, γ x₀) v) = -v) (hinj : Function.Injective (fderiv 𝕜 γ x₀))
    (htr : IsMaximalTotallyReal (J (z₀, γ x₀)).toLinearMap (fderiv 𝕜 γ x₀).range) :
    ∃ e : OpenPartialHomeomorph ((P × V) × V) (P × W),
      ⇑e = parametricAdaptedNormalExtension γ J ∧ ((z₀, x₀), 0) ∈ e.source ∧
      e.source ⊆ (Z ×ˢ U) ×ˢ univ ∧ e.target ⊆ Ω ∧
      ContDiffOn 𝕜 ℓ e e.source ∧ ContDiffOn 𝕜 ℓ e.symm e.target := by
  have hγℓ : ContDiffOn 𝕜 ℓ γ U := hγ.of_le le_self_add
  have hγ₁ : ContDiffAt 𝕜 1 γ x₀ := (hγℓ.contDiffAt (hU.mem_nhds hx₀)).of_le hℓ
  have hJc : ContinuousAt (fun w ↦ J (z₀, w)) (γ x₀) :=
    (hJ.continuousOn.continuousAt (hΩ.mem_nhds (hγΩ z₀ hz₀ x₀ hx₀))).comp
      (Continuous.prodMk_right z₀).continuousAt
  -- The frame of the adapted extension for `J (z₀, ·)` at `(x₀, 0)` is invertible.
  obtain ⟨D, hD⟩ := (isInvertible_fderiv_adaptedNormalExtension_zero_iff hγ₁ hJc hsq hinj).2 htr
  rw [fderiv_adaptedNormalExtension_zero hγ₁ hJc] at hD
  have hZU : MapsTo Prod.snd (Z ×ˢ U) U := fun q hq ↦ hq.2
  have hγ' : ContDiffOn 𝕜 ℓ (Prod.map id γ) (Z ×ˢ U) :=
    contDiffOn_id.prodMap hγℓ
  have hmaps : MapsTo (Prod.map id γ) (Z ×ˢ U) Ω := fun q hq ↦ hγΩ _ hq.1 _ hq.2
  have hA : ContDiffOn 𝕜 ℓ
      (fun q : P × V ↦ (ContinuousLinearMap.inr 𝕜 P W).comp
        ((J (Prod.map id γ q)).comp (fderiv 𝕜 γ q.2))) (Z ×ˢ U) :=
    contDiffOn_const.clm_comp ((hJ.comp hγ' hmaps).clm_comp
      ((hγ.fderiv_of_isOpen hU le_rfl).comp contDiffOn_snd hZU))
  -- The frame of the parametric extension is the identity on `P` times that frame.
  have hframe : ((fderiv 𝕜 (Prod.map id γ) (z₀, x₀)).coprod
      ((ContinuousLinearMap.inr 𝕜 P W).comp
        ((J (z₀, γ x₀)).comp (fderiv 𝕜 γ x₀)))).IsInvertible := by
    have hd := (hasFDerivAt_id (𝕜 := 𝕜) z₀).prodMap (z₀, x₀)
      (hγ₁.differentiableAt one_ne_zero).hasFDerivAt
    refine ⟨(ContinuousLinearEquiv.prodAssoc 𝕜 P V V).trans
      ((ContinuousLinearEquiv.refl 𝕜 P).prodCongr D), ?_⟩
    rw [hd.fderiv]
    refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_
    · simp
    · have h := DFunLike.congr_fun hD (p.1.2, p.2)
      simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply] at h
      simp [← h]
  obtain ⟨e, he, h₀, hsU, htΩ, hc, hcs⟩ :=
    exists_normalExtensionChart (hZ.prod hU) hΩ ⟨hz₀, hx₀⟩ hℓ hγ' hA hmaps hframe
  exact ⟨e, he.trans (parametricAdaptedNormalExtension_eq_normalExtension γ J).symm, h₀, hsU,
    htΩ, hc, hcs⟩

end Chart

end TauCeti

namespace OpenPartialHomeomorph

variable {𝕜 P V W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {γ : V → W} {J : P × W → W →L[𝕜] W} {e : OpenPartialHomeomorph ((P × V) × V) (P × W)}

/-- *The parametric chart preserves the parameter.* -/
theorem fst_fst_symm_of_coe_eq_parametricAdaptedNormalExtension
    (he : ⇑e = TauCeti.parametricAdaptedNormalExtension γ J) {q : P × W} (hq : q ∈ e.target) :
    (e.symm q).1.1 = q.1 := by
  have h := congrArg Prod.fst (e.right_inv hq)
  rwa [he, TauCeti.parametricAdaptedNormalExtension_apply] at h

/-- *The pulled-back structure is standard on the zero section.* At a point $`((z, x), 0)` of the
source of a parametric adapted chart where $`J (z, \cdot)^2 = -1` at {lean}`γ x`, the field
$`(z, w) \mapsto id \times J (z, w)`, acting as the identity on the parameter and as $`J(z, w)` on
{lean}`W`, pulled back by the chart is the identity on the parameter and the standard structure
$`(v, w) \mapsto (-w, v)` on $`V \times V`. -/
theorem pullbackEnd_prodMap_of_coe_eq_parametricAdaptedNormalExtension
    (he : ⇑e = TauCeti.parametricAdaptedNormalExtension γ J) {z : P} {x : V}
    (hx : ((z, x), 0) ∈ e.source) (hγ : ContDiffAt 𝕜 1 γ x) (hJ : ContinuousAt J (z, γ x))
    (hsq : ∀ v, J (z, γ x) (J (z, γ x) v) = -v) (hs : DifferentiableAt 𝕜 e.symm (z, γ x))
    (p : (P × V) × V) :
    e.pullbackEnd (fun q ↦ (ContinuousLinearMap.id 𝕜 P).prodMap (J q)) ((z, x), 0) p =
      ((p.1.1, -p.2), p.1.2) := by
  set S : (P × V) × V →L[𝕜] (P × V) × V :=
    (((ContinuousLinearMap.fst 𝕜 P V).comp (ContinuousLinearMap.fst 𝕜 (P × V) V)).prod
      (-ContinuousLinearMap.snd 𝕜 (P × V) V)).prod
      ((ContinuousLinearMap.snd 𝕜 P V).comp (ContinuousLinearMap.fst 𝕜 (P × V) V)) with hS
  have hd := (hasFDerivAt_id (𝕜 := 𝕜) z).prodMap (z, x)
    (hγ.differentiableAt one_ne_zero).hasFDerivAt
  have hA : ContinuousAt (fun q : P × V ↦ (ContinuousLinearMap.inr 𝕜 P W).comp
      ((J (Prod.map id γ q)).comp (fderiv 𝕜 γ q.2))) (z, x) :=
    continuousAt_const.clm_comp ((ContinuousAt.comp (f := Prod.map id γ) hJ
      (continuousAt_id.prodMap hγ.continuousAt)).clm_comp
      ((hγ.continuousAt_fderiv one_ne_zero).comp continuousAt_snd))
  have h := e.pullbackEnd_of_coe_eq_normalExtension
    (J := fun q ↦ (ContinuousLinearMap.id 𝕜 P).prodMap (J q)) (S := S)
    (he.trans (TauCeti.parametricAdaptedNormalExtension_eq_normalExtension γ J)) hx hd hA
    (fun q ↦ ?_) hs
  · rw [h, hS]
    simp
  · ext
    · simp [hS]
    · simp only [hS, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply, Prod.snd_add, ContinuousLinearMap.coe_prodMap',
        Prod.map_apply, id_eq, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        neg_apply, map_add, map_neg, hsq]
      abel

end OpenPartialHomeomorph
