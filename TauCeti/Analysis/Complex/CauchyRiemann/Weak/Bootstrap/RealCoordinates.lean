/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex.EquivRealProd
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior elliptic bootstrapping in the real coordinates $`(s, t)`

Strips, cylinders and their ends are parametrized by real coordinates
$`z = (s, t) \in \mathbb{R} \times \mathbb{R}`, and the Sobolev spaces of sections over them (the
Sobolev spaces of sections over strips, the Sobolev spaces of sections over cylinders) give weak
derivatives on open subsets of $`\mathbb{R} \times \mathbb{R}`. Interior elliptic bootstrapping
({name}`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn`) is stated for weak solutions on open subsets
of $`\mathbb{C}`. This file states it in the real coordinates.

Let $`V` be a finite-dimensional real normed space, $`\Omega \subseteq \mathbb{R} \times \mathbb{R}`
open, $`2 < p` and $`\mathcal{l} \le \infty`, and let
$`A : \mathbb{R} \times \mathbb{R} \to V \to \operatorname{End} V` and
$`G : \mathbb{R} \times \mathbb{R} \to V \to V` be of class $`C^{\mathcal{l}}` jointly in $`(z, x)`
on an open set $`W \subseteq (\mathbb{R} \times \mathbb{R}) \times V`. A map $`u`, continuous on
$`\Omega` with graph $`(z, u(z))` in $`W` for $`z \in \Omega`, with a weak derivative $`Du` on
$`\Omega` that is locally $`L^p` on $`\Omega`, such that $`A(z, u z)^2 = -1` and

$`Du(z)(1, 0) + A(z, u(z))(Du(z)(0, 1)) + G(z, u(z)) = 0`

almost everywhere on $`\Omega`, is of class $`C^{\mathcal{l}}` on $`\Omega`
({forward}`TauCeti.contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero`). Read through the
identification $`\mathbb{C} \simeq \mathbb{R} \times \mathbb{R}`, $`s + i t \mapsto (s, t)`
({name}`Complex.equivRealProdCLM`), which preserves Lebesgue measure, $`u` is a weak solution of
$`\partial s u + J(z, u) \partial t u = \eta(z, u)` with $`J = A` and $`\eta = -G`, in the sense of
{name}`TauCeti.IsWeakCauchyRiemannOn`; this transfer holds on any set
$`S \subseteq \mathbb{R} \times \mathbb{R}`, not only on open ones, with the weak derivative taken
on the interior of $`S` ({forward}`TauCeti.isWeakCauchyRiemannOn_comp_equivRealProdCLM`). This
covers the quasilinear equations $`\partial s u + A(z, u) \partial t u + G(z, u) = 0` of strips and
cylinders, such as the Floer equation.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Appendix B.4
  (elliptic bootstrapping).
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- *Weak solutions in real coordinates.* Let $`S \subseteq \mathbb{R} \times \mathbb{R}`, and let
{lean}`u` be continuous on {lean}`S` with a weak derivative {lean}`Du` on the interior of {lean}`S`
that is locally $`L^p` on {lean}`S`. If $`Du(z)(1, 0) + A(z, u(z))(Du(z)(0, 1)) + G(z, u(z)) = 0`
almost everywhere on the interior of {lean}`S`, then, read in the complex coordinate $`z = s + i t`
through {name}`Complex.equivRealProdCLM`, {lean}`u` is a weak solution of
$`\partial s u + A(z, u) \partial t u = -G(z, u)` on the preimage of {lean}`S`, in the sense of
{name}`TauCeti.IsWeakCauchyRiemannOn`. -/
theorem isWeakCauchyRiemannOn_comp_equivRealProdCLM {p : ENNReal} {S : Set (ℝ × ℝ)}
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} {u : ℝ × ℝ → V} (hu : ContinuousOn u S)
    {Du : ℝ × ℝ → ℝ × ℝ →L[ℝ] V} (hDu : HasWeakFDerivOn volume (Opens.interior S) u Du)
    (hDuloc : MemLpLoc p S Du)
    (h : ∀ᵐ z ∂volume.restrict (interior S),
      Du z (1, 0) + A z (u z) (Du z (0, 1)) + G z (u z) = 0) :
    IsWeakCauchyRiemannOn p (Complex.equivRealProdCLM ⁻¹' S)
      (fun z ↦ A (Complex.equivRealProdCLM z)) (fun z v ↦ -G (Complex.equivRealProdCLM z) v)
      (u ∘ Complex.equivRealProdCLM) := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have hint : interior (e ⁻¹' S) = e ⁻¹' interior S := (e.toHomeomorph.preimage_interior S).symm
  have huc : ContinuousOn (u ∘ e) (e ⁻¹' S) := hu.comp e.continuous.continuousOn fun _ hz ↦ hz
  refine isWeakCauchyRiemannOn_iff.2 ⟨huc, huc.memLpLoc, fun z ↦ (Du (e z)).comp
    (e : ℂ →L[ℝ] ℝ × ℝ), hDu.comp_continuousLinearEquiv_of_isAddHaarMeasure e
      fun z hz ↦ ?_, ((e.memLpLoc_comp_right_iff volume volume).2 hDuloc).clm_comp
        ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) V).flip (e : ℂ →L[ℝ] ℝ × ℝ)), ?_⟩
  · rw [Opens.coe_interior, hint] at hz
    exact hz
  · rw [hint]
    filter_upwards [Complex.ae_restrict_preimage_equivRealProdCLM isOpen_interior.measurableSet h]
      with z hz
    rw [← sub_eq_zero, sub_neg_eq_add, ← hz]
    simp [e]

/-- *Interior elliptic bootstrapping in real coordinates.* Let $`2 < p` and
$`\mathcal{l} \le \infty`, let $`\Omega \subseteq \mathbb{R} \times \mathbb{R}` be open, and let
{lean}`A` and {lean}`G` be of class $`C^{\mathcal{l}}` jointly in $`(z, x)` on an open set
$`W \subseteq (\mathbb{R} \times \mathbb{R}) \times V`. If {lean}`u` is continuous on {lean}`Ω`,
with $`(z, u z) \in W` for $`z \in \Omega`, and has a weak derivative {lean}`Du` on {lean}`Ω`,
locally $`L^p` on {lean}`Ω`, with $`A(z, u z)^2 = -1` and
$`Du(z)(1, 0) + A(z, u(z))(Du(z)(0, 1)) + G(z, u(z)) = 0` almost everywhere on {lean}`Ω`, then
{lean}`u` is of class $`C^{\mathcal{l}}` on {lean}`Ω`. -/
theorem contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero {p : ENNReal} (hp : 2 < p) {ℓ : ℕ∞}
    {Ω : Opens (ℝ × ℝ)} {W : Set ((ℝ × ℝ) × V)} (hW : IsOpen W)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V}
    (hA : ContDiffOn ℝ ℓ (fun y : (ℝ × ℝ) × V ↦ A y.1 y.2) W)
    (hG : ContDiffOn ℝ ℓ (fun y : (ℝ × ℝ) × V ↦ G y.1 y.2) W)
    {u : ℝ × ℝ → V} (hu : ContinuousOn u Ω) (huW : ∀ z ∈ Ω, (z, u z) ∈ W)
    {Du : ℝ × ℝ → ℝ × ℝ →L[ℝ] V}
    (hDu : HasWeakFDerivOn volume Ω u Du) (hDuloc : MemLpLoc p Ω Du)
    (hA2 : ∀ᵐ z ∂volume.restrict (Ω : Set (ℝ × ℝ)), A z (u z) * A z (u z) = -1)
    (h : ∀ᵐ z ∂volume.restrict (Ω : Set (ℝ × ℝ)),
      Du z (1, 0) + A z (u z) (Du z (0, 1)) + G z (u z) = 0) :
    ContDiffOn ℝ ℓ u Ω := by
  -- Read everything in the complex coordinate `z = s + i t`, through `e : ℂ ≃ ℝ × ℝ`.
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  set Ω' : Opens ℂ := ⟨e ⁻¹' Ω, Ω.isOpen.preimage e.continuous⟩
  have hweak : IsWeakCauchyRiemannOn p (Ω' : Set ℂ) (fun z ↦ A (e z))
      (fun z v ↦ -G (e z) v) (u ∘ e) :=
    isWeakCauchyRiemannOn_comp_equivRealProdCLM hu (by rwa [Opens.interior_coe]) hDuloc
      (by rwa [Ω.isOpen.interior_eq])
  -- The set on which `A` and `G` are of class `C^ℓ`, read in the complex coordinate.
  set m : ℂ × V → (ℝ × ℝ) × V := fun y ↦ (e y.1, y.2)
  have hm : ContDiff ℝ ℓ m := (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo m (m ⁻¹' W) W := fun _ hy ↦ hy
  have hreg := contDiffOn_of_isWeakCauchyRiemannOn hp (hW.preimage hm.continuous)
    (hA.comp hm.contDiffOn hmaps) ((hG.comp hm.contDiffOn hmaps).neg)
    (fun z hz ↦ huW (e z) hz)
    (Complex.ae_restrict_preimage_equivRealProdCLM Ω.isOpen.measurableSet hA2) hweak
  have h' := hreg.comp e.symm.contDiff.contDiffOn (s := Ω) fun z hz ↦ by simpa [Ω'] using hz
  simpa [Function.comp_def] using h'

end TauCeti
