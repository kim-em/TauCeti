/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm
public import TauCeti.Analysis.Fourier.CompactAbelian
import scripts.DocRoles

set_option doc.verso true

/-!
# The theta functional as a sum of rational slices

Let $`D` be an isotropic splitting of a framed hermitian space $`V` over $`V_0` along $`p`,
$`\theta` a bounded form on $`\mathcal{S}(V)` invariant under the rational vectors of $`V`,
$`\theta_0` a theta functional of $`V_0` and $`\mu` a right-invariant probability measure on
$`\mathbb{A}^p / E^p`. The numbers $`\theta_0(f[\xi])`, $`\xi \in E^p`, are the Fourier coefficients
of the periodic function $`b \mapsto \theta(\varrho(x^{-1} k b) f)` on $`\mathbb{A}^p / E^p`. So
when they are summable their sum is the value $`\theta(f)` of that function at $`0`, and if the zero
term vanished, every such function would vanish, and with it $`\theta`.

## Main results

* {forward}`TauCeti.IsotropicSplitting.apply_slice_rationalVectors`: $`\theta_0(f[\xi])` is the
  integral against $`\mu` of $`b \mapsto \theta(\varrho(x^{-1} k b) f)` times the character of
  $`-\xi`, so for invariant probability $`\mu` the Fourier coefficient of that function at the
  character of $`-\xi`.
* {forward}`TauCeti.IsotropicSplitting.hasSum_apply_slice`: if the family $`\theta_0(f[\xi])` is
  summable, its sum is $`\theta(f)`.
* {forward}`TauCeti.IsotropicSplitting.zeroTerm_ne_zero`: for $`\theta \ne 0` the zero term is not
  $`0`.

## References

Ported from the source's summation lemma for theta slices (hasSum for the theta slice) and the
source's lemma that the zero term does not vanish in
[src/Lib/Weil/MixedModel/ZeroTerm.lean][ZeroTerm] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). The source derives the summability of the coefficients from
Wiener's bound; here it is a hypothesis of the summation formula, and the non-vanishing of the zero
term is proved without it, from the uniqueness of Fourier coefficients.

[ZeroTerm]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ZeroTerm.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel WeilData

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)

variable {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  [IsFiniteMeasure μ] {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- *The rational slices are Fourier coefficients*: $`\theta_0(f[\xi])` is the integral against
{lean}`μ` over $`b \in \mathbb{A}^p / E^p` of $`\chi_{-\xi}(b) \cdot \theta(\varrho(x^{-1} k b) f)`,
where $`\chi_{\xi}(b) = \beta_1(\xi, b)^2` for the datum $`\beta_1` of the standard signs on
$`\mathbb{A}^p`. When {lean}`μ` is the invariant probability measure this is the Fourier coefficient
of $`b \mapsto \theta(\varrho(x^{-1} k b) f)` at $`\chi_{-\xi}`. Here {lean}`E` contains primitive
fourth and seventh roots of unity, {lean}`θ` is invariant under the rational vectors of {lean}`V`,
{lean}`θ₀` is a theta functional of {lean}`V₀` for a right-invariant probability measure on the core
quotient, and {lean}`μ` is a finite measure on $`\mathbb{A}^p / E^p`. -/
theorem apply_slice_rationalVectors (f : W.spaceOfData s) (ξ : p → E) :
    θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ) f) =
      ∫ q, ((W.isSelfDualLattice_rationalVectors
        (FramedHermitianSpace.standard E p)).characterFamily (-ξ) q : ℂ) *
        θ (W.dataHeisenbergRep s (D.kVec (Quotient.out q)) f) ∂μ := by
  have h := D.apply_dataHeisenbergRep_zeroTerm W μ hθ h₄ h₇ hθ₀
    (W.dataHeisenbergRep s (D.lVec ((FramedHermitianSpace.standard E p).rationalVectors ξ)) f) 0
  rw [HeisenbergDatum.Representation.zero_apply] at h
  have h_inv (g : W.spaceOfData s) :
      θ (W.dataHeisenbergRep s (V.rationalVectors (D.l *ᵥ ξ)) g) = θ g := by
    simpa only [dataHeisenbergRep_eq] using hθ.apply_heisenbergRep _ g
  have h_phase (b : (p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) :
      adelicHeisenbergDatum n (W.j / 2) W.half_j_mem_skewAdjoint s (D.kVec b)
          (D.lVec ((FramedHermitianSpace.standard E p).rationalVectors ξ)) =
        adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1
          ((FramedHermitianSpace.standard E p).rationalVectors (-ξ)) b := by
    rw [map_neg, ← D.adelicHeisenbergDatum_lVec_kVec, map_neg, HeisenbergDatum.neg_apply]
  rw [slice_apply, h]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  -- Move `ϱ(x⁻¹ l ξ)` to the left, where `θ` absorbs it; the commutator is `χ_{-ξ}(b)`.
  dsimp only
  rw [map_zero, zero_add, HeisenbergDatum.Representation.apply_apply_comm, map_smul, h_phase,
    lVec_rationalVectors, h_inv, HeisenbergDatum.IsSelfDualLattice.coe_characterFamily_apply,
    smul_eq_mul]

variable [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]

include hθ h₄ h₇ hθ₀ in
/-- *The theta value is the sum of the theta values of the rational slices*: if the family
$`\theta_0(f[\xi])`, $`\xi \in E^p`, is summable, its sum is $`\theta(f)`. Here {lean}`E` contains
primitive fourth and seventh roots of unity, {lean}`θ` is invariant under the rational vectors of
{lean}`V`, {lean}`θ₀` is a theta functional of {lean}`V₀` for a right-invariant probability measure
on the core quotient, and the slices are taken against a right-invariant probability measure
{lean}`μ` on $`\mathbb{A}^p / E^p`. -/
theorem hasSum_apply_slice {f : W.spaceOfData s}
    (hf : Summable fun ξ : p → E ↦
      θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ) f)) :
    HasSum (fun ξ : p → E ↦
      θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ) f)) (θ f) := by
  set hφ := W.isSelfDualLattice_rationalVectors (FramedHermitianSpace.standard E p)
  have h_inv := D.apply_dataHeisenbergRep_kVec_of_mem W hθ
  -- Fourier inversion at `0` for `q ↦ θ(ϱ(x⁻¹ k b) f)`.
  have h := hφ.characterFamily.hasSum_addChar_mul μ hφ.continuous_characterFamily_apply
    hφ.injective_characterFamily hφ.eq_zero_of_forall_characterFamily_eq_one
    ((W.dataHeisenbergRep s).continuous_apply_map_out (D.adelicHeisenbergDatum_kVec_kVec _ _)
      h_inv f) hf (fun ξ ↦ D.apply_slice_rationalVectors W μ hθ h₄ h₇ hθ₀ f ξ) 0
  simpa only [AddChar.map_zero_eq_one, Circle.coe_one, one_mul,
    h_inv _ ((QuotientAddGroup.eq_zero_iff _).1 (QuotientAddGroup.out_eq' 0))] using h

include hθ h₄ h₇ hθ₀ in
/-- *The zero term is not zero* for a nonzero form {lean}`θ` invariant under the rational vectors of
{lean}`V`, if {lean}`E` contains primitive fourth and seventh roots of unity, {lean}`θ₀` is a theta
functional of {lean}`V₀` for a right-invariant probability measure on the core quotient, and
{lean}`μ` is a right-invariant probability measure on $`\mathbb{A}^p / E^p`. -/
theorem zeroTerm_ne_zero (h_ne : θ ≠ 0) : D.zeroTerm W μ θ θ₀ ≠ 0 := by
  intro h_zero
  refine h_ne (ContinuousLinearMap.ext fun f ↦ ?_)
  have h_slice (ξ : p → E) :
      θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ) f) = 0 := by
    simp [slice_apply, h_zero]
  have h := D.hasSum_apply_slice W μ hθ h₄ h₇ hθ₀ (f := f)
    (by simpa only [h_slice] using summable_zero)
  simp only [h_slice] at h
  exact h.unique hasSum_zero

end IsotropicSplitting

end TauCeti
