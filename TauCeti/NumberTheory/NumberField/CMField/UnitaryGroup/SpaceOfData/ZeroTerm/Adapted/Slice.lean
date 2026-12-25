/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.RationalSlices
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Fourier
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec.Uncurry
import scripts.DocRoles

set_option doc.verso true

/-!
# The rational slices sum to the theta value, and slices of a moved vacuum

Let $`D` be an isotropic splitting of a framed hermitian space $`V` over $`V_0` along $`p`,
$`\theta` a bounded form on $`\mathcal{S}(V)` invariant under the rational vectors of $`V`,
$`\theta_0` a theta functional of $`V_0` for a right-invariant probability measure on the core
quotient, and $`\mu` a right-invariant probability measure on $`\mathbb{A}^p / E^p`, with $`E`
containing primitive fourth and seventh roots of unity. Wiener's bound for the slices makes the
family $`\theta_0(f[\xi])`, $`\xi \in E^p`, summable, so its sum is $`\theta(f)`. For $`g` adapted
to $`t`, the slices of $`\omega(g) \operatorname{vac}` are
$`c |\operatorname{vac}(t^* x)|^2 \operatorname{vac}_0`, and $`c \ne 0` when $`\theta \ne 0`, since
otherwise the zero term would vanish on all translates of $`\omega(g) \operatorname{vac}`.
Superposing translates of the vacuum gives the slices of $`\omega(g) f` for every $`f`.

## Main results

* {forward}`TauCeti.IsotropicSplitting.hasSum_apply_slice_rationalVectors`:
  $`\theta(f) = \sum_{\xi \in E^p} \theta_0(f[\xi])`.
* {forward}`TauCeti.IsotropicSplitting.hasSum_apply_slice_adelicUncurry_map`: for a splitting along
  $`q \times p`, the same expansion over the rational $`q \times p` matrices,
  $`\theta(f) = \sum_{\xi \in M_{q \times p}(E)} \theta_0(f[\xi])`.
* {forward}`TauCeti.IsotropicSplitting.IsAdapted.exists_ne_zero_slice_dataWeilRep_dataVacuum`: for
  $`g` adapted to $`t` and $`\theta \ne 0` there is $`c \ne 0` with
  $`(\omega(g) \operatorname{vac})[x] = c |\operatorname{vac}(t^* x)|^2 \operatorname{vac}_0`.
* {forward}`TauCeti.IsotropicSplitting.IsMixedLaw.eq_slice_iff_hasSum`: the theta sum on a single
  vector with nonzero theta value characterizes the slices among families satisfying the mixed law.
* {forward}`TauCeti.IsotropicSplitting.IsMixedLaw.exists_eq_smul_slice`: for $`\theta \ne 0`, every
  family with the mixed law is a multiple of the slices.
* {forward}`TauCeti.IsotropicSplitting.IsAdapted.exists_ne_zero_slice_dataWeilRep_eq_integral`: for
  $`g` adapted to $`t` and $`\theta \ne 0` there is $`c \ne 0` with
  $`(\omega(g) f)[x] = c \int \langle \varrho(y) \operatorname{vac}, f \rangle \beta_1(x + (x + a_y), b_y) |\operatorname{vac}(t^*(x + a_y))|^2 \varrho(w_y) \operatorname{vac}_0 \, d\lambda(y)`,
  where $`a_y`, $`w_y`, $`b_y` are the coordinates of $`g(y)` in the splitting and $`\lambda` is the
  measure {name (full := TauCeti.WeilData.vacuumMeasure)}`WeilData.vacuumMeasure` of the adelic
  vacuum on $`\mathbb{A}^n`.

## References

Ported from the source's theta expansion lemma for slices and the source's lemma on the slices of a
moved vacuum vector in [src/Lib/Weil/MixedModel/ZeroTerm.lean][ZeroTerm] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean).
{forward (full := TauCeti.IsotropicSplitting.IsMixedLaw.exists_eq_smul_slice)}`IsMixedLaw.exists_eq_smul_slice`
is the first step of [New.Space.Splitting.exists_zeroTerm_omega_eq_smul][ThetaInvariance-250] in
[src/Lib/Weil/MixedModel/ThetaInvariance.lean][ThetaInvariance] of the same repository.

[ZeroTerm]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ZeroTerm.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[ThetaInvariance]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ThetaInvariance.lean
[ThetaInvariance-250]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ThetaInvariance.lean#L250
-/

public section
noncomputable section

open Matrix NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel WeilData

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E p).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)
  (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- *The theta value is the sum of the theta values of the rational slices*:
$`\theta(f) = \sum_{\xi \in E^p} \theta_0(f[\xi])`. Here {lean}`E` contains primitive fourth and
seventh roots of unity, {lean}`θ` is invariant under the rational vectors of {lean}`V`, {lean}`θ₀`
is a theta functional of {lean}`V₀` for a right-invariant probability measure on the core quotient,
and the slices are taken against a right-invariant probability measure {lean}`μ` on
$`\mathbb{A}^p / E^p`. -/
theorem hasSum_apply_slice_rationalVectors (f : W.spaceOfData s) :
    HasSum (fun ξ : p → E ↦
      θ₀ (D.slice W μ θ θ₀ ((FramedHermitianSpace.standard E p).rationalVectors ξ) f)) (θ f) :=
  by
    apply D.hasSum_apply_slice W μ hθ h₄ h₇ hθ₀
    simpa only [IsMixedLaw.rationalSlices_apply] using
      (((D.isMixedLaw_slice W μ hθ hθ₀).rationalSlices W h₄ h₇ f).memℓp.summable_of_one.mapL θ₀)

/-- The theta functional factors through the bounded operator of rational slices:
sum in the smaller space of data before applying its theta functional. -/
theorem eq_comp_tsumCLM_rationalSlices :
    θ = θ₀.comp ((lp.tsumCLM ℂ (p → E) (W.spaceOfData s₀)).comp
      ((D.isMixedLaw_slice W μ hθ hθ₀).rationalSlices W h₄ h₇)) := by
  apply ContinuousLinearMap.ext
  intro f
  let u := (D.isMixedLaw_slice W μ hθ hθ₀).rationalSlices W h₄ h₇ f
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, lp.tsumCLM_apply]
  rw [θ₀.map_tsum u.memℓp.summable_of_one]
  simpa only [u, IsMixedLaw.rationalSlices_apply] using
    (D.hasSum_apply_slice_rationalVectors W μ hθ h₄ h₇ hθ₀ f).tsum_eq.symm

include hθ h₄ h₇ hθ₀ in
/-- *The slices of a moved vacuum.* Let {lean}`g` be adapted to {lean}`t` and $`\theta \ne 0`. There
is $`c \ne 0` with
$`(\omega(g) \operatorname{vac})[x] = c |\operatorname{vac}(t^* x)|^2 \operatorname{vac}_0` for all
$`x \in \mathbb{A}^p`. Here {lean}`E` contains primitive fourth and seventh roots of unity,
{lean}`θ` is invariant under the rational vectors of {lean}`V`, {lean}`θ₀` is a theta functional of
{lean}`V₀` for a right-invariant probability measure on the core quotient, and the slices are taken
against a right-invariant probability measure {lean}`μ` on $`\mathbb{A}^p / E^p`. -/
theorem IsAdapted.exists_ne_zero_slice_dataWeilRep_dataVacuum {g : adelicUnitaryGroup E s}
    {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} (hg : D.IsAdapted g t) (h_ne : θ ≠ 0) :
    ∃ c ≠ (0 : ℂ), ∀ x, D.slice W μ θ θ₀ x (W.dataWeilRep s h₄ h₇ g (W.dataVacuum s)) =
      (c * ‖W.adelicVacuum p
        (((↑t.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2 : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec x)‖
          ^ 2) • W.dataVacuum s₀ := by
  have hT := D.isMixedLaw_slice W μ hθ hθ₀
  obtain ⟨c, hc⟩ := hg.exists_apply_dataWeilRep_dataVacuum_of_isMixedLaw W h₄ h₇ hT
  exact ⟨c, hT.ne_zero_of_apply_dataWeilRep_dataVacuum W h₄ h₇
    (by rw [slice_zero]; exact D.zeroTerm_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne) hc, hc⟩

include hθ h₄ h₇ hθ₀ in
/-- *The slices of a moved vector.* Let {lean}`g` be adapted to {lean}`t`, $`\theta \ne 0`, and
write $`g y = x^{-1}(l a_y + \iota x_0 w_y + k b_y)` in the coordinates {name}`lCoordVec`,
{name}`ιCoordVec` and {name}`kCoordVec` of the splitting. There is $`c \ne 0` with
$`(\omega(g) f)[x] = c \int \langle \varrho(y) \operatorname{vac}, f \rangle \beta_1(x + (x + a_y), b_y) |\operatorname{vac}(t^*(x + a_y))|^2 \varrho(w_y) \operatorname{vac}_0 \, d\lambda(y)`
for all $`x` and $`f`, where $`\lambda` is the measure {lean}`W.vacuumMeasure n` of the adelic
vacuum on $`\mathbb{A}^n`. Here {lean}`E` contains primitive fourth and seventh roots of unity,
{lean}`θ` is invariant under the rational vectors of {lean}`V`, {lean}`θ₀` is a theta functional of
{lean}`V₀` for a right-invariant probability measure on the core quotient, and the slices are taken
against a right-invariant probability measure {lean}`μ` on $`\mathbb{A}^p / E^p`. -/
theorem IsAdapted.exists_ne_zero_slice_dataWeilRep_eq_integral {g : adelicUnitaryGroup E s}
    {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]} (hg : D.IsAdapted g t) (h_ne : θ ≠ 0) :
    ∃ c ≠ (0 : ℂ), ∀ x f, D.slice W μ θ θ₀ x (W.dataWeilRep s h₄ h₇ g f) = c • ∫ y,
      (ReproducingModel.innerSL (W.dataHeisenbergRep s y (W.dataVacuum s)) f *
        adelicHeisenbergDatum p (W.j / 2) W.half_j_mem_skewAdjoint 1
          (x + (x + D.lCoordVec (g • y))) (D.kCoordVec (g • y)) *
        ‖W.adelicVacuum p
          (((↑t.1 : Matrix p p (InfiniteAdeleRing E))ᴴ, (↑t.2 : Matrix p p 𝔸ᶠ[E])ᴴ).adelicMulVec
            (x + D.lCoordVec (g • y)))‖ ^ 2) •
        W.dataHeisenbergRep s₀ (D.ιCoordVec (g • y)) (W.dataVacuum s₀) ∂W.vacuumMeasure n := by
  obtain ⟨c, hc_ne, hc⟩ :=
    IsAdapted.exists_ne_zero_slice_dataWeilRep_dataVacuum D W μ hθ h₄ h₇ hθ₀ hg h_ne
  refine ⟨c, hc_ne, fun x f ↦ ?_⟩
  rw [(D.isMixedLaw_slice W μ hθ hθ₀).apply_dataWeilRep_eq_integral W h₄ h₇ hc x f,
    ← integral_smul]
  congr! 2 with y
  rw [smul_smul]
  congr 1
  ring

include hθ h₄ h₇ hθ₀ in
/-- *The mixed law determines the slices up to a scalar*: for $`\theta \ne 0`, every family of
bounded maps $`T_{\xi} : \mathcal{S}(V) \to \mathcal{S}(V_0)` with the mixed law is $`c` times the
slices. Here {lean}`E` contains primitive fourth and seventh roots of unity, {lean}`θ` is invariant
under the rational vectors of {lean}`V`, {lean}`θ₀` is a theta functional of {lean}`V₀` for a
right-invariant probability measure on the core quotient, and the slices are taken against a
right-invariant probability measure {lean}`μ` on $`\mathbb{A}^p / E^p`. -/
theorem IsMixedLaw.exists_eq_smul_slice (h_ne : θ ≠ 0)
    {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hT : D.IsMixedLaw W T) : ∃ c : ℂ, T = c • D.slice W μ θ θ₀ :=
  hT.exists_eq_smul W h₄ h₇ (D.isMixedLaw_slice W μ hθ hθ₀)
    (by rw [slice_zero]; exact D.zeroTerm_ne_zero W μ hθ h₄ h₇ hθ₀ h_ne)

include hθ h₄ h₇ hθ₀ in
/-- A family satisfying the mixed law agrees with the slices everywhere if and only if its
rational theta sum is correct on one test vector with nonzero theta value. -/
theorem IsMixedLaw.eq_slice_iff_hasSum
    {T : ((p → InfiniteAdeleRing E) × (p → 𝔸ᶠ[E])) → W.spaceOfData s →L[ℂ] W.spaceOfData s₀}
    (hT : D.IsMixedLaw W T) {f : W.spaceOfData s} (hf : θ f ≠ 0) :
    T = D.slice W μ θ θ₀ ↔
      HasSum (fun ξ : p → E ↦ θ₀ (T ((FramedHermitianSpace.standard E p).rationalVectors ξ) f))
        (θ f) := by
  have hs := D.hasSum_apply_slice_rationalVectors W μ hθ h₄ h₇ hθ₀ f
  refine ⟨fun h ↦ h.symm ▸ hs, fun h ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hT.exists_eq_smul_slice D W μ hθ h₄ h₇ hθ₀
    (fun hzero ↦ hf (by rw [hzero]; rfl))
  simp only [Pi.smul_apply, _root_.smul_apply, map_smul] at h
  have hc : c = 1 := mul_right_cancel₀ hf ((hs.const_smul c).unique h |>.trans (one_mul _).symm)
  rw [hc, one_smul]

end IsotropicSplitting

/-! ### The theta expansion along matrices -/

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] [Fintype q]
  [DecidableEq q] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram (q × p))
  {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((q × p → InfiniteAdeleRing E) × (q × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (q × p)).rationalVectors.range))
  [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {θ : W.spaceOfData s →L[ℂ] ℂ} {θ₀ : W.spaceOfData s₀ →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant V.rationalVectors θ)
  {ν₀ : Measure (((n₀ → InfiniteAdeleRing E) × (n₀ → 𝔸ᶠ[E])) ⧸ V₀.rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (hθ₀ : IsThetaFunctional V₀.rationalVectors ν₀ θ₀)

include hθ h₄ h₇ hθ₀ in
/-- *The theta expansion along rational matrices*: for a splitting along $`q \times p`,
$`\theta(f) = \sum_{\xi \in M_{q \times p}(E)} \theta_0(f[\xi])`, the slice at $`\xi` being taken at
the adelic vector of $`\xi`. Here {lean}`E` contains primitive fourth and seventh roots of unity,
{lean}`θ` is invariant under the rational vectors of {lean}`V`, {lean}`θ₀` is a theta functional of
{lean}`V₀` for a right-invariant probability measure on the core quotient, and the slices are taken
against a right-invariant probability measure {lean}`μ` on
$`\mathbb{A}^{q \times p} / E^{q \times p}`. -/
theorem hasSum_apply_slice_adelicUncurry_map (f : W.spaceOfData s) :
    HasSum (fun ξ : Matrix q p E ↦ θ₀ (D.slice W μ θ θ₀
      (adelicUncurry E q p (ξ.map (algebraMap E _), ξ.map (algebraMap E _))) f)) (θ f) := by
  -- Reindex the expansion over `q × p → E` by the bijection `ξ ↦ vec ξᵀ`.
  have h := (Equiv.ofBijective _
    (vec_bijective.comp (transposeAddEquiv q p E).bijective)).hasSum_iff.2
      (D.hasSum_apply_slice_rationalVectors W μ hθ h₄ h₇ hθ₀ f)
  simpa only [Function.comp_def, Equiv.ofBijective_apply, transposeAddEquiv_apply,
    adelicUncurry_map, FramedHermitianSpace.rationalVectors_standard] using h

end IsotropicSplitting

end TauCeti
