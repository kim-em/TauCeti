/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Basic
public import TauCeti.Data.Matrix.Countable
public import TauCeti.NumberTheory.NumberField.Countable
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RationalInvariance
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.Vacuum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Rational
import scripts.DocRoles

set_option doc.verso true

/-!
# Terms of the theta kernel of a pair at rational matrices

Let $`D` be an isotropic splitting of a framed hermitian space $`V` (signs $`s` on $`n`) over $`V_0`
(signs $`s_0` on $`n_0`) along $`p`, and $`T = (J_T, x_T)` a framed hermitian space of signs $`s'`
on $`n'`. For automorphic characters $`a`, $`b` of $`U(1)`, the Weil representation $`\omega_{a,b}`
of the pair acts on the space of data of $`\operatorname{Hom}(V, T)`
({name}`TauCeti.WeilData.pairWeilRep`). The *term* of the theta kernel at a rational $`n' \times p`
matrix $`\xi` is

  $`\theta_\xi(f; g, h) = \theta_0((\omega_{a,b}(g, h) f)[x_T^{-1} \xi])`,

the theta value of the matrix slice ({name}`TauCeti.IsotropicSplitting.homSlice`) at
$`x_T^{-1} \xi`. When $`\theta` is invariant under the rational vectors of
$`\operatorname{Hom}(V, T)` and $`\theta_0` is a theta functional of $`\operatorname{Hom}(V_0, T)`,
the theta kernel $`\theta(\omega_{a,b}(g, h) f)` is the sum of its terms. A datum has *integrable
terms* at $`g` against a weight $`y` on $`G(s')` when
$`\int \sum_\xi |\theta_\xi(f; g, h) y(h)| \, d\nu(h) < \infty`; then the integral of the kernel
against $`y` is the sum of the integrals of the terms. Rational points $`\gamma \in U(J_T)(E)` of
the target group permute the terms: $`\theta_{\gamma\xi}(f; g, \gamma h) = \theta_\xi(f; g, h)`. For
fixed $`g`, the sum of the absolute values of the terms has moderate growth in $`h`:
$`\sum_\xi |\theta_\xi(f; g, h)| \le C \|f\| \operatorname{ht}_T(h)^B`.

## Main definitions

* {forward}`TauCeti.IsotropicSplitting.thetaTerm`: the term $`\theta_\xi(f; g, h)`.
* {forward}`TauCeti.IsotropicSplitting.HasIntegrableTerms`: integrability of
  $`h \mapsto \sum_\xi |\theta_\xi(f; g, h) y(h)|`.

## Main results

* {forward}`TauCeti.IsotropicSplitting.hasSum_thetaTerm`:
  $`\theta(\omega_{a,b}(g, h) f) = \sum_\xi \theta_\xi(f; g, h)`.
* {forward}`TauCeti.IsotropicSplitting.HasIntegrableTerms.summable_norm_integral`: for data with
  integrable terms, $`\sum_\xi \left|\int \theta_\xi(f; g, h) y(h) \, d\nu(h)\right| < \infty`.
* {forward}`TauCeti.IsotropicSplitting.HasIntegrableTerms.integral_mul_eq_tsum`:
  $`\int \theta(\omega_{a,b}(g, h) f) y(h) \, d\nu(h) = \sum_\xi \int \theta_\xi(f; g, h) y(h) \, d\nu(h)`
  for data with integrable terms.
* {forward}`TauCeti.IsotropicSplitting.thetaTerm_mul_rationalEmbedding_mul`:
  $`\theta_{\gamma\xi}(f; g, \gamma h) = \theta_\xi(f; g, h)` for $`\gamma \in U(J_T)(E)`.
* {forward}`TauCeti.IsotropicSplitting.exists_tsum_enorm_thetaTerm_le`:
  $`\sum_\xi |\theta_\xi(f; g, h)| \le C \|f\| \operatorname{ht}_T(h)^B` for fixed $`g`.

## Attribution

Ported from the source's definition New.Space.Splitting.thetaTerm, the source's definition
New.Space.Splitting.HasIntegrableTerms, the source's lemma
[New.Space.Splitting.thetaTerm\_ratEmbed\_mul][ThetaIntegrals-89] and the source's lemma
[New.Space.Splitting.exists\_tsum\_thetaTerm\_le][ThetaIntegrals-134] in
[src/Lib/Weil/DualPair/ThetaIntegrals.lean][ThetaIntegrals] of
leanprover-community/riemann-hypothesis at [bc0e48a9c6][riemannhypothesis-bc0e48a]
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean). There $`\theta` and $`\theta_0` are the theta functionals and
the measure on $`[T]` is the quotient measure; here they are parameters. The source applies the
expansion of the kernel over the terms inside the proofs that use it; here it is stated
({forward (full := TauCeti.IsotropicSplitting.hasSum_thetaTerm)}`hasSum_thetaTerm`,
{forward (full := TauCeti.IsotropicSplitting.HasIntegrableTerms.integral_mul_eq_tsum)}`HasIntegrableTerms.integral_mul_eq_tsum`).

[ThetaIntegrals]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ThetaIntegrals.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[ThetaIntegrals-89]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ThetaIntegrals.lean#L89
[ThetaIntegrals-134]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/ThetaIntegrals.lean#L134
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ENNReal

namespace TauCeti

namespace IsotropicSplitting

open ReproducingModel WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype n'] [DecidableEq n'] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {s' : n' → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)
  (T : FramedHermitianSpace E s') {Φ : CMType E} (W : WeilData Φ)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range))
  (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (θ₀ : W.spaceOfData (pairSigns s' s₀) →L[ℂ] ℂ)
  (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- The *term* $`\theta_\xi(f; g, h) = \theta_0((\omega_{a,b}(g, h) f)[x_T^{-1} \xi])` of the theta
kernel of the pair at a rational $`n' \times p` matrix {lean}`ξ`: the value of {lean}`θ₀` at the
matrix slice ({name}`TauCeti.IsotropicSplitting.homSlice`) at $`x_T^{-1} \xi` of
$`\omega_{a,b}(g, h) f`. -/
def thetaTerm (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s) (ξ : Matrix n' p E)
    (h : adelicUnitaryGroup E s') : ℂ :=
  θ₀ (D.homSlice T W μ θ θ₀
    (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
      ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _))
    (W.pairWeilRep s s' a b h₄ h₇ (g, h) f))

theorem thetaTerm_def (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s)
    (ξ : Matrix n' p E) (h : adelicUnitaryGroup E s') :
    D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h = θ₀ (D.homSlice T W μ θ θ₀
      (((T.frame.1⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _),
        ((T.frame.2⁻¹ : GL n' _) : Matrix n' n' _) * ξ.map (algebraMap E _))
      (W.pairWeilRep s s' a b h₄ h₇ (g, h) f)) :=
  (rfl)

/-- Each term is continuous in the second variable. -/
@[fun_prop]
theorem continuous_thetaTerm (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s)
    (ξ : Matrix n' p E) : Continuous fun h ↦ D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h := by
  simp only [thetaTerm_def]
  fun_prop

section Integrable

variable [MeasurableSpace (adelicUnitaryGroup E s')]

/-- A datum {lean}`f` has *integrable terms* at {lean}`g` against a weight {lean}`y` on $`G(s')`,
for a measure {lean}`ν` on $`G(s')`, if
$`\int \sum_\xi |\theta_\xi(f; g, h) y(h)| \, d\nu(h) < \infty`, the sum running over the rational
$`n' \times p` matrices $`\xi`. For the quotient measure of $`\Gamma_T \backslash G(s')` this is
integrability of the sum of the terms over $`[T]`. -/
def HasIntegrableTerms (ν : Measure (adelicUnitaryGroup E s')) (f : W.spaceOfData (pairSigns s' s))
    (g : adelicUnitaryGroup E s) (y : adelicUnitaryGroup E s' → ℂ) : Prop :=
  ∫⁻ h, ∑' ξ : Matrix n' p E, ‖D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h‖ₑ ∂ν < ∞

theorem hasIntegrableTerms_iff (ν : Measure (adelicUnitaryGroup E s'))
    (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s)
    (y : adelicUnitaryGroup E s' → ℂ) :
    D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν f g y ↔
      ∫⁻ h, ∑' ξ : Matrix n' p E, ‖D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h‖ₑ ∂ν < ∞ :=
  Iff.rfl

/-- If {lean}`f` has integrable terms at {lean}`g` against a measurable weight {lean}`y`, the
integrals $`\int \theta_\xi(f; g, h) y(h) \, d\nu(h)` of the terms are absolutely summable over the
rational $`n' \times p` matrices $`\xi`. -/
theorem HasIntegrableTerms.summable_norm_integral [OpensMeasurableSpace (adelicUnitaryGroup E s')]
    {ν : Measure (adelicUnitaryGroup E s')} {f : W.spaceOfData (pairSigns s' s)}
    {g : adelicUnitaryGroup E s} {y : adelicUnitaryGroup E s' → ℂ}
    (hf : D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν f g y) (hy : AEStronglyMeasurable y ν) :
    Summable fun ξ : Matrix n' p E ↦ ‖∫ h, D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h ∂ν‖ := by
  have h_meas (ξ : Matrix n' p E) :
      AEStronglyMeasurable (fun h ↦ D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h) ν :=
    (D.continuous_thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ).aestronglyMeasurable.mul hy
  have hne : ∑' ξ : Matrix n' p E,
      ‖∫ h, D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h ∂ν‖ₑ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ((D.hasIntegrableTerms_iff T W μ θ θ₀ a b h₄ h₇ ν f g y).mp hf).ne ?_
    rw [lintegral_tsum fun ξ ↦ (h_meas ξ).eNorm]
    exact tsum_le_tsum fun ξ ↦ eNorm_integral_le_lintegral_eNorm _
  simpa only [toReal_eNorm] using ENNReal.summable_toReal hne

end Integrable

section Expansion

variable {θ θ₀} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsProbabilityMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- *The theta kernel is the sum of its terms*:
$`\theta(\omega_{a,b}(g, h) f) = \sum_\xi \theta_\xi(f; g, h)` over the rational $`n' \times p`
matrices $`\xi`. Here {lean}`E` contains primitive fourth and seventh roots of unity, {lean}`θ` is
invariant under the rational vectors of $`\operatorname{Hom}(V, T)`, {lean}`θ₀` is a theta
functional of $`\operatorname{Hom}(V_0, T)` for a right-invariant probability measure on its core
quotient, and the slices are taken against a right-invariant probability measure {lean}`μ` on
$`\mathbb{A}^{n' \times p} / E^{n' \times p}`. -/
theorem hasSum_thetaTerm (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s)
    (h : adelicUnitaryGroup E s') :
    HasSum (fun ξ ↦ D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h)
      (θ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f)) :=
  D.hasSum_apply_homSlice T W μ hθ h₄ h₇ hθ₀ _

include hθ hθ₀ in
/-- *Integrating the kernel term by term.* If {lean}`f` has integrable terms at {lean}`g` against a
weight {lean}`y`, then
$`\int \theta(\omega_{a,b}(g, h) f) y(h) \, d\nu(h) = \sum_\xi \int \theta_\xi(f; g, h) y(h) \, d\nu(h)`.
The hypotheses on {lean}`E`, {lean}`θ`, {lean}`θ₀` and {lean}`μ` are those of
{name}`TauCeti.IsotropicSplitting.hasSum_thetaTerm`. -/
theorem HasIntegrableTerms.integral_mul_eq_tsum [MeasurableSpace (adelicUnitaryGroup E s')]
    [OpensMeasurableSpace (adelicUnitaryGroup E s')]
    {ν : Measure (adelicUnitaryGroup E s')} {f : W.spaceOfData (pairSigns s' s)}
    {g : adelicUnitaryGroup E s} {y : adelicUnitaryGroup E s' → ℂ}
    (hf : D.HasIntegrableTerms T W μ θ θ₀ a b h₄ h₇ ν f g y) (hy : AEStronglyMeasurable y ν) :
    ∫ h, θ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) * y h ∂ν =
      ∑' ξ : Matrix n' p E, ∫ h, D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h ∂ν := by
  have h_meas (ξ : Matrix n' p E) :
      AEStronglyMeasurable (fun h ↦ D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h) ν :=
    (D.continuous_thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ).aestronglyMeasurable.mul hy
  -- The kernel times `y` is the sum of the terms times `y`.
  have h_sum (h : adelicUnitaryGroup E s') : θ (W.pairWeilRep s s' a b h₄ h₇ (g, h) f) * y h =
      ∑' ξ : Matrix n' p E, D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h * y h :=
    ((D.hasSum_thetaTerm T W μ a b h₄ h₇ hθ hθ₀ f g h).mul_right (y h)).tsum_eq.symm
  simp only [h_sum]
  refine integral_tsum h_meas ?_
  rw [← lintegral_tsum fun ξ ↦ (h_meas ξ).eNorm]
  exact hf.ne

end Expansion

section Invariance

open GlobalNumberFields

variable {θ θ₀} [μ.IsAddRightInvariant] (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)
  {ν₀ : Measure (((n' × n₀ → InfiniteAdeleRing E) × (n' × n₀ → 𝔸ᶠ[E])) ⧸
    (V₀.hom T).rationalVectors.range)}
  [IsFiniteMeasure ν₀] [ν₀.IsAddRightInvariant]
  (hθ₀ : IsThetaFunctional (V₀.hom T).rationalVectors ν₀ θ₀)

include hθ hθ₀ in
/-- *The terms are invariant under rational points of the target group*:
$`\theta_{\gamma\xi}(f; g, \gamma h) = \theta_\xi(f; g, h)` for $`\gamma \in U(J_T)(E)`, where
$`\gamma h` is the product with the adelic point $`x_T^{-1} \gamma x_T` of {lean}`γ`. Here {lean}`θ`
is invariant under the rational vectors of $`\operatorname{Hom}(V, T)`, {lean}`θ₀` is a theta
functional of $`\operatorname{Hom}(V_0, T)` for a finite right-invariant measure on its core
quotient, and the slices are taken against a right-invariant measure {lean}`μ` on
$`\mathbb{A}^{n' \times p} / E^{n' \times p}`. -/
theorem thetaTerm_mul_rationalEmbedding_mul (γ : unitaryGroupOf T.gram)
    (f : W.spaceOfData (pairSigns s' s)) (g : adelicUnitaryGroup E s) (ξ : Matrix n' p E)
    (h : adelicUnitaryGroup E s') :
    D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g (((γ : GL n' E) : Matrix n' n' E) * ξ)
        (T.rationalEmbedding γ * h) =
      D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h := by
  have hγ : T.rationalEmbedding γ ∈ T.rationalPoints := by
    rw [FramedHermitianSpace.rationalPoints_def]
    exact MonoidHom.mem_range.2 ⟨γ, rfl⟩
  -- `(1, γ)` is the Levi element `m(1, 1)` paired with `γ`, so it moves the slice at `x_T⁻¹ γ ξ`
  -- to `ω(1, γ)` of the slice at `γ⁻¹ x_T⁻¹ γ ξ = x_T⁻¹ ξ`, with the character `a υ^{-|p|}`.
  have h_levi := D.homSlice_pairWeilRep_adelicLevi T W μ hθ h₄ h₇ hθ₀
    (a / HeckeCharacter.normOneAutomorphicRestriction W.υ ^ Fintype.card p) b 1 1
    (T.rationalEmbedding γ)
  -- At `m = 1` the scalar of the Levi law is `1`.
  have h_one : IdeleGroup.ofInfiniteIdele (𝓞 E) E
      (GeneralLinearGroup.det (1 : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]).1) *
        IdeleGroup.ofFiniteIdele (𝓞 E) E
          (GeneralLinearGroup.det (1 : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]).2) = 1 := by
    rw [Prod.fst_one, Prod.snd_one, map_one, map_one, map_one, map_one, mul_one]
  rw [← QuotientGroup.mk_mul, h_one, QuotientGroup.mk_one] at h_levi
  simp only [map_one, Units.val_one, inv_one, NNReal.coe_one, Real.sqrt_one, Complex.ofReal_one,
    one_pow, mul_one, one_smul, div_mul_cancel, Prod.mk_one_one, Prod.fst_one, Prod.snd_one,
    Matrix.mul_one] at h_levi
  rw [thetaTerm_def, thetaTerm_def, ← one_mul g, ← Prod.mk_mul_mk, map_mul, mul_apply_eq_comp,
    one_mul, h_levi, pairWeilRep_of_mem_rationalPoints W _ b h₄ h₇ (one_mem V₀.rationalPoints) hγ,
    hθ₀.isLatticeInvariant.apply_dataWeilRep_of_mem_rationalPoints W h₄ h₇
      (onHom_mem_rationalPoints_hom V₀ T (one_mem V₀.rationalPoints) hγ)]
  -- `(x_T⁻¹ γ x_T)⁻¹ (x_T⁻¹ γ ξ) = x_T⁻¹ ξ`.
  rw [FramedHermitianSpace.coe_rationalEmbedding, Matrix.map_mul, Matrix.map_mul,
    ← GeneralLinearGroup.val_map_apply, ← GeneralLinearGroup.val_map_apply]
  simp only [← Matrix.mul_assoc, ← Units.val_mul, _root_.mul_inv_rev, inv_inv, mul_assoc,
    mul_inv_cancel_left, inv_mul_cancel, mul_one]

include hθ hθ₀ in
/-- *The terms have moderate growth in the target variable*: for each $`g \in G(s)` there are
$`C \ge 0` and $`B` with $`\sum_\xi |\theta_\xi(f; g, h)| \le C \|f\| \operatorname{ht}_T(h)^B` for
all data $`f` and all $`h \in G(s')`, the sum running over the rational $`n' \times p` matrices
$`\xi`. Here {lean}`E` contains primitive fourth and seventh roots of unity, {lean}`θ` is invariant
under the rational vectors of $`\operatorname{Hom}(V, T)`, {lean}`θ₀` is a theta functional of
$`\operatorname{Hom}(V_0, T)` for a finite right-invariant measure on its core quotient, and the
slices are taken against a right-invariant measure {lean}`μ` on
$`\mathbb{A}^{n' \times p} / E^{n' \times p}`. -/
theorem exists_tsum_enorm_thetaTerm_le (g : adelicUnitaryGroup E s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ B : ℕ, ∀ (f : W.spaceOfData (pairSigns s' s))
      (h : adelicUnitaryGroup E s'), ∑' ξ : Matrix n' p E,
        ‖D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h‖ₑ ≤
          ENNReal.ofReal (C * ‖f‖ * T.height h ^ B) := by
  -- A rational translate `δ h` where `ω_{a,b}(g, δ h)` is bounded by a power of `ht_T(h)`, and
  -- Wiener's bound for the slices of the induced splitting.
  obtain ⟨A, hA⟩ :=
    (T.eventually_exists_norm_le_two_pow_mul_height_pow (W.pairWeilRep s s' a b h₄ h₇) g).exists
  obtain ⟨M, hM⟩ :=
    ((D.homSource T).isMixedLaw_slice W μ hθ hθ₀).exists_tsum_enorm_rationalVectors_le W h₄ h₇
  refine ⟨‖θ₀‖ * M * 2 ^ A, by positivity, A, fun f h ↦ ?_⟩
  obtain ⟨γ, hγ, hδ⟩ := hA h
  rw [FramedHermitianSpace.rationalPoints_def] at hγ
  obtain ⟨δ, rfl⟩ := MonoidHom.mem_range.1 hγ
  set F := W.pairWeilRep s s' a b h₄ h₇ (g, T.rationalEmbedding δ * h) f
  set v : Matrix n' p E → n' × p → E :=
    fun ξ ↦ vec (((δ : GL n' E) : Matrix n' n' E) * ξ)ᵀ
  have hv : Function.Injective v :=
    vec_bijective.injective.comp ((transposeAddEquiv n' p E).injective.comp
      (Matrix.mul_right_injective_of_invertible _))
  have hF : ‖F‖ₑ ≤ ENNReal.ofReal (2 ^ A * T.height h ^ A) * ‖f‖ₑ := by
    have h_op := ((W.pairWeilRep s s' a b h₄ h₇).toContRepresentation
      (g, T.rationalEmbedding δ * h)).le_opENorm f
    rw [ContinuousRep.toContRepresentation_apply] at h_op
    refine h_op.trans ?_
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hδ
  -- `δ` permutes the terms, and each term is `θ₀` of a slice of `F` at a rational vector.
  calc ∑' ξ : Matrix n' p E, ‖D.thetaTerm T W μ θ θ₀ a b h₄ h₇ f g ξ h‖ₑ
      = ∑' ξ : Matrix n' p E, ‖θ₀ ((D.homSource T).slice W μ θ θ₀
          ((FramedHermitianSpace.standard E (n' × p)).rationalVectors (v ξ)) F)‖ₑ := by
        refine tsum_congr fun ξ ↦ ?_
        rw [← D.thetaTerm_mul_rationalEmbedding_mul T W μ a b h₄ h₇ hθ hθ₀ δ, thetaTerm_def,
          homSlice_inv_frame_mul_map]
    _ ≤ ∑' ξ : Matrix n' p E, ‖θ₀‖ₑ * ‖(D.homSource T).slice W μ θ θ₀
          ((FramedHermitianSpace.standard E (n' × p)).rationalVectors (v ξ)) F‖ₑ :=
        tsum_le_tsum fun _ ↦ θ₀.le_opENorm _
    _ ≤ ‖θ₀‖ₑ * ∑' η : n' × p → E, ‖(D.homSource T).slice W μ θ θ₀
          ((FramedHermitianSpace.standard E (n' × p)).rationalVectors η) F‖ₑ := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact tsum_comp_le_tsum_of_injective hv fun η ↦ ‖(D.homSource T).slice W μ θ θ₀
          ((FramedHermitianSpace.standard E (n' × p)).rationalVectors η) F‖ₑ
    _ ≤ ‖θ₀‖ₑ * (M * (ENNReal.ofReal (2 ^ A * T.height h ^ A) * ‖f‖ₑ)) := by
        grw [hM F, hF]
    _ = ENNReal.ofReal (‖θ₀‖ * M * 2 ^ A * ‖f‖ * T.height h ^ A) := by
        have hh := (T.height_pos h).le
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul,
          ← ENNReal.ofReal_mul, ← ENNReal.ofReal_mul]
        · congr 1
          ring
        all_goals positivity

end Invariance

end IsotropicSplitting

end TauCeti
