/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Pairing.SelfDual
public import TauCeti.LinearAlgebra.BilinearForm.Prod

import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.PartialFourier
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.MeasureTheory.Integral.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial Fourier transforms for bilinear pairings

Let $`V_1` and $`V_2` be finite-dimensional real vector spaces with bilinear forms $`B_1` and
$`B_2`, and let $`\operatorname{prod}(B_1, B_2)` be the form
$`((x_1, x_2), (y_1, y_2)) \mapsto B_1 x_1 y_1 + B_2 x_2 y_2` on $`V_1 \times V_2`, for which the
two factors are orthogonal in both orders. Every pairing on a space split as $`V_1 \oplus V_2` with
$`B (V_1, V_2) = B (V_2, V_1) = 0` is of this form. With the character
$`\mathbf{e} = \exp(2\pi i \cdot)` and the self-dual measures
{name (full := LinearMap.BilinForm.selfDualMeasure)}`selfDualMeasure` of $`B_1` and $`B_2`, the
partial Fourier transforms are

$`\operatorname{partialFourierSnd}_{B_2}(f)(x, \eta) = \int \mathbf{e}(-B_2(y, \eta)) f(x, y) \, dy`,
$`\operatorname{partialFourierFst}_{B_1}(f)(\xi, y) = \int \mathbf{e}(-B_1(x, \xi)) f(x, y) \, dx`.

For functions, the untouched factor may be any type. A degenerate form gives the zero measure and
hence the zero transform. All inversion results require a complete target $`F`. Suppose that $`B_2`
is nondegenerate and $`B_2(\tau(x), y) = B_2(y, x)`. Applying the second transform twice at
$`(x, \eta)` gives $`f(x, -\tau \eta)` whenever the fibre and its transform are integrable and the
fibre is continuous at $`-\tau \eta`. For alternating $`B_2` this gives back $`f (x, \eta)`.

The self-dual measure of $`\operatorname{prod}(B_1, B_2)` is the product of the self-dual measures
({forward}`LinearMap.BilinForm.selfDualMeasure_prod`), so by Fubini's theorem the Fourier transform
for $`\operatorname{prod}(B_1, B_2)` of an integrable $`f` is either composite of the two partial
transforms, and these commute. On Schwartz space the partial transforms are continuous linear maps.
They are continuous linear automorphisms for nondegenerate forms and complete $`F`. We transport
preservation of $`\mathcal{S}(V_1 \times V_2, F)` and continuity from the Euclidean case
{name}`SchwartzMap.partialFourierSnd` along the coordinates of
{name}`LinearMap.BilinForm.exists_fourierIntegral_selfDualMeasure_eq`.

## Main definitions

* {forward}`LinearMap.BilinForm.partialFourierSnd`,
  {forward}`LinearMap.BilinForm.partialFourierFst`: the partial Fourier transforms of functions on
  $`V_1 \times V_2`.
* {forward}`LinearMap.BilinForm.schwartzPartialFourierSnd`,
  {forward}`LinearMap.BilinForm.schwartzPartialFourierFst`: the partial transforms as continuous
  linear maps of $`\mathcal{S}(V_1 \times V_2, F)`, and
  {forward (full := LinearMap.BilinForm.schwartzPartialFourierSndCLE)}`schwartzPartialFourierSndCLE`,
  {forward (full := LinearMap.BilinForm.schwartzPartialFourierFstCLE)}`schwartzPartialFourierFstCLE`:
  the continuous linear equivalences for nondegenerate forms and complete $`F`, with inverses
  {forward (full := LinearMap.BilinForm.schwartzPartialFourierSndCLE_symm_apply)}`schwartzPartialFourierSndCLE_symm_apply`,
  {forward (full := LinearMap.BilinForm.schwartzPartialFourierFstCLE_symm_apply)}`schwartzPartialFourierFstCLE_symm_apply`.

## Main results

* {forward}`LinearMap.BilinForm.fourierIntegral_prod_smul` gives the product formula for
  $`(x, y) \mapsto f_1 x \cdot f_2 y` over any commutative ring with a circle-valued additive
  character. Only the second measure needs to be s-finite.
* {forward}`LinearMap.BilinForm.selfDualMeasure_prod`: the self-dual measure of
  $`\operatorname{prod}(B_1, B_2)` is the product of the self-dual measures.
* {forward}`LinearMap.BilinForm.partialFourierSnd_prod_smul`,
  {forward (full := LinearMap.BilinForm.partialFourierFst_prod_smul)}`partialFourierFst_prod_smul`:
  a partial transform sends $`f_1 \otimes f_2` to the tensor product with the transformed factor.
  The first-variable formula requires complete $`F`.
* {forward}`LinearMap.BilinForm.fourierIntegral_eq_partialFourierFst_partialFourierSnd`,
  {forward (full := LinearMap.BilinForm.fourierIntegral_eq_partialFourierSnd_partialFourierFst)}`fourierIntegral_eq_partialFourierSnd_partialFourierFst`,
  {forward (full := LinearMap.BilinForm.partialFourierFst_partialFourierSnd_comm)}`partialFourierFst_partialFourierSnd_comm`:
  Fubini for integrable functions.
* For complete $`F` and nondegenerate $`B_2`,
  {forward}`LinearMap.BilinForm.partialFourierSnd_partialFourierSnd` computes the square at
  $`(x, y)` as $`f(x, -\tau y)` under the fibre hypotheses above. See
  {forward (full := LinearMap.BilinForm.partialFourierSnd_partialFourierSnd_of_isAlt)}`partialFourierSnd_partialFourierSnd_of_isAlt`
  for the alternating case and the analogous statements in the first variable.
* {forward}`LinearMap.BilinForm.schwartzPartialFourierSnd_schwartzPartialFourierSnd`,
  {forward (full := LinearMap.BilinForm.schwartzPartialFourierSnd_bijective)}`schwartzPartialFourierSnd_bijective`,
  {forward (full := LinearMap.BilinForm.fourierTransformCLM_prod_eq_schwartzPartialFourierFst_schwartzPartialFourierSnd)}`fourierTransformCLM_prod_eq_schwartzPartialFourierFst_schwartzPartialFourierSnd`,
  {forward (full := LinearMap.BilinForm.schwartzPartialFourierFst_schwartzPartialFourierSnd_comm)}`schwartzPartialFourierFst_schwartzPartialFourierSnd_comm`
  and their analogues in the first variable give the Schwartz-space statements. Inversion and
  bijectivity require complete $`F`.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §2.2.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform
open scoped SchwartzMap
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

/-! ### The partial transform in the second variable -/

section Snd

variable {X V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *The partial Fourier transform in the second variable* for the pairing {lean}`B` and its
self-dual measure: $`(x, \eta) \mapsto \int \mathbf{e}(-B(y, \eta)) f(x, y) \, dy`. -/
def partialFourierSnd (B : BilinForm ℝ V) (f : X × V → F) (p : X × V) : F :=
  VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B (fun y ↦ f (p.1, y)) p.2

/-- The partial transform in the second variable at $`(x, \eta)` is the transform of the fibre
$`f (x, \cdot)` at $`\eta`. -/
theorem partialFourierSnd_apply (B : BilinForm ℝ V) (f : X × V → F) (p : X × V) :
    B.partialFourierSnd f p =
      VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B (fun y ↦ f (p.1, y)) p.2 :=
  (rfl)

/-- The partial transform in the second variable commutes with complex scalars. -/
theorem partialFourierSnd_const_smul (B : BilinForm ℝ V) (c : ℂ) (f : X × V → F) :
    B.partialFourierSnd (c • f) = c • B.partialFourierSnd f := by
  ext p
  simp only [partialFourierSnd_apply, Pi.smul_apply]
  exact congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ (fun y ↦ f (p.1, y)) c) p.2

/-- The partial transform in the second variable of $`(x, y) \mapsto f_1 x \cdot f_2 y` is
$`(x, \eta) \mapsto f_1 x \cdot \hat{f}_2 \eta`. -/
theorem partialFourierSnd_prod_smul (B : BilinForm ℝ V) (f₁ : X → ℂ) (f₂ : V → F) (p : X × V) :
    B.partialFourierSnd (fun q ↦ f₁ q.1 • f₂ q.2) p =
      f₁ p.1 • VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f₂ p.2 := by
  rw [partialFourierSnd_apply]
  exact congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ f₂ (f₁ p.1)) p.2

/-- The partial transform in the second variable is additive at $`p = (x, \eta)` on functions whose
fibres through $`x` are integrable. -/
theorem partialFourierSnd_add [OpensMeasurableSpace V] (B : BilinForm ℝ V)
    {f g : X × V → F} {p : X × V}
    (hf : Integrable (fun y ↦ f (p.1, y)) B.selfDualMeasure)
    (hg : Integrable (fun y ↦ g (p.1, y)) B.selfDualMeasure) :
    B.partialFourierSnd (f + g) p = B.partialFourierSnd f p + B.partialFourierSnd g p := by
  have hphase : AEMeasurable (fun y ↦ -B y p.2) B.selfDualMeasure :=
    (B.flip p.2).continuous_of_finiteDimensional.neg.aemeasurable
  simp only [partialFourierSnd_apply, VectorFourier.fourierIntegral, Pi.add_apply, smul_add]
  exact integral_add (hf.fourierChar_smul hphase) (hg.fourierChar_smul hphase)

variable [BorelSpace V] [CompleteSpace F]

/-- *Inversion in the second variable for complete {lean}`F`.* If {lean}`B` is nondegenerate,
{lean}`∀ x y, B (τ x) y = B y x`, the fibre $`f (x, \cdot)` through $`p = (x, \eta)` and its
transform are integrable and the fibre is continuous at $`-\tau \eta`, then applying the partial
transform twice gives $`f(x, -\tau \eta)`. -/
theorem partialFourierSnd_partialFourierSnd {B : BilinForm ℝ V} (hB : B.Nondegenerate)
    {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x) {f : X × V → F} {p : X × V}
    (hf : Integrable (fun y ↦ f (p.1, y)) B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B fun y ↦ f (p.1, y))
      B.selfDualMeasure)
    (hc : ContinuousAt (fun y ↦ f (p.1, y)) (-τ p.2)) :
    B.partialFourierSnd (B.partialFourierSnd f) p = f (p.1, -τ p.2) := by
  simp only [partialFourierSnd_apply]
  exact fourierIntegral_fourierIntegral_selfDualMeasure_of_transpose hB hτ hf hf' hc

/-- For complete {lean}`F` and nondegenerate alternating {lean}`B`, applying the partial transform
in the second variable twice recovers the value at any point where the fibre and its transform are
integrable and the fibre is continuous. -/
theorem partialFourierSnd_partialFourierSnd_of_isAlt {B : BilinForm ℝ V} (hB : B.Nondegenerate)
    (halt : B.IsAlt) {f : X × V → F} {p : X × V}
    (hf : Integrable (fun y ↦ f (p.1, y)) B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B fun y ↦ f (p.1, y))
      B.selfDualMeasure)
    (hc : ContinuousAt (fun y ↦ f (p.1, y)) p.2) :
    B.partialFourierSnd (B.partialFourierSnd f) p = f p := by
  simp only [partialFourierSnd_apply]
  exact fourierIntegral_fourierIntegral_selfDualMeasure_of_isAlt hB halt hf hf' hc

end Snd

/-! ### The partial transform in the first variable -/

section Fst

variable {V Y F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *The partial Fourier transform in the first variable* for the pairing {lean}`B` and its
self-dual measure: $`(\xi, y) \mapsto \int \mathbf{e}(-B(x, \xi)) f(x, y) \, dx`. -/
def partialFourierFst (B : BilinForm ℝ V) (f : V × Y → F) (p : V × Y) : F :=
  B.partialFourierSnd (f ∘ Prod.swap) p.swap

/-- The partial transform in the first variable at $`(\xi, y)` is the transform of the fibre
$`f (\cdot, y)` at $`\xi`. -/
theorem partialFourierFst_apply (B : BilinForm ℝ V) (f : V × Y → F) (p : V × Y) :
    B.partialFourierFst f p =
      VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B (fun x ↦ f (x, p.2)) p.1 :=
  (rfl)

/-- The partial transform in the first variable is the partial transform in the second variable
conjugated by {name}`Prod.swap`. -/
theorem partialFourierFst_eq_partialFourierSnd_comp_swap (B : BilinForm ℝ V) (f : V × Y → F) :
    B.partialFourierFst f = B.partialFourierSnd (f ∘ Prod.swap) ∘ Prod.swap :=
  (rfl)

/-- The partial transform in the first variable commutes with complex scalars. -/
theorem partialFourierFst_const_smul (B : BilinForm ℝ V) (c : ℂ) (f : V × Y → F) :
    B.partialFourierFst (c • f) = c • B.partialFourierFst f := by
  exact congrArg (fun g ↦ g ∘ Prod.swap) (B.partialFourierSnd_const_smul c (f ∘ Prod.swap))

/-- For complete {lean}`F`, the partial transform in the first variable of
$`(x, y) \mapsto f_1 x \cdot f_2 y` is $`(\xi, y) \mapsto \hat{f}_1 \xi \cdot f_2 y`. -/
theorem partialFourierFst_prod_smul [CompleteSpace F] (B : BilinForm ℝ V) (f₁ : V → ℂ)
    (f₂ : Y → F) (p : V × Y) :
    B.partialFourierFst (fun q ↦ f₁ q.1 • f₂ q.2) p =
      VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B f₁ p.1 • f₂ p.2 := by
  simp only [partialFourierFst_apply, VectorFourier.fourierIntegral, Circle.smul_def,
    ← smul_assoc, integral_smul_const]

/-- The partial transform in the first variable is additive at $`p = (\xi, y)` on functions whose
fibres through $`y` are integrable. -/
theorem partialFourierFst_add [OpensMeasurableSpace V] (B : BilinForm ℝ V)
    {f g : V × Y → F} {p : V × Y}
    (hf : Integrable (fun x ↦ f (x, p.2)) B.selfDualMeasure)
    (hg : Integrable (fun x ↦ g (x, p.2)) B.selfDualMeasure) :
    B.partialFourierFst (f + g) p = B.partialFourierFst f p + B.partialFourierFst g p := by
  exact B.partialFourierSnd_add (f := f ∘ Prod.swap) (g := g ∘ Prod.swap) (p := p.swap) hf hg

variable [BorelSpace V] [CompleteSpace F]

/-- *Inversion in the first variable for complete {lean}`F`.* If {lean}`B` is nondegenerate,
{lean}`∀ x y, B (τ x) y = B y x`, the fibre $`f (\cdot, y)` through $`p = (\xi, y)` and its
transform are integrable and the fibre is continuous at $`-\tau \xi`, then applying the partial
transform twice gives $`f(-\tau \xi, y)`. -/
theorem partialFourierFst_partialFourierFst {B : BilinForm ℝ V} (hB : B.Nondegenerate)
    {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x) {f : V × Y → F} {p : V × Y}
    (hf : Integrable (fun x ↦ f (x, p.2)) B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B fun x ↦ f (x, p.2))
      B.selfDualMeasure)
    (hc : ContinuousAt (fun x ↦ f (x, p.2)) (-τ p.1)) :
    B.partialFourierFst (B.partialFourierFst f) p = f (-τ p.1, p.2) := by
  exact partialFourierSnd_partialFourierSnd hB hτ (f := f ∘ Prod.swap) (p := p.swap) hf hf' hc

/-- For complete {lean}`F` and nondegenerate alternating {lean}`B`, applying the partial transform
in the first variable twice recovers the value at any point where the fibre and its transform are
integrable and the fibre is continuous. -/
theorem partialFourierFst_partialFourierFst_of_isAlt {B : BilinForm ℝ V} (hB : B.Nondegenerate)
    (halt : B.IsAlt) {f : V × Y → F} {p : V × Y}
    (hf : Integrable (fun x ↦ f (x, p.2)) B.selfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral 𝐞 B.selfDualMeasure B fun x ↦ f (x, p.2))
      B.selfDualMeasure)
    (hc : ContinuousAt (fun x ↦ f (x, p.2)) p.1) :
    B.partialFourierFst (B.partialFourierFst f) p = f p := by
  exact partialFourierSnd_partialFourierSnd_of_isAlt hB halt (f := f ∘ Prod.swap) (p := p.swap)
    hf hf' hc

end Fst

/-! ### The orthogonal sum -/

section ProductMeasure

variable {𝕜 V₁ V₂ F : Type*} [CommRing 𝕜] {e : AddChar 𝕜 Circle}

/-- The character of the orthogonal sum splits into its two factors. -/
private theorem fourierIntegrand_prod [AddCommMonoid V₁] [Module 𝕜 V₁] [AddCommMonoid V₂]
    [Module 𝕜 V₂] [MulAction ℂ F] (B₁ : BilinForm 𝕜 V₁) (B₂ : BilinForm 𝕜 V₂) (q ξ : V₁ × V₂)
    (v : F) :
    (e (-B₁.prod B₂ q ξ) : ℂ) • v = (e (-B₁ q.1 ξ.1) : ℂ) • (e (-B₂ q.2 ξ.2) : ℂ) • v := by
  rw [prod_apply, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_smul]

variable [AddCommGroup V₁] [Module 𝕜 V₁] [MeasurableSpace V₁]
  [AddCommGroup V₂] [Module 𝕜 V₂] [MeasurableSpace V₂]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The transform for {lean}`B₁.prod B₂` and a product measure of
$`(x, y) \mapsto f_1 x \cdot f_2 y` is $`(\xi, \eta) \mapsto \hat{f}_1 \xi \cdot \hat{f}_2 \eta`.
Only the second measure needs to be s-finite. -/
theorem fourierIntegral_prod_smul (μ₁ : Measure V₁) (μ₂ : Measure V₂) [SFinite μ₂]
    (B₁ : BilinForm 𝕜 V₁) (B₂ : BilinForm 𝕜 V₂) (f₁ : V₁ → ℂ) (f₂ : V₂ → F) (ξ : V₁ × V₂) :
    VectorFourier.fourierIntegral e (μ₁.prod μ₂) (B₁.prod B₂) (fun q ↦ f₁ q.1 • f₂ q.2) ξ =
      VectorFourier.fourierIntegral e μ₁ B₁ f₁ ξ.1 •
        VectorFourier.fourierIntegral e μ₂ B₂ f₂ ξ.2 := by
  simp only [VectorFourier.fourierIntegral, Circle.smul_def]
  rw [← TauCeti.integral_prod_smul_of_sFinite_right]
  congr 1
  funext q
  rw [fourierIntegrand_prod, smul_comm _ (f₁ q.1), ← smul_assoc]

end ProductMeasure

section Prod

variable {V₁ V₂ F : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [MeasurableSpace V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [MeasurableSpace V₂]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

variable [BorelSpace V₁] [BorelSpace V₂]

/-- The self-dual measure of {lean}`B₁.prod B₂` is the product of the self-dual measures, for
nondegenerate forms. -/
private theorem selfDualMeasure_prod_of_nondegenerate {B₁ : BilinForm ℝ V₁}
    {B₂ : BilinForm ℝ V₂} (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate) :
    (B₁.prod B₂).selfDualMeasure = B₁.selfDualMeasure.prod B₂.selfDualMeasure := by
  have := isAddHaarMeasure_selfDualMeasure hB₁
  have := isAddHaarMeasure_selfDualMeasure hB₂
  obtain ⟨g₁, hg₁⟩ := SchwartzMap.exists_apply_zero_ne_zero V₁
  obtain ⟨g₂, hg₂⟩ := SchwartzMap.exists_apply_zero_ne_zero V₂
  have hF : VectorFourier.fourierIntegral 𝐞 (B₁.selfDualMeasure.prod B₂.selfDualMeasure)
      (B₁.prod B₂) (fun q ↦ g₁ q.1 • g₂ q.2) =
      fun q ↦ fourierTransformCLM hB₁ g₁ q.1 • fourierTransformCLM hB₂ g₂ q.2 := by
    ext ξ
    rw [fourierIntegral_prod_smul, coe_fourierTransformCLM, coe_fourierTransformCLM]
  have hflip : (B₁.prod B₂).flip = B₁.flip.prod B₂.flip := by
    simp only [flip_eq_linearMap_flip, flip_prod]
  refine (eq_selfDualMeasure (nondegenerate_prod_iff.2 ⟨hB₁, hB₂⟩) _
    (g₁.integrable.smul_prod g₂.integrable) ?_ (x := 0) (by fun_prop) ?_ ?_).symm
  · rw [hF]
    exact (SchwartzMap.integrable _).smul_prod (SchwartzMap.integrable _)
  · simpa using mul_ne_zero hg₁ hg₂
  · rw [hF, hflip, fourierIntegral_prod_smul, coe_fourierTransformCLM, coe_fourierTransformCLM,
      fourierIntegral_fourierIntegral_selfDualMeasure hB₁ g₁.integrable
        (by rw [← coe_fourierTransformCLM hB₁]; exact SchwartzMap.integrable _)
        g₁.continuous.continuousAt,
      fourierIntegral_fourierIntegral_selfDualMeasure hB₂ g₂.integrable
        (by rw [← coe_fourierTransformCLM hB₂]; exact SchwartzMap.integrable _)
        g₂.continuous.continuousAt]
    simp

/-- *The self-dual measure of an orthogonal sum is the product of the self-dual measures.* -/
theorem selfDualMeasure_prod (B₁ : BilinForm ℝ V₁) (B₂ : BilinForm ℝ V₂) :
    (B₁.prod B₂).selfDualMeasure = B₁.selfDualMeasure.prod B₂.selfDualMeasure := by
  by_cases hB₁ : B₁.Nondegenerate
  · by_cases hB₂ : B₂.Nondegenerate
    · exact selfDualMeasure_prod_of_nondegenerate hB₁ hB₂
    rw [selfDualMeasure_eq_zero_iff.2 hB₂, Measure.prod_zero,
      selfDualMeasure_eq_zero_iff.2 (by simp [hB₂])]
  rw [selfDualMeasure_eq_zero_iff.2 hB₁, Measure.zero_prod,
    selfDualMeasure_eq_zero_iff.2 (by simp [hB₁])]

/-- *Fubini for partial Fourier transforms*: the transform for {lean}`B₁.prod B₂` and its self-dual
measure of an integrable function is its partial transform in the second variable followed by
the partial transform in the first. -/
theorem fourierIntegral_eq_partialFourierFst_partialFourierSnd {B₁ : BilinForm ℝ V₁}
    {B₂ : BilinForm ℝ V₂} {f : V₁ × V₂ → F} (hf : Integrable f (B₁.prod B₂).selfDualMeasure) :
    VectorFourier.fourierIntegral 𝐞 (B₁.prod B₂).selfDualMeasure (B₁.prod B₂) f =
      B₁.partialFourierFst (B₂.partialFourierSnd f) := by
  ext ξ
  have hi := (VectorFourier.fourierIntegral_convergent_iff continuous_fourierChar
    (B₁.prod B₂).toContinuousBilinearMap.continuous₂ ξ).2 hf
  rw [selfDualMeasure_prod] at hi ⊢
  rw [VectorFourier.fourierIntegral, integral_prod _ hi]
  simp only [Circle.smul_def, fourierIntegrand_prod, partialFourierFst_apply,
    partialFourierSnd_apply, VectorFourier.fourierIntegral, integral_smul]

/-- *Fubini for partial Fourier transforms*: the transform for {lean}`B₁.prod B₂` and its self-dual
measure of an integrable function is its partial transform in the first variable followed by the
partial transform in the second. -/
theorem fourierIntegral_eq_partialFourierSnd_partialFourierFst {B₁ : BilinForm ℝ V₁}
    {B₂ : BilinForm ℝ V₂} {f : V₁ × V₂ → F} (hf : Integrable f (B₁.prod B₂).selfDualMeasure) :
    VectorFourier.fourierIntegral 𝐞 (B₁.prod B₂).selfDualMeasure (B₁.prod B₂) f =
      B₂.partialFourierSnd (B₁.partialFourierFst f) := by
  ext ξ
  have hi := (VectorFourier.fourierIntegral_convergent_iff continuous_fourierChar
    (B₁.prod B₂).toContinuousBilinearMap.continuous₂ ξ).2 hf
  rw [selfDualMeasure_prod] at hi ⊢
  rw [VectorFourier.fourierIntegral, integral_prod_symm _ hi]
  simp only [Circle.smul_def, fourierIntegrand_prod, smul_comm (𝐞 (-B₁ _ ξ.1) : ℂ),
    partialFourierFst_apply, partialFourierSnd_apply, VectorFourier.fourierIntegral,
    integral_smul]

/-- The partial Fourier transforms in the two variables commute on integrable functions. -/
theorem partialFourierFst_partialFourierSnd_comm {B₁ : BilinForm ℝ V₁} {B₂ : BilinForm ℝ V₂}
    {f : V₁ × V₂ → F} (hf : Integrable f (B₁.prod B₂).selfDualMeasure) :
    B₁.partialFourierFst (B₂.partialFourierSnd f) =
      B₂.partialFourierSnd (B₁.partialFourierFst f) := by
  rw [← fourierIntegral_eq_partialFourierFst_partialFourierSnd hf,
    fourierIntegral_eq_partialFourierSnd_partialFourierFst hf]

end Prod

/-! ### The second variable on Schwartz space -/

section SchwartzSnd

variable {V₁ V₂ F : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [MeasurableSpace V₂] [BorelSpace V₂] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The partial transform in the second variable is a continuous linear map of Schwartz space: in
the coordinates of {name}`exists_fourierIntegral_selfDualMeasure_eq` it is the Euclidean partial
transform {name}`SchwartzMap.partialFourierSnd`. -/
private theorem exists_clm_eq_partialFourierSnd (B₂ : BilinForm ℝ V₂) :
    ∃ T : 𝓢(V₁ × V₂, F) →L[ℂ] 𝓢(V₁ × V₂, F), ∀ f, ⇑(T f) = B₂.partialFourierSnd ⇑f := by
  obtain ⟨c, L, M, h⟩ := exists_fourierIntegral_selfDualMeasure_eq (E := F) B₂
  let Φ : WithLp 2 (V₁ × EuclideanSpace ℝ (Fin (Module.finrank ℝ V₂))) ≃L[ℝ] V₁ × V₂ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).trans
      ((ContinuousLinearEquiv.refl ℝ V₁).prodCongr L.symm)
  let Ψ : (V₁ × V₂) ≃L[ℝ] WithLp 2 (V₁ × EuclideanSpace ℝ (Fin (Module.finrank ℝ V₂))) :=
    ((ContinuousLinearEquiv.refl ℝ V₁).prodCongr M).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
  -- `Φ` is `L⁻¹` on the second coordinate and `Ψ` is `M` there, so the fibre of `f ∘ Φ` through
  -- `x` is `f (x, ·) ∘ L⁻¹`, and the Euclidean partial transform of `f ∘ Φ` at `Ψ (x, η)` is
  -- `𝓕 (f (x, ·) ∘ L⁻¹) (M η)`, the self-dual transform of the fibre up to `c`.
  have hΦ (x : V₁) (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ V₂))) :
      Φ (WithLp.toLp 2 (x, v)) = (x, L.symm v) := by
    simp [Φ]
  have hΨ (q : V₁ × V₂) : Ψ q = WithLp.toLp 2 (q.1, M q.2) := by
    simp [Ψ]
  refine ⟨c • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Ψ ∘L SchwartzMap.partialFourierSnd ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ Φ, fun f ↦ ?_⟩
  ext p
  rw [partialFourierSnd_apply, h]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, hΨ, SchwartzMap.coe_partialFourierSnd,
    Real.partialFourierSnd_apply, hΦ, WithLp.toLp_fst, WithLp.toLp_snd, Function.comp_def]

/-- *The partial Fourier transform in the second variable preserves Schwartz space*:
$`f \mapsto ((x, \eta) \mapsto \int \mathbf{e}(-B_2(y, \eta)) f(x, y) \, dy)` as a continuous linear
map of $`\mathcal{S}(V_1 \times V_2, F)` ({forward}`coe_schwartzPartialFourierSnd`). It is zero for
degenerate {lean}`B₂`, whose self-dual measure is zero. -/
def schwartzPartialFourierSnd (B₂ : BilinForm ℝ V₂) :
    𝓢(V₁ × V₂, F) →L[ℂ] 𝓢(V₁ × V₂, F) :=
  -- Keep evaluation definitionally equal to the integral while reusing the transported CLM.
  let h := exists_clm_eq_partialFourierSnd (V₁ := V₁) (F := F) B₂
  let T := h.choose
  have hT : ∀ f, ⇑(T f) = B₂.partialFourierSnd ⇑f := h.choose_spec
  T.copy (fun f ↦
    { toFun := B₂.partialFourierSnd f
      smooth' := by rw [← hT]; exact (T f).smooth'
      decay' := by rw [← hT]; exact (T f).decay' }) (by
        ext f p
        exact (congrFun (hT f) p).symm)

/-- {lean}`B₂.schwartzPartialFourierSnd f` is the partial transform of {lean}`f` in the second
variable. -/
@[simp]
theorem coe_schwartzPartialFourierSnd (B₂ : BilinForm ℝ V₂) (f : 𝓢(V₁ × V₂, F)) :
    ⇑(B₂.schwartzPartialFourierSnd f) = B₂.partialFourierSnd ⇑f :=
  (rfl)

variable [CompleteSpace F]

/-- *Schwartz inversion in the second variable for complete {lean}`F`.* If {lean}`B₂` is
nondegenerate and $`B_2(\tau(x), y) = B_2(y, x)`, applying the transform twice is
$`f \mapsto ((x, y) \mapsto f(x, -\tau y))`. -/
theorem schwartzPartialFourierSnd_schwartzPartialFourierSnd {B₂ : BilinForm ℝ V₂}
    (hB₂ : B₂.Nondegenerate) {τ : V₂ → V₂} (hτ : ∀ x y, B₂ (τ x) y = B₂ y x)
    (f : 𝓢(V₁ × V₂, F)) (p : V₁ × V₂) :
    B₂.schwartzPartialFourierSnd (B₂.schwartzPartialFourierSnd f) p = f (p.1, -τ p.2) := by
  simpa only [coe_schwartzPartialFourierSnd, partialFourierSnd_apply, coe_fourierTransformCLM,
    SchwartzMap.coe_sliceRightCLM] using
    fourierTransformCLM_fourierTransformCLM hB₂ hτ (SchwartzMap.sliceRightCLM ℂ p.1 f) p.2

/-- For complete {lean}`F` and nondegenerate alternating {lean}`B₂`, applying the partial transform
in the second variable twice is the identity on Schwartz space. -/
theorem schwartzPartialFourierSnd_schwartzPartialFourierSnd_of_isAlt {B₂ : BilinForm ℝ V₂}
    (hB₂ : B₂.Nondegenerate) (halt : B₂.IsAlt) (f : 𝓢(V₁ × V₂, F)) :
    B₂.schwartzPartialFourierSnd (B₂.schwartzPartialFourierSnd f) = f := by
  ext p
  rw [schwartzPartialFourierSnd_schwartzPartialFourierSnd hB₂ (τ := fun x ↦ -x)
    (fun x y ↦ by rw [LinearMap.map_neg₂, halt.neg_eq]), neg_neg]

/-- *The partial Fourier transform in the second variable as a topological automorphism*: for
nondegenerate {lean}`B₂` and complete {lean}`F`,
{lean}`B₂.schwartzPartialFourierSnd (V₁ := V₁) (F := F)` is a continuous linear equivalence of
$`\mathcal{S}(V_1 \times V_2, F)`. -/
def schwartzPartialFourierSndCLE {B₂ : BilinForm ℝ V₂} (hB₂ : B₂.Nondegenerate) :
    𝓢(V₁ × V₂, F) ≃L[ℂ] 𝓢(V₁ × V₂, F) :=
  SchwartzMap.continuousLinearEquivOfApplyApply B₂.schwartzPartialFourierSnd <| by
    obtain ⟨τ, hτ⟩ := exists_transpose hB₂
    refine ⟨(ContinuousLinearEquiv.refl ℝ V₁).prodCongr
      (τ.trans (LinearEquiv.neg ℝ)).toContinuousLinearEquiv, fun f ↦ ?_⟩
    ext p
    rw [schwartzPartialFourierSnd_schwartzPartialFourierSnd hB₂ hτ]
    simp

/-- {name}`LinearMap.BilinForm.schwartzPartialFourierSndCLE` applied to a nondegeneracy proof $`hB`
is the partial transform in the second variable. -/
@[simp]
theorem coe_schwartzPartialFourierSndCLE {B₂ : BilinForm ℝ V₂} (hB₂ : B₂.Nondegenerate) :
    ⇑(schwartzPartialFourierSndCLE (V₁ := V₁) (F := F) hB₂) = B₂.schwartzPartialFourierSnd :=
  SchwartzMap.coe_continuousLinearEquivOfApplyApply _ _

/-- For nondegenerate {lean}`B₂` and complete {lean}`F`, the partial transform in the second
variable is a bijection of Schwartz space. -/
theorem schwartzPartialFourierSnd_bijective {B₂ : BilinForm ℝ V₂} (hB₂ : B₂.Nondegenerate) :
    Function.Bijective (B₂.schwartzPartialFourierSnd (V₁ := V₁) (F := F)) := by
  rw [← coe_schwartzPartialFourierSndCLE hB₂]
  exact ContinuousLinearEquiv.bijective _

/-- For complete {lean}`F` and nondegenerate {lean}`B₂` with $`B_2(\tau(x), y) = B_2(y, x)`,
{lean}`(schwartzPartialFourierSndCLE hB₂).symm f` at {lean}`(p.1, -τ p.2)` is the partial transform
of {lean}`f` in the second variable at {lean}`p`. -/
theorem schwartzPartialFourierSndCLE_symm_apply {B₂ : BilinForm ℝ V₂}
    (hB₂ : B₂.Nondegenerate) {τ : V₂ → V₂} (hτ : ∀ x y, B₂ (τ x) y = B₂ y x)
    (f : 𝓢(V₁ × V₂, F)) (p : V₁ × V₂) :
    (schwartzPartialFourierSndCLE hB₂).symm f (p.1, -τ p.2) = B₂.schwartzPartialFourierSnd f p := by
  rw [← schwartzPartialFourierSnd_schwartzPartialFourierSnd hB₂ hτ,
    ← coe_schwartzPartialFourierSndCLE hB₂, ContinuousLinearEquiv.apply_symm_apply]

end SchwartzSnd

/-! ### The first variable on Schwartz space -/

section SchwartzFst

variable {V₁ V₂ F : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [MeasurableSpace V₁]
  [BorelSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *The partial Fourier transform in the first variable preserves Schwartz space*:
$`f \mapsto ((\xi, y) \mapsto \int \mathbf{e}(-B_1(x, \xi)) f(x, y) \, dx)` as a continuous linear
map of $`\mathcal{S}(V_1 \times V_2, F)` ({forward}`coe_schwartzPartialFourierFst`). -/
def schwartzPartialFourierFst (B₁ : BilinForm ℝ V₁) :
    𝓢(V₁ × V₂, F) →L[ℂ] 𝓢(V₁ × V₂, F) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.prodComm ℝ V₁ V₂) ∘L
    B₁.schwartzPartialFourierSnd ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.prodComm ℝ V₂ V₁)

/-- {lean}`B₁.schwartzPartialFourierFst f` is the partial transform of {lean}`f` in the first
variable. -/
@[simp]
theorem coe_schwartzPartialFourierFst (B₁ : BilinForm ℝ V₁) (f : 𝓢(V₁ × V₂, F)) :
    ⇑(B₁.schwartzPartialFourierFst f) = B₁.partialFourierFst ⇑f := by
  simp only [schwartzPartialFourierFst, ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, coe_schwartzPartialFourierSnd,
    partialFourierFst_eq_partialFourierSnd_comp_swap, Function.comp_def,
    ContinuousLinearEquiv.prodComm_apply]

variable [CompleteSpace F]

/-- *Schwartz inversion in the first variable for complete {lean}`F`.* If {lean}`B₁` is
nondegenerate and {lean}`∀ x y, B₁ (τ x) y = B₁ y x`, applying the transform twice is
$`f \mapsto ((x, y) \mapsto f(-\tau x, y))`. -/
theorem schwartzPartialFourierFst_schwartzPartialFourierFst {B₁ : BilinForm ℝ V₁}
    (hB₁ : B₁.Nondegenerate) {τ : V₁ → V₁} (hτ : ∀ x y, B₁ (τ x) y = B₁ y x)
    (f : 𝓢(V₁ × V₂, F)) (p : V₁ × V₂) :
    B₁.schwartzPartialFourierFst (B₁.schwartzPartialFourierFst f) p = f (-τ p.1, p.2) := by
  simpa only [coe_schwartzPartialFourierFst, partialFourierFst_eq_partialFourierSnd_comp_swap,
    coe_schwartzPartialFourierSnd, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_def, ContinuousLinearEquiv.prodComm_apply, Prod.swap_swap, Prod.swap_prod_mk,
    Prod.snd_swap, Prod.fst_swap]
    using schwartzPartialFourierSnd_schwartzPartialFourierSnd hB₁ hτ
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.prodComm ℝ V₂ V₁) f)
      p.swap

/-- For complete {lean}`F` and nondegenerate alternating {lean}`B₁`, applying the partial transform
in the first variable twice is the identity on Schwartz space. -/
theorem schwartzPartialFourierFst_schwartzPartialFourierFst_of_isAlt {B₁ : BilinForm ℝ V₁}
    (hB₁ : B₁.Nondegenerate) (halt : B₁.IsAlt) (f : 𝓢(V₁ × V₂, F)) :
    B₁.schwartzPartialFourierFst (B₁.schwartzPartialFourierFst f) = f := by
  ext p
  rw [schwartzPartialFourierFst_schwartzPartialFourierFst hB₁ (τ := fun x ↦ -x)
    (fun x y ↦ by rw [LinearMap.map_neg₂, halt.neg_eq]), neg_neg]

/-- *The partial Fourier transform in the first variable as a topological automorphism*: for
nondegenerate {lean}`B₁` and complete {lean}`F`,
{lean}`B₁.schwartzPartialFourierFst (V₂ := V₂) (F := F)` is a continuous linear equivalence of
$`\mathcal{S}(V_1 \times V_2, F)`. -/
def schwartzPartialFourierFstCLE {B₁ : BilinForm ℝ V₁} (hB₁ : B₁.Nondegenerate) :
    𝓢(V₁ × V₂, F) ≃L[ℂ] 𝓢(V₁ × V₂, F) :=
  SchwartzMap.continuousLinearEquivOfApplyApply B₁.schwartzPartialFourierFst <| by
    obtain ⟨τ, hτ⟩ := exists_transpose hB₁
    refine ⟨(τ.trans (LinearEquiv.neg ℝ)).toContinuousLinearEquiv.prodCongr
      (ContinuousLinearEquiv.refl ℝ V₂), fun f ↦ ?_⟩
    ext p
    rw [schwartzPartialFourierFst_schwartzPartialFourierFst hB₁ hτ]
    simp

/-- {name}`LinearMap.BilinForm.schwartzPartialFourierFstCLE` applied to a nondegeneracy proof $`hB`
is the partial transform in the first variable. -/
@[simp]
theorem coe_schwartzPartialFourierFstCLE {B₁ : BilinForm ℝ V₁} (hB₁ : B₁.Nondegenerate) :
    ⇑(schwartzPartialFourierFstCLE (V₂ := V₂) (F := F) hB₁) = B₁.schwartzPartialFourierFst :=
  SchwartzMap.coe_continuousLinearEquivOfApplyApply _ _

/-- For nondegenerate {lean}`B₁` and complete {lean}`F`, the partial transform in the first variable
is a bijection of Schwartz space. -/
theorem schwartzPartialFourierFst_bijective {B₁ : BilinForm ℝ V₁} (hB₁ : B₁.Nondegenerate) :
    Function.Bijective (B₁.schwartzPartialFourierFst (V₂ := V₂) (F := F)) := by
  rw [← coe_schwartzPartialFourierFstCLE hB₁]
  exact ContinuousLinearEquiv.bijective _

/-- For complete {lean}`F` and nondegenerate {lean}`B₁` with {lean}`∀ x y, B₁ (τ x) y = B₁ y x`,
{lean}`(schwartzPartialFourierFstCLE hB₁).symm f` at {lean}`(-τ p.1, p.2)` is the partial transform
of {lean}`f` in the first variable at {lean}`p`. -/
theorem schwartzPartialFourierFstCLE_symm_apply {B₁ : BilinForm ℝ V₁}
    (hB₁ : B₁.Nondegenerate) {τ : V₁ → V₁} (hτ : ∀ x y, B₁ (τ x) y = B₁ y x)
    (f : 𝓢(V₁ × V₂, F)) (p : V₁ × V₂) :
    (schwartzPartialFourierFstCLE hB₁).symm f (-τ p.1, p.2) = B₁.schwartzPartialFourierFst f p := by
  rw [← schwartzPartialFourierFst_schwartzPartialFourierFst hB₁ hτ,
    ← coe_schwartzPartialFourierFstCLE hB₁, ContinuousLinearEquiv.apply_symm_apply]

end SchwartzFst

/-! ### Fubini on Schwartz space -/

section SchwartzProd

variable {V₁ V₂ F : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [MeasurableSpace V₁]
  [BorelSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [MeasurableSpace V₂] [BorelSpace V₂] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *Fubini on Schwartz space*: the transform for {lean}`B₁.prod B₂` and its self-dual measure is
the partial transform in the second variable followed by that in the first. -/
theorem fourierTransformCLM_prod_eq_schwartzPartialFourierFst_schwartzPartialFourierSnd
    {B₁ : BilinForm ℝ V₁} {B₂ : BilinForm ℝ V₂} (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate)
    (f : 𝓢(V₁ × V₂, F)) :
    fourierTransformCLM (nondegenerate_prod_iff.2 ⟨hB₁, hB₂⟩) f =
      B₁.schwartzPartialFourierFst (B₂.schwartzPartialFourierSnd f) := by
  ext p
  rw [coe_fourierTransformCLM, coe_schwartzPartialFourierFst, coe_schwartzPartialFourierSnd,
    fourierIntegral_eq_partialFourierFst_partialFourierSnd (integrable_selfDualMeasure _ f)]

/-- *Fubini on Schwartz space*: the transform for {lean}`B₁.prod B₂` and its self-dual measure is
the partial transform in the first variable followed by that in the second. -/
theorem fourierTransformCLM_prod_eq_schwartzPartialFourierSnd_schwartzPartialFourierFst
    {B₁ : BilinForm ℝ V₁} {B₂ : BilinForm ℝ V₂} (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate)
    (f : 𝓢(V₁ × V₂, F)) :
    fourierTransformCLM (nondegenerate_prod_iff.2 ⟨hB₁, hB₂⟩) f =
      B₂.schwartzPartialFourierSnd (B₁.schwartzPartialFourierFst f) := by
  ext p
  rw [coe_fourierTransformCLM, coe_schwartzPartialFourierSnd, coe_schwartzPartialFourierFst,
    fourierIntegral_eq_partialFourierSnd_partialFourierFst (integrable_selfDualMeasure _ f)]

/-- The partial Fourier transforms in the two variables commute on Schwartz space. -/
theorem schwartzPartialFourierFst_schwartzPartialFourierSnd_comm (B₁ : BilinForm ℝ V₁)
    (B₂ : BilinForm ℝ V₂) (f : 𝓢(V₁ × V₂, F)) :
    B₁.schwartzPartialFourierFst (B₂.schwartzPartialFourierSnd f) =
      B₂.schwartzPartialFourierSnd (B₁.schwartzPartialFourierFst f) := by
  ext p
  simp only [coe_schwartzPartialFourierFst, coe_schwartzPartialFourierSnd]
  exact congrFun (partialFourierFst_partialFourierSnd_comm
    (integrable_selfDualMeasure (B₁.prod B₂) f)) p

end SchwartzProd

end LinearMap.BilinForm
