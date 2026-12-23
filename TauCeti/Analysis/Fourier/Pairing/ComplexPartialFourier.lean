/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Pairing.PartialFourier

import TauCeti.LinearAlgebra.BilinearForm.Transfer
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial Fourier transforms for a nondegenerate complex pairing

Let $`V_1` and $`V_2` be finite-dimensional complex vector spaces with complex bilinear forms $`B_1`
and $`B_2`. With the character
$`\psi_{\mathbb{C}} = \mathbf{e} \circ \operatorname{Tr}_{\mathbb{C}/\mathbb{R}}`
({name}`TauCeti.complexTraceChar`) and the complex self-dual measures
{name}`LinearMap.BilinForm.complexSelfDualMeasure` of B₁,
{name}`LinearMap.BilinForm.complexSelfDualMeasure` of B₂, the partial Fourier transforms are

$`\operatorname{complexPartialFourierSnd}_{B_2}(f)(x, \eta) = \int \psi_{\mathbb{C}}(-B_2(y, \eta)) f(x, y) \, dy`,
$`\operatorname{complexPartialFourierFst}_{B_1}(f)(\xi, y) = \int \psi_{\mathbb{C}}(-B_1(x, \xi)) f(x, y) \, dx`.

Since $`\psi_{\mathbb{C}}(B(x, y)) = \mathbf{e}(\operatorname{Tr}_{\mathbb{C}/\mathbb{R}}(B(x, y)))`
and the complex self-dual measure of $`B` is the self-dual measure of the real form
$`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ B`, each is the real partial transform
{name}`LinearMap.BilinForm.partialFourierSnd` (resp.
{name (full := LinearMap.BilinForm.partialFourierFst)}`partialFourierFst`) for
$`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ B`
({forward}`LinearMap.BilinForm.complexPartialFourierSnd_eq_partialFourierSnd`). Transposes,
alternation and nondegeneracy pass from $`B` to
$`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ B`, and
$`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ \operatorname{prod}(B_1, B_2)` is the orthogonal
sum of the two real forms, so the real theory gives: the tensor formula, Fubini (either composite of
the two partial transforms is the transform for $`\operatorname{prod}(B_1, B_2)`, and they commute),
the square $`f \mapsto f \circ (1 \times (-\tau))` for $`B_2(\tau(x), y) = B_2(y, x)`, and, on
Schwartz space, continuous linear maps which are continuous linear automorphisms for nondegenerate
forms.

## Main definitions

* {forward}`LinearMap.BilinForm.complexPartialFourierSnd`,
  {forward}`LinearMap.BilinForm.complexPartialFourierFst`: the partial transforms for
  $`\psi_{\mathbb{C}}` of functions on $`X \times V_2` and $`V_1 \times Y`.
* {forward}`LinearMap.BilinForm.complexSchwartzPartialFourierSnd`,
  {forward}`LinearMap.BilinForm.complexSchwartzPartialFourierFst`: the partial transforms as
  continuous linear maps of $`\mathcal{S}(V_1 \times V_2, F)`, and
  {forward (full := LinearMap.BilinForm.complexSchwartzPartialFourierSndCLE)}`complexSchwartzPartialFourierSndCLE`,
  {forward (full := LinearMap.BilinForm.complexSchwartzPartialFourierFstCLE)}`complexSchwartzPartialFourierFstCLE`:
  the continuous linear equivalences for nondegenerate forms, with inverses
  {forward (full := LinearMap.BilinForm.complexSchwartzPartialFourierSndCLE_symm_apply)}`complexSchwartzPartialFourierSndCLE_symm_apply`,
  {forward (full := LinearMap.BilinForm.complexSchwartzPartialFourierFstCLE_symm_apply)}`complexSchwartzPartialFourierFstCLE_symm_apply`.

## Main results

* {forward}`LinearMap.BilinForm.complexSelfDualMeasure_prod`: the complex self-dual measure of
  $`B_1` and $`B_2` combined by {name}`LinearMap.BilinForm.prod` is the product of the complex
  self-dual measures.
* {forward}`LinearMap.BilinForm.complexPartialFourierSnd_prod_smul`,
  {forward (full := LinearMap.BilinForm.complexPartialFourierFst_prod_smul)}`complexPartialFourierFst_prod_smul`:
  the tensor formulas.
* {forward}`LinearMap.BilinForm.fourierIntegral_eq_complexPartialFourierFst_complexPartialFourierSnd`,
  {forward (full := LinearMap.BilinForm.fourierIntegral_eq_complexPartialFourierSnd_complexPartialFourierFst)}`fourierIntegral_eq_complexPartialFourierSnd_complexPartialFourierFst`,
  {forward (full := LinearMap.BilinForm.complexPartialFourierFst_complexPartialFourierSnd_comm)}`complexPartialFourierFst_complexPartialFourierSnd_comm`:
  Fubini for integrable functions.
* {forward}`LinearMap.BilinForm.complexPartialFourierSnd_complexPartialFourierSnd`:
  $`f \mapsto f(x, -\tau(y))` for the square, with the alternating case, and the same in the first
  variable.
* {forward}`LinearMap.BilinForm.complexSchwartzPartialFourierSnd_complexSchwartzPartialFourierSnd`,
  {forward (full := LinearMap.BilinForm.complexSchwartzPartialFourierSnd_bijective)}`complexSchwartzPartialFourierSnd_bijective`,
  {forward (full := LinearMap.BilinForm.fourierIntegral_eq_complexSchwartzPartialFourierFst_complexSchwartzPartialFourierSnd)}`fourierIntegral_eq_complexSchwartzPartialFourierFst_complexSchwartzPartialFourierSnd`,
  {forward (full := LinearMap.BilinForm.complexSchwartzPartialFourierFst_complexSchwartzPartialFourierSnd_comm)}`complexSchwartzPartialFourierFst_complexSchwartzPartialFourierSnd_comm`
  and their analogues: the Schwartz-space statements.

## References

* J. Tate, _Fourier analysis in number fields and Hecke's zeta-functions_, in J. W. S. Cassels and
  A. Fröhlich, eds., _Algebraic Number Theory_ (1967), §2.2.
* A. Weil, _Basic Number Theory_, Chapter VII, §2.
-/

public section

noncomputable section

open MeasureTheory Real
open scoped SchwartzMap FourierTransform
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

/-! ### The partial transform in the second variable -/

section Snd

variable {X V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *The partial Fourier transform in the second variable* for the complex pairing {lean}`B`, the
character $`\psi_{\mathbb{C}}` and the complex self-dual measure:
$`(x, \eta) \mapsto \int \psi_{\mathbb{C}}(-B(y, \eta)) f(x, y) \, dy`. -/
def complexPartialFourierSnd (B : BilinForm ℂ V) (f : X × V → F) (p : X × V) : F :=
  VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B
    (fun y ↦ f (p.1, y)) p.2

/-- The complex partial transform in the second variable at $`(x, \eta)` is the transform of the
fibre $`f (x, \cdot)` at $`\eta`. -/
theorem complexPartialFourierSnd_apply (B : BilinForm ℂ V) (f : X × V → F) (p : X × V) :
    B.complexPartialFourierSnd f p =
      VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B
        (fun y ↦ f (p.1, y)) p.2 :=
  (rfl)

/-- The complex partial transform in the second variable is the real partial transform for the
real form $`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ B`. -/
theorem complexPartialFourierSnd_eq_partialFourierSnd (B : BilinForm ℂ V) (f : X × V → F) :
    B.complexPartialFourierSnd f = ((Algebra.trace ℝ ℂ).compBilinForm B).partialFourierSnd f := by
  ext p
  rw [complexPartialFourierSnd_apply, partialFourierSnd_apply,
    fourierIntegral_complexTraceChar_eq, complexSelfDualMeasure_eq_selfDualMeasure]

/-- The complex partial transform in the second variable commutes with complex scalars. -/
theorem complexPartialFourierSnd_const_smul (B : BilinForm ℂ V) (c : ℂ) (f : X × V → F) :
    B.complexPartialFourierSnd (c • f) = c • B.complexPartialFourierSnd f := by
  simp only [complexPartialFourierSnd_eq_partialFourierSnd, partialFourierSnd_const_smul]

/-- The complex partial transform in the second variable of $`(x, y) \mapsto f_1 x \cdot f_2 y` is
$`(x, \eta) \mapsto f_1 x \cdot \hat{f}_2 \eta`. -/
theorem complexPartialFourierSnd_prod_smul (B : BilinForm ℂ V) (f₁ : X → ℂ) (f₂ : V → F)
    (p : X × V) :
    B.complexPartialFourierSnd (fun q ↦ f₁ q.1 • f₂ q.2) p =
      f₁ p.1 • VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B
        f₂ p.2 := by
  rw [complexPartialFourierSnd_eq_partialFourierSnd, partialFourierSnd_prod_smul,
    fourierIntegral_complexTraceChar_eq, complexSelfDualMeasure_eq_selfDualMeasure]

variable [BorelSpace V]

/-- The complex partial transform in the second variable is additive at $`p = (x, \eta)` on
functions whose fibres through $`x` are integrable. -/
theorem complexPartialFourierSnd_add (B : BilinForm ℂ V) {f g : X × V → F} {p : X × V}
    (hf : Integrable (fun y ↦ f (p.1, y)) B.complexSelfDualMeasure)
    (hg : Integrable (fun y ↦ g (p.1, y)) B.complexSelfDualMeasure) :
    B.complexPartialFourierSnd (f + g) p =
      B.complexPartialFourierSnd f p + B.complexPartialFourierSnd g p := by
  rw [complexSelfDualMeasure_eq_selfDualMeasure] at hf hg
  simp only [complexPartialFourierSnd_eq_partialFourierSnd]
  exact partialFourierSnd_add _ hf hg

variable [CompleteSpace F]

/-- *Inversion for the complex partial transform in the second variable*: if {lean}`B` is
nondegenerate, {lean}`∀ x y, B (τ x) y = B y x`, the fibre $`f (x, \cdot)` through $`p = (x, \eta)`
and its transform are integrable and the fibre is continuous at $`-\tau \eta`, then applying the
partial transform twice gives $`f(x, -\tau(\eta))`. -/
theorem complexPartialFourierSnd_complexPartialFourierSnd {B : BilinForm ℂ V}
    (hB : B.Nondegenerate) {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x) {f : X × V → F}
    {p : X × V} (hf : Integrable (fun y ↦ f (p.1, y)) B.complexSelfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral TauCeti.complexTraceChar
      B.complexSelfDualMeasure B fun y ↦ f (p.1, y)) B.complexSelfDualMeasure)
    (hc : ContinuousAt (fun y ↦ f (p.1, y)) (-τ p.2)) :
    B.complexPartialFourierSnd (B.complexPartialFourierSnd f) p = f (p.1, -τ p.2) := by
  rw [fourierIntegral_complexTraceChar_eq, complexSelfDualMeasure_eq_selfDualMeasure] at hf'
  rw [complexSelfDualMeasure_eq_selfDualMeasure] at hf
  simp only [complexPartialFourierSnd_eq_partialFourierSnd]
  exact partialFourierSnd_partialFourierSnd hB.trace_compBilinForm
    ((Algebra.trace ℝ ℂ).compBilinForm_transpose hτ) hf hf' hc

/-- For a nondegenerate alternating complex {lean}`B`, applying the complex partial transform in the
second variable twice is the identity at points where the fibre and its transform are integrable
and the fibre is continuous. -/
theorem complexPartialFourierSnd_complexPartialFourierSnd_of_isAlt {B : BilinForm ℂ V}
    (hB : B.Nondegenerate) (halt : B.IsAlt) {f : X × V → F} {p : X × V}
    (hf : Integrable (fun y ↦ f (p.1, y)) B.complexSelfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral TauCeti.complexTraceChar
      B.complexSelfDualMeasure B fun y ↦ f (p.1, y)) B.complexSelfDualMeasure)
    (hc : ContinuousAt (fun y ↦ f (p.1, y)) p.2) :
    B.complexPartialFourierSnd (B.complexPartialFourierSnd f) p = f p := by
  rw [fourierIntegral_complexTraceChar_eq, complexSelfDualMeasure_eq_selfDualMeasure] at hf'
  rw [complexSelfDualMeasure_eq_selfDualMeasure] at hf
  simp only [complexPartialFourierSnd_eq_partialFourierSnd]
  exact partialFourierSnd_partialFourierSnd_of_isAlt hB.trace_compBilinForm
    (halt.compBilinForm _) hf hf' hc

end Snd

/-! ### The partial transform in the first variable -/

section Fst

variable {V Y F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *The partial Fourier transform in the first variable* for the complex pairing {lean}`B`, the
character $`\psi_{\mathbb{C}}` and the complex self-dual measure:
$`(\xi, y) \mapsto \int \psi_{\mathbb{C}}(-B(x, \xi)) f(x, y) \, dx`. -/
def complexPartialFourierFst (B : BilinForm ℂ V) (f : V × Y → F) (p : V × Y) : F :=
  VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B
    (fun x ↦ f (x, p.2)) p.1

/-- The complex partial transform in the first variable at $`(\xi, y)` is the transform of the fibre
$`f (\cdot, y)` at $`\xi`. -/
theorem complexPartialFourierFst_apply (B : BilinForm ℂ V) (f : V × Y → F) (p : V × Y) :
    B.complexPartialFourierFst f p =
      VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B
        (fun x ↦ f (x, p.2)) p.1 :=
  (rfl)

/-- The complex partial transform in the first variable is the real partial transform for the
real form $`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ B`. -/
theorem complexPartialFourierFst_eq_partialFourierFst (B : BilinForm ℂ V) (f : V × Y → F) :
    B.complexPartialFourierFst f = ((Algebra.trace ℝ ℂ).compBilinForm B).partialFourierFst f := by
  ext p
  rw [complexPartialFourierFst_apply, partialFourierFst_apply,
    fourierIntegral_complexTraceChar_eq, complexSelfDualMeasure_eq_selfDualMeasure]

/-- The complex partial transform in the first variable commutes with complex scalars. -/
theorem complexPartialFourierFst_const_smul (B : BilinForm ℂ V) (c : ℂ) (f : V × Y → F) :
    B.complexPartialFourierFst (c • f) = c • B.complexPartialFourierFst f := by
  simp only [complexPartialFourierFst_eq_partialFourierFst, partialFourierFst_const_smul]

/-- The complex partial transform in the first variable of $`(x, y) \mapsto f_1 x \cdot f_2 y` is
$`(\xi, y) \mapsto \hat{f}_1 \xi \cdot f_2 y`. -/
theorem complexPartialFourierFst_prod_smul [CompleteSpace F] (B : BilinForm ℂ V) (f₁ : V → ℂ)
    (f₂ : Y → F) (p : V × Y) :
    B.complexPartialFourierFst (fun q ↦ f₁ q.1 • f₂ q.2) p =
      VectorFourier.fourierIntegral TauCeti.complexTraceChar B.complexSelfDualMeasure B f₁ p.1 •
        f₂ p.2 := by
  rw [complexPartialFourierFst_eq_partialFourierFst, partialFourierFst_prod_smul,
    fourierIntegral_complexTraceChar_eq, complexSelfDualMeasure_eq_selfDualMeasure]

variable [BorelSpace V]

/-- The complex partial transform in the first variable is additive at $`p = (\xi, y)` on functions
whose fibres through $`y` are integrable. -/
theorem complexPartialFourierFst_add (B : BilinForm ℂ V) {f g : V × Y → F} {p : V × Y}
    (hf : Integrable (fun x ↦ f (x, p.2)) B.complexSelfDualMeasure)
    (hg : Integrable (fun x ↦ g (x, p.2)) B.complexSelfDualMeasure) :
    B.complexPartialFourierFst (f + g) p =
      B.complexPartialFourierFst f p + B.complexPartialFourierFst g p := by
  rw [complexSelfDualMeasure_eq_selfDualMeasure] at hf hg
  simp only [complexPartialFourierFst_eq_partialFourierFst]
  exact partialFourierFst_add _ hf hg

variable [CompleteSpace F]

/-- *Inversion for the complex partial transform in the first variable*: if {lean}`B` is
nondegenerate, {lean}`∀ x y, B (τ x) y = B y x`, the fibre $`f (\cdot, y)` through $`p = (\xi, y)`
and its transform are integrable and the fibre is continuous at $`-\tau \xi`, then applying the
partial transform twice gives $`f(-\tau(\xi), y)`. -/
theorem complexPartialFourierFst_complexPartialFourierFst {B : BilinForm ℂ V}
    (hB : B.Nondegenerate) {τ : V → V} (hτ : ∀ x y, B (τ x) y = B y x) {f : V × Y → F}
    {p : V × Y} (hf : Integrable (fun x ↦ f (x, p.2)) B.complexSelfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral TauCeti.complexTraceChar
      B.complexSelfDualMeasure B fun x ↦ f (x, p.2)) B.complexSelfDualMeasure)
    (hc : ContinuousAt (fun x ↦ f (x, p.2)) (-τ p.1)) :
    B.complexPartialFourierFst (B.complexPartialFourierFst f) p = f (-τ p.1, p.2) := by
  rw [fourierIntegral_complexTraceChar_eq, complexSelfDualMeasure_eq_selfDualMeasure] at hf'
  rw [complexSelfDualMeasure_eq_selfDualMeasure] at hf
  simp only [complexPartialFourierFst_eq_partialFourierFst]
  exact partialFourierFst_partialFourierFst hB.trace_compBilinForm
    ((Algebra.trace ℝ ℂ).compBilinForm_transpose hτ) hf hf' hc

/-- For a nondegenerate alternating complex {lean}`B`, applying the complex partial transform in the
first variable twice is the identity at points where the fibre and its transform are integrable
and the fibre is continuous. -/
theorem complexPartialFourierFst_complexPartialFourierFst_of_isAlt {B : BilinForm ℂ V}
    (hB : B.Nondegenerate) (halt : B.IsAlt) {f : V × Y → F} {p : V × Y}
    (hf : Integrable (fun x ↦ f (x, p.2)) B.complexSelfDualMeasure)
    (hf' : Integrable (VectorFourier.fourierIntegral TauCeti.complexTraceChar
      B.complexSelfDualMeasure B fun x ↦ f (x, p.2)) B.complexSelfDualMeasure)
    (hc : ContinuousAt (fun x ↦ f (x, p.2)) p.1) :
    B.complexPartialFourierFst (B.complexPartialFourierFst f) p = f p := by
  rw [fourierIntegral_complexTraceChar_eq, complexSelfDualMeasure_eq_selfDualMeasure] at hf'
  rw [complexSelfDualMeasure_eq_selfDualMeasure] at hf
  simp only [complexPartialFourierFst_eq_partialFourierFst]
  exact partialFourierFst_partialFourierFst_of_isAlt hB.trace_compBilinForm
    (halt.compBilinForm _) hf hf' hc

end Fst

/-! ### The orthogonal sum -/

section Prod

variable {V₁ V₂ F : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁] [MeasurableSpace V₁]
  [BorelSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  [MeasurableSpace V₂] [BorelSpace V₂] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *The complex self-dual measure of an orthogonal sum is the product of the complex self-dual
measures.* -/
theorem complexSelfDualMeasure_prod (B₁ : BilinForm ℂ V₁) (B₂ : BilinForm ℂ V₂) :
    (B₁.prod B₂).complexSelfDualMeasure =
      B₁.complexSelfDualMeasure.prod B₂.complexSelfDualMeasure := by
  simp only [complexSelfDualMeasure_eq_selfDualMeasure, compBilinForm_prod, selfDualMeasure_prod]

omit [BorelSpace V₁] [BorelSpace V₂] in
/-- The transform for $`\psi_{\mathbb{C}}` and {lean}`B₁.prod B₂` is the transform for $`\mathbf{e}`
and the orthogonal sum of the real trace forms. -/
private theorem fourierIntegral_complexTraceChar_prod_eq (B₁ : BilinForm ℂ V₁)
    (B₂ : BilinForm ℂ V₂) (f : V₁ × V₂ → F) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar (B₁.prod B₂).complexSelfDualMeasure
      (B₁.prod B₂) f =
    VectorFourier.fourierIntegral 𝐞 (((Algebra.trace ℝ ℂ).compBilinForm B₁).prod
      ((Algebra.trace ℝ ℂ).compBilinForm B₂)).selfDualMeasure
      (((Algebra.trace ℝ ℂ).compBilinForm B₁).prod ((Algebra.trace ℝ ℂ).compBilinForm B₂)) f := by
  rw [fourierIntegral_complexTraceChar_eq, complexSelfDualMeasure_eq_selfDualMeasure,
    compBilinForm_prod]

/-- *Fubini for complex partial Fourier transforms*: the transform for $`\psi_{\mathbb{C}}`,
{lean}`B₁.prod B₂` and its complex self-dual measure of an integrable function is its partial
transform in the second variable followed by the partial transform in the first. -/
theorem fourierIntegral_eq_complexPartialFourierFst_complexPartialFourierSnd
    {B₁ : BilinForm ℂ V₁} {B₂ : BilinForm ℂ V₂} {f : V₁ × V₂ → F}
    (hf : Integrable f (B₁.prod B₂).complexSelfDualMeasure) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar (B₁.prod B₂).complexSelfDualMeasure
      (B₁.prod B₂) f = B₁.complexPartialFourierFst (B₂.complexPartialFourierSnd f) := by
  rw [complexSelfDualMeasure_eq_selfDualMeasure, compBilinForm_prod] at hf
  rw [fourierIntegral_complexTraceChar_prod_eq, complexPartialFourierSnd_eq_partialFourierSnd,
    complexPartialFourierFst_eq_partialFourierFst]
  exact fourierIntegral_eq_partialFourierFst_partialFourierSnd hf

/-- *Fubini for complex partial Fourier transforms*: the transform for $`\psi_{\mathbb{C}}`,
{lean}`B₁.prod B₂` and its complex self-dual measure of an integrable function is its partial
transform in the first variable followed by the partial transform in the second. -/
theorem fourierIntegral_eq_complexPartialFourierSnd_complexPartialFourierFst
    {B₁ : BilinForm ℂ V₁} {B₂ : BilinForm ℂ V₂} {f : V₁ × V₂ → F}
    (hf : Integrable f (B₁.prod B₂).complexSelfDualMeasure) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar (B₁.prod B₂).complexSelfDualMeasure
      (B₁.prod B₂) f = B₂.complexPartialFourierSnd (B₁.complexPartialFourierFst f) := by
  rw [complexSelfDualMeasure_eq_selfDualMeasure, compBilinForm_prod] at hf
  rw [fourierIntegral_complexTraceChar_prod_eq, complexPartialFourierSnd_eq_partialFourierSnd,
    complexPartialFourierFst_eq_partialFourierFst]
  exact fourierIntegral_eq_partialFourierSnd_partialFourierFst hf

/-- The complex partial Fourier transforms in the two variables commute on integrable
functions. -/
theorem complexPartialFourierFst_complexPartialFourierSnd_comm {B₁ : BilinForm ℂ V₁}
    {B₂ : BilinForm ℂ V₂} {f : V₁ × V₂ → F}
    (hf : Integrable f (B₁.prod B₂).complexSelfDualMeasure) :
    B₁.complexPartialFourierFst (B₂.complexPartialFourierSnd f) =
      B₂.complexPartialFourierSnd (B₁.complexPartialFourierFst f) := by
  rw [← fourierIntegral_eq_complexPartialFourierFst_complexPartialFourierSnd hf,
    fourierIntegral_eq_complexPartialFourierSnd_complexPartialFourierFst hf]

end Prod

/-! ### Schwartz functions -/

section SchwartzSnd

variable {V₁ V₂ F : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂] [MeasurableSpace V₂]
  [BorelSpace V₂] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *The complex partial Fourier transform in the second variable on Schwartz space*:
$`f \mapsto ((x, \eta) \mapsto \int \psi_{\mathbb{C}}(-B_2(y, \eta)) f(x, y) \, dy)` as a continuous
linear map of $`\mathcal{S}(V_1 \times V_2, F)` ({forward}`coe_complexSchwartzPartialFourierSnd`),
the real one for $`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ B_2`. -/
def complexSchwartzPartialFourierSnd (B₂ : BilinForm ℂ V₂) :
    𝓢(V₁ × V₂, F) →L[ℂ] 𝓢(V₁ × V₂, F) :=
  ((Algebra.trace ℝ ℂ).compBilinForm B₂).schwartzPartialFourierSnd

/-- {lean}`B₂.complexSchwartzPartialFourierSnd f` is the complex partial transform of {lean}`f` in
the second variable. -/
@[simp]
theorem coe_complexSchwartzPartialFourierSnd (B₂ : BilinForm ℂ V₂) (f : 𝓢(V₁ × V₂, F)) :
    ⇑(B₂.complexSchwartzPartialFourierSnd f) = B₂.complexPartialFourierSnd ⇑f := by
  rw [complexSchwartzPartialFourierSnd, coe_schwartzPartialFourierSnd,
    complexPartialFourierSnd_eq_partialFourierSnd]

variable [CompleteSpace F]

/-- *Inversion for the complex partial transform in the second variable on Schwartz space*: if
{lean}`B₂` is nondegenerate and $`B_2(\tau(x), y) = B_2(y, x)`, applying it twice is
$`f \mapsto ((x, y) \mapsto f(x, -\tau(y)))`. -/
theorem complexSchwartzPartialFourierSnd_complexSchwartzPartialFourierSnd {B₂ : BilinForm ℂ V₂}
    (hB₂ : B₂.Nondegenerate) {τ : V₂ → V₂} (hτ : ∀ x y, B₂ (τ x) y = B₂ y x)
    (f : 𝓢(V₁ × V₂, F)) (p : V₁ × V₂) :
    B₂.complexSchwartzPartialFourierSnd (B₂.complexSchwartzPartialFourierSnd f) p =
      f (p.1, -τ p.2) :=
  schwartzPartialFourierSnd_schwartzPartialFourierSnd hB₂.trace_compBilinForm
    ((Algebra.trace ℝ ℂ).compBilinForm_transpose hτ) f p

/-- For a nondegenerate alternating complex {lean}`B₂`, applying the complex partial transform in
the second variable twice is the identity on Schwartz space. -/
theorem complexSchwartzPartialFourierSnd_complexSchwartzPartialFourierSnd_of_isAlt
    {B₂ : BilinForm ℂ V₂} (hB₂ : B₂.Nondegenerate) (halt : B₂.IsAlt) (f : 𝓢(V₁ × V₂, F)) :
    B₂.complexSchwartzPartialFourierSnd (B₂.complexSchwartzPartialFourierSnd f) = f :=
  schwartzPartialFourierSnd_schwartzPartialFourierSnd_of_isAlt hB₂.trace_compBilinForm
    (halt.compBilinForm _) f

/-- For nondegenerate {lean}`B₂` and complete {lean}`F`, the complex partial transform in the second
variable is a bijection of Schwartz space. -/
theorem complexSchwartzPartialFourierSnd_bijective {B₂ : BilinForm ℂ V₂}
    (hB₂ : B₂.Nondegenerate) :
    Function.Bijective (B₂.complexSchwartzPartialFourierSnd (V₁ := V₁) (F := F)) :=
  schwartzPartialFourierSnd_bijective hB₂.trace_compBilinForm

/-- For nondegenerate {lean}`B₂` and complete {lean}`F`, the complex partial transform in the second
variable as a continuous linear equivalence of $`\mathcal{S}(V_1 \times V_2, F)`. -/
def complexSchwartzPartialFourierSndCLE {B₂ : BilinForm ℂ V₂} (hB₂ : B₂.Nondegenerate) :
    𝓢(V₁ × V₂, F) ≃L[ℂ] 𝓢(V₁ × V₂, F) :=
  schwartzPartialFourierSndCLE hB₂.trace_compBilinForm

/-- {name}`complexSchwartzPartialFourierSndCLE` hB is the complex partial transform in the second
variable. -/
@[simp]
theorem coe_complexSchwartzPartialFourierSndCLE {B₂ : BilinForm ℂ V₂}
    (hB₂ : B₂.Nondegenerate) :
    ⇑(complexSchwartzPartialFourierSndCLE (V₁ := V₁) (F := F) hB₂) =
      B₂.complexSchwartzPartialFourierSnd :=
  coe_schwartzPartialFourierSndCLE _

/-- The inverse of {name}`complexSchwartzPartialFourierSndCLE`: if $`B_2(\tau(x), y) = B_2(y, x)`,
then {lean}`(complexSchwartzPartialFourierSndCLE hB₂).symm f` at {lean}`(p.1, -τ p.2)` is the
complex partial transform of {lean}`f` in the second variable at {lean}`p`. -/
theorem complexSchwartzPartialFourierSndCLE_symm_apply {B₂ : BilinForm ℂ V₂}
    (hB₂ : B₂.Nondegenerate) {τ : V₂ → V₂} (hτ : ∀ x y, B₂ (τ x) y = B₂ y x)
    (f : 𝓢(V₁ × V₂, F)) (p : V₁ × V₂) :
    (complexSchwartzPartialFourierSndCLE hB₂).symm f (p.1, -τ p.2) =
      B₂.complexSchwartzPartialFourierSnd f p :=
  schwartzPartialFourierSndCLE_symm_apply hB₂.trace_compBilinForm
    ((Algebra.trace ℝ ℂ).compBilinForm_transpose hτ) f p

end SchwartzSnd

section SchwartzFst

variable {V₁ V₂ F : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁] [MeasurableSpace V₁]
  [BorelSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *The complex partial Fourier transform in the first variable on Schwartz space*:
$`f \mapsto ((\xi, y) \mapsto \int \psi_{\mathbb{C}}(-B_1(x, \xi)) f(x, y) \, dx)` as a continuous
linear map of $`\mathcal{S}(V_1 \times V_2, F)` ({forward}`coe_complexSchwartzPartialFourierFst`),
the real one for $`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ B_1`. -/
def complexSchwartzPartialFourierFst (B₁ : BilinForm ℂ V₁) :
    𝓢(V₁ × V₂, F) →L[ℂ] 𝓢(V₁ × V₂, F) :=
  ((Algebra.trace ℝ ℂ).compBilinForm B₁).schwartzPartialFourierFst

/-- {lean}`B₁.complexSchwartzPartialFourierFst f` is the complex partial transform of {lean}`f` in
the first variable. -/
@[simp]
theorem coe_complexSchwartzPartialFourierFst (B₁ : BilinForm ℂ V₁) (f : 𝓢(V₁ × V₂, F)) :
    ⇑(B₁.complexSchwartzPartialFourierFst f) = B₁.complexPartialFourierFst ⇑f := by
  rw [complexSchwartzPartialFourierFst, coe_schwartzPartialFourierFst,
    complexPartialFourierFst_eq_partialFourierFst]

variable [CompleteSpace F]

/-- *Inversion for the complex partial transform in the first variable on Schwartz space*: if
{lean}`B₁` is nondegenerate and {lean}`∀ x y, B₁ (τ x) y = B₁ y x`, applying it twice is
$`f \mapsto ((x, y) \mapsto f(-\tau(x), y))`. -/
theorem complexSchwartzPartialFourierFst_complexSchwartzPartialFourierFst {B₁ : BilinForm ℂ V₁}
    (hB₁ : B₁.Nondegenerate) {τ : V₁ → V₁} (hτ : ∀ x y, B₁ (τ x) y = B₁ y x)
    (f : 𝓢(V₁ × V₂, F)) (p : V₁ × V₂) :
    B₁.complexSchwartzPartialFourierFst (B₁.complexSchwartzPartialFourierFst f) p =
      f (-τ p.1, p.2) :=
  schwartzPartialFourierFst_schwartzPartialFourierFst hB₁.trace_compBilinForm
    ((Algebra.trace ℝ ℂ).compBilinForm_transpose hτ) f p

/-- For a nondegenerate alternating complex {lean}`B₁`, applying the complex partial transform in
the first variable twice is the identity on Schwartz space. -/
theorem complexSchwartzPartialFourierFst_complexSchwartzPartialFourierFst_of_isAlt
    {B₁ : BilinForm ℂ V₁} (hB₁ : B₁.Nondegenerate) (halt : B₁.IsAlt) (f : 𝓢(V₁ × V₂, F)) :
    B₁.complexSchwartzPartialFourierFst (B₁.complexSchwartzPartialFourierFst f) = f :=
  schwartzPartialFourierFst_schwartzPartialFourierFst_of_isAlt hB₁.trace_compBilinForm
    (halt.compBilinForm _) f

/-- For nondegenerate {lean}`B₁` and complete {lean}`F`, the complex partial transform in the first
variable is a bijection of Schwartz space. -/
theorem complexSchwartzPartialFourierFst_bijective {B₁ : BilinForm ℂ V₁}
    (hB₁ : B₁.Nondegenerate) :
    Function.Bijective (B₁.complexSchwartzPartialFourierFst (V₂ := V₂) (F := F)) :=
  schwartzPartialFourierFst_bijective hB₁.trace_compBilinForm

/-- For nondegenerate {lean}`B₁` and complete {lean}`F`, the complex partial transform in the first
variable as a continuous linear equivalence of $`\mathcal{S}(V_1 \times V_2, F)`. -/
def complexSchwartzPartialFourierFstCLE {B₁ : BilinForm ℂ V₁} (hB₁ : B₁.Nondegenerate) :
    𝓢(V₁ × V₂, F) ≃L[ℂ] 𝓢(V₁ × V₂, F) :=
  schwartzPartialFourierFstCLE hB₁.trace_compBilinForm

/-- {name}`complexSchwartzPartialFourierFstCLE` hB is the complex partial transform in the first
variable. -/
@[simp]
theorem coe_complexSchwartzPartialFourierFstCLE {B₁ : BilinForm ℂ V₁}
    (hB₁ : B₁.Nondegenerate) :
    ⇑(complexSchwartzPartialFourierFstCLE (V₂ := V₂) (F := F) hB₁) =
      B₁.complexSchwartzPartialFourierFst :=
  coe_schwartzPartialFourierFstCLE _

/-- The inverse of {name}`complexSchwartzPartialFourierFstCLE`: if
{lean}`∀ x y, B₁ (τ x) y = B₁ y x`, then {lean}`(complexSchwartzPartialFourierFstCLE hB₁).symm f` at
{lean}`(-τ p.1, p.2)` is the complex partial transform of {lean}`f` in the first variable at
{lean}`p`. -/
theorem complexSchwartzPartialFourierFstCLE_symm_apply {B₁ : BilinForm ℂ V₁}
    (hB₁ : B₁.Nondegenerate) {τ : V₁ → V₁} (hτ : ∀ x y, B₁ (τ x) y = B₁ y x)
    (f : 𝓢(V₁ × V₂, F)) (p : V₁ × V₂) :
    (complexSchwartzPartialFourierFstCLE hB₁).symm f (-τ p.1, p.2) =
      B₁.complexSchwartzPartialFourierFst f p :=
  schwartzPartialFourierFstCLE_symm_apply hB₁.trace_compBilinForm
    ((Algebra.trace ℝ ℂ).compBilinForm_transpose hτ) f p

end SchwartzFst

section Schwartz

variable {V₁ V₂ F : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁] [MeasurableSpace V₁]
  [BorelSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  [MeasurableSpace V₂] [BorelSpace V₂] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- *Fubini on Schwartz space* for complex pairings: the transform for $`\psi_{\mathbb{C}}`,
{lean}`B₁.prod B₂` and its complex self-dual measure is the complex partial transform in the second
variable followed by that in the first. -/
theorem fourierIntegral_eq_complexSchwartzPartialFourierFst_complexSchwartzPartialFourierSnd
    (B₁ : BilinForm ℂ V₁) (B₂ : BilinForm ℂ V₂) (f : 𝓢(V₁ × V₂, F)) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar (B₁.prod B₂).complexSelfDualMeasure
      (B₁.prod B₂) f =
      B₁.complexSchwartzPartialFourierFst (B₂.complexSchwartzPartialFourierSnd f) := by
  rw [coe_complexSchwartzPartialFourierFst, coe_complexSchwartzPartialFourierSnd,
    fourierIntegral_eq_complexPartialFourierFst_complexPartialFourierSnd
      (integrable_complexSelfDualMeasure (B₁.prod B₂) f)]

/-- *Fubini on Schwartz space* for complex pairings: the transform for $`\psi_{\mathbb{C}}`,
{lean}`B₁.prod B₂` and its complex self-dual measure is the complex partial transform in the first
variable followed by that in the second. -/
theorem fourierIntegral_eq_complexSchwartzPartialFourierSnd_complexSchwartzPartialFourierFst
    (B₁ : BilinForm ℂ V₁) (B₂ : BilinForm ℂ V₂) (f : 𝓢(V₁ × V₂, F)) :
    VectorFourier.fourierIntegral TauCeti.complexTraceChar (B₁.prod B₂).complexSelfDualMeasure
      (B₁.prod B₂) f =
      B₂.complexSchwartzPartialFourierSnd (B₁.complexSchwartzPartialFourierFst f) := by
  rw [coe_complexSchwartzPartialFourierSnd, coe_complexSchwartzPartialFourierFst,
    fourierIntegral_eq_complexPartialFourierSnd_complexPartialFourierFst
      (integrable_complexSelfDualMeasure (B₁.prod B₂) f)]

/-- The complex partial Fourier transforms in the two variables commute on Schwartz space. -/
theorem complexSchwartzPartialFourierFst_complexSchwartzPartialFourierSnd_comm
    (B₁ : BilinForm ℂ V₁) (B₂ : BilinForm ℂ V₂) (f : 𝓢(V₁ × V₂, F)) :
    B₁.complexSchwartzPartialFourierFst (B₂.complexSchwartzPartialFourierSnd f) =
      B₂.complexSchwartzPartialFourierSnd (B₁.complexSchwartzPartialFourierFst f) := by
  ext p
  simp only [coe_complexSchwartzPartialFourierFst, coe_complexSchwartzPartialFourierSnd]
  exact congrFun (complexPartialFourierFst_complexPartialFourierSnd_comm
    (integrable_complexSelfDualMeasure (B₁.prod B₂) f)) p

end Schwartz

end LinearMap.BilinForm
