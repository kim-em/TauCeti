/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.LocalDiffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Translations of a torus acting on the realizations of its normal operator

Let $`C = \mathbb{C} / \Lambda` be a torus, for a discrete subgroup $`\Lambda` of $`\mathbb{C}`, and
$`a \in C`. Translation by $`a` is a diffeomorphism $`\tau_a : x \mapsto a + x` of $`C`
({name}`Diffeomorph.constVAdd`). On the double cover $`\mathbb{C} / \ker \iota` of a torus cut out
by a sign character $`\iota`, the deck transformation is such a translation, by the class of a
lattice vector $`\omega_0` with $`\iota \omega_0 = 1`, and $`a + a = 0`. This file lets translations
act on the two spaces between which the normal Cauchy–Riemann operator of a torus is realized
({name}`TauCeti.torusCauchyRiemannSobolevL`), and shows that they commute with that operator when
its coefficients are invariant.

*Sections.* On the Sobolev sections $`W^{k,p}(C, \mathbb{C})` of the trivial line, $`\tau_a` acts by
pulling back, $`\sigma \mapsto \sigma \circ \tau_a`
({name}`TauCeti.SobolevSection.compDiffeomorphL`), complex linearly
({name}`TauCeti.SobolevSection.compDiffeomorphL_almostComplexStructure`). When $`a + a = 0` this is
an involution ({forward}`TauCeti.SobolevSection.compDiffeomorphL_constVAdd_involutive`).
Translations of sections compose ({forward}`TauCeti.SobolevSection.compDiffeomorphL_constVAdd_add`),
so translation by $`n \cdot a` is the $`n`-th power of translation by $`a`
({forward}`TauCeti.SobolevSection.compDiffeomorphL_constVAdd_nsmul`); on a cyclic cover this makes
the deck transformation an endomorphism of finite order.

*One-forms.* The tangent bundle of $`C` is canonically trivial and the derivative of $`\tau_a` is
the identity in this trivialization, so a one-form $`\theta` pulls back to
$`x \mapsto \theta (a + x)`. On the Sobolev one-forms $`W^{k,p}(C, T^*C \otimes F)` with values in a
finite-dimensional complex vector space $`F` this is {forward}`TauCeti.torusOneFormTranslateL`: if
$`\theta` represents $`w`, then $`x \mapsto \theta (a + x)` represents its image
({forward}`TauCeti.SobolevSection.Represents.torusOneFormTranslateL`). It is the precomposition of
one-forms with the local diffeomorphism $`\tau_a` ({name}`TauCeti.torusOneFormCompL`), which reads
one-forms as sections of a trivial bundle and pulls these back. The pullback of a $`(0,1)`-form is a
$`(0,1)`-form, since the complex structure of $`C` is multiplication by $`i` at every point, so the
translation restricts to the Sobolev $`(0,1)`-forms $`W^{k,p}(C, \Lambda^{0,1} \otimes F)`
({forward}`TauCeti.torusZeroOneTranslateL`, an instance of {name}`TauCeti.torusZeroOneCompL`), where
it is complex linear ({forward}`TauCeti.torusZeroOneTranslateL_almostComplexStructure`).
Translations compose ({forward}`TauCeti.torusOneFormTranslateL_add`,
{forward}`TauCeti.torusZeroOneTranslateL_add`), so translation by an element with $`a + a = 0` is an
involution ({forward}`TauCeti.torusZeroOneTranslateL_involutive`), and translation by $`n \cdot a`
is the $`n`-th power of translation by $`a` ({forward}`TauCeti.torusZeroOneTranslateL_nsmul`).

*The operator.* If the coefficients $`\nu` and $`\mu` of
$`D = \partial\operatorname{bar} + \nu + \mu \operatorname{conj}` are invariant under $`\tau_a`,
then $`D (\sigma \circ \tau_a) = (D \sigma) \circ \tau_a`
({forward}`TauCeti.torusCauchyRiemannOperator_comp_add_left`; for $`\partial\operatorname{bar}`
itself this is
{forward}`TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_comp_add_left`), and
for $`1 \le p < \infty` the realizations $`W^{1,p}(C, \mathbb{C}) \to L^p(C, \Lambda^{0,1})` satisfy
$`D \circ \tau_a^* = \tau_a^* \circ D`
({forward}`TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL`), an instance of
{name}`TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL`. More generally, if the
coefficients of $`D'` translated by $`a` are those of $`D`, then
$`D \circ \tau_a^* = \tau_a^* \circ D'`
({forward}`TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_apply_add`); for instance
$`D'` is $`\partial\operatorname{bar} + \nu - \mu \operatorname{conj}` when $`\nu` is invariant and
$`\mu` changes sign under $`\tau_a`.

So on the double cover of a torus, with coefficients pulled back from the torus, the deck
translation is a continuous involution of both spaces that commutes with multiplication by $`i` and
with the realization of the normal operator. These are the hypotheses on the involutions under which
canonical determinant signs multiply along eigenspaces
({name (scope := "TauCeti.Analysis.Fredholm.DeterminantLine.Involution.Complex")}`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul`).
The identification of the $`\pm1`-eigenspaces with the realizations twisted by sign characters is
not made here.

## Main definitions

* {forward}`TauCeti.torusOneFormTranslateL`: the action of a translation on Sobolev one-forms.
* {forward}`TauCeti.torusZeroOneTranslateL`: its action on Sobolev $`(0,1)`-forms.

## Main results

* {forward}`TauCeti.SobolevSection.Represents.torusOneFormTranslateL`: the action on
  representatives.
* {forward}`TauCeti.torusZeroOneTranslateL_involutive`: translation by an element of order two is an
  involution of the $`(0,1)`-forms.
* {forward}`TauCeti.SobolevSection.compDiffeomorphL_constVAdd_involutive`: the same on sections.
* {forward}`TauCeti.SobolevSection.compDiffeomorphL_constVAdd_nsmul`,
  {forward}`TauCeti.torusZeroOneTranslateL_nsmul`: translation by $`n \cdot a` is the $`n`-th power
  of translation by $`a`.
* {forward}`TauCeti.torusZeroOneTranslateL_almostComplexStructure`: translations of $`(0,1)`-forms
  are complex linear.
* {forward}`TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_comp_add_left`:
  $`\partial\operatorname{bar}` commutes with translations.
* {forward}`TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL`: translations commute with the
  realization of a normal operator with invariant coefficients.
* {forward}`TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_apply_add`: translations
  intertwine the realizations of two normal operators whose coefficients differ by the translation.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  *44* (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set MeasureTheory ComplexConjugate
open scoped Manifold ContDiff ENNReal

namespace TauCeti

open SmoothAlmostComplexStructure

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

/-! ### Translations of the torus

Translation $`\tau_a : x \mapsto a + x` of $`\mathbb{C} / \Lambda` by $`a` is the translation
diffeomorphism of the additive self-action, the value at $`a` of
{lean}`fun a : ℂ ⧸ Λ => Diffeomorph.constVAdd (M := ℂ ⧸ Λ) 𝓘(ℝ, ℂ) ∞ a`, whose laws are the
lemmas {name}`Diffeomorph.constVAdd_apply`, {name}`Diffeomorph.constVAdd_zero`,
{name}`Diffeomorph.constVAdd_add` and {name}`Diffeomorph.constVAdd_symm`. -/

/-- *The deck involution on sections.* Pulling Sobolev sections back along the translation by an
element {lean}`a` with $`a + a = 0`, such as the deck transformation of a double cover of a torus,
is an involution. -/
theorem SobolevSection.compDiffeomorphL_constVAdd_involutive {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {a : ℂ ⧸ Λ} (ha : a + a = 0) :
    Function.Involutive (compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) μ p k) :=
    fun w ↦ by
  rw [← ContinuousLinearMap.comp_apply,
    compDiffeomorphL_comp_self fun x ↦ by simp [← add_assoc, ha],
    ContinuousLinearMap.id_apply]

/-- *Translations of sections compose*: pulling Sobolev sections back along the translation by
$`a + b` is pulling back along the translation by {lean}`b`, then along the translation by
{lean}`a`. -/
theorem SobolevSection.compDiffeomorphL_constVAdd_add {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) (a b : ℂ ⧸ Λ) :
    compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ (a + b)) μ p k =
      (compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) μ p k).comp
        (compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ b) μ p k) := by
  rw [add_comm, Diffeomorph.constVAdd_add, compDiffeomorphL_trans]

/-- *Iterated translations of sections*: pulling Sobolev sections back along the translation by
$`n \cdot a` is the {lean}`n`-th power of pulling back along the translation by {lean}`a`. On a
cyclic cover of a torus, with {lean}`a` the class of a generator of the deck group, this makes the
deck transformation an endomorphism of finite order. -/
theorem SobolevSection.compDiffeomorphL_constVAdd_nsmul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k n : ℕ) (a : ℂ ⧸ Λ) :
    compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ (n • a)) μ p k =
      compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) μ p k ^ n := by
  induction n with
  | zero =>
    rw [zero_nsmul, Diffeomorph.constVAdd_zero, compDiffeomorphL_refl, pow_zero,
      ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [succ_nsmul, compDiffeomorphL_constVAdd_add, ih, pow_succ, ContinuousLinearMap.mul_def]

/-! ### The operator commutes with translations -/

/-- *The normal operator commutes with translations.* If the coefficients {lean}`ν'` and {lean}`μ'`
translated by {lean}`a` are {lean}`ν` and {lean}`μ`, then
$`D (\sigma \circ \tau_a) = (D' \sigma) \circ \tau_a` for every function {lean}`σ`, where $`D` and
$`D'` are the operators with coefficients {lean}`ν`, {lean}`μ` and {lean}`ν'`, {lean}`μ'`, with the
one-forms at {lean}`x` and at $`a + x` both read on the tangent space $`\mathbb{C}`. For
coefficients invariant under translation by {lean}`a`, $`D'` is $`D`. -/
theorem torusCauchyRiemannOperator_comp_add_left {ν μ ν' μ' : ℂ ⧸ Λ → ℂ} {a : ℂ ⧸ Λ}
    (hν : ∀ x, ν' (a + x) = ν x) (hμ : ∀ x, μ' (a + x) = μ x) (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ) :
    torusCauchyRiemannOperator Λ ν μ (fun y ↦ σ (a + y)) x =
      torusCauchyRiemannOperator Λ ν' μ' σ (a + x) := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hσ : (fun w : ℂ ↦ σ ((c : ℂ ⧸ Λ) + (w : ℂ ⧸ Λ))) = fun w ↦ σ ((w + c : ℂ) : ℂ ⧸ Λ) :=
    funext fun w ↦ by rw [QuotientAddGroup.mk_add, add_comm]
  refine (torusCauchyRiemannOperator_quotientMk_apply (ν := ν) (μ := μ) _ z v).trans
    (Eq.trans ?_ (torusCauchyRiemannOperator_quotientMk_apply (ν := ν') (μ := μ') σ (c + z) v).symm)
  rw [hσ, conjWirtingerDeriv_comp_add_right (fun w : ℂ ↦ σ w), add_comm z c,
    QuotientAddGroup.mk_add, hν, hμ]

/-- $`\partial\operatorname{bar}` commutes with translations of the torus:
$`\partial\operatorname{bar}(\sigma \circ \tau_a) = (\partial\operatorname{bar}(\sigma)) \circ \tau_a`,
the one-forms at {lean}`x` and at $`a + x` both read on the tangent space $`\mathbb{C}`. -/
theorem SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_comp_add_left
    (σ : ℂ ⧸ Λ → ℂ) (a x : ℂ ⧸ Λ) :
    (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction (fun y ↦ σ (a + y)) x =
      (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction σ (a + x) := by
  have h := torusCauchyRiemannOperator_comp_add_left (ν := 0) (μ := 0) (ν' := 0) (μ' := 0) (a := a)
    (fun _ ↦ rfl) (fun _ ↦ rfl) σ x
  ext v
  have hv := congr($h v)
  rw [torusCauchyRiemannOperator_apply (fun y ↦ σ (a + y)) x v,
    torusCauchyRiemannOperator_apply σ (a + x) v] at hv
  simp only [Pi.zero_apply, zero_mul, add_zero] at hv
  exact hv

/-! ### Translations of one-forms -/

section OneForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) F (Trivial (ℂ ⧸ Λ) F)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

/-- *Translation of Sobolev one-forms.* The pullback $`\theta \mapsto (x \mapsto \theta (a + x))` of
one-forms on $`\mathbb{C} / \Lambda` along the translation $`\tau_a`, as a continuous linear map of
$`W^{k,p}(\mathbb{C} / \Lambda, T^*C \otimes F)`
({forward}`TauCeti.SobolevSection.Represents.torusOneFormTranslateL`): precomposition with $`\tau_a`
({name}`TauCeti.torusOneFormCompL`). The derivative of $`\tau_a` is the identity of $`\mathbb{C}`,
so no derivative enters. -/
def torusOneFormTranslateL (a : ℂ ⧸ Λ) :
    SobolevSection A.tangentHom volume p k →L[ℝ] SobolevSection A.tangentHom volume p k :=
  torusOneFormCompL A A p k _ (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a).isLocalDiffeomorph
    (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a).surjective

variable {A p k}

/-- *Translation of one-forms, read as sections of a trivial bundle*
({name}`TauCeti.torusOneFormSobolevEquiv`), is the pullback along the translation
({name}`TauCeti.SobolevSection.compDiffeomorphL`). -/
theorem torusOneFormSobolevEquiv_torusOneFormTranslateL (a : ℂ ⧸ Λ)
    (w : SobolevSection A.tangentHom volume p k) :
    torusOneFormSobolevEquiv A p k (torusOneFormTranslateL A p k a w) =
      SobolevSection.compDiffeomorphL _ _ (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p k
        (torusOneFormSobolevEquiv A p k w) := by
  rw [SobolevSection.compDiffeomorphL_eq_compLocalDiffeomorphL]
  exact torusOneFormSobolevEquiv_torusOneFormCompL _ _ _ w

/-- *Translation of a representative.* If the one-form {lean}`θ` represents {lean}`w`, then
$`x \mapsto \theta (a + x)` represents the translate of {lean}`w` by {lean}`a`. -/
theorem SobolevSection.Represents.torusOneFormTranslateL (a : ℂ ⧸ Λ)
    {w : SobolevSection A.tangentHom volume p k} {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F} (hθ : w.Represents θ) :
    (torusOneFormTranslateL A p k a w).Represents fun x ↦ θ (a + x) := by
  have h := hθ.torusOneFormCompL (A' := A) (p := p) (k := k)
    (hf := (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a).isLocalDiffeomorph)
    (hfs := (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a).surjective)
  simp only [Diffeomorph.constVAdd_apply, vadd_eq_add] at h
  exact h

/-- The translate of {lean}`w` by {lean}`a` is the Sobolev one-form represented by
$`x \mapsto \theta (a + x)`, for any one-form {lean}`θ` representing {lean}`w`. -/
theorem torusOneFormTranslateL_apply_eq_iff (a : ℂ ⧸ Λ)
    {w w' : SobolevSection A.tangentHom volume p k} {θ : ℂ ⧸ Λ → ℂ →L[ℝ] F}
    (hθ : w.Represents θ) :
    torusOneFormTranslateL A p k a w = w' ↔ w'.Represents fun x ↦ θ (a + x) :=
  ⟨fun h ↦ h ▸ SobolevSection.Represents.torusOneFormTranslateL a hθ,
    fun h ↦ SobolevSection.eq_of_ae_eq_coord (SobolevSection.Represents.torusOneFormTranslateL a hθ)
      h⟩

variable (A p k) in
/-- Translation by $`0` is the identity. -/
@[simp]
theorem torusOneFormTranslateL_zero :
    torusOneFormTranslateL A p k (0 : ℂ ⧸ Λ) = ContinuousLinearMap.id ℝ _ :=
  torusOneFormCompL_eq_id _ _ fun x ↦ by simp only [Diffeomorph.constVAdd_apply, zero_vadd]

variable (A p k) in
/-- *Translations compose*: translating by $`a + b` is translating by {lean}`b`, then by {lean}`a`.
-/
theorem torusOneFormTranslateL_add (a b : ℂ ⧸ Λ) :
    torusOneFormTranslateL A p k (a + b) =
      (torusOneFormTranslateL A p k a).comp (torusOneFormTranslateL A p k b) :=
  (torusOneFormCompL_comp_torusOneFormCompL _ _ _ _ fun x ↦ by
    simp only [Diffeomorph.constVAdd_apply, vadd_vadd, add_comm b a]).symm

/-! ### Translations of $`(0,1)`-forms -/

/-- *Translations preserve $`(0,1)`-forms.* -/
theorem torusOneFormTranslateL_mem_zeroOneSobolevSections (a : ℂ ⧸ Λ)
    {w : SobolevSection A.tangentHom volume p k} (hw : w ∈ zeroOneSobolevSections A volume p k) :
    torusOneFormTranslateL A p k a w ∈ zeroOneSobolevSections A volume p k :=
  torusOneFormCompL_mem_zeroOneSobolevSections hw

variable (A p k) in
/-- *Translation of Sobolev $`(0,1)`-forms.* The pullback
$`\theta \mapsto (x \mapsto \theta (a + x))` along the translation $`\tau_a`, as a continuous linear
map of the Sobolev $`(0,1)`-forms $`W^{k,p}(\mathbb{C} / \Lambda, \Lambda^{0,1} \otimes F)`: the
restriction of {name}`TauCeti.torusOneFormTranslateL` ({name}`TauCeti.torusZeroOneCompL`). -/
def torusZeroOneTranslateL (a : ℂ ⧸ Λ) :
    zeroOneSobolevSections A volume p k →L[ℝ] zeroOneSobolevSections A volume p k :=
  torusZeroOneCompL A A p k _ (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a).isLocalDiffeomorph
    (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a).surjective

@[simp]
theorem coe_torusZeroOneTranslateL (a : ℂ ⧸ Λ) (w : zeroOneSobolevSections A volume p k) :
    (torusZeroOneTranslateL A p k a w : SobolevSection A.tangentHom volume p k) =
      torusOneFormTranslateL A p k a w :=
  coe_torusZeroOneCompL w

variable (A p k) in
/-- Translation of $`(0,1)`-forms by $`0` is the identity. -/
@[simp]
theorem torusZeroOneTranslateL_zero :
    torusZeroOneTranslateL A p k (0 : ℂ ⧸ Λ) = ContinuousLinearMap.id ℝ _ := by
  ext1 w
  exact Subtype.ext (by simp)

variable (A p k) in
/-- *Translations of $`(0,1)`-forms compose*: translating by $`a + b` is translating by {lean}`b`,
then by {lean}`a`. -/
theorem torusZeroOneTranslateL_add (a b : ℂ ⧸ Λ) :
    torusZeroOneTranslateL A p k (a + b) =
      (torusZeroOneTranslateL A p k a).comp (torusZeroOneTranslateL A p k b) := by
  ext1 w
  exact Subtype.ext (by simp [torusOneFormTranslateL_add])

variable (A p k) in
/-- *The deck involution.* Translation by an element {lean}`a` with $`a + a = 0`, such as the deck
transformation of a double cover of a torus, is an involution of the Sobolev $`(0,1)`-forms. -/
theorem torusZeroOneTranslateL_involutive {a : ℂ ⧸ Λ} (ha : a + a = 0) :
    Function.Involutive (torusZeroOneTranslateL A p k a) := fun w ↦ by
  rw [← ContinuousLinearMap.comp_apply, ← torusZeroOneTranslateL_add, ha,
    torusZeroOneTranslateL_zero, ContinuousLinearMap.id_apply]

variable (A p k) in
/-- *Iterated translations of $`(0,1)`-forms*: translating by $`n \cdot a` is the {lean}`n`-th power
of translating by {lean}`a`. -/
theorem torusZeroOneTranslateL_nsmul (n : ℕ) (a : ℂ ⧸ Λ) :
    torusZeroOneTranslateL A p k (n • a) = torusZeroOneTranslateL A p k a ^ n := by
  induction n with
  | zero => rw [zero_nsmul, torusZeroOneTranslateL_zero, pow_zero, ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [succ_nsmul, add_comm, torusZeroOneTranslateL_add, ih, pow_succ',
      ContinuousLinearMap.mul_def]

/-- *Translations of $`(0,1)`-forms are complex linear*: they commute with multiplication by $`i`
({name}`TauCeti.zeroOneSobolevSections.almostComplexStructure`). -/
theorem torusZeroOneTranslateL_almostComplexStructure (a : ℂ ⧸ Λ)
    (w : zeroOneSobolevSections A volume p k) :
    torusZeroOneTranslateL A p k a (zeroOneSobolevSections.almostComplexStructure A volume p k w) =
      zeroOneSobolevSections.almostComplexStructure A volume p k
        (torusZeroOneTranslateL A p k a w) :=
  torusZeroOneCompL_almostComplexStructure w

end OneForm

/-! ### Translations commute with the realization of the normal operator -/

section Operator

variable {A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ν μ : ℂ ⧸ Λ → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
  (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)

include hν hμ in
/-- *Translations intertwine realizations of normal operators.* If the coefficients {lean}`ν'` and
{lean}`μ'` translated by {lean}`a` are {lean}`ν` and {lean}`μ`, then for $`1 \le p < \infty` the
realizations
$`W^{1,p}(\mathbb{C} / \Lambda, \mathbb{C}) \to L^p(\mathbb{C} / \Lambda, \Lambda^{0,1})` of
$`D = \partial\operatorname{bar} + \nu + \mu \operatorname{conj}` and
$`D' = \partial\operatorname{bar} + \nu' + \mu' \operatorname{conj}`
({name}`TauCeti.torusCauchyRiemannSobolevL`) satisfy $`D \circ \tau_a^* = \tau_a^* \circ D'` for the
pullbacks along $`\tau_a` of sections ({name}`TauCeti.SobolevSection.compDiffeomorphL`) and of
$`(0,1)`-forms ({name}`TauCeti.torusZeroOneTranslateL`). -/
theorem torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_apply_add {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') {a : ℂ ⧸ Λ}
    (hνa : ∀ x, ν' (a + x) = ν x) (hμa : ∀ x, μ' (a + x) = μ x) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν hμ p).comp
        (SobolevSection.compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1) =
      (torusZeroOneTranslateL A p 0 a).comp (torusCauchyRiemannSobolevL A hν' hμ' p) := by
  rw [SobolevSection.compDiffeomorphL_eq_compLocalDiffeomorphL]
  refine torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL hν' hμ' hν hμ _ _ (fun σ x ↦ ?_) hp
  -- The type of `torusCauchyRiemannOperator Λ ν μ σ y` depends on `y`, so `simp` cannot rewrite
  -- the point `τ_a x` and `rw` does; `simp` rewrites the translate under the binder.
  rw [Diffeomorph.constVAdd_apply, vadd_eq_add]
  simpa only [Diffeomorph.constVAdd_apply, vadd_eq_add]
    using torusCauchyRiemannOperator_comp_add_left hνa hμa σ x

include hν hμ in
/-- *Translations commute with the realization of the normal operator.* If the coefficients
{lean}`ν` and {lean}`μ` are invariant under translation by {lean}`a`, then for $`1 \le p < \infty`
the realization
$`W^{1,p}(\mathbb{C} / \Lambda, \mathbb{C}) \to L^p(\mathbb{C} / \Lambda, \Lambda^{0,1})` of
$`\partial\operatorname{bar} + \nu + \mu \operatorname{conj}`
({name}`TauCeti.torusCauchyRiemannSobolevL`) intertwines the pullbacks along $`\tau_a` of sections
({name}`TauCeti.SobolevSection.compDiffeomorphL`) and of $`(0,1)`-forms
({name}`TauCeti.torusZeroOneTranslateL`). -/
theorem torusCauchyRiemannSobolevL_comp_compDiffeomorphL {a : ℂ ⧸ Λ}
    (hνa : ∀ x, ν (a + x) = ν x) (hμa : ∀ x, μ (a + x) = μ x) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν hμ p).comp
        (SobolevSection.compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1) =
      (torusZeroOneTranslateL A p 0 a).comp (torusCauchyRiemannSobolevL A hν hμ p) :=
  torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_apply_add hν hμ hν hμ hνa hμa hp

end Operator

end TauCeti
