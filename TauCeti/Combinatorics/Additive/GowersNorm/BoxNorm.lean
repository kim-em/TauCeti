/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.GowersNorm.Integrability
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Box inner products and box norms

Let $`X 0, \ldots, X (k - 1)` be spaces carrying measures $`\mu i`, usually probability measures,
and write $`P` = {name (full := MeasureTheory.Measure.pi)}`Measure.pi` of $`\mu`. For a family
$`F : (\operatorname{Fin} k \to \operatorname{Bool}) \to (\forall i, X(i)) \to \mathbb{C}` indexed
by the vertices of the discrete cube, the _box inner product_ is

$`\operatorname{boxInner}(\mu, F) = \iint \prod_{\omega} C^{|\omega|} F(\omega, \operatorname{select}(\omega, x^0, x^1)) \, dP(x^0) \, dP(x^1)`,

an average over the boxes spanned by two independent points $`x^0, x^1` of the product, where $`C`
is complex conjugation and $`|\omega|` the weight of $`\omega`. The _box norm_ of
$`F : (\forall i, X(i)) \to \mathbb{C}` is the $`2^k`-th root of the real part of the box inner
product of the constant family {forward_lean}`fun _ ↦ F`. For finite sets with uniform measures
these are the box norms of Gowers, and the box inner products of Green and Tao. Directional box
norms and Gowers norms on a measured abelian group are box norms of functions of the form
$`y \mapsto f (x + y 0 + \cdots + y (k - 1))`.

This file sets up the definitions and the computations that later inequalities run on:

* {forward}`TauCeti.MeasureTheory.boxInner_update_smul`,
  {forward}`TauCeti.MeasureTheory.boxInner_update_add`: the box inner product is additive in each
  $`F \omega`, and linear or conjugate-linear according to the parity of the weight of $`\omega`;
* {forward}`TauCeti.MeasureTheory.boxInner_eq_integral_boxInner`: *splitting off the first
  coordinate*, the box inner product in dimension $`k + 1` is the average over pairs $`(a, a')`
  of first coordinates of a box inner product in dimension $`k`, of the family
  $`y \mapsto F((\mathrm{false}, \omega), (a, y)) \cdot \operatorname{conj}(F((\mathrm{true}, \omega), (a', y)))`,
  which is integrable in $`(a, a')` ({forward}`TauCeti.MeasureTheory.integrable_boxInner_cons`);
* {forward}`TauCeti.MeasureTheory.boxInner_eq_integral_mul_conj`: integrating out the first
  coordinate instead writes it as an average, over the boxes of the other coordinates, of
  $`A \cdot \operatorname{conj}(B)`, where $`A` and $`B` are first-coordinate averages built from
  the halves $`F((\mathrm{false}, \cdot))` and $`F((\mathrm{true}, \cdot))` of the family;
* {forward}`TauCeti.MeasureTheory.boxInner_const_eq_integral_norm_sq`,
  {forward}`TauCeti.MeasureTheory.re_boxInner_const_nonneg`,
  {forward}`TauCeti.MeasureTheory.im_boxInner_const`: for a constant family $`A = B`, so the box
  inner product is an average of squared norms; for σ-finite $`\mu i`, in every positive dimension
  it is real and nonnegative, with no integrability assumption;
* {forward}`TauCeti.MeasureTheory.boxNorm_pow_eq_integral_boxNorm_pow`: the *inductive formula*
  $`\operatorname{boxNorm}(\mu, F)^{2^{k + 1}} = \iint \operatorname{boxNorm}(\operatorname{Fin.tail} \mu, F(a, \cdot) \cdot \operatorname{conj}(F(a', \cdot)))^{2^k}`;
* {forward}`TauCeti.MeasureTheory.boxNorm_eq_norm_integral`: in dimension one,
  $`\operatorname{boxNorm}(\mu, F) = \left\| \int F \, dP \right\|`.

Theorems about integrals over the box assume that the functions lie in $`L^{2^k}(P)`, which by
Hölder's inequality makes every product over the cube integrable
({name}`TauCeti.DiscreteCube.integrable_prod_conjPow_select`).

## References

* W. T. Gowers, _Hypergraph regularity and the multidimensional Szemerédi theorem_, Ann. of Math.
  166 (2007) 897–946.
* B. Green and T. Tao, _Linear equations in primes_, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B: Definition B.1 and (B.2).
-/

public section

open MeasureTheory Finset ComplexConjugate TauCeti.DiscreteCube
open scoped ENNReal

namespace TauCeti.MeasureTheory

section Defs

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)]

/-- The *box inner product* of a family {lean}`F` of functions on {lean}`∀ i, X i` indexed by the
vertices of the cube {lean}`Fin k → Bool`: the integral, over two independent points $`x^0, x^1` of
the product measure {lean}`Measure.pi μ`, of
$`\prod_{\omega} \operatorname{conjPow}(\omega, F(\omega, \operatorname{select}(\omega, x^0, x^1)))`.
-/
noncomputable def boxInner (μ : ∀ i, Measure (X i)) (F : (Fin k → Bool) → (∀ i, X i) → ℂ) : ℂ :=
  ∫ x : (∀ i, X i) × (∀ i, X i), ∏ ω, conjPow ω (F ω (select ω x.1 x.2))
    ∂((Measure.pi μ).prod (Measure.pi μ))

/-- The *box norm* of {lean}`F : (∀ i, X i) → ℂ`: the $`2^k`-th root of the real part of the box
inner product of the constant family {lean}`fun _ ↦ F`. In positive dimension and for σ-finite
$`\mu i`, that inner product is real and nonnegative
({forward}`TauCeti.MeasureTheory.ofReal_boxNorm_pow_eq_boxInner`).
-/
noncomputable def boxNorm (μ : ∀ i, Measure (X i)) (F : (∀ i, X i) → ℂ) : ℝ :=
  (boxInner μ fun _ ↦ F).re ^ ((2 ^ k : ℝ)⁻¹)

variable (μ : ∀ i, Measure (X i))

theorem boxInner_def (F : (Fin k → Bool) → (∀ i, X i) → ℂ) :
    boxInner μ F = ∫ x : (∀ i, X i) × (∀ i, X i), ∏ ω, conjPow ω (F ω (select ω x.1 x.2))
      ∂((Measure.pi μ).prod (Measure.pi μ)) :=
  (rfl)

theorem boxNorm_def (F : (∀ i, X i) → ℂ) :
    boxNorm μ F = (boxInner μ fun _ ↦ F).re ^ ((2 ^ k : ℝ)⁻¹) :=
  (rfl)

omit [∀ i, MeasurableSpace (X i)] in
/-- Replacing the function at the vertex {lean}`ω` by {lean}`G` replaces the factor at {lean}`ω` of
the product over the cube. -/
private theorem prod_conjPow_update (F : (Fin k → Bool) → (∀ i, X i) → ℂ) (ω : Fin k → Bool)
    (G : (∀ i, X i) → ℂ) (x : (∀ i, X i) × (∀ i, X i)) :
    ∏ ω', conjPow ω' (Function.update F ω G ω' (select ω' x.1 x.2)) =
      conjPow ω (G (select ω x.1 x.2)) *
        ∏ ω' ∈ univ \ {ω}, conjPow ω' (F ω' (select ω' x.1 x.2)) := by
  have h : (fun ω' ↦ conjPow ω' (Function.update F ω G ω' (select ω' x.1 x.2))) =
      Function.update (fun ω' ↦ conjPow ω' (F ω' (select ω' x.1 x.2))) ω
        (conjPow ω (G (select ω x.1 x.2))) :=
    funext <| Function.apply_update
      (fun ω' (H : (∀ i, X i) → ℂ) ↦ conjPow ω' (H (select ω' x.1 x.2))) F ω G
  rw [h, prod_update_of_mem (mem_univ ω)]

/-- Scaling the function at the vertex {lean}`ω` by {lean}`c` scales the box inner product by
{lean}`conjPow ω c`: the box inner product is linear in {lean}`F ω` when the weight of {lean}`ω` is
even and conjugate-linear when it is odd. -/
theorem boxInner_update_smul (F : (Fin k → Bool) → (∀ i, X i) → ℂ) (ω : Fin k → Bool)
    (G : (∀ i, X i) → ℂ) (c : ℂ) :
    boxInner μ (Function.update F ω (c • G)) =
      conjPow ω c * boxInner μ (Function.update F ω G) := by
  simp only [boxInner, ← integral_const_mul, prod_conjPow_update, Pi.smul_apply, smul_eq_mul,
    map_mul, mul_assoc]

end Defs

section Additive

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, IsProbabilityMeasure (μ i)]

/-- The box inner product is additive in the function at each vertex, when all the functions
involved lie in $`L^{2^k}`. -/
theorem boxInner_update_add {F : (Fin k → Bool) → (∀ i, X i) → ℂ} (ω : Fin k → Bool)
    {G₁ G₂ : (∀ i, X i) → ℂ} (hF : ∀ ω', ω' ≠ ω → MemLp (F ω') (2 ^ k) (Measure.pi μ))
    (hG₁ : MemLp G₁ (2 ^ k) (Measure.pi μ)) (hG₂ : MemLp G₂ (2 ^ k) (Measure.pi μ)) :
    boxInner μ (Function.update F ω (G₁ + G₂)) =
      boxInner μ (Function.update F ω G₁) + boxInner μ (Function.update F ω G₂) := by
  have hint (G : (∀ i, X i) → ℂ) (hG : MemLp G (2 ^ k) (Measure.pi μ)) :=
    integrable_prod_conjPow_select (Fintype.card_fin k) (F := Function.update F ω G) fun ω' ↦ by
      rcases eq_or_ne ω' ω with rfl | h
      · simpa using hG
      · simpa [h] using hF ω' h
  simp only [boxInner]
  rw [← integral_add (hint G₁ hG₁) (hint G₂ hG₂)]
  simp only [prod_conjPow_update, Pi.add_apply, map_add, add_mul]

end Additive

section Split

/-! ### Splitting off the first coordinate -/

variable {k : ℕ} {X : Fin (k + 1) → Type*}

/-- Splitting a box along its first coordinate: the product over the cube {lean}`Fin (k + 1) → Bool`
at the box spanned by {lean}`Fin.cons a y` and {lean}`Fin.cons a' y'` is the product over the half
$`(\mathrm{false}, \omega)` at first coordinate {lean}`a`, times the conjugate of the product over
the half $`(\mathrm{true}, \omega)` at first coordinate {lean}`a'`, both at the vertices of the box
spanned by $`y, y'`. -/
private theorem prod_conjPow_select_cons (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (a a' : X 0) (y y' : ∀ i : Fin k, X i.succ) :
    ∏ ω, conjPow ω (F ω (select ω (Fin.cons a y) (Fin.cons a' y'))) =
      (∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons false ω) (Fin.cons a (select ω y y')))) *
        conj (∏ ω : Fin k → Bool,
          conjPow ω (F (Fin.cons true ω) (Fin.cons a' (select ω y y')))) := by
  rw [DiscreteCube.prod_cons, map_prod]
  simp [select_cons, conjPow_cons]

/-- The same splitting, with the two halves combined vertex by vertex into the family
$`y \mapsto F((\mathrm{false}, \omega), (a, y)) \cdot \operatorname{conj}(F((\mathrm{true}, \omega), (a', y)))`. -/
private theorem prod_conjPow_select_cons' (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (a a' : X 0) (y y' : ∀ i : Fin k, X i.succ) :
    ∏ ω, conjPow ω (F ω (select ω (Fin.cons a y) (Fin.cons a' y'))) =
      ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons false ω) (Fin.cons a (select ω y y')) *
        conj (F (Fin.cons true ω) (Fin.cons a' (select ω y y')))) := by
  rw [prod_conjPow_select_cons, map_prod, ← prod_mul_distrib]
  simp [map_mul]

variable [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]

/-- {name}`Measure.measurePreserving_finCons_prod` for the family {lean}`μ`, written as
{lean}`Fin.cons (μ 0) (Fin.tail μ)`. -/
private theorem measurePreserving_cons_cons :
    MeasurePreserving
      (fun z : (X 0 × X 0) × ((∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ)) ↦
        ((Fin.cons z.1.1 z.2.1 : ∀ i, X i), (Fin.cons z.1.2 z.2.2 : ∀ i, X i)))
      (((μ 0).prod (μ 0)).prod ((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))))
      ((Measure.pi μ).prod (Measure.pi μ)) := by
  simpa only [Fin.cons_self_tail] using Measure.measurePreserving_finCons_prod (μ 0) (Fin.tail μ)

/-- An integrable function over the box space is integrable after prepending first
coordinates. -/
private theorem integrable_comp_cons_cons {g : (∀ i, X i) × (∀ i, X i) → ℂ}
    (hg : Integrable g ((Measure.pi μ).prod (Measure.pi μ))) :
    Integrable (fun z : (X 0 × X 0) × ((∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ)) ↦
        g (Fin.cons z.1.1 z.2.1, Fin.cons z.1.2 z.2.2))
      (((μ 0).prod (μ 0)).prod ((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ)))) :=
  (measurePreserving_cons_cons μ).integrable_comp_of_integrable hg

/-- The integral over the box space as an integral over the product of the space of pairs of
first coordinates and the space of pairs of remaining coordinates. -/
private theorem integral_eq_integral_cons_cons {g : (∀ i, X i) × (∀ i, X i) → ℂ}
    (hg : Integrable g ((Measure.pi μ).prod (Measure.pi μ))) :
    ∫ x, g x ∂((Measure.pi μ).prod (Measure.pi μ)) =
      ∫ z : (X 0 × X 0) × ((∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ)),
        g (Fin.cons z.1.1 z.2.1, Fin.cons z.1.2 z.2.2)
        ∂(((μ 0).prod (μ 0)).prod ((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ)))) := by
  have hΨ := measurePreserving_cons_cons μ
  rw [← hΨ.map_eq, integral_map hΨ.measurable.aemeasurable]
  rw [hΨ.map_eq]
  exact hg.aestronglyMeasurable

/-- Splitting off the first coordinate, with the pair $`(a, a')` of first coordinates outside, for
an integrable integrand. -/
private theorem boxInner_eq_integral_boxInner_of_integrable
    (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (hF : Integrable (fun x : (∀ i, X i) × (∀ i, X i) ↦ ∏ ω, conjPow ω (F ω (select ω x.1 x.2)))
      ((Measure.pi μ).prod (Measure.pi μ))) :
    boxInner μ F = ∫ a : X 0 × X 0, boxInner (Fin.tail μ) (fun ω y ↦
        F (Fin.cons false ω) (Fin.cons a.1 y) * conj (F (Fin.cons true ω) (Fin.cons a.2 y)))
      ∂((μ 0).prod (μ 0)) := by
  rw [boxInner, integral_eq_integral_cons_cons μ hF,
    integral_prod _ (integrable_comp_cons_cons μ hF)]
  simp only [boxInner, prod_conjPow_select_cons']

/-- For an integrable integrand, the box inner products in the remaining coordinates of the families
obtained by fixing the pair $`(a, a')` of first coordinates are integrable in $`(a, a')`. -/
private theorem integrable_boxInner_cons_of_integrable
    (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (hF : Integrable (fun x : (∀ i, X i) × (∀ i, X i) ↦ ∏ ω, conjPow ω (F ω (select ω x.1 x.2)))
      ((Measure.pi μ).prod (Measure.pi μ))) :
    Integrable (fun a : X 0 × X 0 ↦ boxInner (Fin.tail μ) (fun ω y ↦
        F (Fin.cons false ω) (Fin.cons a.1 y) * conj (F (Fin.cons true ω) (Fin.cons a.2 y))))
      ((μ 0).prod (μ 0)) := by
  refine ((integrable_comp_cons_cons μ hF).integral_prod_left).congr (ae_of_all _ fun a ↦ ?_)
  simp only [boxInner, prod_conjPow_select_cons']

/-- Splitting off the first coordinate, with the pair $`(a, a')` of first coordinates inside, for
an integrable integrand. -/
private theorem boxInner_eq_integral_mul_conj_of_integrable
    (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (hF : Integrable (fun x : (∀ i, X i) × (∀ i, X i) ↦ ∏ ω, conjPow ω (F ω (select ω x.1 x.2)))
      ((Measure.pi μ).prod (Measure.pi μ))) :
    boxInner μ F = ∫ y : (∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ),
      (∫ a, ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons false ω) (Fin.cons a (select ω y.1 y.2)))
        ∂μ 0) *
      conj (∫ a, ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons true ω) (Fin.cons a (select ω y.1 y.2)))
        ∂μ 0)
      ∂((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))) := by
  rw [boxInner, integral_eq_integral_cons_cons μ hF,
    integral_prod_symm _ (integrable_comp_cons_cons μ hF)]
  simp only [prod_conjPow_select_cons, ← integral_conj, ← integral_prod_mul]

/-- For a constant family and an integrable integrand, the box inner product is the average over
the boxes of the remaining coordinates of the squared norm of a first-coordinate average. -/
private theorem boxInner_const_eq_integral_norm_sq_of_integrable (F : (∀ i, X i) → ℂ)
    (hF : Integrable (fun x : (∀ i, X i) × (∀ i, X i) ↦
      ∏ ω : Fin (k + 1) → Bool, conjPow ω (F (select ω x.1 x.2)))
      ((Measure.pi μ).prod (Measure.pi μ))) :
    boxInner μ (fun _ ↦ F) = ((∫ y : (∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ),
      ‖∫ a, ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons a (select ω y.1 y.2))) ∂μ 0‖ ^ 2
      ∂((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))) : ℝ) : ℂ) := by
  rw [boxInner_eq_integral_mul_conj_of_integrable μ _ hF, ← integral_complex_ofReal]
  simp only [Complex.mul_conj', Complex.ofReal_pow]

/-- In dimension $`k + 1`, the box inner product of a constant family is a nonnegative real number:
an average of squared norms when the integrand is integrable, and $`0` otherwise. No integrability
is assumed. -/
private theorem exists_nonneg_boxInner_const_eq_ofReal_succ (F : (∀ i, X i) → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ boxInner μ (fun _ ↦ F) = r := by
  by_cases hF : Integrable (fun x : (∀ i, X i) × (∀ i, X i) ↦
      ∏ ω : Fin (k + 1) → Bool, conjPow ω (F (select ω x.1 x.2)))
      ((Measure.pi μ).prod (Measure.pi μ))
  · exact ⟨_, integral_nonneg fun _ ↦ by positivity,
      boxInner_const_eq_integral_norm_sq_of_integrable μ F hF⟩
  · exact ⟨0, le_rfl, by rw [boxInner, integral_undef hF, Complex.ofReal_zero]⟩

section Probability

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- *Splitting off the first coordinate.* For functions in $`L^{2^{k + 1}}`, the box inner
product in dimension $`k + 1` is the average, over pairs $`(a, a')` of first coordinates, of the box
inner product in the remaining {lean}`k` coordinates of the family whose function at $`\omega` is
$`y \mapsto F((\mathrm{false}, \omega), (a, y)) \cdot \operatorname{conj}(F((\mathrm{true}, \omega), (a', y)))`. -/
theorem boxInner_eq_integral_boxInner (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (hF : ∀ ω, MemLp (F ω) (2 ^ (k + 1)) (Measure.pi μ)) :
    boxInner μ F = ∫ a : X 0 × X 0, boxInner (Fin.tail μ) (fun ω y ↦
        F (Fin.cons false ω) (Fin.cons a.1 y) * conj (F (Fin.cons true ω) (Fin.cons a.2 y)))
      ∂((μ 0).prod (μ 0)) :=
  boxInner_eq_integral_boxInner_of_integrable μ F
    (integrable_prod_conjPow_select (Fintype.card_fin _) hF)

/-- For functions in $`L^{2^{k + 1}}`, the box inner product in the remaining {lean}`k` coordinates
of the family whose function at $`\omega` is
$`y \mapsto F((\mathrm{false}, \omega), (a, y)) \cdot \operatorname{conj}(F((\mathrm{true}, \omega), (a', y)))`
is integrable in the pair $`(a, a')` of first coordinates. -/
theorem integrable_boxInner_cons (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (hF : ∀ ω, MemLp (F ω) (2 ^ (k + 1)) (Measure.pi μ)) :
    Integrable (fun a : X 0 × X 0 ↦ boxInner (Fin.tail μ) (fun ω y ↦
        F (Fin.cons false ω) (Fin.cons a.1 y) * conj (F (Fin.cons true ω) (Fin.cons a.2 y))))
      ((μ 0).prod (μ 0)) :=
  integrable_boxInner_cons_of_integrable μ F
    (integrable_prod_conjPow_select (Fintype.card_fin _) hF)

/-- *Integrating out the first coordinate.* For functions in $`L^{2^{k + 1}}`, the box inner product
in dimension $`k + 1` is the average, over the boxes spanned by two points $`y, y'` of the remaining
coordinates, of $`A \cdot \operatorname{conj}(B)`, where $`A` and $`B` are the averages over the
first coordinate $`a` of the products over the cube {lean}`Fin k → Bool` of the halves
$`F((\mathrm{false}, \omega))` and $`F((\mathrm{true}, \omega))` of the family, evaluated at
{forward_lean}`Fin.cons a (select ω y y')`. -/
theorem boxInner_eq_integral_mul_conj (F : (Fin (k + 1) → Bool) → (∀ i, X i) → ℂ)
    (hF : ∀ ω, MemLp (F ω) (2 ^ (k + 1)) (Measure.pi μ)) :
    boxInner μ F = ∫ y : (∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ),
      (∫ a, ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons false ω) (Fin.cons a (select ω y.1 y.2)))
        ∂μ 0) *
      conj (∫ a, ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons true ω) (Fin.cons a (select ω y.1 y.2)))
        ∂μ 0)
      ∂((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))) :=
  boxInner_eq_integral_mul_conj_of_integrable μ F
    (integrable_prod_conjPow_select (Fintype.card_fin _) hF)

/-- For {lean}`F` in $`L^{2^{k + 1}}`, the box inner product of the constant family
{lean}`fun _ ↦ F` is the average, over the boxes spanned by two points $`y, y'` of the remaining
coordinates, of the squared norm of the average over the first coordinate $`a` of
$`\prod_{\omega} \operatorname{conjPow}(\omega, F(a, \operatorname{select}(\omega, y, y')))`. -/
theorem boxInner_const_eq_integral_norm_sq (F : (∀ i, X i) → ℂ)
    (hF : MemLp F (2 ^ (k + 1)) (Measure.pi μ)) :
    boxInner μ (fun _ ↦ F) = ((∫ y : (∀ i : Fin k, X i.succ) × (∀ i : Fin k, X i.succ),
      ‖∫ a, ∏ ω : Fin k → Bool, conjPow ω (F (Fin.cons a (select ω y.1 y.2))) ∂μ 0‖ ^ 2
      ∂((Measure.pi (Fin.tail μ)).prod (Measure.pi (Fin.tail μ))) : ℝ) : ℂ) :=
  boxInner_const_eq_integral_norm_sq_of_integrable μ F
    (integrable_prod_conjPow_select (Fintype.card_fin _) fun _ ↦ hF)

end Probability

end Split

section Positivity

/-! ### Positivity and the box norm -/

variable {k : ℕ} {X : Fin k → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, SigmaFinite (μ i)]

/-- In positive dimension, the box inner product of a constant family has nonnegative real part.
No integrability is assumed. -/
theorem re_boxInner_const_nonneg (hk : k ≠ 0) (F : (∀ i, X i) → ℂ) :
    0 ≤ (boxInner μ fun _ ↦ F).re := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨r, hr, h⟩ := exists_nonneg_boxInner_const_eq_ofReal_succ μ F
  rwa [h, Complex.ofReal_re]

/-- In positive dimension, the box inner product of a constant family is real. No integrability
is assumed. -/
theorem im_boxInner_const (hk : k ≠ 0) (F : (∀ i, X i) → ℂ) :
    (boxInner μ fun _ ↦ F).im = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨r, -, h⟩ := exists_nonneg_boxInner_const_eq_ofReal_succ μ F
  rw [h, Complex.ofReal_im]

/-- In positive dimension, the box norm is nonnegative. -/
theorem boxNorm_nonneg (hk : k ≠ 0) (F : (∀ i, X i) → ℂ) : 0 ≤ boxNorm μ F :=
  Real.rpow_nonneg (re_boxInner_const_nonneg μ hk F) _

/-- The $`2^k`-th power of the box norm is the real part of the box inner product of the
constant family. In dimension $`0` the root is the first power, so no positivity is needed
there. -/
theorem boxNorm_pow_eq_re_boxInner (F : (∀ i, X i) → ℂ) :
    boxNorm μ F ^ 2 ^ k = (boxInner μ fun _ ↦ F).re := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [boxNorm]
  rw [boxNorm, ← Real.rpow_mul_natCast (re_boxInner_const_nonneg μ hk F)]
  simp

/-- In positive dimension, the $`2^k`-th power of the box norm is the box inner product of the
constant family. -/
theorem ofReal_boxNorm_pow_eq_boxInner (hk : k ≠ 0) (F : (∀ i, X i) → ℂ) :
    ((boxNorm μ F ^ 2 ^ k : ℝ) : ℂ) = boxInner μ fun _ ↦ F := by
  rw [boxNorm_pow_eq_re_boxInner, Complex.ext_iff]
  simp [im_boxInner_const μ hk F]

end Positivity

section Inductive

/-! ### The inductive formula -/

variable {k : ℕ} {X : Fin (k + 1) → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, IsProbabilityMeasure (μ i)]

/-- *The inductive formula for box norms.* For {lean}`F` in $`L^{2^{k + 1}}`, the $`2^{k + 1}`-th
power of the box norm of {lean}`F` is the average, over pairs $`(a, a')` of first coordinates, of
the $`2^k`-th power of the box norm in the remaining coordinates of
$`y \mapsto F(a, y) \cdot \operatorname{conj}(F(a', y))`. -/
theorem boxNorm_pow_eq_integral_boxNorm_pow (F : (∀ i, X i) → ℂ)
    (hF : MemLp F (2 ^ (k + 1)) (Measure.pi μ)) :
    boxNorm μ F ^ 2 ^ (k + 1) = ∫ a : X 0 × X 0,
      boxNorm (Fin.tail μ) (fun y ↦ F (Fin.cons a.1 y) * conj (F (Fin.cons a.2 y))) ^ 2 ^ k
      ∂((μ 0).prod (μ 0)) := by
  simp_rw [boxNorm_pow_eq_re_boxInner]
  rw [boxInner_eq_integral_boxInner μ _ fun _ ↦ hF]
  exact (integral_re (integrable_boxInner_cons μ _ fun _ ↦ hF)).symm

end Inductive

section DimensionOne

/-! ### Dimension one -/

variable {X : Fin 1 → Type*} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
  [∀ i, SigmaFinite (μ i)]

omit [∀ i, MeasurableSpace (X i)] in
/-- In dimension one, the product over the cube at the box spanned by $`x^0, x^1` is
$`F(x^0) \cdot \operatorname{conj}(F(x^1))`. -/
private theorem prod_conjPow_select_fin_one (F : (∀ i, X i) → ℂ) (x₀ x₁ : ∀ i, X i) :
    ∏ ω : Fin 1 → Bool, conjPow ω (F (select ω x₀ x₁)) = F x₀ * conj (F x₁) := by
  have h (b : Bool) (ω : Fin 0 → Bool) :
      select (Fin.cons b ω : Fin 1 → Bool) x₀ x₁ = bif b then x₁ else x₀ := by
    ext i
    cases b <;> simp [select_apply, Fin.fin_one_eq_zero i]
  rw [DiscreteCube.prod_cons, Fintype.prod_subsingleton _ 0, Fintype.prod_subsingleton _ 0]
  simp only [h, conjPow_cons, conjPow_zero, Bool.cond_false, Bool.cond_true, Bool.false_eq_true,
    ↓reduceIte]

/-- In dimension one, the box inner product of a constant family is $`\left\| \int F \right\|^2`. No
integrability is assumed. -/
theorem boxInner_const_eq_norm_integral_sq (F : (∀ i, X i) → ℂ) :
    boxInner μ (fun _ ↦ F) = ((‖∫ x, F x ∂Measure.pi μ‖ ^ 2 : ℝ) : ℂ) := by
  have h := integral_prod_mul (μ := Measure.pi μ) (ν := Measure.pi μ) F fun x ↦ conj (F x)
  simp only [boxInner, prod_conjPow_select_fin_one, h, integral_conj, RCLike.mul_conj]
  simp

/-- In dimension one, the box norm of {lean}`F` is the norm of its integral. -/
theorem boxNorm_eq_norm_integral (F : (∀ i, X i) → ℂ) :
    boxNorm μ F = ‖∫ x, F x ∂Measure.pi μ‖ := by
  rw [boxNorm, boxInner_const_eq_norm_integral_sq, Complex.ofReal_re,
    show ((2 : ℝ) ^ 1)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (norm_nonneg _) two_ne_zero

end DimensionOne

end TauCeti.MeasureTheory
