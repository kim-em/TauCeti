/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.AlmostComplexType
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Complex
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.VectorValued
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
public import TauCeti.Topology.Algebra.Module.Alternating.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hermitian Gram product and Hodge star of complex-valued forms, and their types

Let $`V` be a finite-dimensional real inner product space. The fibres of the bundle of
complex-valued differential $`k`-forms are the continuous real alternating maps from $`V^k` to
$`\mathbb{C}`. Complexifying the metric identification {name}`TauCeti.alternatingFormEquiv` of real
forms with $`\bigwedge^k V` identifies them with the complexified exterior power
$`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^k V`: the complexified $`k`-vector $`z \otimes x` is
sent to the form $`v \mapsto z \langle x, v_1 \wedge \cdots \wedge v_k \rangle`
({forward}`TauCeti.complexAlternatingFormEquiv`). Transporting the Hermitian Gram metric of
$`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^k V`, the sesquilinear complexification of the inner
product of $`\bigwedge^k V`, defines the *Hermitian Gram product* of complex-valued forms
({forward}`TauCeti.complexAlternatingFormInner`), conjugate-linear in the first argument. Writing
forms by their real and imaginary parts,

$`h(a + i b, c + i d) = \langle a, c\rangle + \langle b, d\rangle + i (\langle a, d\rangle - \langle b, c\rangle)`

for the inner product $`\langle \cdot, \cdot \rangle` of real forms
({name}`TauCeti.alternatingFormInner`). It is Hermitian and positive definite.

For a skew-adjoint endomorphism $`J` of $`V`, for instance an orthogonal complex structure, the
identification exchanges the types: a complexified $`k`-vector of type $`(q,p)`
({name}`exteriorPower.typeSubmodule`) is sent to a form of type $`(p,q)`
({name}`ContinuousAlternatingMap.IsOfType`), and conversely
({forward}`TauCeti.isOfType_complexAlternatingFormEquiv_iff`). Indeed the derivation action of $`J`
on the form of $`x` is the form of $`-J \cdot x`, because $`J` acts skew-adjointly on
$`\bigwedge^k V`. Since distinct types of complexified $`k`-vectors are orthogonal
({name}`exteriorPower.sesqComplexification_eq_zero_of_mem_typeSubmodule`), *forms of distinct types
are orthogonal* for the Hermitian Gram product
({forward}`ContinuousAlternatingMap.IsOfType.complexAlternatingFormInner_eq_zero`). For a complex
structure, $`J^2 = -1`, every form is the sum of its components of each type, so the type
decomposition of $`k`-forms is an orthogonal splitting
({forward}`TauCeti.complexAlternatingFormInner_eq_sum_typeProjection`) and the type projections are
orthogonal projections
({forward}`TauCeti.complexAlternatingFormInner_typeProjection_left_eq_right`).

These are the pointwise metric facts behind the orthogonal type splitting of complex-valued
differential forms on a Hermitian manifold, through which the formal adjoint of $`\bar\partial` is
the component of the formal adjoint of $`d` of the right type.

For an orientation of $`V`, transporting the complex-linear Hodge star
{name}`Orientation.complexHodgeStar` of $`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge V` along the
same identification gives the *complex-linear Hodge star of complex-valued forms*
({forward}`Orientation.complexFormHodgeStar`), which acts on real and imaginary parts by the Hodge
star {name}`Orientation.formHodgeStar` of real forms. Since the identification exchanges the types,
the type law of {name}`Orientation.complexHodgeStar` becomes the *type law* for forms
({forward}`Orientation.isOfType_complexFormHodgeStar_iff`): for skew-adjoint $`J` and
$`\operatorname{finrank}(\mathbb{R}, V) = 2 \cdot m`, $`\star` maps the forms of type $`(p,q)` onto
those of type $`(m - q, m - p)`. This is the fibre of the type law of the Hodge star of
complex-valued differential forms.

## Main definitions

* {forward}`TauCeti.complexAlternatingFormEquiv`: the complex-linear equivalence
  $`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^k V \simeq_{\mathbb{C}} \operatorname{Alt}^k_{\mathbb{R}}(V, \mathbb{C})`
  onto the continuous real alternating $`k`-forms on $`V` with values in $`\mathbb{C}`.
* {forward}`TauCeti.complexAlternatingFormInner`: the Hermitian Gram product of complex-valued
  $`k`-forms.
* {forward}`Orientation.complexFormHodgeStar`: the complex-linear Hodge star of complex-valued
  forms.

## Main results

* {forward}`TauCeti.complexAlternatingFormInner_eq`: the Hermitian Gram product through real and
  imaginary parts.
* {forward}`TauCeti.complexAlternatingFormInner_conj`,
  {forward}`TauCeti.complexAlternatingFormInner_self`,
  {forward}`TauCeti.complexAlternatingFormInner_self_pos`,
  {forward}`TauCeti.complexAlternatingFormInner_self_eq_zero`: it is Hermitian and positive
  definite, transported from the sesquilinear complexification.
* {forward}`TauCeti.isOfType_complexAlternatingFormEquiv_iff`,
  {forward}`TauCeti.isOfType_iff_complexAlternatingFormEquiv_symm_mem_typeSubmodule`: for
  skew-adjoint $`J`, the identification sends the complexified $`k`-vectors of type $`(q,p)` to the
  forms of type $`(p,q)`.
* {forward}`ContinuousAlternatingMap.IsOfType.complexAlternatingFormInner_eq_zero`: forms of
  distinct types are orthogonal.
* {forward}`TauCeti.complexAlternatingFormInner_eq_sum_typeProjection`,
  {forward}`TauCeti.complexAlternatingFormInner_typeProjection_left_eq_right`: for an orthogonal
  complex structure the type decomposition is an orthogonal splitting.
* {forward}`Orientation.compContinuousAlternatingMap_complexFormHodgeStar`: real-linear functionals
  of the coefficients commute with $`\star`, so $`\star(a + i b) = \star a + i \star b`.
* {forward}`Orientation.vectorFormHodgeStar_continuousAlternatingMapLinearEquiv_complex`: $`\star`
  is the Hodge star {name}`Orientation.vectorFormHodgeStar` of vector-valued forms with values in
  $`\mathbb{C}`.
* {forward}`Orientation.isOfType_complexFormHodgeStar_iff`: the type law of the complex Hodge star.

## References

* D. Huybrechts, _Complex Geometry: An Introduction_, Universitext, Springer, 2005, Section 1.2.
* J.-P. Demailly, _Complex Analytic and Differential Geometry_, Chapter VI, §5.
-/

public section

noncomputable section

open Complex Module exteriorPower
open scoped TensorProduct RealInnerProductSpace ComplexConjugate ComplexOrder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ}

namespace TauCeti

/-! ### Complex-valued forms as complexified $`k`-vectors -/

variable (V k) in
/-- The real-linear map sending $`x \in \bigwedge^k V` to the complex-valued form
$`v \mapsto \langle x, v_1 \wedge \cdots \wedge v_k \rangle`. -/
private def ofRealAlternatingForm : ⋀[ℝ]^k V →ₗ[ℝ] V [⋀^Fin k]→L[ℝ] ℂ where
  toFun x := ofRealCLM.compContinuousAlternatingMap (alternatingFormEquiv V k x)
  map_add' x y := by
    ext v
    simp
  map_smul' c x := by
    ext v
    simp

private theorem ofRealAlternatingForm_apply (x : ⋀[ℝ]^k V) (v : Fin k → V) :
    ofRealAlternatingForm V k x v = (⟪x, ιMulti ℝ k v⟫ : ℂ) := by
  simp [ofRealAlternatingForm]

/-- The form of $`1 \otimes a + I \otimes b` is {lean}`α` when $`a` and $`b` represent the real and
imaginary parts of {lean}`α`. -/
private theorem liftBaseChange_ofRealAlternatingForm_re_add_im (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    (ofRealAlternatingForm V k).liftBaseChange ℂ
        (1 ⊗ₜ (alternatingFormEquiv V k).symm (reCLM.compContinuousAlternatingMap α) +
          I ⊗ₜ (alternatingFormEquiv V k).symm (imCLM.compContinuousAlternatingMap α)) = α := by
  ext v
  simp [ofRealAlternatingForm_apply, mul_comm I, Complex.re_add_im]

private theorem liftBaseChange_ofRealAlternatingForm_bijective :
    Function.Bijective ((ofRealAlternatingForm V k).liftBaseChange ℂ) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    obtain ⟨a, b, rfl⟩ := exists_one_tmul_add_I_tmul u
    rw [LinearMap.mem_ker] at hu
    -- Evaluating at `v`, the real and imaginary parts are `⟪a, ∧v⟫` and `⟪b, ∧v⟫`.
    have hv (v : Fin k → V) : (⟪a, ιMulti ℝ k v⟫ : ℂ) + I * ⟪b, ιMulti ℝ k v⟫ = 0 := by
      have := congrArg (fun α : V [⋀^Fin k]→L[ℝ] ℂ ↦ α v) hu
      simpa [ofRealAlternatingForm_apply] using this
    have ha : a = 0 := ext_inner_ιMulti fun v ↦ by simpa using congrArg Complex.re (hv v)
    have hb : b = 0 := ext_inner_ιMulti fun v ↦ by simpa using congrArg Complex.im (hv v)
    simp [ha, hb]
  · exact fun α ↦ ⟨_, liftBaseChange_ofRealAlternatingForm_re_add_im α⟩

variable (V k) in
/-- *Complex-valued forms are complexified {lean}`k`-vectors.* The complex-linear equivalence
between $`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^k V` and the continuous real alternating maps
from $`V^k` to $`\mathbb{C}` complexifying {name}`TauCeti.alternatingFormEquiv`: it sends
$`z \otimes x` to the form $`v \mapsto z \langle x, v_1 \wedge \cdots \wedge v_k \rangle`. -/
def complexAlternatingFormEquiv : ℂ ⊗[ℝ] ⋀[ℝ]^k V ≃ₗ[ℂ] V [⋀^Fin k]→L[ℝ] ℂ :=
  LinearEquiv.ofBijective _ liftBaseChange_ofRealAlternatingForm_bijective

/-- The form of $`z \otimes x` evaluates on $`(v_1, \ldots, v_k)` as
$`z \langle x, v_1 \wedge \cdots \wedge v_k \rangle`. -/
@[simp]
theorem complexAlternatingFormEquiv_tmul_apply (z : ℂ) (x : ⋀[ℝ]^k V) (v : Fin k → V) :
    complexAlternatingFormEquiv V k (z ⊗ₜ x) v = z * ⟪x, ιMulti ℝ k v⟫ := by
  simp [complexAlternatingFormEquiv, ofRealAlternatingForm_apply]

/-- On real {lean}`k`-vectors, the identification is the real one,
{name}`TauCeti.alternatingFormEquiv`, followed by the inclusion of real-valued forms. -/
theorem complexAlternatingFormEquiv_one_tmul (x : ⋀[ℝ]^k V) :
    complexAlternatingFormEquiv V k (1 ⊗ₜ x) =
      ofRealCLM.compContinuousAlternatingMap (alternatingFormEquiv V k x) := by
  ext v
  simp

/-- The complexified {lean}`k`-vector representing a complex-valued form {lean}`α` is $`a + i b`,
where $`a` and $`b` represent the real and imaginary parts of {lean}`α`. -/
theorem complexAlternatingFormEquiv_symm_apply (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    (complexAlternatingFormEquiv V k).symm α =
      1 ⊗ₜ (alternatingFormEquiv V k).symm (reCLM.compContinuousAlternatingMap α) +
        I ⊗ₜ (alternatingFormEquiv V k).symm (imCLM.compContinuousAlternatingMap α) := by
  rw [LinearEquiv.symm_apply_eq]
  exact (liftBaseChange_ofRealAlternatingForm_re_add_im α).symm

/-! ### Types under the identification -/

/-- *The derivation action under the identification.* For a skew-adjoint endomorphism {lean}`J` of
{lean}`V`, the derivation action of {lean}`J` on the form of a complexified {lean}`k`-vector
{lean}`x` is the form of $`-J \cdot x`, where {lean}`J` acts on
$`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^k V` by the complexified derivation
{name}`exteriorPower.lieMap`. -/
theorem alternatingDerivation_complexAlternatingFormEquiv {J : V →L[ℝ] V}
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (x : ℂ ⊗[ℝ] ⋀[ℝ]^k V) :
    J.alternatingDerivation (complexAlternatingFormEquiv V k x) =
      -complexAlternatingFormEquiv V k ((lieMap k (J : V →ₗ[ℝ] V)).baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, neg_add]
  | tmul z y =>
    ext v
    -- `⟪y, J • (v₁ ∧ ⋯ ∧ vₖ)⟫ = -⟪J • y, v₁ ∧ ⋯ ∧ vₖ⟫` by skew-adjointness of `J` on `⋀ᵏ V`.
    have h := inner_lieMap_left (A := (J : V →ₗ[ℝ] V)) hJ y (ιMulti ℝ k v)
    rw [lieMap_apply_ιMulti, inner_sum] at h
    simp only [ContinuousLinearMap.alternatingDerivation_apply,
      complexAlternatingFormEquiv_tmul_apply, LinearMap.baseChange_tmul,
      FunLike.coe_neg, Pi.neg_apply, h, ContinuousLinearMap.coe_coe]
    push_cast
    rw [mul_neg, neg_neg, Finset.mul_sum]

/-- *The identification exchanges the types.* For a skew-adjoint endomorphism {lean}`J` of {lean}`V`
and $`p + q = k`, the form of a complexified {lean}`k`-vector {lean}`x` has type $`(p,q)` exactly
when {lean}`x` has type $`(q,p)`. -/
theorem isOfType_complexAlternatingFormEquiv_iff {J : V →L[ℝ] V}
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) {p q : ℕ} (hpq : p + q = k) {x : ℂ ⊗[ℝ] ⋀[ℝ]^k V} :
    (complexAlternatingFormEquiv V k x).IsOfType J p q ↔
      x ∈ typeSubmodule k (J : V →ₗ[ℝ] V) q p := by
  rw [ContinuousAlternatingMap.isOfType_iff, mem_typeSubmodule (by omega),
    alternatingDerivation_complexAlternatingFormEquiv hJ, and_iff_right hpq]
  -- The form of `-J • x` is `(p - q) i` times the form of `x` exactly when
  -- `J • x = (q - p) i • x`, by injectivity of the identification.
  rw [neg_eq_iff_eq_neg, ← map_smul, ← map_neg, (complexAlternatingFormEquiv V k).injective.eq_iff,
    ← neg_smul, ← neg_mul, neg_sub]

/-- *The identification exchanges the types*, read from the forms: for a skew-adjoint endomorphism
{lean}`J` of {lean}`V` and $`p + q = k`, a complex-valued {lean}`k`-form has type $`(p,q)` exactly
when the complexified {lean}`k`-vector representing it has type $`(q,p)`. -/
theorem isOfType_iff_complexAlternatingFormEquiv_symm_mem_typeSubmodule {J : V →L[ℝ] V}
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) {p q : ℕ} (hpq : p + q = k) {α : V [⋀^Fin k]→L[ℝ] ℂ} :
    α.IsOfType J p q ↔
      (complexAlternatingFormEquiv V k).symm α ∈ typeSubmodule k (J : V →ₗ[ℝ] V) q p := by
  rw [← isOfType_complexAlternatingFormEquiv_iff hJ hpq, LinearEquiv.apply_symm_apply]

/-! ### The Hermitian Gram product -/

variable (V k) in
/-- *The Hermitian Gram product of complex-valued {lean}`k`-forms*, conjugate-linear in the first
argument: the Hermitian Gram metric of $`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^k V`, the
sesquilinear complexification of the inner product of $`\bigwedge^k V`, transported along
{name}`TauCeti.complexAlternatingFormEquiv`. Through real and imaginary parts it is
$`h(a + i b, c + i d) = \langle a, c\rangle + \langle b, d\rangle + i (\langle a, d\rangle - \langle b, c\rangle)`
({forward}`TauCeti.complexAlternatingFormInner_eq`). -/
def complexAlternatingFormInner :
    (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ⋆[ℂ] (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] ℂ :=
  ((LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^k V))).comp
    (complexAlternatingFormEquiv V k).symm.toLinearMap).compl₂
      (complexAlternatingFormEquiv V k).symm.toLinearMap

theorem complexAlternatingFormInner_apply (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k α β =
      LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^k V))
        ((complexAlternatingFormEquiv V k).symm α) ((complexAlternatingFormEquiv V k).symm β) :=
  (rfl)

/-- The identification between $`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^k V` and the continuous
real alternating maps from $`V^k` to $`\mathbb{C}` is an isometry for the Hermitian Gram products.
-/
@[simp]
theorem complexAlternatingFormInner_complexAlternatingFormEquiv (x y : ℂ ⊗[ℝ] ⋀[ℝ]^k V) :
    complexAlternatingFormInner V k (complexAlternatingFormEquiv V k x)
        (complexAlternatingFormEquiv V k y) =
      LinearMap.BilinForm.sesqComplexification (innerₗ (⋀[ℝ]^k V)) x y := by
  simp [complexAlternatingFormInner_apply]

/-- *The Hermitian Gram product through real and imaginary parts*:
$`h(\alpha, \beta) = \langle\operatorname{Re} \alpha, \operatorname{Re} \beta\rangle + \langle\operatorname{Im} \alpha, \operatorname{Im} \beta\rangle + i(\langle\operatorname{Re} \alpha, \operatorname{Im} \beta\rangle - \langle\operatorname{Im} \alpha, \operatorname{Re} \beta\rangle)`.
-/
theorem complexAlternatingFormInner_eq (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k α β =
      ((alternatingFormInner V k (reCLM.compContinuousAlternatingMap α)
            (reCLM.compContinuousAlternatingMap β) +
          alternatingFormInner V k (imCLM.compContinuousAlternatingMap α)
            (imCLM.compContinuousAlternatingMap β) : ℝ) : ℂ) +
        ((alternatingFormInner V k (reCLM.compContinuousAlternatingMap α)
            (imCLM.compContinuousAlternatingMap β) -
          alternatingFormInner V k (imCLM.compContinuousAlternatingMap α)
            (reCLM.compContinuousAlternatingMap β) : ℝ) : ℂ) * I := by
  rw [complexAlternatingFormInner_apply, complexAlternatingFormEquiv_symm_apply,
    complexAlternatingFormEquiv_symm_apply]
  simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.sesqComplexification_tmul_tmul,
    map_one, conj_I, innerₗ_apply_apply, alternatingFormInner_apply]
  push_cast
  linear_combination (-⟪(alternatingFormEquiv V k).symm (imCLM.compContinuousAlternatingMap α),
    (alternatingFormEquiv V k).symm (imCLM.compContinuousAlternatingMap β)⟫ : ℂ) * I_mul_I

/-- On real-valued forms, the Hermitian Gram product is the inner product of forms. -/
@[simp]
theorem complexAlternatingFormInner_ofRealCLM (a b : V [⋀^Fin k]→L[ℝ] ℝ) :
    complexAlternatingFormInner V k (ofRealCLM.compContinuousAlternatingMap a)
        (ofRealCLM.compContinuousAlternatingMap b) =
      alternatingFormInner V k a b := by
  simp [complexAlternatingFormInner_eq]

/-- *The Hermitian Gram product is Hermitian*:
$`\operatorname{conj}(h(\alpha, \beta)) = h(\beta, \alpha)`. -/
theorem complexAlternatingFormInner_conj (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    conj (complexAlternatingFormInner V k α β) = complexAlternatingFormInner V k β α :=
  isSymm_innerₗ.sesqComplexification.eq _ _

/-- The Hermitian Gram square of a form is the real number
$`\langle\operatorname{Re} \alpha, \operatorname{Re} \alpha\rangle + \langle\operatorname{Im} \alpha, \operatorname{Im} \alpha\rangle`.
-/
theorem complexAlternatingFormInner_self (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k α α =
      ((alternatingFormInner V k (reCLM.compContinuousAlternatingMap α)
          (reCLM.compContinuousAlternatingMap α) +
        alternatingFormInner V k (imCLM.compContinuousAlternatingMap α)
          (imCLM.compContinuousAlternatingMap α) : ℝ) : ℂ) := by
  rw [complexAlternatingFormInner_apply, complexAlternatingFormEquiv_symm_apply,
    LinearMap.BilinForm.sesqComplexification_one_tmul_add_I_tmul_self isSymm_innerₗ]
  simp only [innerₗ_apply_apply, alternatingFormInner_apply]

/-- The Hermitian Gram square of a nonzero form is positive. -/
theorem complexAlternatingFormInner_self_pos {α : V [⋀^Fin k]→L[ℝ] ℂ} (hα : α ≠ 0) :
    0 < complexAlternatingFormInner V k α α :=
  LinearMap.BilinForm.sesqComplexification_self_pos isSymm_innerₗ posDef_toQuadraticMap_innerₗ
    ((complexAlternatingFormEquiv V k).symm.map_ne_zero_iff.2 hα)

/-- The Hermitian Gram product is positive semidefinite. -/
theorem complexAlternatingFormInner_self_nonneg (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    0 ≤ complexAlternatingFormInner V k α α := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · exact (complexAlternatingFormInner_self_pos hα).le

/-- *The Hermitian Gram product is positive definite.* -/
@[simp]
theorem complexAlternatingFormInner_self_eq_zero {α : V [⋀^Fin k]→L[ℝ] ℂ} :
    complexAlternatingFormInner V k α α = 0 ↔ α = 0 :=
  ⟨fun h ↦ by_contra fun hα ↦ (complexAlternatingFormInner_self_pos hα).ne' h,
    by rintro rfl; simp⟩

end TauCeti

/-! ### Orthogonality of the types -/

open TauCeti

/-- *Forms of distinct types are orthogonal.* For a skew-adjoint endomorphism {lean}`J` of
{lean}`V`, such as an orthogonal complex structure, complex-valued {lean}`k`-forms of distinct types
$`(p,q) \ne (r,s)` are orthogonal for the Hermitian Gram product. -/
theorem ContinuousAlternatingMap.IsOfType.complexAlternatingFormInner_eq_zero {J : V →L[ℝ] V}
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) {α β : V [⋀^Fin k]→L[ℝ] ℂ} {p q r s : ℕ}
    (hα : α.IsOfType J p q) (hβ : β.IsOfType J r s) (hne : (p, q) ≠ (r, s)) :
    complexAlternatingFormInner V k α β = 0 := by
  rw [complexAlternatingFormInner_apply]
  refine sesqComplexification_eq_zero_of_mem_typeSubmodule (J := (J : V →ₗ[ℝ] V)) hJ
    (p := q) (q := p) (r := s) (s := r)
    (fun h ↦ hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))) ?_ ?_
  · exact (isOfType_iff_complexAlternatingFormEquiv_symm_mem_typeSubmodule hJ hα.add_eq).1 hα
  · exact (isOfType_iff_complexAlternatingFormEquiv_symm_mem_typeSubmodule hJ hβ.add_eq).1 hβ

namespace TauCeti

variable {J : V →L[ℝ] V}

/-- The Hermitian Gram product of the type-$`(p,q)` component of {lean}`α` with {lean}`β` only sees
the type-$`(p,q)` component of {lean}`β`. -/
private theorem complexAlternatingFormInner_typeProjection_typeProjection
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hJJ : ∀ v, J (J v) = -v) {p q : ℕ} (hpq : p + q = k)
    (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k (J.typeProjection p q α) β =
      complexAlternatingFormInner V k (J.typeProjection p q α) (J.typeProjection p q β) := by
  conv_lhs => rw [← J.sum_typeProjection β]
  rw [map_sum]
  refine Finset.sum_eq_single (p, q) (fun rs _ hrs ↦ ?_) (fun h ↦ absurd
    (Finset.mem_antidiagonal.2 hpq) h)
  exact (J.isOfType_typeProjection hJJ hpq α).complexAlternatingFormInner_eq_zero hJ
    (J.isOfType_typeProjection hJJ (Finset.mem_antidiagonal.1 ‹_›) β) (Ne.symm hrs)

/-- *The type decomposition is an orthogonal splitting.* For an orthogonal complex structure
{lean}`J`, the Hermitian Gram product of two complex-valued {lean}`k`-forms is the sum of the
products of their components of each type. -/
theorem complexAlternatingFormInner_eq_sum_typeProjection (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hJJ : ∀ v, J (J v) = -v) (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k α β =
      ∑ pq ∈ Finset.antidiagonal k, complexAlternatingFormInner V k
        (J.typeProjection pq.1 pq.2 α) (J.typeProjection pq.1 pq.2 β) := by
  conv_lhs => rw [← J.sum_typeProjection α]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun pq hpq ↦ complexAlternatingFormInner_typeProjection_typeProjection
    hJ hJJ (Finset.mem_antidiagonal.1 hpq) α β

/-- *The type projections are orthogonal projections.* For an orthogonal complex structure
{lean}`J`, the projection onto the forms of type $`(p,q)` is self-adjoint for the Hermitian Gram
product. -/
theorem complexAlternatingFormInner_typeProjection_left_eq_right
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hJJ : ∀ v, J (J v) = -v) (p q : ℕ)
    (α β : V [⋀^Fin k]→L[ℝ] ℂ) :
    complexAlternatingFormInner V k (J.typeProjection p q α) β =
      complexAlternatingFormInner V k α (J.typeProjection p q β) := by
  by_cases hpq : p + q = k
  · rw [complexAlternatingFormInner_typeProjection_typeProjection hJ hJJ hpq,
      ← complexAlternatingFormInner_conj,
      ← complexAlternatingFormInner_typeProjection_typeProjection hJ hJJ hpq β α,
      complexAlternatingFormInner_conj]
  · simp [ContinuousLinearMap.typeProjection_eq_zero hJJ hpq]

end TauCeti

/-! ### The complex-linear Hodge star of complex-valued forms -/

namespace Orientation

open TauCeti

variable {n : ℕ} [Fact (finrank ℝ V = n)] (o : Orientation ℝ V (Fin n)) {l : ℕ}

/-- The *complex-linear Hodge star of complex-valued alternating forms*, {lean}`k`-forms to
{lean}`l`-forms for {lean}`k + l = finrank ℝ V`: the complex-linear Hodge star
{name}`Orientation.complexHodgeStar` of $`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^k V` transported
along {name}`TauCeti.complexAlternatingFormEquiv`. It acts on real and imaginary parts by the Hodge
star {name}`Orientation.formHodgeStar` of real forms, $`\star(a + i b) = \star a + i \star b`
({forward}`Orientation.compContinuousAlternatingMap_complexFormHodgeStar`). -/
def complexFormHodgeStar (hkl : k + l = finrank ℝ V) :
    (V [⋀^Fin k]→L[ℝ] ℂ) ≃ₗ[ℂ] V [⋀^Fin l]→L[ℝ] ℂ :=
  ((complexAlternatingFormEquiv V k).symm.trans (o.complexHodgeStar hkl)).trans
    (complexAlternatingFormEquiv V l)

/-- The complex Hodge star of the form of a complexified {lean}`k`-vector {lean}`x` is the form of
$`\star x`. -/
@[simp]
theorem complexFormHodgeStar_complexAlternatingFormEquiv (hkl : k + l = finrank ℝ V)
    (x : ℂ ⊗[ℝ] ⋀[ℝ]^k V) :
    o.complexFormHodgeStar hkl (complexAlternatingFormEquiv V k x) =
      complexAlternatingFormEquiv V l (o.complexHodgeStar hkl x) := by
  simp [complexFormHodgeStar]

/-- The complexified {lean}`l`-vector representing $`\star \alpha` is the complex Hodge star of the
complexified {lean}`k`-vector representing {lean}`α`. -/
@[simp]
theorem complexAlternatingFormEquiv_symm_complexFormHodgeStar (hkl : k + l = finrank ℝ V)
    (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    (complexAlternatingFormEquiv V l).symm (o.complexFormHodgeStar hkl α) =
      o.complexHodgeStar hkl ((complexAlternatingFormEquiv V k).symm α) := by
  simp [complexFormHodgeStar]

/-- A real-linear functional {lean}`T` of the coefficients commutes with the Hodge star,
$`T \circ \star\alpha = \star(T \circ \alpha)`. For $`T = \operatorname{re}, \operatorname{im}` this
says that $`\star(a + i b) = \star a + i \star b`. -/
@[simp]
theorem compContinuousAlternatingMap_complexFormHodgeStar (hkl : k + l = finrank ℝ V)
    (T : ℂ →L[ℝ] ℝ) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    T.compContinuousAlternatingMap (o.complexFormHodgeStar hkl α) =
      o.formHodgeStar hkl (T.compContinuousAlternatingMap α) := by
  -- On the form of `z ⊗ x`, `T` gives `T z` times the real form of `x`.
  have hT {j : ℕ} (z : ℂ) (x : ⋀[ℝ]^j V) : T.compContinuousAlternatingMap
      (complexAlternatingFormEquiv V j (z ⊗ₜ x)) = T z • alternatingFormEquiv V j x := by
    ext v
    simp [alternatingFormEquiv_apply, mul_comm z, ← Complex.real_smul, mul_comm (T z)]
  obtain ⟨u, rfl⟩ := (complexAlternatingFormEquiv V k).surjective α
  induction u using TensorProduct.inductionOn with
  | add u w hu hw =>
    have hadd {j : ℕ} (f g : V [⋀^Fin j]→L[ℝ] ℂ) : T.compContinuousAlternatingMap (f + g) =
        T.compContinuousAlternatingMap f + T.compContinuousAlternatingMap g :=
      map_add (ContinuousLinearMap.compContinuousAlternatingMapₗ ℝ V ℂ ℝ T) f g
    simp only [map_add, hadd, hu, hw]
  | tmul z x =>
    rw [complexFormHodgeStar_complexAlternatingFormEquiv, complexHodgeStar_tmul, hT, hT,
      map_smul, formHodgeStar_alternatingFormEquiv]

/-- On complex-valued forms, read as real-linear maps on $`\bigwedge^k V`, the Hodge star
{name}`Orientation.vectorFormHodgeStar` of vector-valued forms is the complex-linear Hodge star of
complex-valued forms. -/
@[simp]
theorem vectorFormHodgeStar_continuousAlternatingMapLinearEquiv_complex
    (hkl : k + l = finrank ℝ V) (α : V [⋀^Fin k]→L[ℝ] ℂ) :
    o.vectorFormHodgeStar hkl (continuousAlternatingMapLinearEquiv ℝ V k ℂ α) =
      continuousAlternatingMapLinearEquiv ℝ V l ℂ (o.complexFormHodgeStar hkl α) := by
  have hcomp {j : ℕ} (T : ℂ →L[ℝ] ℝ) (β : V [⋀^Fin j]→L[ℝ] ℂ) :
      (T : ℂ →ₗ[ℝ] ℝ) ∘ₗ continuousAlternatingMapLinearEquiv ℝ V j ℂ β =
        continuousAlternatingMapLinearEquiv ℝ V j ℝ (T.compContinuousAlternatingMap β) := by
    ext v
    simp
  -- Every real-linear functional `T`, in particular `re` and `im`, takes both sides to `⋆(T ∘ α)`.
  have h (T : ℂ →L[ℝ] ℝ) :
      (T : ℂ →ₗ[ℝ] ℝ) ∘ₗ o.vectorFormHodgeStar hkl (continuousAlternatingMapLinearEquiv ℝ V k ℂ α) =
        (T : ℂ →ₗ[ℝ] ℝ) ∘ₗ
          continuousAlternatingMapLinearEquiv ℝ V l ℂ (o.complexFormHodgeStar hkl α) := by
    rw [← vectorFormHodgeStar_comp, hcomp, hcomp,
      vectorFormHodgeStar_continuousAlternatingMapLinearEquiv,
      compContinuousAlternatingMap_complexFormHodgeStar]
  exact LinearMap.ext fun x ↦ Complex.ext congr($(h reCLM) x) congr($(h imCLM) x)

/-- *The type law for the complex Hodge star of complex-valued forms.* For a skew-adjoint
endomorphism {lean}`J` of {lean}`V`, such as an orthogonal complex structure, $`\star` maps the
{lean}`k`-forms of type $`(p,q)` ({name}`ContinuousAlternatingMap.IsOfType`) onto the
{lean}`l`-forms of type $`(p',q')` whenever $`p' - q' = p - q`. If
$`\operatorname{finrank}(\mathbb{R}, V) = 2 \cdot m` and $`p, q \le m`, this is
$`(p', q') = (m - q, m - p)`. -/
theorem isOfType_complexFormHodgeStar_iff (hkl : k + l = finrank ℝ V) {J : V →L[ℝ] V}
    (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) {p q p' q' : ℕ} (hpq : p + q = k) (hpq' : p' + q' = l)
    (h : p + q' = p' + q) {α : V [⋀^Fin k]→L[ℝ] ℂ} :
    (o.complexFormHodgeStar hkl α).IsOfType J p' q' ↔ α.IsOfType J p q := by
  -- The identification with `ℂ ⊗[ℝ] ⋀ V` exchanges the types, so this is the type law of
  -- `Orientation.complexHodgeStar` for the exchanged types.
  rw [isOfType_iff_complexAlternatingFormEquiv_symm_mem_typeSubmodule hJ hpq',
    isOfType_iff_complexAlternatingFormEquiv_symm_mem_typeSubmodule hJ hpq,
    complexAlternatingFormEquiv_symm_complexFormHodgeStar]
  exact o.complexHodgeStar_mem_typeSubmodule_iff hkl hJ (by omega) (by omega) (by omega)

end Orientation
