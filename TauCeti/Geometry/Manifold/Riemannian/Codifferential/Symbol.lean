/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Commutators with functions and the principal symbol of $`d^*` and $`\Delta`

Multiplication by a smooth function $`f` commutes with the exterior derivative $`d` and the
codifferential $`d^*` up to zeroth-order terms:

$`d(f\alpha) = f\,d\alpha + df \land \alpha` and
$`d\cdot(f(\beta)) = f(d)\cdot\beta - \iota_{\operatorname{grad}(f)}(\beta)`

({forward}`TauCeti.SmoothForm.codifferential_funSMulₗ`). Hence $`d^*` has order one
($`[[d^*, f], g] = 0`), and the double commutator of the Hodge Laplacian $`\Delta = d\cdot d + dd^*`
with $`f` and $`g` is $`[[\Delta, f], g] = -2 \langle df, dg \rangle`, in particular
$`[[\Delta, f], f] = -2 |df|^2`. With the normalization $`\sigma(P)(df) = \frac{1}{2} [[P, f], f]`
of the principal symbol of a second-order operator, this says that the principal symbol of $`\Delta`
at $`df_x` is $`-|df_x|^2 \operatorname{Id}`, that is $`|\xi|^2 \operatorname{Id}` at $`\xi = df_x`
in the Fourier convention $`\sigma(\partial_j) = i \xi_j`.

The zeroth-order operators in these commutators are the contraction
$`\iota_{\operatorname{grad}(f)}` with the gradient ({forward}`TauCeti.SmoothForm.gradInteriorₗ`)
and exterior multiplication $`\varepsilon_{df} = df \land \cdot`
({name}`TauCeti.SmoothForm.extDerivWedgeₗ`). Both are linear over smooth functions, and they satisfy
the Koszul identity
$`df \land \iota_{\operatorname{grad}(g)}(\alpha) + \iota_{\operatorname{grad}(g)}(df \land \alpha) = \langle \operatorname{grad}(g), \operatorname{grad}(f) \rangle \alpha`
({forward}`TauCeti.SmoothForm.extDerivWedgeₗ_gradInteriorₗ_add_apply`). In particular the Laplacian
of the pair $`(df \land \cdot, \iota_{\operatorname{grad}(f)})` is multiplication by $`|df|^2`
({forward}`TauCeti.SmoothForm.laplacian_extDerivWedgeₗ_gradInteriorₗ_apply`), which supplies the
potential term of the Witten Laplacian.

## Main definitions

* {forward}`TauCeti.SmoothForm.gradInteriorₗ`: the contraction $`\iota_{\operatorname{grad}(f)}` of
  smooth forms with the gradient of a smooth function.

## Main results

* {forward}`TauCeti.SmoothForm.coe_codifferential_funSMulₗ`,
  {forward}`TauCeti.SmoothForm.codifferential_funSMulₗ`: the Leibniz rule
  $`d\cdot(f(\beta)) = f(d)\cdot\beta - \iota_{\operatorname{grad}(f)}(\beta)`.
* {forward}`TauCeti.SmoothForm.gradInteriorₗ_apply`: at a point, $`\iota_{\operatorname{grad}(f)}`
  is the contraction with the gradient of $`f` there.
* {forward}`TauCeti.SmoothForm.codifferential_gradInteriorₗ`: the codifferential anticommutes with
  the contraction by a gradient,
  $`d\cdot(\iota_{\operatorname{grad}(f)}(\beta)) = -\iota_{\operatorname{grad}(f)}(d)\cdot\beta`.
* {forward}`TauCeti.SmoothForm.extDerivWedgeₗ_apply_eq_wedgeCovector`: exterior multiplication by
  $`df` is pointwise exterior multiplication {name}`TauCeti.wedgeCovector` by the gradient of $`f`,
  evaluated on functions and one-forms in {forward}`TauCeti.SmoothForm.extDerivWedgeₗ_zero_apply`
  and {forward}`TauCeti.SmoothForm.extDerivWedgeₗ_one_apply`.
* {forward}`TauCeti.SmoothForm.codifferential_lie_lie_funSMulₗ_eq_zero`: $`d^*` has order one,
  $`[[d^*, f], g] = 0`.
* {forward}`TauCeti.SmoothForm.extDerivWedgeₗ_gradInteriorₗ_add_apply`,
  {forward}`TauCeti.SmoothForm.gradInteriorₗ_extDerivWedgeₗ_zero_apply`,
  {forward}`TauCeti.SmoothForm.extDerivWedgeₗ_gradInteriorₗ_apply_top`: the Koszul identity
  $`df \land \iota_{\operatorname{grad}(g)} + \iota_{\operatorname{grad}(g)}(df \land \cdot) = \langle \operatorname{grad}(g), \operatorname{grad}(f) \rangle`.
* {forward}`TauCeti.SmoothForm.laplacian_extDerivWedgeₗ_gradInteriorₗ_apply`: the Laplacian of the
  pair $`(df \land \cdot, \iota_{\operatorname{grad}(f)})` is multiplication by $`|df|^2`.
* {forward}`TauCeti.SmoothForm.coe_lie_lie_hodgeLaplacian_funSMulₗ`,
  {forward}`TauCeti.SmoothForm.coe_lie_lie_hodgeLaplacian_funSMulₗ_self`: the principal symbol of
  the Hodge Laplacian, $`[[\Delta, f], g] = -2 \langle df, dg \rangle` and
  $`[[\Delta, f], f] = -2 |df|^2`.

## References

* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothForm

section Commutator

variable [IsManifold I ∞ M] {k : ℕ}

/-- The double commutator $`[[Q P, f], g]` of a composite of two operators whose commutators
$`[P, h] = A(h)` and $`[Q, h] = B(h)` with every smooth function $`h` are fibrewise is
$`B(g)(A(f)) + B(f)(A(g))`. -/
private theorem lie_lie_comp_funSMulₗ_apply {j : ℕ}
    (P : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ j)
    (Q : SmoothForm I M ℝ j →ₗ[ℝ] SmoothForm I M ℝ k)
    (A : C^∞⟮I, M; ℝ⟯ → ∀ x : M,
      (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] TangentSpace I x [⋀^Fin j]→L[ℝ] ℝ)
    (B : C^∞⟮I, M; ℝ⟯ → ∀ x : M,
      (TangentSpace I x [⋀^Fin j]→L[ℝ] ℝ) →ₗ[ℝ] TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (hP : ∀ h α x, (P (funSMulₗ h α)).val x = h x • (P α).val x + A h x (α.val x))
    (hQ : ∀ h β x, (Q (funSMulₗ h β)).val x = h x • (Q β).val x + B h x (β.val x))
    (f g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k) (x : M) :
    (⁅⁅Q ∘ₗ P, funSMulₗ (F := ℝ) (k := k) f⁆, funSMulₗ g⁆ α).val x =
      B g x (A f x (α.val x)) + B f x (A g x (α.val x)) := by
  -- `P (f g α) = f P (g α) + g P (f α) - f g P α` as smooth forms.
  have hγ : P (funSMulₗ f (funSMulₗ g α)) =
      funSMulₗ f (P (funSMulₗ g α)) + funSMulₗ g (P (funSMulₗ f α)) -
        funSMulₗ f (funSMulₗ g (P α)) := by
    refine Subtype.ext (funext fun y ↦ ?_)
    simp only [hP, coe_funSMulₗ, map_smul, Submodule.coe_add, Submodule.coe_sub, Pi.add_apply,
      Pi.sub_apply]
    module
  simp only [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.comp_apply,
    map_sub, map_add, hγ, hQ, hP, map_smul, Submodule.coe_add, Submodule.coe_sub, coe_funSMulₗ,
    Pi.add_apply, Pi.sub_apply]
  module

end Commutator

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section GradOperators

variable {k : ℕ}

/-- Exterior multiplication $`\varepsilon_u` by the gradient $`u = \operatorname{grad}(f, x)` of
{lean}`f` at {lean}`x` on alternating forms of the tangent space, {name}`TauCeti.wedgeCovector`. -/
private def gradWedge (f : M → ℝ) (j : ℕ) (x : M) :
    (TangentSpace I x [⋀^Fin j]→L[ℝ] ℝ) →ₗ[ℝ] TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℝ :=
  wedgeCovector (Manifold.mgradient I f x) j

/-- The contraction $`\iota_u` by the gradient $`u = \operatorname{grad}(f, x)` of {lean}`f` at
{lean}`x` on alternating forms of the tangent space, the interior product
{name}`ContinuousAlternatingMap.curryLeftFlipL`. -/
private def gradContr (f : M → ℝ) (j : ℕ) (x : M) :
    (TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℝ) →ₗ[ℝ] TangentSpace I x [⋀^Fin j]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.curryLeftFlipL (𝕜 := ℝ) (F := ℝ) (n := j) (Manifold.mgradient I f x)

/-- The contraction by the gradient is the interior product with it. -/
private theorem gradContr_apply (f : M → ℝ) (j : ℕ) (β : RoughForm I M ℝ (j + 1)) (x : M) :
    gradContr f j x (β x) = RoughForm.interior (Manifold.mgradient I f) β x := by
  ext v
  simp [gradContr]

/-- $`\iota_v \varepsilon_u = \langle v, u \rangle` on functions, for the gradients $`u` of
{lean}`f` and $`v` of {lean}`g`. -/
private theorem gradContr_gradWedge_zero (f g : M → ℝ) (x : M)
    (w : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ) :
    gradContr g 0 x (gradWedge f 0 x w) =
      ⟪Manifold.mgradient I g x, Manifold.mgradient I f x⟫ • w :=
  curryLeftFlipL_wedgeCovector_zero _ _ w

/-- The Koszul homotopy identity
$`\varepsilon_u \iota_v + \iota_v \varepsilon_u = \langle v, u \rangle` in positive degrees, for the
gradients $`u` of {lean}`f` and $`v` of {lean}`g`. -/
private theorem gradWedge_gradContr_add (f g : M → ℝ) (j : ℕ) (x : M)
    (w : TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℝ) :
    gradWedge f j x (gradContr g j x w) + gradContr g (j + 1) x (gradWedge f (j + 1) x w) =
      ⟪Manifold.mgradient I g x, Manifold.mgradient I f x⟫ • w :=
  (add_comm _ _).trans (curryLeftFlipL_wedgeCovector_add _ _ j w)

/-- Exterior multiplication by $`df` is exterior multiplication by the gradient of {lean}`f`, read
through the identification of forms with the exterior algebra:
$`(df \land \alpha)(x) = \varepsilon_{\operatorname{grad}(f, x)}(\alpha(x))`. -/
theorem extDerivWedgeₗ_apply_eq_wedgeCovector (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k)
    (x : M) :
    (extDerivWedgeₗ f k α).val x = wedgeCovector (Manifold.mgradient I f x) k (α.val x) := by
  have hdf : mvfderiv I f x = innerSL ℝ (Manifold.mgradient I f x) := by
    ext w
    rw [innerSL_apply_apply, Manifold.inner_mgradient]
  ext v
  rw [extDerivWedgeₗ_apply, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
    ← ContinuousAlternatingMap.wedge_def, mextDeriv_ofFunction, hdf]
  simp only [wedgeCovector_apply, alternatingFormEquiv_wedgeLeft_apply,
    LinearEquiv.apply_symm_apply]

/-- $`(df \land c)(v) = c \langle \operatorname{grad}(f), v \rangle` for a smooth function
{lean}`c`. -/
theorem extDerivWedgeₗ_zero_apply (f : C^∞⟮I, M; ℝ⟯) (c : SmoothForm I M ℝ 0) (x : M)
    (v : TangentSpace I x) :
    (extDerivWedgeₗ f 0 c).val x ![v] = c.val x 0 * ⟪Manifold.mgradient I f x, v⟫ := by
  rw [extDerivWedgeₗ_apply_eq_wedgeCovector, wedgeCovector_zero_apply, Subsingleton.elim ![] 0,
    real_inner_comm, mul_comm]

/-- $`(df \land \sigma)(a, b) = \langle a, \operatorname{grad}(f) \rangle \sigma(b) -
\langle b, \operatorname{grad}(f) \rangle \sigma(a)` for a smooth one-form {lean}`σ`. -/
theorem extDerivWedgeₗ_one_apply (f : C^∞⟮I, M; ℝ⟯) (σ : SmoothForm I M ℝ 1) (x : M)
    (a b : TangentSpace I x) :
    (extDerivWedgeₗ f 1 σ).val x ![a, b] =
      ⟪a, Manifold.mgradient I f x⟫ * σ.val x ![b] -
        ⟪b, Manifold.mgradient I f x⟫ * σ.val x ![a] := by
  rw [extDerivWedgeₗ_apply_eq_wedgeCovector, wedgeCovector_one_apply]

/-- The Leibniz rule $`d(f\alpha) = f\,d\alpha + df \land \alpha` for smooth forms, with
$`df \land \cdot` written as exterior multiplication by the gradient. -/
private theorem mextDerivₗ_funSMulₗ_eq_gradWedge (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k)
    (x : M) :
    (mextDerivₗ I k (funSMulₗ f α)).val x =
      f x • (mextDerivₗ I k α).val x + gradWedge f k x (α.val x) := by
  rw [mextDerivₗ_funSMulₗ, Submodule.coe_add, Pi.add_apply,
    extDerivWedgeₗ_apply_eq_wedgeCovector]
  simp only [coe_funSMulₗ]
  exact add_comm _ _

end GradOperators

section PrincipalSymbol

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

/-- *The Leibniz rule for the codifferential*:
$`d\cdot(f(\beta)) = f(d)\cdot\beta - \iota_{\operatorname{grad}(f)}(\beta)` for a smooth function
{lean}`f` and a smooth $`(k + 1)`-form {lean}`β`. The commutator
$`[d^*, f] = -\iota_{\operatorname{grad}(f)}` is a zeroth-order operator, the principal symbol of
$`d^*` at $`df` up to the factor $`i`. -/
theorem coe_codifferential_funSMulₗ (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (f : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ (k + 1)) :
    (codifferential o hkl (funSMulₗ f β) : RoughForm I M ℝ k) =
      (fun x ↦ f x • (codifferential o hkl β).val x) -
        RoughForm.interior (Manifold.mgradient I f) β.val := by
  have hlk : l + 1 + k = m := by omega
  funext x
  have hfin := o.fact_finrank_tangentSpace x
  rw [codifferential_apply o hkl hlk, hodgeStar_funSMulₗ, codifferential_apply o hkl hlk]
  simp only [SetLike.val_smul, coe_hodgeStar, Pi.smul_apply, RoughForm.hodgeStar_apply,
    mextDerivₗ_funSMulₗ_eq_gradWedge, map_add, map_smul, smul_add, Pi.sub_apply]
  rw [smul_comm, sub_eq_add_neg, ← gradContr_apply]
  congr 1
  -- `(-1) ^ (m (k + 2) + 1) ⋆ ε_u ⋆ = -ι_u` on `(k + 1)`-forms.
  exact (o.orientationAt x).neg_one_pow_smul_formHodgeStar_wedgeCovector_formHodgeStar _
    (hkl.trans hfin.out.symm) (hlk.trans hfin.out.symm) _

/-- *The codifferential has order one*: its double commutator with multiplication by smooth
functions {lean}`f` and {lean}`g` vanishes, $`[[d^*, f], g] = 0`, since
$`[d^*, f] = -\iota_{\operatorname{grad}(f)}` is fibrewise
({name}`TauCeti.SmoothForm.coe_codifferential_funSMulₗ`). Since $`d^*` changes the degree, the
commutators are written out as differences of composites. -/
theorem codifferential_lie_lie_funSMulₗ_eq_zero (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (f g : C^∞⟮I, M; ℝ⟯) :
    (codifferential o hkl ∘ₗ funSMulₗ f - funSMulₗ f ∘ₗ codifferential o hkl) ∘ₗ funSMulₗ g -
      funSMulₗ g ∘ₗ (codifferential o hkl ∘ₗ funSMulₗ f - funSMulₗ f ∘ₗ codifferential o hkl) =
      0 := by
  refine LinearMap.ext fun β ↦ Subtype.ext (funext fun x ↦ ?_)
  ext v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_sub, Pi.sub_apply,
    _root_.sub_apply, LinearMap.zero_apply, Submodule.coe_zero, Pi.zero_apply,
    FunLike.coe_zero, coe_codifferential_funSMulₗ, coe_funSMulₗ,
    _root_.smul_apply, smul_eq_mul, RoughForm.interior_apply]
  ring

/-- $`[d^*, f] = -\iota_{\operatorname{grad}(f)}`, in the form consumed by the double commutator
computation. -/
private theorem codifferential_funSMulₗ_apply (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (f : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ (k + 1)) (x : M) :
    (codifferential o hkl (funSMulₗ f β)).val x =
      f x • (codifferential o hkl β).val x + (-gradContr f k x) (β.val x) := by
  rw [congrFun (coe_codifferential_funSMulₗ o hkl f β) x, Pi.sub_apply, sub_eq_add_neg,
    LinearMap.neg_apply, gradContr_apply]

/-! ### Exterior multiplication by $`df` and contraction with $`\operatorname{grad}(f)` -/

/-- *The contraction $`\iota_{\operatorname{grad}(f)}`* of smooth $`(k + 1)`-forms with the gradient
of a smooth function {lean}`f`, as a linear map to smooth {lean}`k`-forms. It is the commutator
$`-[d^*, f]` of the codifferential with multiplication by {lean}`f`
({forward}`TauCeti.SmoothForm.codifferential_funSMulₗ`). With exterior multiplication by $`df`
({name}`TauCeti.SmoothForm.extDerivWedgeₗ`) it satisfies the Koszul identity
$`df \land \iota_{\operatorname{grad}(g)}(\alpha) + \iota_{\operatorname{grad}(g)}(df \land \alpha) = \langle \operatorname{grad}(g), \operatorname{grad}(f) \rangle \alpha`
({forward}`TauCeti.SmoothForm.extDerivWedgeₗ_gradInteriorₗ_add_apply`). -/
def gradInteriorₗ (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) :
    SmoothForm I M ℝ (k + 1) →ₗ[ℝ] SmoothForm I M ℝ k where
  toFun β := ⟨RoughForm.interior (Manifold.mgradient I f) β.val,
    (β.isSmoothForm.interior
      (Manifold.contMDiff_mgradient_infty f.contMDiff)).mem_smoothBundleForms⟩
  map_add' β γ := Subtype.ext (RoughForm.interior_add _ β.val γ.val)
  map_smul' c β := Subtype.ext (RoughForm.interior_smul c _ β.val)

/-- The rough form underlying $`\iota_{\operatorname{grad}(f)}(\beta)` is the interior product with
the gradient. -/
@[simp]
theorem coe_gradInteriorₗ (f : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ (k + 1)) :
    (gradInteriorₗ f k β : RoughForm I M ℝ k) =
      RoughForm.interior (Manifold.mgradient I f) β.val :=
  (rfl)

/-- At a point, $`\iota_{\operatorname{grad}(f)}(\beta)` is the contraction of {lean}`β` with the
gradient of {lean}`f` there.
-/
theorem gradInteriorₗ_apply (f : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ (k + 1)) (x : M) :
    (gradInteriorₗ f k β).val x = (β.val x).curryLeft (Manifold.mgradient I f x) :=
  RoughForm.interior_apply_eq_curryLeft _ β.val x

/-- *The Leibniz rule for the codifferential* as an identity of smooth forms:
$`d\cdot(f(\beta)) = f(d)\cdot\beta - \iota_{\operatorname{grad}(f)}(\beta)`. -/
theorem codifferential_funSMulₗ (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (f : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ (k + 1)) :
    codifferential o hkl (funSMulₗ f β) =
      funSMulₗ f (codifferential o hkl β) - gradInteriorₗ f k β := by
  apply Subtype.ext
  rw [coe_codifferential_funSMulₗ, Submodule.coe_sub, coe_funSMulₗ, coe_gradInteriorₗ]

/-- *The codifferential anticommutes with the contraction by a gradient*:
$`d\cdot(\iota_{\operatorname{grad}(f)}(\beta)) = -\iota_{\operatorname{grad}(f)}(d)\cdot\beta`.
Apply $`d^* d^* = 0` to the Leibniz rule
$`d\cdot(f(\beta)) = f(d)\cdot\beta - \iota_{\operatorname{grad}(f)}(\beta)`
({name}`TauCeti.SmoothForm.codifferential_funSMulₗ`). -/
theorem codifferential_gradInteriorₗ {l' : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 1 + l' = m) (hkl' : k + 1 + l = m) (f : C^∞⟮I, M; ℝ⟯)
    (β : SmoothForm I M ℝ (k + 1 + 1)) :
    codifferential o hkl' (gradInteriorₗ f (k + 1) β) =
      -gradInteriorₗ f k (codifferential o hkl β) := by
  have h := codifferential_codifferential o hkl' hkl (funSMulₗ f β)
  rw [codifferential_funSMulₗ o hkl, map_sub, codifferential_funSMulₗ o hkl',
    codifferential_codifferential o hkl' hkl, map_zero, zero_sub, sub_eq_zero] at h
  exact h.symm

/-- The contraction with a gradient is linear over smooth functions:
$`\iota_{\operatorname{grad}(f)}(g \beta) = g\, \iota_{\operatorname{grad}(f)}(\beta)`. -/
@[simp]
theorem gradInteriorₗ_funSMulₗ (f g : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℝ (k + 1)) :
    gradInteriorₗ f k (funSMulₗ g β) = funSMulₗ g (gradInteriorₗ f k β) := by
  apply Subtype.ext
  rw [coe_gradInteriorₗ, coe_funSMulₗ, coe_funSMulₗ, coe_gradInteriorₗ]
  exact RoughForm.interior_smul_pointwise _ _ β.val

/-- *The Koszul identity* for exterior multiplication by $`df` and contraction with
$`\operatorname{grad}(g)` on forms of positive degree:
$`df \land \iota_{\operatorname{grad}(g)}(\alpha) + \iota_{\operatorname{grad}(g)}(df \land \alpha) = \langle \operatorname{grad}(g), \operatorname{grad}(f) \rangle \alpha`.
-/
theorem extDerivWedgeₗ_gradInteriorₗ_add_apply (f g : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ (k + 1)) (x : M) :
    (extDerivWedgeₗ f k (gradInteriorₗ g k α)).val x +
        (gradInteriorₗ g (k + 1) (extDerivWedgeₗ f (k + 1) α)).val x =
      ⟪Manifold.mgradient I g x, Manifold.mgradient I f x⟫ • α.val x := by
  rw [extDerivWedgeₗ_apply_eq_wedgeCovector, coe_gradInteriorₗ, coe_gradInteriorₗ,
    ← gradContr_apply, ← gradContr_apply, extDerivWedgeₗ_apply_eq_wedgeCovector]
  exact gradWedge_gradContr_add f g k x (α.val x)

/-- *The Koszul identity in the top degree*: on a manifold of dimension $`k + 1`,
$`df \land \iota_{\operatorname{grad}(g)}(\alpha) = \langle \operatorname{grad}(g), \operatorname{grad}(f) \rangle \alpha`
for a top-degree form {lean}`α`, since $`df \land \alpha` vanishes. -/
theorem extDerivWedgeₗ_gradInteriorₗ_apply_top (hm : Module.finrank ℝ E = k + 1)
    (f g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ (k + 1)) (x : M) :
    (extDerivWedgeₗ f k (gradInteriorₗ g k α)).val x =
      ⟪Manifold.mgradient I g x, Manifold.mgradient I f x⟫ • α.val x := by
  have h := extDerivWedgeₗ_gradInteriorₗ_add_apply f g α x
  rwa [eq_zero_of_finrank_lt (by omega) (extDerivWedgeₗ f (k + 1) α), map_zero,
    ZeroMemClass.coe_zero, Pi.zero_apply, add_zero] at h

/-- *The Koszul identity on functions*:
$`\iota_{\operatorname{grad}(g)}(df \land \varphi) = \langle \operatorname{grad}(g), \operatorname{grad}(f) \rangle \varphi`
for a smooth $`0`-form {lean}`φ`. -/
theorem gradInteriorₗ_extDerivWedgeₗ_zero_apply (f g : C^∞⟮I, M; ℝ⟯) (φ : SmoothForm I M ℝ 0)
    (x : M) :
    (gradInteriorₗ g 0 (extDerivWedgeₗ f 0 φ)).val x =
      ⟪Manifold.mgradient I g x, Manifold.mgradient I f x⟫ • φ.val x := by
  rw [coe_gradInteriorₗ, ← gradContr_apply, extDerivWedgeₗ_apply_eq_wedgeCovector]
  exact gradContr_gradWedge_zero f g x (φ.val x)

/-- *The Laplacian of the pair $`(df \land \cdot, \iota_{\operatorname{grad}(f)})` is multiplication
by $`|\operatorname{grad}(f)|^2`*:
$`\iota_{\operatorname{grad}(f)}(df \land \alpha) + df \land \iota_{\operatorname{grad}(f)}(\alpha) = |\operatorname{grad}(f)|^2 \alpha`
on a manifold of dimension {lean}`m`, with only the first term in degree $`0` and only the second in
the top degree. -/
theorem laplacian_extDerivWedgeₗ_gradInteriorₗ_apply (hm : Module.finrank ℝ E = m)
    (f : C^∞⟮I, M; ℝ⟯) (hkl : k + l = m) (α : SmoothForm I M ℝ k) (x : M) :
    (laplacian (extDerivWedgeₗ f) (fun {k _} _ ↦ gradInteriorₗ f k) hkl α).val x =
      ‖Manifold.mgradient I f x‖ ^ 2 • α.val x := by
  rcases k with _ | k <;> rcases l with _ | l
  · -- On a zero-dimensional manifold both sides vanish.
    have : Subsingleton E := Module.finrank_zero_iff.1 (hm.trans (by omega))
    have h0 : ‖Manifold.mgradient I f x‖ = 0 :=
      norm_eq_zero.2 (Subsingleton.elim (α := E) _ _)
    rw [laplacian_zero_zero, h0]
    simp
  · rw [laplacian_zero_add_one _ _ hkl (by omega), gradInteriorₗ_extDerivWedgeₗ_zero_apply,
      real_inner_self_eq_norm_sq]
  · rw [laplacian_add_one_zero, extDerivWedgeₗ_gradInteriorₗ_apply_top (by omega),
      real_inner_self_eq_norm_sq]
  · rw [laplacian_add_one_add_one _ _ hkl (by omega), Submodule.coe_add, Pi.add_apply,
      ← real_inner_self_eq_norm_sq]
    exact (add_comm _ _).trans (extDerivWedgeₗ_gradInteriorₗ_add_apply f f α x)

/-- *The principal symbol of the Hodge Laplacian*, polarized: for smooth functions {lean}`f` and
{lean}`g`, the double commutator of $`\Delta = d\cdot d + dd^*` with multiplication by {lean}`f` and
{lean}`g` is multiplication by $`-2 \langle \operatorname{grad}(f), \operatorname{grad}(g) \rangle`,
$`[[\Delta, f], g] \alpha = -2 \langle df, dg \rangle \alpha`. -/
theorem coe_lie_lie_hodgeLaplacian_funSMulₗ (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (f g : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k) :
    (⁅⁅hodgeLaplacian o hkl, funSMulₗ (F := ℝ) (k := k) f⁆, funSMulₗ g⁆ α : RoughForm I M ℝ k) =
      fun x ↦ (-2 * ⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫) • α.val x := by
  funext x
  have hm := (o.fact_finrank_tangentSpace x).out
  have hgf := real_inner_comm (Manifold.mgradient I f x) (Manifold.mgradient I g x)
  rcases k with _ | k <;> rcases l with _ | l
  · -- On a zero-dimensional manifold both sides vanish.
    have : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.1 (hm.trans (by omega))
    have hL : hodgeLaplacian o hkl = 0 := LinearMap.ext (hodgeLaplacian_zero_zero o hkl)
    rw [hL, Subsingleton.elim (Manifold.mgradient I f x) 0]
    simp [Ring.lie_def]
  · -- On functions `Δ = d*d`, and `[[d*d, f], g] = -ι_v ε_u - ι_u ε_v = -2 ⟪u, v⟫`.
    have h : 0 + 1 + l = m := by omega
    rw [hodgeLaplacian_zero_add_one_eq_comp o hkl h,
      lie_lie_comp_funSMulₗ_apply _ _ (fun f ↦ gradWedge f 0) (fun f ↦ -gradContr f 0)
        (mextDerivₗ_funSMulₗ_eq_gradWedge ·) (codifferential_funSMulₗ_apply o h ·)]
    simp only [Pi.neg_apply, LinearMap.neg_apply, gradContr_gradWedge_zero, hgf]
    module
  · -- In the top degree `Δ = dd*`, and `[[dd*, f], g] = -ε_v ι_u - ε_u ι_v = -2 ⟪u, v⟫`, since
    -- exterior multiplication into degree `k + 2` vanishes.
    have hε (f g : C^∞⟮I, M; ℝ⟯) :
        gradWedge f k x (gradContr g k x (α.val x)) =
          ⟪Manifold.mgradient I g x, Manifold.mgradient I f x⟫ • α.val x := by
      rw [← gradWedge_gradContr_add f g k x (α.val x),
        (gradWedge f (k + 1) x (α.val x)).eq_zero_of_finrank_lt (by rw [Fintype.card_fin]; omega),
        map_zero, add_zero]
    rw [hodgeLaplacian_add_one_zero_eq_comp o hkl,
      lie_lie_comp_funSMulₗ_apply _ _ (fun f ↦ -gradContr f k) (fun f ↦ gradWedge f k)
        (codifferential_funSMulₗ_apply o hkl ·) (mextDerivₗ_funSMulₗ_eq_gradWedge ·)]
    simp only [Pi.neg_apply, LinearMap.neg_apply, map_neg, hε, hgf]
    module
  · -- In between, `[[Δ, f], g] = -(ι_v ε_u + ε_u ι_v) - (ι_u ε_v + ε_v ι_u) = -2 ⟪u, v⟫`.
    have h : k + 1 + 1 + l = m := by omega
    -- The ring commutator is additive in its first argument; `add_lie` would need the Lie ring
    -- structure of `Mathlib.Algebra.Lie.OfAssociative`, which is not imported here.
    have hadd (a b c d : Module.End ℝ (SmoothForm I M ℝ (k + 1))) :
        ⁅⁅a + b, c⁆, d⁆ = ⁅⁅a, c⁆, d⁆ + ⁅⁅b, c⁆, d⁆ := by
      simp only [Ring.lie_def, add_mul, mul_add, sub_mul, mul_sub]
      abel
    rw [hodgeLaplacian_add_one_add_one_eq_comp_add_comp o hkl h, hadd]
    simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
      lie_lie_comp_funSMulₗ_apply _ _ (fun f ↦ gradWedge f (k + 1)) (fun f ↦ -gradContr f (k + 1))
        (mextDerivₗ_funSMulₗ_eq_gradWedge ·) (codifferential_funSMulₗ_apply o h ·),
      lie_lie_comp_funSMulₗ_apply _ _ (fun f ↦ -gradContr f k) (fun f ↦ gradWedge f k)
        (codifferential_funSMulₗ_apply o hkl ·) (mextDerivₗ_funSMulₗ_eq_gradWedge ·),
      Pi.neg_apply, LinearMap.neg_apply, map_neg]
    linear_combination (norm := module) -gradWedge_gradContr_add f g k x (α.val x) -
      gradWedge_gradContr_add g f k x (α.val x) - hgf • α.val x

/-- *The principal symbol of the Hodge Laplacian*: for a smooth function {lean}`f`, the double
commutator of $`\Delta = d\cdot d + dd^*` with multiplication by {lean}`f` is multiplication by
$`-2 |\operatorname{grad}(f)|^2`, $`[[\Delta, f], f] \alpha = -2 |df|^2 \alpha`. With the
normalization $`\sigma(P)(df) = \frac{1}{2} [[P, f], f]` of second-order principal symbols, the
symbol of $`\Delta` at $`df_x` is $`-|df_x|^2 \operatorname{Id}`, or $`|\xi|^2 \operatorname{Id}` at
$`\xi = df_x` in the Fourier convention $`\sigma(\partial_j) = i \xi_j`. -/
theorem coe_lie_lie_hodgeLaplacian_funSMulₗ_self (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ k) :
    (⁅⁅hodgeLaplacian o hkl, funSMulₗ (F := ℝ) (k := k) f⁆, funSMulₗ f⁆ α : RoughForm I M ℝ k) =
      fun x ↦ (-2 * ⟪Manifold.mgradient I f x, Manifold.mgradient I f x⟫) • α.val x :=
  coe_lie_lie_hodgeLaplacian_funSMulₗ o hkl f f α

end PrincipalSymbol

end SmoothForm

end TauCeti
