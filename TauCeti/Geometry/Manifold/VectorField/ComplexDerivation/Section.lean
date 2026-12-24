/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Complex
public import TauCeti.Geometry.Manifold.DifferentialOperator.Restrict.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Section.ComplexModule
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex derivations as smooth sections of the complexified tangent bundle

Let $`M` be a finite-dimensional, Hausdorff, boundaryless real manifold and
$`A_{\mathbb{C}} = C^{\infty}(M, \mathbb{C})` its algebra of complex-valued smooth functions. The
complex derivations of $`A_{\mathbb{C}}` correspond complex-linearly to
$`\mathbb{C} \otimes_{\mathbb{R}} \Gamma(TM)`
({name}`TauCeti.complexDerivationEquivComplexifiedVectorField`), and
$`\mathbb{C} \otimes_{\mathbb{R}} \Gamma(TM)` is identified with the smooth sections of the
complexified tangent bundle $`\mathbb{C} \otimes_{\mathbb{R}} TM`
({name}`ContMDiffSection.complexificationEquiv`). Both sides are modules over $`A_{\mathbb{C}}`: a
function acts on a derivation by multiplying its values, and on a section of
$`\mathbb{C} \otimes_{\mathbb{R}} TM` pointwise
({name}`ContMDiffSection.instModuleContMDiffMapOfNormedAlgebra`). This file shows that the composite
identification is $`A_{\mathbb{C}}`-linear, so that complex derivations are exactly the smooth
complex vector fields, as modules over the complex-valued functions:

$`\operatorname{Der}_{\mathbb{C}}(C^{\infty}(M, \mathbb{C})) \simeq \Gamma(\mathbb{C} \otimes_{\mathbb{R}} TM)`
as $`C^{\infty}(M, \mathbb{C})`-modules
({forward}`TauCeti.complexDerivationEquivSmoothComplexVectorField`).

This is the complex form of the $`C^{\infty}(M, \mathbb{R})`-linear dictionary
{name}`TauCeti.derivationEquivSmoothVectorField` between real derivations and smooth vector fields.
A derivation $`\delta` goes to the section $`Z = X + i Y` whose real and imaginary parts $`X` and
$`Y` are the vector fields of the real and imaginary parts of $`\delta`, and $`\delta`
differentiates along $`Z`:

$`\delta f x = (df_x)_{\mathbb{C}} (Z x)`,

where $`(df_x)_{\mathbb{C}} : \mathbb{C} \otimes_{\mathbb{R}} T_x M \to \mathbb{C}` is the
complex-linear extension of the differential of $`f`
({forward}`TauCeti.liftBaseChange_mvfderiv_complexDerivationEquivSmoothComplexVectorField`). This
formula characterizes $`Z`
({forward}`TauCeti.complexDerivationEquivSmoothComplexVectorField_eq_iff`). Under the
identification, the commutator of complex derivations is the complex Lie bracket of complex vector
fields {name}`TauCeti.complexMlieBracket`
({forward}`TauCeti.complexDerivationEquivSmoothComplexVectorField_lie`), and restricting a
derivation to an open subset restricts its complex vector field
({forward}`TauCeti.complexDerivationEquivSmoothComplexVectorField_restrictComplexDerivation`).

## Main definitions

* {forward}`TauCeti.complexDerivationEquivSmoothComplexVectorField`: the
  $`C^{\infty}(M, \mathbb{C})`-linear equivalence between the complex derivations of
  $`C^{\infty}(M, \mathbb{C})` and the smooth sections of $`\mathbb{C} \otimes_{\mathbb{R}} TM`.

## Main results

* {forward}`TauCeti.liftBaseChange_mvfderiv_complexDerivationEquivSmoothComplexVectorField`: a
  complex derivation differentiates along its complex vector field,
  $`\delta f x = (df_x)_{\mathbb{C}} (Z x)`.
* {forward}`TauCeti.complexDerivationEquivSmoothComplexVectorField_eq_iff`: this formula determines
  the complex vector field of a complex derivation.
* {forward}`TauCeti.complexDerivationEquivSmoothComplexVectorField_lie`: commutators of complex
  derivations are complex Lie brackets.
* {forward}`TauCeti.complexDerivationEquivSmoothComplexVectorField_restrictComplexDerivation`: the
  identification commutes with restriction to open subsets.

## References

* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, Lemma 3.3, p. 16, for the real dictionary between derivations and vector fields.
* D. Huybrechts, _Complex Geometry: An Introduction_, Springer, 2005, §1.2 and §2.6, for the
  complexified tangent bundle and complex vector fields.
-/

public section

noncomputable section

open Bundle VectorField
open scoped Manifold ContDiff TensorProduct TauCeti.Complexification

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

/-- *Complex derivations are smooth complex vector fields.* On a finite-dimensional, Hausdorff,
boundaryless real manifold, the complex derivations of $`C^{\infty}(M, \mathbb{C})` correspond
$`C^{\infty}(M, \mathbb{C})`-linearly to the smooth sections of the complexified tangent bundle
$`\mathbb{C} \otimes_{\mathbb{R}} TM`: a derivation $`\delta` goes to the section $`X + i Y`, where
$`X` and $`Y` are the vector fields of the real and imaginary parts of $`\delta`. No continuity of
the derivations is assumed. -/
def complexDerivationEquivSmoothComplexVectorField :
    Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ ≃ₗ[C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯]
      Cₛ^∞⟮I; Complexification E, fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x⟯ where
  __ := complexDerivationEquivComplexifiedVectorField.trans
      (ContMDiffSection.complexificationEquiv I E ∞ (TangentSpace I : M → Type _))
  map_smul' f δ := by
    apply (ContMDiffSection.complexificationEquivProd I E ∞ (TangentSpace I : M → Type _)).injective
    ext x <;> simp <;> abel

/-- The real part of the complex vector field of {lean}`δ` is the vector field of the real part of
{lean}`δ`. -/
@[simp]
theorem realPartLinearMap_complexDerivationEquivSmoothComplexVectorField
    (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiffSection.realPartLinearMap I E ∞ (TangentSpace I : M → Type _)
        (complexDerivationEquivSmoothComplexVectorField δ) =
      derivationEquivSmoothVectorField δ.re := by
  simp [complexDerivationEquivSmoothComplexVectorField]

/-- The imaginary part of the complex vector field of {lean}`δ` is the vector field of the imaginary
part of {lean}`δ`. -/
@[simp]
theorem imaginaryPartLinearMap_complexDerivationEquivSmoothComplexVectorField
    (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ContMDiffSection.imaginaryPartLinearMap I E ∞ (TangentSpace I : M → Type _)
        (complexDerivationEquivSmoothComplexVectorField δ) =
      derivationEquivSmoothVectorField δ.im := by
  simp [complexDerivationEquivSmoothComplexVectorField]

/-- The complex vector field of {lean}`δ` at {lean}`x` is $`1 \otimes X x + i \otimes Y x`, where
$`X` and $`Y` are the vector fields of the real and imaginary parts of {lean}`δ`. -/
@[simp]
theorem complexDerivationEquivSmoothComplexVectorField_apply
    (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    complexDerivationEquivSmoothComplexVectorField δ x =
      1 ⊗ₜ δ.re.vectorField x + Complex.I ⊗ₜ δ.im.vectorField x := by
  simp [complexDerivationEquivSmoothComplexVectorField]

/-- The inverse equivalence sends a complex vector field {lean}`Z` to the complexified derivative
along its real part plus $`i` times the complexified derivative along its imaginary part. -/
@[simp]
theorem complexDerivationEquivSmoothComplexVectorField_symm_apply
    (Z : Cₛ^∞⟮I; Complexification E, fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x⟯) :
    complexDerivationEquivSmoothComplexVectorField.symm Z =
      Derivation.complexify (vectorFieldDerivation
          (ContMDiffSection.realPartLinearMap I E ∞ (TangentSpace I : M → Type _) Z)) +
        Complex.I • Derivation.complexify (vectorFieldDerivation
          (ContMDiffSection.imaginaryPartLinearMap I E ∞ (TangentSpace I : M → Type _) Z)) := by
  simp [complexDerivationEquivSmoothComplexVectorField]

/-- *A complex derivation differentiates along its complex vector field.* If {lean}`δ` corresponds
to the complex vector field $`Z`, then $`\delta f x = (df_x)_{\mathbb{C}} (Z x)`, where
$`(df_x)_{\mathbb{C}}` is the complex-linear extension of the differential of {lean}`f` to
$`\mathbb{C} \otimes_{\mathbb{R}} T_x M`. -/
theorem liftBaseChange_mvfderiv_complexDerivationEquivSmoothComplexVectorField
    (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    (mvfderiv I f x : TangentSpace I x →ₗ[ℝ] ℂ).liftBaseChange ℂ
        (complexDerivationEquivSmoothComplexVectorField δ x) = δ f x := by
  conv_rhs => rw [← δ.complexify_re_add_I_smul_complexify_im]
  -- Keep `complexify` and `mvfderiv` folded so that the pointwise formula can fire.
  simp [← Derivation.mvfderiv_vectorField_eq_complexify, -Derivation.complexify_apply]

/-- A complex derivation {lean}`δ` corresponds to the complex vector field {lean}`Z` exactly when it
differentiates every complex-valued smooth function along {lean}`Z`:
$`\delta f x = (df_x)_{\mathbb{C}} (Z x)`. -/
theorem complexDerivationEquivSmoothComplexVectorField_eq_iff
    {δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯}
    {Z : Cₛ^∞⟮I; Complexification E, fun x : M ↦ ℂ ⊗[ℝ] TangentSpace I x⟯} :
    complexDerivationEquivSmoothComplexVectorField δ = Z ↔
      ∀ (f : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M),
        δ f x = (mvfderiv I f x : TangentSpace I x →ₗ[ℝ] ℂ).liftBaseChange ℂ (Z x) := by
  refine ⟨fun h f x ↦ h ▸
    (liftBaseChange_mvfderiv_complexDerivationEquivSmoothComplexVectorField δ f x).symm,
    fun h ↦ ?_⟩
  rw [← LinearEquiv.eq_symm_apply]
  ext f x
  rw [h, ← liftBaseChange_mvfderiv_complexDerivationEquivSmoothComplexVectorField,
    LinearEquiv.apply_symm_apply]

/-- *Commutators are complex Lie brackets.* The complex vector field of the commutator of two
complex derivations is the complex Lie bracket of their complex vector fields. -/
theorem complexDerivationEquivSmoothComplexVectorField_lie
    (δ₁ δ₂ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    complexDerivationEquivSmoothComplexVectorField ⁅δ₁, δ₂⁆ x =
      complexMlieBracket I (complexDerivationEquivSmoothComplexVectorField δ₁)
        (complexDerivationEquivSmoothComplexVectorField δ₂) x := by
  have h (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
      ⇑(complexDerivationEquivSmoothComplexVectorField δ) =
        fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] δ.re.vectorField y + Complex.I ⊗ₜ[ℝ] δ.im.vectorField y :=
    funext (complexDerivationEquivSmoothComplexVectorField_apply δ)
  rw [h δ₁, h δ₂, complexMlieBracket_one_tmul_add_I_tmul,
    complexDerivationEquivSmoothComplexVectorField_apply, one_tmul_add_I_tmul_inj,
    Derivation.re_lie, Derivation.im_lie]
  simp [Derivation.vectorField_lie]

/-- *Restriction to an open subset.* The complex vector field of the restriction of {lean}`δ` to an
open subset {lean}`U` is, at each point of {lean}`U`, the complex vector field of {lean}`δ`, read in
the tangent space of {lean}`U`. -/
theorem complexDerivationEquivSmoothComplexVectorField_restrictComplexDerivation
    (U : TopologicalSpace.Opens M)
    (δ : Derivation ℂ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : U) :
    complexDerivationEquivSmoothComplexVectorField (U.restrictComplexDerivation δ) x =
      ((Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toLinearMap.baseChange ℂ)
        (complexDerivationEquivSmoothComplexVectorField δ x) := by
  simp [Derivation.vectorField_restrictDerivation]

end TauCeti
