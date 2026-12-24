/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.FiniteDimensional
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.ConjCovector
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.LinearAlgebra.Complex.Finrank
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphic $`1`-forms and antiholomorphic $`(0,1)`-forms

On a complex manifold $`M` modelled on $`E`, with its almost complex structure
{name}`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold` applied to $`E` and $`M`, a complex
valued $`(0,1)`-form at a point, that is a $`(0,1)`-form with values in the trivial bundle
$`M \times \mathbb{C}`, is a real linear map $`\eta : E \to \mathbb{C}` with
$`\eta (i \cdot v) = -(i \cdot \eta v)`: a complex antilinear covector
({forward}`TauCeti.isZeroOneForm_ofComplexManifold_iff`). Complex conjugation
$`\varphi \mapsto \operatorname{conj} \circ \varphi` is a real linear bijection from the complex
linear covectors (continuous $`\mathbb{C}`-linear maps from $`E` to $`\mathbb{C}`) onto the complex
antilinear ones ({name}`TauCeti.conjCovectorEquiv`, from
{module}`TauCeti.Topology.Algebra.Module.ContinuousLinearMap.ConjCovector`).

On a Riemann surface $`X` this identifies the holomorphic $`1`-forms
{name}`TauCeti.RiemannSurface.holomorphicOneForms` of $`X` in the meromorphic differential theory
with the antiholomorphic $`(0,1)`-forms $`x \mapsto \operatorname{conj} \circ \omega(x)`, which is
how the cokernel of $`\bar\partial` on functions, a space of antiholomorphic $`(0,1)`-forms by
$`L^2`-duality, is compared with the holomorphic differentials. As real vector spaces the two are
isomorphic ({forward}`TauCeti.RiemannSurface.holomorphicOneFormsEquivAntiholomorphic`), so the real
dimension of the antiholomorphic $`(0,1)`-forms is twice the complex dimension $`g` of the
holomorphic $`1`-forms ({forward}`TauCeti.RiemannSurface.finrank_antiholomorphicZeroOneForms`),
finite when $`X` is compact and connected.

## Main declarations

* {forward}`TauCeti.isZeroOneForm_ofComplexManifold_iff`: the complex valued $`(0,1)`-forms of a
  complex manifold are the complex antilinear covectors.
* {forward}`TauCeti.RiemannSurface.OneForm.conjZeroOne`: the conjugate $`(0,1)`-form of a $`1`-form,
  a $`(0,1)`-form ({forward}`TauCeti.RiemannSurface.OneForm.isZeroOneForm_conjZeroOne`); every
  complex valued $`(0,1)`-covector is the conjugate of a unique complex covector
  ({forward}`TauCeti.RiemannSurface.isZeroOneForm_iff_existsUnique_conjCovector`), and such a
  covector $`\tau` is $`v \mapsto \operatorname{conj}(v) \cdot \tau(1)`
  ({forward}`TauCeti.RiemannSurface.apply_eq_conj_mul_apply_one`).
* {forward}`TauCeti.RiemannSurface.antiholomorphicZeroOneForms` of $`X`: the conjugates of the
  holomorphic $`1`-forms, with
  {forward}`TauCeti.RiemannSurface.holomorphicOneFormsEquivAntiholomorphic` and
  {forward}`TauCeti.RiemannSurface.finrank_antiholomorphicZeroOneForms`.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition, Appendix
  C.1 and the proof of Theorem C.1.10 (the cokernel of $`\bar\partial` on the trivial bundle).
* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §9 (holomorphic and antiholomorphic differential forms).
-/

public section

open Module
open scoped ComplexConjugate Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

/-! ### $`(0,1)`-forms on a complex manifold -/

section ComplexManifold

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) (⊤ : ℕ∞) M]

/-- On a complex manifold, a complex valued $`(0,1)`-form at a point, for the almost complex
structure of the manifold, is a complex antilinear covector. -/
theorem isZeroOneForm_ofComplexManifold_iff {x : M} {η : E →L[ℝ] ℂ} :
    (ofComplexManifold E M).IsZeroOneForm (V := Bundle.Trivial M ℂ) (x := x) η ↔
      η ∈ antilinearCovectors E := by
  rw [mem_antilinearCovectors_iff]
  refine isZeroOneForm_iff.trans (forall_congr' fun v ↦ ?_)
  exact Iff.of_eq (congrArg (fun w ↦ η w = -(Complex.I • η v))
    (ofComplexManifold_apply (E := E) (M := M) x v))

end ComplexManifold

/-! ### Antiholomorphic $`(0,1)`-forms on a Riemann surface -/

namespace RiemannSurface

open SmoothAlmostComplexStructure

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- On a Riemann surface, a real linear map $`\eta : T_x X \to \mathbb{C}` is a complex valued
$`(0,1)`-form at {lean}`x` exactly when it is the conjugate of a unique complex covector at
{lean}`x`. -/
theorem isZeroOneForm_iff_existsUnique_conjCovector [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] {x : X}
    {η : ℂ →L[ℝ] ℂ} :
    (ofComplexManifold ℂ X).IsZeroOneForm (V := Bundle.Trivial X ℂ) (x := x) η ↔
      ∃! φ : TangentSpace 𝓘(ℂ) x →L[ℂ] ℂ, conjCovector ℂ φ = η :=
  isZeroOneForm_ofComplexManifold_iff.trans mem_antilinearCovectors_iff_existsUnique

/-- On a Riemann surface, a complex valued $`(0,1)`-form at {lean}`x` is $`\tau(1) \cdot d\bar{z}`:
$`\tau(v) = \operatorname{conj}(v) \cdot \tau(1)`. -/
theorem apply_eq_conj_mul_apply_one [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] {x : X}
    {τ : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] Bundle.Trivial X ℂ x}
    (hτ : (ofComplexManifold ℂ X).IsZeroOneForm τ) (v : ℂ) :
    τ v = conj v * τ (1 : ℂ) := by
  have h := ContinuousLinearMap.antilinearOfOneL_apply_eq_of_antilinear (τ : ℂ →L[ℝ] ℂ)
    fun w ↦ by
    have hw := isZeroOneForm_iff.1 hτ w
    rwa [ofComplexManifold_apply] at hw
  exact (DFunLike.congr_fun h v).symm.trans
    (ContinuousLinearMap.antilinearOfOneL_apply_apply _ v)

namespace OneForm

/-- The conjugate $`(0,1)`-form $`x \mapsto \operatorname{conj} \circ \omega(x)` of a $`1`-form
{lean}`ω` on a Riemann surface, a complex valued $`(0,1)`-form for the almost complex structure of
{lean}`X` ({forward}`TauCeti.RiemannSurface.OneForm.isZeroOneForm_conjZeroOne`). -/
def conjZeroOne (ω : OneForm X) (x : X) : TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ :=
  conjCovector ℂ (ω x)

@[simp]
theorem conjZeroOne_apply (ω : OneForm X) (x : X) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    ω.conjZeroOne x v = conj (ω x v) :=
  conjCovector_apply (E := ℂ) (ω x) v

/-- The conjugate of a $`1`-form is a $`(0,1)`-form for the almost complex structure of {lean}`X`.
-/
theorem isZeroOneForm_conjZeroOne [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X] (ω : OneForm X) (x : X) :
    (ofComplexManifold ℂ X).IsZeroOneForm (V := Bundle.Trivial X ℂ) (ω.conjZeroOne x) :=
  isZeroOneForm_ofComplexManifold_iff.2 (conjCovector_mem_antilinearCovectors _)

variable (X) in
/-- Conjugation $`\omega \mapsto (x \mapsto \operatorname{conj} \circ \omega(x))` of $`1`-forms, as
a real linear map into the real $`1`-forms with complex values. -/
def conjZeroOneₗ : OneForm X →ₗ[ℝ] Π x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ where
  toFun ω := ω.conjZeroOne
  map_add' ω η := funext fun x ↦ map_add (conjCovector ℂ) (ω x) (η x)
  map_smul' c ω := funext fun x ↦ map_smul (conjCovector ℂ) c (ω x)

@[simp]
theorem conjZeroOneₗ_apply (ω : OneForm X) : conjZeroOneₗ X ω = ω.conjZeroOne :=
  (rfl)

/-- A $`1`-form is determined by its conjugate $`(0,1)`-form. -/
theorem conjZeroOne_injective : Function.Injective (conjZeroOne (X := X)) := fun _ _ h ↦
  funext fun x ↦ conjCovector_injective (congrFun h x)

end OneForm

variable (X) in
/-- The antiholomorphic $`(0,1)`-forms on a Riemann surface: the conjugates
$`x \mapsto \operatorname{conj} \circ \omega(x)` of the holomorphic $`1`-forms $`\omega`, as a real
subspace of the complex valued real $`1`-forms. Each is a $`(0,1)`-form
({forward}`TauCeti.RiemannSurface.isZeroOneForm_of_mem_antiholomorphicZeroOneForms`). -/
def antiholomorphicZeroOneForms : Submodule ℝ (Π x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ) :=
  ((holomorphicOneForms X).restrictScalars ℝ).map (OneForm.conjZeroOneₗ X)

theorem mem_antiholomorphicZeroOneForms {η : Π x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ} :
    η ∈ antiholomorphicZeroOneForms X ↔ ∃ ω ∈ holomorphicOneForms X, ω.conjZeroOne = η :=
  Iff.rfl

theorem conjZeroOne_mem_antiholomorphicZeroOneForms {ω : OneForm X}
    (hω : ω ∈ holomorphicOneForms X) : ω.conjZeroOne ∈ antiholomorphicZeroOneForms X :=
  ⟨ω, hω, rfl⟩

/-- An antiholomorphic $`(0,1)`-form is a $`(0,1)`-form at every point. -/
theorem isZeroOneForm_of_mem_antiholomorphicZeroOneForms [IsManifold 𝓘(ℂ) (⊤ : ℕ∞) X]
    {η : Π x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ} (hη : η ∈ antiholomorphicZeroOneForms X)
    (x : X) : (ofComplexManifold ℂ X).IsZeroOneForm (V := Bundle.Trivial X ℂ) (η x) := by
  obtain ⟨ω, -, rfl⟩ := hη
  exact ω.isZeroOneForm_conjZeroOne x

variable (X) in
/-- Conjugation identifies the holomorphic $`1`-forms with the antiholomorphic $`(0,1)`-forms, as
real vector spaces. -/
def holomorphicOneFormsEquivAntiholomorphic :
    holomorphicOneForms X ≃ₗ[ℝ] antiholomorphicZeroOneForms X :=
  (((holomorphicOneForms X).restrictScalarsEquiv ℝ).restrictScalars ℝ).symm ≪≫ₗ
    Submodule.equivMapOfInjective (OneForm.conjZeroOneₗ X) OneForm.conjZeroOne_injective _

@[simp]
theorem coe_holomorphicOneFormsEquivAntiholomorphic_apply (ω : holomorphicOneForms X) :
    (holomorphicOneFormsEquivAntiholomorphic X ω : Π x : X, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ) =
      (ω : OneForm X).conjZeroOne :=
  (rfl)

/-- The real dimension of the antiholomorphic $`(0,1)`-forms is twice the complex dimension of the
holomorphic $`1`-forms. On a compact connected Riemann surface both are finite
({forward}`TauCeti.RiemannSurface.finiteDimensional_antiholomorphicZeroOneForms`). -/
theorem finrank_antiholomorphicZeroOneForms :
    finrank ℝ (antiholomorphicZeroOneForms X) = 2 * finrank ℂ (holomorphicOneForms X) := by
  rw [← (holomorphicOneFormsEquivAntiholomorphic X).finrank_eq]
  exact finrank_real_eq_two_mul_finrank_complex (V := holomorphicOneForms X)

/-- On a compact connected Riemann surface the antiholomorphic $`(0,1)`-forms form a
finite-dimensional real vector space. -/
instance finiteDimensional_antiholomorphicZeroOneForms [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X]
    [CompactSpace X] : FiniteDimensional ℝ (antiholomorphicZeroOneForms X) :=
  have : Module.Finite ℝ (holomorphicOneForms X) := Module.Finite.trans ℂ _
  Module.Finite.equiv (holomorphicOneFormsEquivAntiholomorphic X)

end RiemannSurface

end TauCeti
