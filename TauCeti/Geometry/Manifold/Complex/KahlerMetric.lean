/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import scripts.DocRoles

set_option doc.verso true

/-!
# Kähler metrics on complex manifolds

Let $`M` be a complex manifold modelled on $`\mathcal{I}(\mathbb{C}, E)`, regarded as a real
manifold modelled on $`\mathcal{I}(\mathbb{R}, E)`, and let $`g` be a smooth Riemannian metric on
it. Every tangent space of $`M` is $`E`, on which the almost complex structure of $`M` is
multiplication by $`i`. The metric is _Hermitian_ when $`g(i v, i w) = g(v, w)`; its _fundamental
form_ is then the smooth real two-form $`\omega(v, w) = g(i v, w)`
({forward}`Bundle.ContMDiffRiemannianMetric.fundamentalForm`). A Hermitian metric is _Kähler_ when
its fundamental form is closed ({forward}`TauCeti.IsKahlerMetric`).

The fundamental form is compatible with the complex structure: it is invariant under $`i` and
positive on complex lines, $`\omega(v, i v) = g(v, v)`. On a complex manifold the almost complex
structure is integrable, so a Kähler metric makes its fundamental form a Kähler form on the real
carrier ({name}`TauCeti.SmoothTwoForm.IsKahler`). Conversely, a metric is Kähler as soon as
$`g(v, w) = \omega(v, i w)` for some Kähler form $`\omega`, which is then its fundamental form
({forward}`TauCeti.isKahlerMetric_iff_exists_isKahler`). A finite-dimensional complex inner product
space, such as flat $`\mathbb{C}^n`, with the metric
$`\operatorname{Re} \langle \cdot, \cdot \rangle`, is Kähler
({forward}`TauCeti.isKahlerMetric_of_inner_eq`).

## Main definitions

* {forward}`Bundle.ContMDiffRiemannianMetric.fundamentalForm`: the fundamental form
  $`\omega(v, w) = g(i v, w)` of a Hermitian metric on a complex manifold.
* {forward}`TauCeti.IsKahlerMetric`: a Riemannian metric on a complex manifold is Kähler.

## Main results

* {forward}`Bundle.ContMDiffRiemannianMetric.fundamentalForm_eq_kahlerTwoForm`: the fundamental form
  is the Kähler two-form {name}`TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm` for the metric
  $`g`.
* {forward}`Bundle.ContMDiffRiemannianMetric.val_fundamentalForm_eq_iff`: a rough two-form $`\psi`
  is the fundamental form exactly when $`\psi_x(v) = g(i v_0, v_1)`.
* {forward}`Bundle.ContMDiffRiemannianMetric.compatible_fundamentalForm`: the fundamental form of a
  Hermitian metric is compatible with the complex structure.
* {forward}`TauCeti.isKahlerMetric_iff`: a metric is Kähler exactly when it is Hermitian and some
  closed rough two-form $`\psi` satisfies $`\psi_x(v) = g(i v_0, v_1)`.
* {forward}`TauCeti.IsKahlerMetric.isKahler_fundamentalForm` and
  {forward}`TauCeti.isKahlerMetric_iff_exists_isKahler`: comparison with the Kähler condition
  {name}`TauCeti.SmoothTwoForm.IsKahler` on two-forms.
* {forward}`TauCeti.isKahlerMetric_of_inner_eq`: the flat metric of a complex inner product space,
  such as $`\mathbb{C}^n`, is Kähler.

## References

* Daniel Huybrechts, _Complex Geometry: An Introduction_, Universitext, Springer, 2005,
  Section 3.1.
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold RealInnerProductSpace TauCeti.ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti TauCeti.SmoothAlmostComplexStructure

/-- The *fundamental form* $`\omega(v, w) = g(i v, w)` of a Hermitian metric {lean}`g` on a complex
manifold, the smooth real two-form of the almost complex structure of the manifold
({name}`TauCeti.SmoothAlmostComplexStructure.kahlerTwoForm`) for the metric {lean}`g`. -/
def fundamentalForm
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) :
    SmoothTwoForm 𝓘(ℝ, E) M :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  (ofComplexManifold E M).kahlerTwoForm fun x u w ↦ by
    rw [ofComplexManifold_apply_tangentSpace, ofComplexManifold_apply_tangentSpace]
    exact hg x u w

variable (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  (hg : ∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w)

omit [FiniteDimensional ℂ E] in
include hg in
/-- A Hermitian metric is invariant under the almost complex structure of the manifold. -/
theorem inner_ofComplexManifold_apply (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x (ofComplexManifold E M x v) (ofComplexManifold E M x w) = g.inner x v w := by
  rw [ofComplexManifold_apply_tangentSpace, ofComplexManifold_apply_tangentSpace]
  exact hg x v w

/-- The fundamental form of a Hermitian metric {lean}`g` is the Kähler two-form of the almost
complex structure of the manifold, once {lean}`g` is installed as the Riemannian bundle structure.
-/
theorem fundamentalForm_eq_kahlerTwoForm :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ hJ : ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x),
        ⟪ofComplexManifold E M x u, ofComplexManifold E M x w⟫ = ⟪u, w⟫,
      g.fundamentalForm hg = (ofComplexManifold E M).kahlerTwoForm hJ :=
  fun _ ↦ (rfl)

/-- The fundamental form of a Hermitian metric is $`\omega(v_0, v_1) = g(J v_0, v_1)` for the almost
complex structure $`J` of the manifold, which is multiplication by $`i`. -/
theorem fundamentalForm_apply (x : M) (v : Fin 2 → TangentSpace 𝓘(ℝ, E) x) :
    (g.fundamentalForm hg).val x v = g.inner x (ofComplexManifold E M x (v 0)) (v 1) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  rw [← FinVec.etaExpand_eq v]
  exact kahlerTwoForm_apply_two _ _ x (v 0) (v 1)

/-- The fundamental form of a Hermitian metric is $`\omega(v_0, v_1) = g(i v_0, v_1)`. -/
theorem fundamentalForm_apply_eq_inner_I_smul (x : M) (v : Fin 2 → E) :
    (g.fundamentalForm hg).val x v = g.inner x (Complex.I • v 0) (v 1) :=
  (g.fundamentalForm_apply hg x v).trans
    (congrArg (fun u ↦ g.inner x u (v 1)) (ofComplexManifold_apply_tangentSpace x (v 0)))

/-- A rough two-form {lean}`ψ` is the fundamental form of a Hermitian metric exactly when
$`\psi_x(v) = g(i v_0, v_1)`. -/
theorem val_fundamentalForm_eq_iff {ψ : RoughForm 𝓘(ℝ, E) M ℝ 2} :
    (g.fundamentalForm hg).val = ψ ↔
      ∀ x (v : Fin 2 → E), ψ x v = g.inner x (Complex.I • v 0) (v 1) := by
  refine ⟨fun h x v ↦ h ▸ g.fundamentalForm_apply_eq_inner_I_smul hg x v,
    fun h ↦ funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_⟩
  exact (g.fundamentalForm_apply_eq_inner_I_smul hg x v).trans (h x v).symm

/-- The fundamental form of a Hermitian metric evaluated on a pair is $`\omega(v, w) = g(J v, w)`.
-/
@[simp]
theorem fundamentalForm_apply_two (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (g.fundamentalForm hg).val x ![v, w] = g.inner x (ofComplexManifold E M x v) w := by
  rw [fundamentalForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- {name}`fundamentalForm_apply_two` for the pair evaluation
{name}`TauCeti.SmoothBundleForm.eval₂`, in which compatibility with the complex structure is stated.
-/
theorem eval₂_fundamentalForm (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (g.fundamentalForm hg).eval₂ x v w = g.inner x (ofComplexManifold E M x v) w := by
  rw [SmoothBundleForm.eval₂_apply, fundamentalForm_apply_two]

/-- A Hermitian metric is recovered from its fundamental form as $`g(v, w) = \omega(v, J w)`. -/
theorem inner_eq_eval₂_fundamentalForm (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    g.inner x v w = (g.fundamentalForm hg).eval₂ x v (ofComplexManifold E M x w) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hJ := g.inner_ofComplexManifold_apply hg
  rw [g.fundamentalForm_eq_kahlerTwoForm hg hJ]
  exact inner_eq_eval₂_kahlerTwoForm hJ x v w

/-- The fundamental form of a Hermitian metric is *compatible* with the complex structure: it is
invariant under multiplication by $`i`, and $`\omega(v, i v) = g(v, v)` is positive for $`v \ne 0`.
-/
theorem compatible_fundamentalForm :
    (g.fundamentalForm hg).Compatible (ofComplexManifold E M) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hJ := g.inner_ofComplexManifold_apply hg
  rw [g.fundamentalForm_eq_kahlerTwoForm hg hJ]
  exact compatible_kahlerTwoForm hJ

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti

open SmoothAlmostComplexStructure

/-- A smooth Riemannian metric {lean}`g` on a complex manifold is *Kähler* when it is Hermitian,
$`g(i v, i w) = g(v, w)`, and its fundamental form $`\omega(v, w) = g(i v, w)` is closed. -/
structure IsKahlerMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) : Prop where
  /-- A Kähler metric is Hermitian: multiplication by $`i` is orthogonal. -/
  inner_I_smul (x : M) (v w : E) : g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w
  /-- The fundamental form of a Kähler metric is closed. -/
  isClosed_fundamentalForm : (g.fundamentalForm inner_I_smul).IsClosed

variable {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- A metric is Kähler exactly when it is Hermitian and the rough two-form
$`\psi_x(v) = g(i v_0, v_1)` is closed. -/
theorem isKahlerMetric_iff :
    IsKahlerMetric g ↔
      (∀ x (v w : E), g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w) ∧
        ∃ ψ : RoughForm 𝓘(ℝ, E) M ℝ 2, mextDeriv ψ = 0 ∧
          ∀ x (v : Fin 2 → E), ψ x v = g.inner x (Complex.I • v 0) (v 1) := by
  refine ⟨fun hg ↦ ⟨hg.inner_I_smul, (g.fundamentalForm hg.inner_I_smul).val,
      (SmoothForm.isClosed_def _).1 hg.isClosed_fundamentalForm,
      (g.val_fundamentalForm_eq_iff hg.inner_I_smul).1 rfl⟩,
    fun ⟨hg, ψ, hψ, hψg⟩ ↦ ⟨hg, ?_⟩⟩
  rwa [SmoothForm.isClosed_def, (g.val_fundamentalForm_eq_iff hg).2 hψg]

/-- The fundamental form of a Kähler metric is a Kähler form for the complex structure of the
manifold. -/
theorem IsKahlerMetric.isKahler_fundamentalForm (hg : IsKahlerMetric g) :
    (g.fundamentalForm hg.inner_I_smul).IsKahler (ofComplexManifold E M) :=
  SmoothTwoForm.isKahler_ofComplexManifold_iff.2
    ⟨hg.isClosed_fundamentalForm, g.compatible_fundamentalForm hg.inner_I_smul⟩

/-- *Kähler metrics are the metrics of Kähler forms.* A metric is Kähler exactly when it is
$`g(v, w) = \sigma(v, J w)` for a Kähler form $`\sigma` of the almost complex structure $`J` of the
manifold; this form is then its fundamental form. -/
theorem isKahlerMetric_iff_exists_isKahler :
    IsKahlerMetric g ↔ ∃ σ : SmoothTwoForm 𝓘(ℝ, E) M, σ.IsKahler (ofComplexManifold E M) ∧
      ∀ x (v w : TangentSpace 𝓘(ℝ, E) x),
        g.inner x v w = σ.eval₂ x v (ofComplexManifold E M x w) := by
  refine ⟨fun hg ↦ ⟨_, hg.isKahler_fundamentalForm,
    g.inner_eq_eval₂_fundamentalForm hg.inner_I_smul⟩, fun ⟨σ, hσ, hgσ⟩ ↦ ?_⟩
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The metric is invariant under `J`, since `g(v, w) = σ(v, J w)`.
  have hJ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
      g.inner x (ofComplexManifold E M x v) (ofComplexManifold E M x w) = g.inner x v w :=
    inner_apply_apply_of_inner_eq (J := ofComplexManifold E M) hgσ x v w
  have hg (x : M) (v w : E) :
      g.inner x (Complex.I • v) (Complex.I • w) = g.inner x v w := by
    simpa only [ofComplexManifold_apply (E := E)] using hJ x v w
  -- The fundamental form of `g` is `σ`, hence closed.
  have hσ' : g.fundamentalForm hg = σ :=
    (g.fundamentalForm_eq_kahlerTwoForm hg hJ).trans (kahlerTwoForm_eq_of_inner_eq hgσ)
  exact ⟨hg, hσ' ▸ hσ.isClosed⟩

section Flat

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- *Flat complex inner product spaces are Kähler.* On a finite-dimensional complex inner product
space {lean}`V`, such as $`\mathbb{C}^n`, a smooth metric equal to the real part
$`\operatorname{Re} \langle u, w \rangle` of the inner product at every point is a Kähler metric. -/
theorem isKahlerMetric_of_inner_eq
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x)}
    (hg : ∀ x (u w : V), g.inner x u w = (inner ℂ u w).re) :
    IsKahlerMetric g := by
  -- The metric is that of the constant Kähler form `Im ⟪·, ·⟫` of multiplication by `i`.
  refine isKahlerMetric_iff_exists_isKahler.2
    ⟨(imInnerSymplecticForm V).constSmooth, ?_, fun x (v w : V) ↦ ?_⟩
  · rw [ofComplexManifold_self_eq_constSmooth]
    exact SymplecticForm.isKahler_constSmooth_iff.2 imInnerSymplecticForm_compatible
  · -- `Im ⟪v, i w⟫ = Re ⟪v, w⟫`.
    have him : (inner ℂ v (Complex.I • w)).im = (inner ℂ v w).re := by
      simp [inner_smul_right]
    rw [hg, ofComplexManifold_apply (E := V), SymplecticForm.constSmooth_apply,
      imInnerSymplecticForm_apply, him]

end Flat

end TauCeti
