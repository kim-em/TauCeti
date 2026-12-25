/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
public import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.MeasureTheory.Function.LpOrder
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.Submodule
import TauCeti.MeasureTheory.Function.StronglyMeasurable.AEScalarTests
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport
import scripts.DocRoles

set_option doc.verso true

/-!
# Tensor extensions of operators between scalar Lebesgue spaces

Let $`T : L^p(\mu) \to L^q(\nu)` be a bounded operator between scalar Lebesgue spaces and let $`X`
be a Banach space. Write $`\varphi \otimes x` for the class of $`s \mapsto \varphi(s) x`. We say
that $`T` *has a tensor extension* to $`X` ({forward}`ContinuousLinearMap.HasTensorExtension`) if
some bounded operator $`T_X : L^p(\mu; X) \to L^q(\nu; X)` satisfies
$`T_X (\varphi \otimes x) = (T \varphi) \otimes x` for all $`\varphi` and $`x`. When $`p < \infty`
the elementary tensors span a dense subspace of $`L^p(\mu; X)`, so such an operator is unique.
{forward}`ContinuousLinearMap.tensorExtension` is this extension when it exists, and zero otherwise.

General properties of the extension:

* {forward}`ContinuousLinearMap.HasTensorExtension.tensorExtension_toSpanSingleton_compLp`: the
  tensor identity $`T_X (\varphi \otimes x) = (T \varphi) \otimes x`, and
  {forward}`ContinuousLinearMap.HasTensorExtension.eq_tensorExtension_iff`: uniqueness for
  $`p < \infty`.
* {forward}`ContinuousLinearMap.HasTensorExtension.compLpL_comp_tensorExtension`: naturality in the
  fibre, for bounded operators $`X \to Y` acting pointwise.
* {forward}`ContinuousLinearMap.HasTensorExtension.tensorExtension_comp`: functoriality in the
  operator.
* {forward}`ContinuousLinearMap.HasTensorExtension.norm_le_norm_tensorExtension`:
  $`\|T\| \le \|T_X\|` for a nonzero fibre, and more generally $`\|T\| \le \|U\|` for every bounded
  operator $`U` satisfying the tensor identity
  ({forward}`ContinuousLinearMap.norm_le_norm_of_forall_toSpanSingleton_compLp`).
* {forward}`ContinuousLinearMap.HasTensorExtension.tensorExtension_mem_linftySigma`: at
  $`q = \infty`, if $`T` takes values in the classes supported on a σ-finite set
  ({name}`TauCeti.linftySigma`), so does $`T_X`.
* {forward}`MeasureTheory.Lp.tensorToLp`: the map from the algebraic tensor product
  $`L^p(\mu) \otimes X` onto the span of the elementary tensors, dense for $`p < \infty`
  ({forward}`MeasureTheory.Lp.denseRange_tensorToLp`). On it the extension acts termwise
  ({forward}`ContinuousLinearMap.HasTensorExtension.tensorExtension_tensorToLp`), and bounded
  operators $`X \to Y` act on the fibre factor ({forward}`ContinuousLinearMap.compLp_tensorToLp`).
  On a finite sum $`\sum_i \psi_i \otimes e_i` with an orthonormal family $`e` in an inner product
  space, its norm is the norm of the square function $`\left(\sum_i |\psi_i|^2\right)^{1/2}`
  ({forward}`MeasureTheory.Lp.eNorm_tensorToLp_sum_tmul_of_orthonormal`).
* {forward}`ContinuousLinearMap.hasTensorExtension_of_norm_le`,
  {forward}`ContinuousLinearMap.norm_tensorExtension_le_of_norm_le`: for $`p < \infty`, a bound on
  the termwise action on finite sums of elementary tensors gives the extension and bounds its norm.
* {forward}`ContinuousLinearMap.HasTensorExtension.of_antilipschitz`: for $`p < \infty`, an
  extension to $`Y` gives one to every Banach space $`X` with an $`L`-antilipschitz operator
  $`J : X \to Y`, of norm at most $`L \|J\| \|T_Y\|`
  ({forward}`ContinuousLinearMap.HasTensorExtension.norm_tensorExtension_le_of_antilipschitz`). This
  covers closed subspaces of $`Y` and Banach spaces isomorphic to them.
* {forward}`ContinuousLinearMap.HasTensorExtension.tensorExtension_mem_lp`: for $`p < \infty`, the
  extension to $`Y` preserves classes with values in a closed subspace of $`Y`.
* {forward}`ContinuousLinearMap.HasTensorExtension.quotient`: for $`p < \infty`, an extension to
  $`Y` gives one to the quotient of $`Y` by a closed subspace, when that quotient is complete (as it
  is for a Banach space $`Y`), of norm at most $`\|T_Y\|`
  ({forward}`ContinuousLinearMap.HasTensorExtension.norm_tensorExtension_quotient_le`).

The main results hold over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, for $`1 \le p < \infty`,
$`1 \le q \le \infty` and every Banach space $`X`. Positivity of an operator
({forward}`ContinuousLinearMap.IsPositiveOnLp`) means that it sends almost everywhere nonnegative
real classes to such classes, in the order of {name}`RCLike`
({syntax command}`open scoped ComplexOrder`).

* *Positive majorants.* Let $`D : L^p(\mu; \mathbb{R}) \to L^q(\nu; \mathbb{R})` be a positive real
  operator with $`|T \varphi| \le D |\varphi|` almost everywhere for every $`\varphi`. Then $`T` has
  a tensor extension to $`X` ({forward}`ContinuousLinearMap.hasTensorExtension_of_ae_norm_le`),
  dominated pointwise by $`D`: if $`\|f(s)\| \le F(s)` almost everywhere, then
  $`\|T_X f(t)\| \le (D F)(t)` almost everywhere
  ({forward}`ContinuousLinearMap.ae_norm_tensorExtension_le_of_ae_norm_le`). Hence
  $`\|T_X\| \le \|D\|` ({forward}`ContinuousLinearMap.norm_tensorExtension_le_of_ae_norm_le`). At
  $`q = \infty`, if $`D` takes values in {name}`TauCeti.linftySigma`, so does $`T_X`
  ({forward}`ContinuousLinearMap.tensorExtension_mem_linftySigma_of_ae_norm_le`).
* *Positive operators.* A positive $`T` is monotone
  ({forward}`ContinuousLinearMap.IsPositiveOnLp.ae_le_of_ae_le`) and satisfies $`|T h| \le re (T F)`
  whenever $`|h| \le F` ({forward}`ContinuousLinearMap.IsPositiveOnLp.ae_norm_le_re_of_ae_norm_le`),
  so $`g \mapsto \operatorname{re}(T g)` is a positive majorant of $`T`. Hence $`T` has a tensor
  extension to $`X` ({forward}`ContinuousLinearMap.IsPositiveOnLp.hasTensorExtension`), dominated
  pointwise by $`T` ({forward}`ContinuousLinearMap.IsPositiveOnLp.ae_norm_tensorExtension_le`), and
  $`\|T_X\| = \|T\|` for a nonzero fibre
  ({forward}`ContinuousLinearMap.IsPositiveOnLp.norm_tensorExtension`).

## Implementation notes

The extension is built on the algebraic tensor product $`L^p(\mu) \otimes X`, which maps onto the
span of the elementary tensors in $`L^p(\mu; X)`. For an operator $`T` with a positive majorant $`D`
the pointwise domination is first proved on finite sums of elementary tensors. A finite sum
$`g = \sum (T \varphi_i) \otimes x_i` is almost everywhere separably valued, so it is enough to
bound the real parts of its scalar tests of norm at most one
({name}`MeasureTheory.AEStronglyMeasurable.ae_norm_le_of_forall_ae_abs_re_le`). Each scalar test
$`l` satisfies $`l \circ g = T (l \circ f)` for $`f = \sum \varphi_i \otimes x_i`, and
$`|T (l \circ f)| \le D |l \circ f| \le D \|f\|`. This gives the norm bound needed to extend by
continuity ({name}`LinearMap.extendOfBound`), and the domination passes to all of $`L^p(\mu; X)`
because real $`L^q` is order closed. The same reduction to real parts of scalar tests on the scalar
field shows that a positive operator is majorized by its real part.

For a quotient $`Y / N` by a closed subspace, a simple function with values in $`Y / N` lifts, value
by value, to a simple $`Y`-valued function whose norm is at most $`1 + \varepsilon` times its own.
Two lifts differ by an $`N`-valued function, which $`T_Y` sends to an $`N`-valued function by
naturality for the inclusion of $`N`. This bounds $`T_Y` modulo $`N` by $`\|T_Y\|`, first on simple
functions and then by density on all of $`L^p(\mu; Y)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, Section 2.1 (extension of positive operators, and passage to subspaces and
  quotients).
-/

public section

noncomputable section

open MeasureTheory TauCeti RCLike
open scoped ENNReal NNReal TensorProduct ComplexOrder

namespace MeasureTheory.Lp

section TensorToLp

open ContinuousLinearMap

variable (𝕜 : Type*) {S : Type*} (X : Type*) [NontriviallyNormedField 𝕜] [MeasurableSpace S]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] (p : ℝ≥0∞) (μ : Measure S)

/-- The linear map from the algebraic tensor product $`L^p(\mu) \otimes X` to $`L^p(\mu; X)` sending
$`\varphi \otimes x` to the class of $`s \mapsto \varphi(s) x`. Its range is the span of the
elementary tensors, which is dense for $`p < \infty`
({forward}`MeasureTheory.Lp.denseRange_tensorToLp`). -/
def tensorToLp : Lp 𝕜 p μ ⊗[𝕜] X →ₗ[𝕜] Lp X p μ :=
  TensorProduct.lift ((lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X).flip.compLpₗ₂ p μ).flip

variable {𝕜 X p μ}

/-- {name}`MeasureTheory.Lp.tensorToLp` sends $`\varphi \otimes x` to the class of
$`s \mapsto \varphi(s) x`. -/
@[simp]
theorem tensorToLp_tmul (φ : Lp 𝕜 p μ) (x : X) :
    tensorToLp 𝕜 X p μ (φ ⊗ₜ x) = (toSpanSingleton 𝕜 x).compLp φ := by
  simp [tensorToLp]

/-- For $`p < \infty`, finite sums of elementary tensors are dense in $`L^p(\mu; X)`. -/
theorem denseRange_tensorToLp [Fact (1 ≤ p)] (hp : p ≠ ∞) : DenseRange (tensorToLp 𝕜 X p μ) := by
  have hle : Submodule.span 𝕜 {f : Lp X p μ | ∃ (φ : Lp 𝕜 p μ) (x : X),
      (toSpanSingleton 𝕜 x).compLp φ = f} ≤ LinearMap.range (tensorToLp 𝕜 X p μ) :=
    Submodule.span_le.2 fun _ ⟨φ, x, hf⟩ ↦ ⟨φ ⊗ₜ x, (tensorToLp_tmul φ x).trans hf⟩
  have h := Submodule.topologicalClosure_mono hle
  rw [Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top hp, top_le_iff] at h
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top]
  exact h

end TensorToLp

section Orthonormal

open ContinuousLinearMap

variable {𝕜 S H ι : Type*} [RCLike 𝕜] [MeasurableSpace S] {p : ℝ≥0∞} {μ : Measure S}
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι]

/-- On a finite sum of elementary tensors with orthonormal second factors, the norm of
{name}`MeasureTheory.Lp.tensorToLp` is the $`L^p` norm of the square function of the first factors.
-/
theorem eNorm_tensorToLp_sum_tmul_of_orthonormal (ψ : ι → Lp 𝕜 p μ) {e : ι → H}
    (he : Orthonormal 𝕜 e) :
    ‖tensorToLp 𝕜 H p μ (∑ i, ψ i ⊗ₜ e i)‖ₑ = eLpNorm (fun s ↦ √(∑ i, ‖ψ i s‖ ^ 2)) p μ := by
  have hnorm (c : ι → 𝕜) : ‖∑ i, c i • e i‖ = √(∑ i, ‖c i‖ ^ 2) := by
    have h := he.synthesisMapIsometry.norm_map (WithLp.toLp 2 c : EuclideanSpace 𝕜 ι)
    rw [Orthonormal.synthesisMapIsometry_apply, EuclideanSpace.norm_eq] at h
    simpa using h
  rw [Lp.eNorm_def, map_sum]
  simp only [tensorToLp_tmul]
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (aestronglyMeasurable_sqrt_sum_sq ψ) ?_
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ (toSpanSingleton 𝕜 (e i)).compLp (ψ i),
    ae_all_iff.2 fun i ↦ (toSpanSingleton 𝕜 (e i)).coeFn_compLp (ψ i)] with s hs hc
  rw [hs, Finset.sum_apply]
  simp only [hc, toSpanSingleton_apply, hnorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

end Orthonormal

end MeasureTheory.Lp

namespace ContinuousLinearMap

section Field

variable {𝕜 S R X Y : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

variable (X) in
/-- A bounded operator $`T : L^p(\mu) \to L^q(\nu)` between scalar Lebesgue spaces *has a tensor
extension* to {lean}`X` if some bounded operator $`L^p(\mu; X) \to L^q(\nu; X)` sends the class of
$`s \mapsto \varphi(s) x` to the class of $`t \mapsto (T \varphi)(t) x`, for all $`\varphi` and
$`x`. -/
def HasTensorExtension (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) : Prop :=
  ∃ U : Lp X p μ →L[𝕜] Lp X q ν, ∀ (φ : Lp 𝕜 p μ) (x : X),
    U ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ)

/-- A bounded operator satisfying the tensor identity witnesses a tensor extension. -/
theorem HasTensorExtension.intro {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (U : Lp X p μ →L[𝕜] Lp X q ν)
    (hU : ∀ (φ : Lp 𝕜 p μ) (x : X),
      U ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ)) :
    T.HasTensorExtension X :=
  ⟨U, hU⟩

variable (X) in
/-- The extension $`T_X : L^p(\mu; X) \to L^q(\nu; X)` of a bounded operator
$`T : L^p(\mu) \to L^q(\nu)`, sending the class of $`s \mapsto \varphi(s) x` to the class of
$`t \mapsto (T \varphi)(t) x`, when {lean}`T` has a tensor extension to {lean}`X`, and zero
otherwise. For $`p < \infty` it is the unique such bounded operator
({forward}`ContinuousLinearMap.HasTensorExtension.eq_tensorExtension_iff`). -/
def tensorExtension (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) : Lp X p μ →L[𝕜] Lp X q ν :=
  open Classical in if h : T.HasTensorExtension X then h.choose else 0

/-- Without a tensor extension, {name}`ContinuousLinearMap.tensorExtension` is zero. -/
@[simp]
theorem tensorExtension_zero_of_not_hasTensorExtension {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    (h : ¬T.HasTensorExtension X) : T.tensorExtension X = 0 := by
  simp [tensorExtension, h]

/-- *The tensor identity.* The extension sends the class of $`s \mapsto \varphi(s) x` to the class
of $`t \mapsto (T \varphi)(t) x`. -/
@[simp]
theorem HasTensorExtension.tensorExtension_toSpanSingleton_compLp
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (h : T.HasTensorExtension X) (φ : Lp 𝕜 p μ) (x : X) :
    T.tensorExtension X ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ) := by
  simp only [tensorExtension, h, dite_true]
  exact h.choose_spec φ x

/-- An operator has a tensor extension exactly when {name}`ContinuousLinearMap.tensorExtension`
satisfies the tensor identity. -/
theorem hasTensorExtension_iff {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} :
    T.HasTensorExtension X ↔ ∀ (φ : Lp 𝕜 p μ) (x : X),
      T.tensorExtension X ((toSpanSingleton 𝕜 x).compLp φ) =
        (toSpanSingleton 𝕜 x).compLp (T φ) :=
  ⟨fun h ↦ h.tensorExtension_toSpanSingleton_compLp, HasTensorExtension.intro _⟩

/-- The extension sends the indicator class $`𝟙_A x` to the class of $`t \mapsto (T 𝟙_A)(t) x`. -/
@[simp]
theorem HasTensorExtension.tensorExtension_indicatorConstLp {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    (h : T.HasTensorExtension X) {A : Set S} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (x : X) :
    T.tensorExtension X (indicatorConstLp p hA hμA x) =
      (toSpanSingleton 𝕜 x).compLp (T (indicatorConstLp p hA hμA (1 : 𝕜))) := by
  rw [← h.tensorExtension_toSpanSingleton_compLp, compLp_indicatorConstLp, toSpanSingleton_apply,
    one_smul]

/-- *Uniqueness.* For $`p < \infty`, a bounded operator satisfying the tensor identity is the
extension. -/
theorem eq_tensorExtension_of_forall (hp : p ≠ ∞) {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    {U : Lp X p μ →L[𝕜] Lp X q ν}
    (hU : ∀ (φ : Lp 𝕜 p μ) (x : X),
      U ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ)) :
    U = T.tensorExtension X := by
  have h : T.HasTensorExtension X := .intro U hU
  refine ext_indicatorConstLp hp fun A hA hμA x ↦ ?_
  rw [h.tensorExtension_indicatorConstLp, ← hU, compLp_indicatorConstLp, toSpanSingleton_apply,
    one_smul]

/-- For $`p < \infty`, a bounded operator $`U : L^p(\mu; X) \to L^q(\nu; X)` is the extension of
{lean}`T` exactly when it sends the class of $`s \mapsto \varphi(s) x` to the class of
$`t \mapsto (T \varphi)(t) x` for all $`\varphi` and $`x`. -/
theorem HasTensorExtension.eq_tensorExtension_iff (hp : p ≠ ∞) {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    (h : T.HasTensorExtension X) (U : Lp X p μ →L[𝕜] Lp X q ν) :
    U = T.tensorExtension X ↔ ∀ (φ : Lp 𝕜 p μ) (x : X),
      U ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ) :=
  ⟨fun hU ↦ hU ▸ h.tensorExtension_toSpanSingleton_compLp, eq_tensorExtension_of_forall hp⟩

/-- *Naturality in the fibre.* For $`p < \infty`, extending {lean}`T` commutes with every bounded
operator $`L : X \to Y` acting pointwise. -/
theorem HasTensorExtension.compLpL_comp_tensorExtension (hp : p ≠ ∞)
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (hX : T.HasTensorExtension X) (hY : T.HasTensorExtension Y)
    (L : X →L[𝕜] Y) :
    L.compLpL q ν ∘L T.tensorExtension X = T.tensorExtension Y ∘L L.compLpL p μ := by
  refine ext_indicatorConstLp hp fun A hA hμA x ↦ ?_
  simp only [comp_apply, compLpL_apply, compLp_indicatorConstLp,
    hX.tensorExtension_indicatorConstLp, hY.tensorExtension_indicatorConstLp, compLp_compLp,
    comp_toSpanSingleton]

variable (X) in
/-- The identity of $`L^p(\mu)` has a tensor extension, the identity of $`L^p(\mu; X)`. -/
theorem hasTensorExtension_id : (ContinuousLinearMap.id 𝕜 (Lp 𝕜 p μ)).HasTensorExtension X :=
  .intro (.id 𝕜 _) fun _ _ ↦ rfl

variable (X) in
/-- For $`p < \infty`, the extension of the identity of $`L^p(\mu)` is the identity of
$`L^p(\mu; X)`.
-/
@[simp]
theorem tensorExtension_id (hp : p ≠ ∞) :
    (ContinuousLinearMap.id 𝕜 (Lp 𝕜 p μ)).tensorExtension X = ContinuousLinearMap.id 𝕜 _ :=
  (eq_tensorExtension_of_forall hp fun _ _ ↦ rfl).symm

section Comp

variable {S' : Type*} [MeasurableSpace S'] {μ' : Measure S'} {p' : ℝ≥0∞} [Fact (1 ≤ p')]
  {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {T₁ : Lp 𝕜 p' μ' →L[𝕜] Lp 𝕜 p μ}

/-- The composite of the extensions satisfies the tensor identity of the composite. -/
private theorem HasTensorExtension.comp_tensorExtension_toSpanSingleton_compLp
    (h : T.HasTensorExtension X) (h₁ : T₁.HasTensorExtension X) (φ : Lp 𝕜 p' μ') (x : X) :
    (T.tensorExtension X ∘L T₁.tensorExtension X) ((toSpanSingleton 𝕜 x).compLp φ) =
      (toSpanSingleton 𝕜 x).compLp ((T ∘L T₁) φ) := by
  rw [comp_apply, h₁.tensorExtension_toSpanSingleton_compLp,
    h.tensorExtension_toSpanSingleton_compLp, comp_apply]

/-- A composite of operators with tensor extensions has a tensor extension. -/
theorem HasTensorExtension.comp (h : T.HasTensorExtension X) (h₁ : T₁.HasTensorExtension X) :
    (T ∘L T₁).HasTensorExtension X :=
  .intro _ (h.comp_tensorExtension_toSpanSingleton_compLp h₁)

/-- *Functoriality.* For $`p' < \infty`, the extension of a composite $`T \circ T_1` is the
composite of the extensions. -/
theorem HasTensorExtension.tensorExtension_comp (hp' : p' ≠ ∞) (h : T.HasTensorExtension X)
    (h₁ : T₁.HasTensorExtension X) :
    (T ∘L T₁).tensorExtension X = T.tensorExtension X ∘L T₁.tensorExtension X :=
  (eq_tensorExtension_of_forall hp' (h.comp_tensorExtension_toSpanSingleton_compLp h₁)).symm

end Comp

/-- At $`q = \infty` and $`p < \infty`, if {lean}`T` takes values in the classes supported on a
σ-finite set, then so does its extension. -/
theorem HasTensorExtension.tensorExtension_mem_linftySigma (hp : p ≠ ∞)
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 ∞ ν} (h : T.HasTensorExtension X)
    (hT : ∀ φ, T φ ∈ linftySigma 𝕜 𝕜 ν) (f : Lp X p μ) :
    T.tensorExtension X f ∈ linftySigma 𝕜 X ν := by
  refine Lp.induction hp (fun f ↦ T.tensorExtension X f ∈ linftySigma 𝕜 X ν)
    (fun x A hA hμA ↦ ?_) (fun f g _ _ _ hf hg ↦ ?_)
    (isClosed_linftySigma.preimage (T.tensorExtension X).continuous) f
  · rw [Lp.simpleFunc.coe_indicatorConst, h.tensorExtension_indicatorConstLp]
    exact (toSpanSingleton 𝕜 x).compLp_mem_linftySigma (hT _)
  · rw [map_add]
    exact add_mem hf hg

/-- On finite sums of elementary tensors the extension acts termwise: it sends the image of
$`t \in L^p(\mu) \otimes X` to the image of $`(T \otimes id) t \in L^q(\nu) \otimes X`. -/
@[simp]
theorem HasTensorExtension.tensorExtension_tensorToLp {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}
    (h : T.HasTensorExtension X) (t : Lp 𝕜 p μ ⊗[𝕜] X) :
    T.tensorExtension X (Lp.tensorToLp 𝕜 X p μ t) =
      Lp.tensorToLp 𝕜 X q ν ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t) := by
  have : (T.tensorExtension X : Lp X p μ →ₗ[𝕜] Lp X q ν) ∘ₗ Lp.tensorToLp 𝕜 X p μ =
      Lp.tensorToLp 𝕜 X q ν ∘ₗ (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X :=
    TensorProduct.ext' fun φ x ↦ by
      simp [h.tensorExtension_toSpanSingleton_compLp]
  exact LinearMap.congr_fun this t

/-- For a nonzero fibre, every bounded operator satisfying the tensor identity has norm at least
$`\|T\|`. -/
theorem norm_le_norm_of_forall_toSpanSingleton_compLp [Nontrivial X]
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {U : Lp X p μ →L[𝕜] Lp X q ν}
    (hU : ∀ (φ : Lp 𝕜 p μ) (x : X),
      U ((toSpanSingleton 𝕜 x).compLp φ) = (toSpanSingleton 𝕜 x).compLp (T φ)) :
    ‖T‖ ≤ ‖U‖ := by
  obtain ⟨y, hy⟩ := exists_ne (0 : X)
  refine opNorm_le_bound _ (norm_nonneg _) fun φ ↦ le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hy)
  rw [← Lp.norm_toSpanSingleton_compLp, ← hU, mul_assoc, ← Lp.norm_toSpanSingleton_compLp]
  exact le_opNorm _ _

/-- For a nonzero fibre, the extension has norm at least $`\|T\|`. -/
theorem HasTensorExtension.norm_le_norm_tensorExtension [Nontrivial X]
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (h : T.HasTensorExtension X) :
    ‖T‖ ≤ ‖T.tensorExtension X‖ :=
  norm_le_norm_of_forall_toSpanSingleton_compLp h.tensorExtension_toSpanSingleton_compLp

omit [Fact (1 ≤ p)] in
/-- A bounded operator $`J : X \to Y` acting pointwise sends the class of a finite sum of elementary
tensors $`\sum \varphi_i \otimes x_i` to the class of $`\sum \varphi_i \otimes J x_i`. -/
@[simp]
theorem compLp_tensorToLp (J : X →L[𝕜] Y) (t : Lp 𝕜 p μ ⊗[𝕜] X) :
    J.compLp (Lp.tensorToLp 𝕜 X p μ t) =
      Lp.tensorToLp 𝕜 Y p μ ((J : X →ₗ[𝕜] Y).lTensor (Lp 𝕜 p μ) t) := by
  have : J.compLpₗ p μ ∘ₗ Lp.tensorToLp 𝕜 X p μ =
      Lp.tensorToLp 𝕜 Y p μ ∘ₗ (J : X →ₗ[𝕜] Y).lTensor (Lp 𝕜 p μ) :=
    TensorProduct.ext' fun φ x ↦ by simp [comp_toSpanSingleton]
  exact LinearMap.congr_fun this t

section Bound

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} {C : ℝ}

/-- *Extension from finite tensors.* For $`p < \infty` and a Banach space {lean}`X`, if the termwise
action of {lean}`T` on finite sums of elementary tensors is bounded, then {lean}`T` has a tensor
extension to {lean}`X`. -/
theorem hasTensorExtension_of_norm_le [CompleteSpace X] (hp : p ≠ ∞)
    (hC : ∀ t : Lp 𝕜 p μ ⊗[𝕜] X,
      ‖Lp.tensorToLp 𝕜 X q ν ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t)‖ ≤
        C * ‖Lp.tensorToLp 𝕜 X p μ t‖) :
    T.HasTensorExtension X := by
  set f := Lp.tensorToLp 𝕜 X q ν ∘ₗ (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X
  have hd := Lp.denseRange_tensorToLp (𝕜 := 𝕜) (X := X) (μ := μ) hp
  refine .intro (f.extendOfBound (Lp.tensorToLp 𝕜 X p μ) C hC) fun φ x ↦ ?_
  simpa only [f, LinearMap.comp_apply, LinearMap.rTensor_tmul, Lp.tensorToLp_tmul, coe_coe] using
    LinearMap.extendOfBound_apply f _ _ hC hd (φ ⊗ₜ x)

/-- For $`p < \infty`, a bound $`C \ge 0` for the termwise action of {lean}`T` on finite sums of
elementary tensors bounds the norm of the extension of {lean}`T`. -/
theorem norm_tensorExtension_le_of_norm_le (hp : p ≠ ∞) (hC₀ : 0 ≤ C)
    (hC : ∀ t : Lp 𝕜 p μ ⊗[𝕜] X,
      ‖Lp.tensorToLp 𝕜 X q ν ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t)‖ ≤
        C * ‖Lp.tensorToLp 𝕜 X p μ t‖) :
    ‖T.tensorExtension X‖ ≤ C := by
  by_cases h : T.HasTensorExtension X
  · refine opNorm_le_bound _ hC₀ fun f ↦ ?_
    refine (Lp.denseRange_tensorToLp (𝕜 := 𝕜) hp).induction_on f
      (isClosed_le (by fun_prop) (by fun_prop)) fun t ↦ ?_
    rw [h.tensorExtension_tensorToLp]
    exact hC t
  · rw [tensorExtension_zero_of_not_hasTensorExtension h, norm_zero]
    exact hC₀

/-- On finite sums of elementary tensors, the termwise action of {lean}`T` on {lean}`X` is bounded
by $`L \|J\| \|T_Y\|` when $`J : X \to Y` is {lean}`L`-antilipschitz. -/
private theorem norm_tensorToLp_rTensor_le_of_antilipschitz (h : T.HasTensorExtension Y)
    {J : X →L[𝕜] Y} {L : ℝ≥0} (hJ : AntilipschitzWith L J) (t : Lp 𝕜 p μ ⊗[𝕜] X) :
    ‖Lp.tensorToLp 𝕜 X q ν ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t)‖ ≤
      L * ‖J‖ * ‖T.tensorExtension Y‖ * ‖Lp.tensorToLp 𝕜 X p μ t‖ := by
  set g := Lp.tensorToLp 𝕜 X q ν ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t)
  have hg : ‖g‖ ≤ L * ‖J.compLp g‖ :=
    Lp.norm_le_mul_norm_of_ae_le_mul (by
      filter_upwards [J.coeFn_compLp g] with r hr
      rw [hr]
      exact J.bound_of_antilipschitz hJ _)
  calc ‖g‖ ≤ L * ‖J.compLp g‖ := hg
    _ = L * ‖T.tensorExtension Y (J.compLp (Lp.tensorToLp 𝕜 X p μ t))‖ := by
        rw [compLp_tensorToLp, compLp_tensorToLp, h.tensorExtension_tensorToLp,
          LinearMap.lTensor_rTensor_comm]
    _ ≤ L * (‖T.tensorExtension Y‖ * (‖J‖ * ‖Lp.tensorToLp 𝕜 X p μ t‖)) := by
        gcongr
        exact (le_opNorm _ _).trans (by gcongr; exact J.norm_compLp_le _)
    _ = L * ‖J‖ * ‖T.tensorExtension Y‖ * ‖Lp.tensorToLp 𝕜 X p μ t‖ := by ring

/-- *Extension to closed subspaces and isomorphic copies.* For $`p < \infty`, if {lean}`T` has a
tensor extension to {lean}`Y` and $`J : X \to Y` is an antilipschitz bounded operator on a Banach
space {lean}`X` (an isomorphism onto a closed subspace of {lean}`Y`), then {lean}`T` has a tensor
extension to {lean}`X`. -/
theorem HasTensorExtension.of_antilipschitz [CompleteSpace X] (hp : p ≠ ∞)
    (h : T.HasTensorExtension Y) {J : X →L[𝕜] Y} {L : ℝ≥0} (hJ : AntilipschitzWith L J) :
    T.HasTensorExtension X :=
  hasTensorExtension_of_norm_le hp (norm_tensorToLp_rTensor_le_of_antilipschitz h hJ)

/-- For $`p < \infty`, if {lean}`T` has a tensor extension to {lean}`Y` and $`J : X \to Y` is
{lean}`L`-antilipschitz, then the extension of {lean}`T` to {lean}`X` has norm at most
$`L \|J\| \|T_Y\|`. -/
theorem HasTensorExtension.norm_tensorExtension_le_of_antilipschitz (hp : p ≠ ∞)
    (h : T.HasTensorExtension Y) {J : X →L[𝕜] Y} {L : ℝ≥0} (hJ : AntilipschitzWith L J) :
    ‖T.tensorExtension X‖ ≤ L * ‖J‖ * ‖T.tensorExtension Y‖ :=
  norm_tensorExtension_le_of_norm_le hp (by positivity)
    (norm_tensorToLp_rTensor_le_of_antilipschitz h hJ)

end Bound

section Quotient

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν} (N : Submodule 𝕜 Y) [IsClosed (N : Set Y)]

variable {N} in
/-- For $`p < \infty`, the extension of {lean}`T` to {lean}`Y` sends classes with values in a closed
subspace {lean}`N` to classes with values in {lean}`N`. -/
theorem HasTensorExtension.tensorExtension_mem_lp (hp : p ≠ ∞) (h : T.HasTensorExtension Y)
    {D : Lp Y p μ} (hD : D ∈ N.lp p μ) : T.tensorExtension Y D ∈ N.lp q ν := by
  -- Write `D` as an `N`-valued class `G` and check the claim on indicator classes of `Lᵖ(μ; N)`.
  obtain ⟨G, rfl⟩ : ∃ G : Lp N p μ, N.subtypeₗᵢ.compLpₗᵢ p μ G = D :=
    ⟨_, (N.coe_lpEquiv_apply _).symm.trans
      (congrArg Subtype.val ((N.lpEquiv p μ).apply_symm_apply ⟨D, hD⟩))⟩
  refine Lp.induction hp (fun G ↦ T.tensorExtension Y (N.subtypeₗᵢ.compLpₗᵢ p μ G) ∈ N.lp q ν)
    (fun x A hA hμA ↦ ?_) (fun f g _ _ _ hf hg ↦ ?_)
    ((N.isClosed_lp ‹_›).preimage
      ((T.tensorExtension Y).continuous.comp (N.subtypeₗᵢ.compLpₗᵢ p μ).continuous)) G
  · rw [Lp.simpleFunc.coe_indicatorConst, LinearIsometry.compLpₗᵢ_indicatorConstLp,
      h.tensorExtension_indicatorConstLp, Submodule.mem_lp_iff]
    filter_upwards [(toSpanSingleton 𝕜 (N.subtypeₗᵢ x)).coeFn_compLp _] with t ht
    rw [ht, toSpanSingleton_apply]
    exact N.smul_mem _ x.property
  · rw [map_add, map_add]
    exact add_mem hf hg

/-- For $`p < \infty`, the extension of {lean}`T` to {lean}`Y`, followed by the quotient map, is
bounded by $`\|T_Y\|` with respect to the norm modulo {lean}`N`. -/
private theorem norm_mkQL_compLp_tensorExtension_le (hp : p ≠ ∞) (h : T.HasTensorExtension Y)
    (F : Lp Y p μ) :
    ‖N.mkQL.compLp (T.tensorExtension Y F)‖ ≤ ‖T.tensorExtension Y‖ * ‖N.mkQL.compLp F‖ := by
  have hc₁ : Continuous fun F : Lp Y p μ ↦ N.mkQL.compLp (T.tensorExtension Y F) :=
    (N.mkQL.compLpL q ν ∘L T.tensorExtension Y).continuous.congr fun _ ↦ compLpL_apply _ _
  have hc₂ : Continuous fun F : Lp Y p μ ↦ N.mkQL.compLp F :=
    (N.mkQL.compLpL p μ).continuous.congr fun _ ↦ compLpL_apply _ _
  refine (Lp.simpleFunc.denseRange hp).induction_on F
    (isClosed_le hc₁.norm (continuous_const.mul hc₂.norm)) fun f ↦ ?_
  -- Compare with the almost isometric lifts of `f` modulo `N`, and let the error tend to zero.
  refine le_of_forall_pos_mul_le (C := ‖T.tensorExtension Y‖ * ‖N.mkQL.compLp (f : Lp Y p μ)‖)
    fun ε hε ↦ ?_
  obtain ⟨H, hD, hH⟩ := N.exists_sub_mem_lp_norm_le f hε
  have hfH : N.mkQL.compLp (T.tensorExtension Y f) = N.mkQL.compLp (T.tensorExtension Y H) := by
    have hsplit : (f : Lp Y p μ) = H + ((f : Lp Y p μ) - H) := by abel
    rw [hsplit, map_add, compLp_add,
      (N.mkQL_compLp_eq_zero_iff _).2 (h.tensorExtension_mem_lp hp hD), add_zero]
  calc ‖N.mkQL.compLp (T.tensorExtension Y f)‖ = ‖N.mkQL.compLp (T.tensorExtension Y H)‖ := by
        rw [hfH]
    _ ≤ ‖T.tensorExtension Y H‖ :=
        (N.mkQL.norm_compLp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) N.norm_mkQL_le)
    _ ≤ ‖T.tensorExtension Y‖ * ((1 + ε) * ‖N.mkQL.compLp (f : Lp Y p μ)‖) :=
        (le_opNorm _ _).trans (by gcongr)
    _ = ‖T.tensorExtension Y‖ * ‖N.mkQL.compLp (f : Lp Y p μ)‖ +
        ε * (‖T.tensorExtension Y‖ * ‖N.mkQL.compLp (f : Lp Y p μ)‖) := by ring

/-- On finite sums of elementary tensors with values in $`Y / N`, the termwise action of {lean}`T`
is bounded by $`\|T_Y\|`. -/
private theorem norm_tensorToLp_rTensor_quotient_le (hp : p ≠ ∞) (h : T.HasTensorExtension Y)
    (t : Lp 𝕜 p μ ⊗[𝕜] (Y ⧸ N)) :
    ‖Lp.tensorToLp 𝕜 (Y ⧸ N) q ν ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor _ t)‖ ≤
      ‖T.tensorExtension Y‖ * ‖Lp.tensorToLp 𝕜 (Y ⧸ N) p μ t‖ := by
  -- Lift `t` to a finite tensor `t'` with values in `Y`.
  have hπ : Function.Surjective (N.mkQL : Y →ₗ[𝕜] Y ⧸ N) := fun v ↦ by
    obtain ⟨y, rfl⟩ := N.mkQ_surjective v
    exact ⟨y, by simp⟩
  obtain ⟨t', rfl⟩ := LinearMap.lTensor_surjective (Lp 𝕜 p μ) hπ t
  rw [← LinearMap.lTensor_rTensor_comm, ← compLp_tensorToLp, ← compLp_tensorToLp,
    ← h.tensorExtension_tensorToLp]
  exact norm_mkQL_compLp_tensorExtension_le N hp h _

/-- *Extension to quotients.* For $`p < \infty`, if {lean}`T` has a tensor extension to {lean}`Y`,
then it has a tensor extension to the quotient of {lean}`Y` by every closed subspace {lean}`N` with
complete quotient, for instance by every closed subspace of a Banach space {lean}`Y`. -/
theorem HasTensorExtension.quotient [CompleteSpace (Y ⧸ N)] (hp : p ≠ ∞)
    (h : T.HasTensorExtension Y) :
    T.HasTensorExtension (Y ⧸ N) :=
  hasTensorExtension_of_norm_le hp (norm_tensorToLp_rTensor_quotient_le N hp h)

/-- For $`p < \infty`, if {lean}`T` has a tensor extension to {lean}`Y`, then its extension to the
quotient of {lean}`Y` by a closed subspace has norm at most $`\|T_Y\|`. -/
theorem HasTensorExtension.norm_tensorExtension_quotient_le (hp : p ≠ ∞)
    (h : T.HasTensorExtension Y) : ‖T.tensorExtension (Y ⧸ N)‖ ≤ ‖T.tensorExtension Y‖ :=
  norm_tensorExtension_le_of_norm_le hp (norm_nonneg _)
    (norm_tensorToLp_rTensor_quotient_le N hp h)

end Quotient

end Field

section RCLike

variable {𝕜 S R X : Type*} [RCLike 𝕜] [MeasurableSpace S] [MeasurableSpace R]
  {μ : Measure S} {ν : Measure R} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- A bounded operator $`T : L^p(\mu) \to L^q(\nu)` between scalar Lebesgue spaces is _positive_ if
it sends almost everywhere nonnegative classes to almost everywhere nonnegative classes. The order
is that of {name}`RCLike` ({syntax command}`open scoped ComplexOrder`), in which a scalar is
nonnegative exactly when it is a nonnegative real number. -/
def IsPositiveOnLp (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) : Prop :=
  ∀ φ : Lp 𝕜 p μ, (∀ᵐ s ∂μ, 0 ≤ φ s) → ∀ᵐ t ∂ν, 0 ≤ T φ t

variable {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν}

/-- An operator is positive exactly when it sends almost everywhere nonnegative classes to almost
everywhere nonnegative classes. -/
theorem isPositiveOnLp_iff :
    T.IsPositiveOnLp ↔ ∀ φ : Lp 𝕜 p μ, (∀ᵐ s ∂μ, 0 ≤ φ s) → ∀ᵐ t ∂ν, 0 ≤ T φ t :=
  Iff.rfl

/-- A positive operator sends an almost everywhere nonnegative class to an almost everywhere
nonnegative class. -/
theorem IsPositiveOnLp.ae_nonneg (hT : T.IsPositiveOnLp) {φ : Lp 𝕜 p μ}
    (hφ : ∀ᵐ s ∂μ, 0 ≤ φ s) : ∀ᵐ t ∂ν, 0 ≤ T φ t :=
  hT φ hφ

/-- A positive operator is monotone for the almost everywhere order of {name}`RCLike`. -/
theorem IsPositiveOnLp.ae_le_of_ae_le (hT : T.IsPositiveOnLp) {φ ψ : Lp 𝕜 p μ}
    (h : ∀ᵐ s ∂μ, φ s ≤ ψ s) : ∀ᵐ t ∂ν, T φ t ≤ T ψ t :=
  (Lp.coeFn_le _ _).2 <| (monotone_iff_map_nonneg T).2
    (fun a ha ↦ (Lp.coeFn_nonneg _).1 <| hT.ae_nonneg <| (Lp.coeFn_nonneg a).2 ha)
    ((Lp.coeFn_le _ _).1 h)

/-- A positive operator bounds the real part of {lean}`T h` by {lean}`T F` whenever $`|h| \le F`. -/
theorem IsPositiveOnLp.ae_abs_re_le_of_ae_norm_le (hT : T.IsPositiveOnLp) {h F : Lp 𝕜 p μ}
    (hF : ∀ᵐ s ∂μ, (‖h s‖ : 𝕜) ≤ F s) : ∀ᵐ t ∂ν, |re (T h t)| ≤ re (T F t) := by
  -- Split `h = a + I b` into real classes `a`, `b`, each squeezed between `-F` and `F`.
  set a := Lp.ofRealLI 𝕜 p μ (Lp.reCLM 𝕜 p μ h)
  set b := Lp.ofRealLI 𝕜 p μ (Lp.imCLM 𝕜 p μ h)
  have ha : ∀ᵐ s ∂μ, a s = (re (h s) : 𝕜) := by
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := 𝕜) (Lp.reCLM 𝕜 p μ h), Lp.coeFn_reCLM h]
      with s hs hs'
    rw [hs, hs']
  have hb : ∀ᵐ s ∂μ, b s = (im (h s) : 𝕜) := by
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := 𝕜) (Lp.imCLM 𝕜 p μ h), Lp.coeFn_imCLM h]
      with s hs hs'
    rw [hs, hs']
  have hle (c : Lp 𝕜 p μ) (r : 𝕜 → ℝ) (hr : ∀ z, |r z| ≤ ‖z‖)
      (hc : ∀ᵐ s ∂μ, c s = (r (h s) : 𝕜)) : ∀ᵐ t ∂ν, T c t ≤ T F t :=
    hT.ae_le_of_ae_le (by
      filter_upwards [hc, hF] with s hs hs'
      rw [hs]
      exact (ofReal_le_ofReal.2 ((le_abs_self _).trans (hr _))).trans hs')
  have hnegc (c : Lp 𝕜 p μ) (r : 𝕜 → ℝ) (hc : ∀ᵐ s ∂μ, c s = (r (h s) : 𝕜)) :
      ∀ᵐ s ∂μ, (-c) s = ((-r (h s) : ℝ) : 𝕜) := by
    filter_upwards [hc, Lp.coeFn_neg c] with s hs hs'
    rw [hs', Pi.neg_apply, hs, ofReal_neg]
  have h₁ := hle a _ abs_re_le_norm ha
  have h₂ := hle (-a) (fun z ↦ -re z) (fun z ↦ (abs_neg _).trans_le (abs_re_le_norm z))
    (hnegc a _ ha)
  have h₃ := hle b _ abs_im_le_norm hb
  have hF₀ : ∀ᵐ t ∂ν, 0 ≤ T F t := hT.ae_nonneg (by
    filter_upwards [hF] with s hs
    exact (ofReal_nonneg.2 (norm_nonneg _)).trans hs)
  have hTh : T h = T a + (I : 𝕜) • T b := by
    rw [← Lp.ofRealLI_reCLM_add_I_smul_imCLM h, map_add, map_smul]
  filter_upwards [h₁, h₂, h₃, hF₀, Lp.coeFn_add (T a) ((I : 𝕜) • T b),
    Lp.coeFn_smul (I : 𝕜) (T b), Lp.coeFn_neg (T a)] with t h₁ h₂ h₃ hF₀ hadd hsmul hneg
  rw [map_neg, hneg, Pi.neg_apply] at h₂
  rw [le_iff_re_im] at h₁ h₂ h₃ hF₀
  simp only [map_zero, map_neg] at h₂ hF₀
  -- The imaginary part of `T b` vanishes, so `re (T h) = re (T a)`.
  have him : im (T b t) = 0 := h₃.2.trans hF₀.2.symm
  have hre : re (T h t) = re (T a t) := by
    rw [hTh, hadd, Pi.add_apply, hsmul, Pi.smul_apply]
    simp [him]
  rw [hre]
  exact abs_le.2 ⟨by linarith [h₂.1], h₁.1⟩

/-- *Positive operators dominate their action on moduli.* If {lean}`T` is positive and $`|h| \le F`,
then $`|T h| \le re (T F)` almost everywhere. -/
theorem IsPositiveOnLp.ae_norm_le_re_of_ae_norm_le (hT : T.IsPositiveOnLp) {h F : Lp 𝕜 p μ}
    (hF : ∀ᵐ s ∂μ, (‖h s‖ : 𝕜) ≤ F s) : ∀ᵐ t ∂ν, ‖T h t‖ ≤ re (T F t) := by
  -- A functional `l` on `𝕜` of norm at most one is multiplication by `c = l 1`, with `‖c‖ ≤ 1`,
  -- and `T` commutes with multiplication by `c`.
  refine (Lp.aestronglyMeasurable _).ae_norm_le_of_forall_ae_abs_re_le (𝕜 := 𝕜) fun l hl ↦ ?_
  have hc : ‖l 1‖ ≤ 1 := by simpa using l.le_of_opNorm_le hl 1
  have hlz (z : 𝕜) : l z = l 1 * z := by simpa [mul_comm] using map_smul l z 1
  have hre := hT.ae_abs_re_le_of_ae_norm_le (h := l 1 • h) (F := F) (by
    filter_upwards [Lp.coeFn_smul (l 1) h, hF] with s hs hs'
    rw [hs, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (ofReal_le_ofReal.2 (mul_le_of_le_one_left (norm_nonneg _) hc)).trans hs')
  filter_upwards [hre, Lp.coeFn_smul (l 1) (T h)] with t ht ht'
  calc |re (l (T h t))| = |re (T (l 1 • h) t)| := by simp [hlz (T h t), ht']
    _ ≤ re (T F t) := ht

section Majorant

/-! ### Operators with a positive majorant -/

variable {D : Lp ℝ p μ →L[ℝ] Lp ℝ q ν}

/-- On finite sums of elementary tensors $`f`, the termwise action of an operator {lean}`T` with
$`|T \varphi| \le D |\varphi|` is dominated pointwise by $`D \|f\|`, for a positive real operator
{lean}`D`. -/
private theorem ae_norm_tensorToLp_rTensor_le (hD : D.IsPositiveOnLp)
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) (t : Lp 𝕜 p μ ⊗[𝕜] X) :
    ∀ᵐ r ∂ν, ‖Lp.tensorToLp 𝕜 X q ν ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t) r‖ ≤
      D (Lp.normLp (Lp.tensorToLp 𝕜 X p μ t)) r := by
  set f := Lp.tensorToLp 𝕜 X p μ t
  set g := Lp.tensorToLp 𝕜 X q ν ((T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X t)
  -- Scalar tests commute with the termwise action.
  have key (l : StrongDual 𝕜 X) : l.compLp g = T (l.compLp f) := by
    have : (l.compLpL q ν : Lp X q ν →ₗ[𝕜] Lp 𝕜 q ν) ∘ₗ Lp.tensorToLp 𝕜 X q ν ∘ₗ
        (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν).rTensor X =
        (T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 q ν) ∘ₗ (l.compLpL p μ : Lp X p μ →ₗ[𝕜] Lp 𝕜 p μ) ∘ₗ
          Lp.tensorToLp 𝕜 X p μ :=
      TensorProduct.ext' fun ψ x ↦ by simp
    exact LinearMap.congr_fun this t
  -- Functionals of norm at most one recover the norm of `g`.
  refine (Lp.aestronglyMeasurable g).ae_norm_le_of_forall_ae_abs_re_le (𝕜 := 𝕜) fun l hl ↦ ?_
  -- `‖l ∘ f‖ ≤ ‖f‖` pointwise, and the positive operator `D` is monotone.
  have hmono := hD.ae_le_of_ae_le (φ := Lp.normLp (l.compLp f)) (ψ := Lp.normLp f) (by
    filter_upwards [Lp.coeFn_normLp (l.compLp f), Lp.coeFn_normLp f, l.coeFn_compLp f]
      with s h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    exact (l.le_of_opNorm_le hl (f s)).trans_eq (one_mul _))
  filter_upwards [hTD (l.compLp f), hmono, l.coeFn_compLp g] with r hr hm hg
  rw [← key, hg] at hr
  exact (abs_re_le_norm _).trans (hr.trans hm)

omit [NormedSpace 𝕜 X] in
/-- A pointwise bound by $`D \|f\|` gives the norm bound $`\|D\| \|f\|`. -/
private theorem norm_le_of_ae_norm_le {u : Lp X q ν} {f : Lp X p μ}
    (hu : ∀ᵐ r ∂ν, ‖u r‖ ≤ D (Lp.normLp f) r) : ‖u‖ ≤ ‖D‖ * ‖f‖ :=
  calc ‖u‖ ≤ ‖D (Lp.normLp f)‖ :=
        Lp.norm_le_norm_of_ae_le (by
          filter_upwards [hu] with r hr
          exact hr.trans (Real.le_norm_self _))
    _ ≤ ‖D‖ * ‖Lp.normLp f‖ := le_opNorm _ _
    _ = ‖D‖ * ‖f‖ := by rw [Lp.norm_normLp]

variable (X) in
/-- *Operators with a positive majorant extend to Bochner spaces.* For $`p < \infty`, if a positive
real operator $`D : L^p(\mu; \mathbb{R}) \to L^q(\nu; \mathbb{R})` satisfies
$`|T \varphi| \le D |\varphi|` almost everywhere for every $`\varphi`, then
$`T : L^p(\mu) \to L^q(\nu)` has a tensor extension to every Banach space {lean}`X`. -/
theorem hasTensorExtension_of_ae_norm_le [CompleteSpace X] (hp : p ≠ ∞) (hD : D.IsPositiveOnLp)
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) : T.HasTensorExtension X :=
  hasTensorExtension_of_norm_le hp fun t ↦
    norm_le_of_ae_norm_le (ae_norm_tensorToLp_rTensor_le hD hTD t)

/-- The extension of an operator with a positive majorant {lean}`D` is dominated by $`D \|f\|`. -/
private theorem ae_norm_tensorExtension_le_normLp (hp : p ≠ ∞) (hD : D.IsPositiveOnLp)
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) (f : Lp X p μ) :
    ∀ᵐ t ∂ν, ‖T.tensorExtension X f t‖ ≤ D (Lp.normLp f) t := by
  by_cases h : T.HasTensorExtension X
  swap
  · -- Without an extension, `T_X f = 0`.
    have h0 : T.tensorExtension X f = 0 := by
      rw [tensorExtension_zero_of_not_hasTensorExtension h, zero_apply]
    filter_upwards [hD.ae_nonneg ((Lp.coeFn_nonneg _).2 (Lp.normLp_nonneg f)),
      Lp.coeFn_zero X q ν] with t ht ht0
    rwa [h0, ht0, Pi.zero_apply, norm_zero]
  -- Compare the two sides in real `L^q`, which is order closed.
  have hmem (f : Lp X p μ) : Lp.normLp (T.tensorExtension X f) ≤ D (Lp.normLp f) ↔
      ∀ᵐ t ∂ν, ‖T.tensorExtension X f t‖ ≤ D (Lp.normLp f) t := by
    rw [← Lp.coeFn_le]
    refine Filter.eventually_congr ?_
    filter_upwards [Lp.coeFn_normLp (T.tensorExtension X f)] with t ht
    rw [ht]
  have hclosed : IsClosed {f : Lp X p μ | Lp.normLp (T.tensorExtension X f) ≤ D (Lp.normLp f)} :=
    isClosed_le (Lp.continuous_normLp.comp (T.tensorExtension X).continuous)
      (D.continuous.comp Lp.continuous_normLp)
  refine (hmem f).1 <| (Lp.denseRange_tensorToLp (𝕜 := 𝕜) hp).induction_on f hclosed fun t ↦ ?_
  rw [hmem, h.tensorExtension_tensorToLp]
  exact ae_norm_tensorToLp_rTensor_le hD hTD t

/-- *Pointwise domination by a positive majorant.* For $`p < \infty`, if a positive real operator
{lean}`D` satisfies $`|T \varphi| \le D |\varphi|` almost everywhere, then the extension of
{lean}`T` satisfies $`\|T_X f(t)\| \le (D F)(t)` almost everywhere whenever $`\|f(s)\| \le F(s)`
almost everywhere. -/
theorem ae_norm_tensorExtension_le_of_ae_norm_le (hp : p ≠ ∞) (hD : D.IsPositiveOnLp)
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) {f : Lp X p μ}
    {F : Lp ℝ p μ} (hF : ∀ᵐ s ∂μ, ‖f s‖ ≤ F s) :
    ∀ᵐ t ∂ν, ‖T.tensorExtension X f t‖ ≤ D F t := by
  have hle := hD.ae_le_of_ae_le (φ := Lp.normLp f) (ψ := F) (by
    filter_upwards [Lp.coeFn_normLp f, hF] with s hs hs'
    rwa [hs])
  filter_upwards [ae_norm_tensorExtension_le_normLp hp hD hTD f, hle] with t ht hle
  exact ht.trans hle

/-- For $`p < \infty`, the extension of an operator with a positive majorant {lean}`D` has norm at
most $`\|D\|`. -/
theorem norm_tensorExtension_le_of_ae_norm_le (hp : p ≠ ∞) (hD : D.IsPositiveOnLp)
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t) :
    ‖T.tensorExtension X‖ ≤ ‖D‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun f ↦
    norm_le_of_ae_norm_le (ae_norm_tensorExtension_le_normLp hp hD hTD f)

/-- At $`q = \infty` and $`p < \infty`, if a positive majorant of {lean}`T` takes values in the
classes supported on a σ-finite set ({name}`TauCeti.linftySigma`), then so does the extension of
{lean}`T`. -/
theorem tensorExtension_mem_linftySigma_of_ae_norm_le (hp : p ≠ ∞)
    {T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 ∞ ν} {D : Lp ℝ p μ →L[ℝ] Lp ℝ ∞ ν} (hD : D.IsPositiveOnLp)
    (hTD : ∀ φ : Lp 𝕜 p μ, ∀ᵐ t ∂ν, ‖T φ t‖ ≤ D (Lp.normLp φ) t)
    (hDσ : ∀ g, D g ∈ linftySigma ℝ ℝ ν) (f : Lp X p μ) :
    T.tensorExtension X f ∈ linftySigma 𝕜 X ν := by
  refine mem_linftySigma_iff.2 <| AEFinStronglyMeasurable.mono
    (mem_linftySigma_iff.1 (hDσ (Lp.normLp f))) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [ae_norm_tensorExtension_le_normLp hp hD hTD f] with t ht
  exact ht.trans (Real.le_norm_self _)

end Majorant

/-! ### Positive operators -/

/-- The real operator $`g \mapsto \operatorname{re}(T g)` on real classes: a positive majorant of
{lean}`T` when {lean}`T` is positive. -/
private def reRestrict (T : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 q ν) : Lp ℝ p μ →L[ℝ] Lp ℝ q ν :=
  Lp.reCLM 𝕜 q ν ∘L T.restrictScalars ℝ ∘L (Lp.ofRealLI 𝕜 p μ).toContinuousLinearMap

private theorem coeFn_reRestrict (g : Lp ℝ p μ) :
    reRestrict T g =ᵐ[ν] fun t ↦ re (T (Lp.ofRealLI 𝕜 p μ g) t) :=
  Lp.coeFn_reCLM _

private theorem norm_reRestrict_le : ‖reRestrict T‖ ≤ ‖T‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun g ↦
    calc ‖reRestrict T g‖ ≤ ‖T (Lp.ofRealLI 𝕜 p μ g)‖ :=
          Lp.norm_le_norm_of_ae_le (by
            filter_upwards [coeFn_reRestrict (T := T) g] with t ht
            rw [ht, Real.norm_eq_abs]
            exact abs_re_le_norm _)
      _ ≤ ‖T‖ * ‖g‖ := (le_opNorm _ _).trans_eq (by rw [LinearIsometry.norm_map])

private theorem IsPositiveOnLp.isPositiveOnLp_reRestrict (hT : T.IsPositiveOnLp) :
    (reRestrict T).IsPositiveOnLp := fun g hg ↦ by
  filter_upwards [coeFn_reRestrict (T := T) g, hT.ae_nonneg (φ := Lp.ofRealLI 𝕜 p μ g) (by
    filter_upwards [Lp.coeFn_ofRealLI (𝕜 := 𝕜) g, hg] with s hs hs'
    rw [hs]
    exact ofReal_nonneg.2 hs')] with t ht ht'
  rw [ht]
  exact (nonneg_iff.1 ht').1

private theorem IsPositiveOnLp.ae_norm_le_reRestrict (hT : T.IsPositiveOnLp) (φ : Lp 𝕜 p μ) :
    ∀ᵐ t ∂ν, ‖T φ t‖ ≤ reRestrict T (Lp.normLp φ) t := by
  filter_upwards [hT.ae_norm_le_re_of_ae_norm_le (Lp.coeFn_ofRealLI_normLp φ).symm.le,
    coeFn_reRestrict (T := T) (Lp.normLp φ)] with t ht ht'
  rwa [ht']

variable (X) in
/-- *Positive operators extend to Bochner spaces.* For $`p < \infty`, a positive operator
$`T : L^p(\mu) \to L^q(\nu)` has a tensor extension to every Banach space {lean}`X`. -/
theorem IsPositiveOnLp.hasTensorExtension [CompleteSpace X] (hp : p ≠ ∞)
    (hT : T.IsPositiveOnLp) : T.HasTensorExtension X :=
  hasTensorExtension_of_ae_norm_le X hp hT.isPositiveOnLp_reRestrict hT.ae_norm_le_reRestrict

omit [NormedSpace 𝕜 X] in
/-- A positive operator sends the class of $`s \mapsto \|f(s)\|` to an almost everywhere nonnegative
class. -/
private theorem ae_nonneg_ofRealLI_normLp (hT : T.IsPositiveOnLp) (f : Lp X p μ) :
    ∀ᵐ t ∂ν, 0 ≤ T (Lp.ofRealLI 𝕜 p μ (Lp.normLp f)) t :=
  hT.ae_nonneg (by
    filter_upwards [Lp.coeFn_ofRealLI_normLp (𝕜 := 𝕜) f] with s hs
    rw [hs]
    exact ofReal_nonneg.2 (norm_nonneg _))

/-- *Pointwise domination.* For $`p < \infty`, the extension of a positive operator {lean}`T`
satisfies $`\|T_X f(t)\| \le (T F)(t)` almost everywhere whenever $`\|f(s)\| \le F(s)` almost
everywhere, in the order of {name}`RCLike`. In particular this holds for {lean}`F` the class of
$`s \mapsto \|f(s)\|`. -/
theorem IsPositiveOnLp.ae_norm_tensorExtension_le (hp : p ≠ ∞) (hT : T.IsPositiveOnLp)
    {f : Lp X p μ} {F : Lp 𝕜 p μ} (hF : ∀ᵐ s ∂μ, (‖f s‖ : 𝕜) ≤ F s) :
    ∀ᵐ t ∂ν, (‖T.tensorExtension X f t‖ : 𝕜) ≤ T F t := by
  have hle := hT.ae_le_of_ae_le (φ := Lp.ofRealLI 𝕜 p μ (Lp.normLp f)) (ψ := F) (by
    filter_upwards [Lp.coeFn_ofRealLI_normLp (𝕜 := 𝕜) f, hF] with s hs hs'
    rwa [hs])
  filter_upwards [ae_norm_tensorExtension_le_normLp hp hT.isPositiveOnLp_reRestrict
      hT.ae_norm_le_reRestrict f, coeFn_reRestrict (T := T) (Lp.normLp f), hle,
    ae_nonneg_ofRealLI_normLp hT f] with t ht hre hle hnonneg
  rw [hre] at ht
  refine le_trans ?_ hle
  rw [le_iff_re_im] at hnonneg ⊢
  rw [ofReal_re, ofReal_im, ← hnonneg.2, map_zero]
  exact ⟨ht, rfl⟩

/-- For $`p < \infty`, the extension of a positive operator has norm at most $`\|T\|`. -/
theorem IsPositiveOnLp.norm_tensorExtension_le (hp : p ≠ ∞) (hT : T.IsPositiveOnLp) :
    ‖T.tensorExtension X‖ ≤ ‖T‖ :=
  (norm_tensorExtension_le_of_ae_norm_le hp hT.isPositiveOnLp_reRestrict
    hT.ae_norm_le_reRestrict).trans norm_reRestrict_le

/-- *The extension is isometric.* For $`p < \infty` and a nonzero fibre, the extension of a positive
operator {lean}`T` has norm $`\|T\|`. -/
theorem IsPositiveOnLp.norm_tensorExtension [Nontrivial X] [CompleteSpace X] (hp : p ≠ ∞)
    (hT : T.IsPositiveOnLp) : ‖T.tensorExtension X‖ = ‖T‖ :=
  le_antisymm (hT.norm_tensorExtension_le hp)
    (hT.hasTensorExtension X hp).norm_le_norm_tensorExtension

end RCLike

end ContinuousLinearMap
