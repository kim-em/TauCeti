/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.DoubleDual
public import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
public import TauCeti.MeasureTheory.Integral.Pettis.Basic
public import TauCeti.MeasureTheory.Integral.Pettis.DunfordLp
import scripts.DocRoles

set_option doc.verso true

/-!
# Pettis integrals against essentially bounded multipliers

Let $`X` be a normed space over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` and let $`f : S \to X`
be weakly integrable ({name}`TauCeti.WeaklyIntegrable`): $`s \mapsto x'(f(s))` is integrable for
every $`x' \in X^*`. The closed graph theorem makes $`T_f : X^* \to L^1(\mu)`,
$`x' \mapsto [x' \circ f]`, a bounded operator ({name}`TauCeti.scalarEvalLp`). Every
$`g \in L^\infty(\mu)` defines the bounded integration functional $`h \mapsto \int g h` on
$`L^1(\mu)`, and its transpose under $`T_f` is the bidual functional

$`x' \mapsto \int g(s) \, x'(f(s)) \, d\mu(s)`,

recorded as the continuous linear map
{forward}`TauCeti.dunfordLinftyCLM` $`L^\infty(\mu) \to X^{**}`. This is the Dunford integration
operator {name}`TauCeti.dunfordLpCLM` at the exponents $`p = 1`, $`q = \infty`
({forward}`TauCeti.dunfordLinftyCLM_eq_dunfordLpCLM`). Its value at the class of $`c 𝟙_A` is $`c`
times the Dunford set integral of $`f` over $`A`
({forward}`TauCeti.dunfordLinftyCLM_toLp_indicator`). Only the integration map from $`L^\infty(\mu)`
to the dual of $`L^1(\mu)` is used, not its injectivity or surjectivity, so the measure is
arbitrary.

For complete $`X` this file proves the adjoint characterization of Pettis integrability
({forward}`TauCeti.pettisIntegrable_iff_range_dunfordLinftyCLM_subset`): $`f` is Pettis integrable
exactly when the whole range of {forward (full := TauCeti.dunfordLinftyCLM)}`dunfordLinftyCLM`
lies in the canonical image of $`X` in its bidual.

The resulting vectors depend linearly and boundedly on $`g`. For a Pettis integrable $`f` this gives
the Pettis integration operator {forward}`TauCeti.pettisLinftyCLM` $`L^\infty(\mu) \to X`, the
unique map with
$`x'(\operatorname{pettisLinftyCLM}(f, hf, g)) = \int g(s) \, x'(f(s)) \, d\mu(s)`, whose values
have the norms of the corresponding values of
{forward (full := TauCeti.dunfordLinftyCLM)}`dunfordLinftyCLM`. Pettis integrability is stable under
multiplication by an essentially bounded scalar function $`\varphi`
({forward}`TauCeti.PettisIntegrable.smul_of_top_right`), and the Pettis integral of
$`\varphi \cdot f` is the value of the Pettis integration operator at the class of $`\varphi`
({forward}`TauCeti.pettisLinftyCLM_toLp`). In particular its value at the class of $`𝟙_A` is the
Pettis integral of $`f` over $`A` ({forward}`TauCeti.pettisLinftyCLM_toLp_indicator`).

## Main declarations

* {forward}`TauCeti.dunfordLinftyCLM`: the bidual functionals
  $`x' \mapsto \int g \cdot (x' \circ f)`, $`g \in L^\infty(\mu)`;
  {forward}`TauCeti.dunfordLinftyCLM_eq_dunfordLpCLM` identifies them with
  {name}`TauCeti.dunfordLpCLM` at $`p = 1`.
* {forward}`TauCeti.pettisIntegrable_iff_range_dunfordLinftyCLM_subset`: a weakly integrable $`f` is
  Pettis integrable exactly when these functionals lie in the canonical image of $`X`.
* {forward}`TauCeti.pettisLinftyCLM`: the Pettis integration operator $`g \mapsto (P)\int g \cdot f`
  from $`L^\infty(\mu)` to $`X`, with {forward}`TauCeti.strongDual_apply_pettisLinftyCLM`,
  {forward}`TauCeti.norm_pettisLinftyCLM_apply` and {forward}`TauCeti.norm_pettisLinftyCLM_le`.
* {forward}`TauCeti.PettisIntegrable.smul_of_top_right` and {forward}`TauCeti.pettisLinftyCLM_toLp`:
  Pettis integrability is stable under multiplication by essentially bounded scalar functions, and
  the Pettis integral of the product is computed by the Pettis integration operator.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, _Analysis in Banach Spaces_, Vol. I,
  Springer, 2016, Definition 1.2.35 and Proposition 1.2.36.
-/

public section

noncomputable section

open MeasureTheory NormedSpace Set
open scoped ENNReal

namespace TauCeti

variable {S 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {mS : MeasurableSpace S} {μ : Measure S} {f : S → X}

/-- The bidual functionals $`x' \mapsto \int g(s) \, x'(f(s)) \, d\mu(s)`, for
$`g \in L^\infty(\mu)`, of a function {lean}`f` with integrable scalar tests. The functional of $`g`
is the transpose of the scalar-evaluation operator $`x' \mapsto [x' \circ f]` into $`L^1(\mu)`,
applied to the integration functional $`h \mapsto \int g h` of $`g`. This is
{name}`TauCeti.dunfordLpCLM` at $`p = 1`, $`q = \infty`, with the scalar-test hypothesis stated as
weak integrability. -/
def dunfordLinftyCLM (f : S → X) (hf : WeaklyIntegrable 𝕜 f μ) :
    Lp 𝕜 ∞ μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
  dunfordLpCLM f fun x' ↦ memLp_one_iff_integrable.2 (hf.integrable_apply x')

section Dunford

variable {hf : WeaklyIntegrable 𝕜 f μ}

/-- The bidual functionals of $`g \in L^\infty(\mu)` are those of the Dunford integration operator
{name}`TauCeti.dunfordLpCLM` at the exponents $`p = 1`, $`q = \infty`. -/
theorem dunfordLinftyCLM_eq_dunfordLpCLM :
    dunfordLinftyCLM f hf =
      dunfordLpCLM f fun x' ↦ memLp_one_iff_integrable.2 (hf.integrable_apply x') := by
  rw [dunfordLinftyCLM]

/-- The functional of $`g \in L^\infty(\mu)` is $`x' \mapsto \int g(s) \, x'(f(s)) \, d\mu(s)`. -/
@[simp]
theorem dunfordLinftyCLM_apply (g : Lp 𝕜 ∞ μ) (x' : StrongDual 𝕜 X) :
    dunfordLinftyCLM f hf g x' = ∫ s, g s * x' (f s) ∂μ := by
  rw [dunfordLinftyCLM_eq_dunfordLpCLM, dunfordLpCLM_apply]

/-- The functional of the class of an essentially bounded {lean}`g` is
$`x' \mapsto \int g \cdot (x' \circ f)`, computed with {lean}`g` itself. -/
theorem dunfordLinftyCLM_toLp {g : S → 𝕜} (hg : MemLp g ∞ μ) (x' : StrongDual 𝕜 X) :
    dunfordLinftyCLM f hf (hg.toLp g) x' = ∫ s, g s * x' (f s) ∂μ := by
  rw [dunfordLinftyCLM_eq_dunfordLpCLM, dunfordLpCLM_toLp]

/-- The functional of the class of $`c 𝟙_A` is {lean}`c` times the Dunford set integral over
{lean}`A`. -/
theorem dunfordLinftyCLM_toLp_indicator {A : Set S} (hA : NullMeasurableSet A μ) (c : 𝕜) :
    dunfordLinftyCLM f hf (((memLp_top_const c).indicator hA).toLp _) =
      c • dunfordSetIntegral f hf A :=
  ContinuousLinearMap.ext fun x' ↦ by
    rw [dunfordLinftyCLM_toLp, smul_apply, dunfordSetIntegral_apply, smul_eq_mul]
    simp_rw [← indicator_mul_left _ _ fun s ↦ x' (f s), integral_indicator₀ hA, integral_const_mul]

/-- Hölder's inequality for the bidual functionals: the functional of {lean}`g` has norm at most
$`\|T_f\| \|g\|_{\infty}`, where $`T_f` is the scalar-evaluation operator $`x' \mapsto [x' \circ f]`
into $`L^1(\mu)`. -/
theorem norm_dunfordLinftyCLM_apply_le (g : Lp 𝕜 ∞ μ) :
    ‖dunfordLinftyCLM f hf g‖ ≤
      ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X))
          fun x' ↦ memLp_one_iff_integrable.2 (hf.integrable_apply x')‖ * ‖g‖ := by
  rw [dunfordLinftyCLM_eq_dunfordLpCLM]
  exact norm_dunfordLpCLM_apply_le f _ g

/-- If {lean}`f` is Pettis integrable, the functional of every $`g \in L^\infty(\mu)` is represented
by a vector of {lean}`X`. -/
private theorem dunfordLinftyCLM_mem_range [CompleteSpace X] (hP : PettisIntegrable 𝕜 f μ)
    (g : Lp 𝕜 ∞ μ) : dunfordLinftyCLM f hf g ∈ range (inclusionInDoubleDual 𝕜 X) := by
  -- these functionals form a closed set containing those of the simple functions, which are
  -- dense in `L∞(μ)`; closedness holds because the canonical image of the Banach space `X` is
  -- closed in the bidual
  -- the functional of the class of a simple function `φ` is `x' ↦ ∫ φ * x' ∘ f`
  have hD (φ : SimpleFunc S 𝕜) (x' : StrongDual 𝕜 X) :
      dunfordLinftyCLM f hf (SimpleFunc.toLpTop μ 𝕜 φ) x' = ∫ s, φ s * x' (f s) ∂μ := by
    rw [← dunfordLinftyCLM_toLp (φ.memLp_top μ), Lp.ext ((SimpleFunc.coeFn_toLpTop (μ := μ)
      (𝕜 := 𝕜) φ).trans (φ.memLp_top μ).coeFn_toLp.symm)]
  refine (SimpleFunc.denseRange_toLpTop (μ := μ) (𝕜 := 𝕜) (E := 𝕜)).induction_on g
    ((isClosed_range_inclusionInDoubleDual 𝕜 X).preimage (dunfordLinftyCLM f hf).continuous)
    fun φ ↦ ?_
  induction φ using SimpleFunc.induction with
  | @const c A hA =>
    obtain ⟨x, hx⟩ := hP.exists_strongDual_apply_eq_setIntegral hA
    refine ⟨c • x, ContinuousLinearMap.ext fun x' ↦ ?_⟩
    rw [dual_def, map_smul, hx, smul_eq_mul, hD]
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      FunLike.coe_zero, Set.piecewise_eq_indicator]
    simp_rw [← indicator_mul_left _ _ fun s ↦ x' (f s), Function.const_apply,
      integral_indicator hA, integral_const_mul]
  | add _ hφ hψ =>
    obtain ⟨x, hx⟩ := hφ
    obtain ⟨y, hy⟩ := hψ
    exact ⟨x + y, by rw [map_add, map_add, map_add, hx, hy]⟩

/-- If {lean}`f` is Pettis integrable, the values of the Dunford integration operator
{name}`TauCeti.dunfordLpCLM` at $`p = 1`, $`q = \infty` are represented by vectors of {lean}`X`. -/
private theorem dunfordLpCLM_one_mem_range [CompleteSpace X] (hP : PettisIntegrable 𝕜 f μ)
    (g : Lp 𝕜 ∞ μ) :
    dunfordLpCLM f (fun x' ↦ memLp_one_iff_integrable.2 (hP.weaklyIntegrable.integrable_apply x'))
      g ∈ range (inclusionInDoubleDual 𝕜 X) := by
  rw [← dunfordLinftyCLM_eq_dunfordLpCLM (hf := hP.weaklyIntegrable)]
  exact dunfordLinftyCLM_mem_range hP g

end Dunford

/-- *Adjoint characterization of Pettis integrability.* A weakly integrable function {lean}`f` with
values in a Banach space {lean}`X` is Pettis integrable exactly when every bidual functional
$`x' \mapsto \int g(s) \, x'(f(s)) \, d\mu(s)`, $`g \in L^\infty(\mu)`, lies in the canonical image
of {lean}`X`. -/
theorem pettisIntegrable_iff_range_dunfordLinftyCLM_subset [CompleteSpace X]
    (hf : WeaklyIntegrable 𝕜 f μ) :
    PettisIntegrable 𝕜 f μ ↔ range (dunfordLinftyCLM f hf) ⊆ range (inclusionInDoubleDual 𝕜 X) := by
  refine ⟨fun hP ↦ range_subset_iff.2 (dunfordLinftyCLM_mem_range hP), fun h ↦ ?_⟩
  refine pettisIntegrable_iff_forall_dunfordSetIntegral_mem_range.2 ⟨hf, fun A hA ↦ ?_⟩
  simpa [dunfordLinftyCLM_toLp_indicator hA.nullMeasurableSet] using
    h (mem_range_self (((memLp_top_const (1 : 𝕜)).indicator hA.nullMeasurableSet).toLp _))

section Pettis

variable [CompleteSpace X] {hf : PettisIntegrable 𝕜 f μ}

variable (f) in
/-- The Pettis integration operator $`g \mapsto (P)\int g \cdot f` from $`L^\infty(\mu)` to a Banach
space {lean}`X`, for a Pettis integrable function {lean}`f`. Its value at $`g` is the unique
$`x \in X` with $`x'(x) = \int g(s) \, x'(f(s)) \, d\mu(s)` for every $`x' \in X^*`
({forward}`TauCeti.pettisLinftyCLM_apply_eq_iff`). It is defined as the lift to {lean}`X` of the
Dunford integration operator {name}`TauCeti.dunfordLpCLM` at $`p = 1`, $`q = \infty`. -/
def pettisLinftyCLM (hf : PettisIntegrable 𝕜 f μ) : Lp 𝕜 ∞ μ →L[𝕜] X :=
  ContinuousLinearMap.liftDoubleDual
    (dunfordLpCLM f fun x' ↦ memLp_one_iff_integrable.2 (hf.weaklyIntegrable.integrable_apply x'))
    (dunfordLpCLM_one_mem_range hf)

/-- The canonical image of the Pettis integral $`(P)\int g \cdot f` in the bidual is the functional
$`x' \mapsto \int g \cdot (x' \circ f)`. -/
@[simp]
theorem inclusionInDoubleDual_pettisLinftyCLM (g : Lp 𝕜 ∞ μ) :
    inclusionInDoubleDual 𝕜 X (pettisLinftyCLM f hf g) =
      dunfordLinftyCLM f hf.weaklyIntegrable g := by
  rw [pettisLinftyCLM, dunfordLinftyCLM_eq_dunfordLpCLM]
  exact ContinuousLinearMap.inclusionInDoubleDual_liftDoubleDual _ _ g

/-- The scalar tests of the Pettis integral $`(P)\int g \cdot f` are the integrals of {lean}`g`
against the scalar tests of {lean}`f`. -/
@[simp]
theorem strongDual_apply_pettisLinftyCLM (g : Lp 𝕜 ∞ μ) (x' : StrongDual 𝕜 X) :
    x' (pettisLinftyCLM f hf g) = ∫ s, g s * x' (f s) ∂μ := by
  rw [pettisLinftyCLM]
  exact strongDual_apply_liftDoubleDual_dunfordLpCLM g x'

/-- The Pettis integral $`(P)\int g \cdot f` is the unique vector whose scalar tests are the
integrals of {lean}`g` against the scalar tests of {lean}`f`. -/
theorem pettisLinftyCLM_apply_eq_iff (g : Lp 𝕜 ∞ μ) (x : X) :
    pettisLinftyCLM f hf g = x ↔ ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, g s * x' (f s) ∂μ := by
  rw [pettisLinftyCLM]
  exact liftDoubleDual_dunfordLpCLM_apply_eq_iff g x

/-- The Pettis integral $`(P)\int g \cdot f` has the norm of the functional
$`x' \mapsto \int g \cdot (x' \circ f)`, since the canonical embedding of {lean}`X` into its bidual
is isometric. -/
theorem norm_pettisLinftyCLM_apply (g : Lp 𝕜 ∞ μ) :
    ‖pettisLinftyCLM f hf g‖ = ‖dunfordLinftyCLM f hf.weaklyIntegrable g‖ := by
  rw [pettisLinftyCLM, dunfordLinftyCLM_eq_dunfordLpCLM]
  exact ContinuousLinearMap.norm_liftDoubleDual_apply _ _ g

/-- The Pettis integration operator is bounded by the norm of the scalar-evaluation operator
$`x' \mapsto [x' \circ f]` into $`L^1(\mu)`. -/
theorem norm_pettisLinftyCLM_le :
    ‖pettisLinftyCLM f hf‖ ≤
      ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X))
          fun x' ↦ memLp_one_iff_integrable.2 (hf.weaklyIntegrable.integrable_apply x')‖ := by
  rw [pettisLinftyCLM]
  exact norm_liftDoubleDual_dunfordLpCLM_le

/-- *Pettis integrability is stable under bounded multipliers.* The product $`\varphi \cdot f` of a
Pettis integrable function {lean}`f` with values in a Banach space and an essentially bounded scalar
function {lean}`φ` is Pettis integrable. -/
theorem PettisIntegrable.smul_of_top_right (hf : PettisIntegrable 𝕜 f μ) {φ : S → 𝕜}
    (hφ : MemLp φ ∞ μ) : PettisIntegrable 𝕜 (φ • f) μ :=
  pettisIntegrable_smul_of_dunfordLpCLM_mem_range (dunfordLpCLM_one_mem_range hf) hφ

/-- The Pettis integral of $`\varphi \cdot f`, for an essentially bounded scalar function {lean}`φ`,
is the value of the Pettis integration operator of {lean}`f` at the class of {lean}`φ`. -/
theorem pettisLinftyCLM_toLp {φ : S → 𝕜} (hφ : MemLp φ ∞ μ) :
    pettisLinftyCLM f hf (hφ.toLp φ) = pettisIntegral 𝕜 μ (φ • f) := by
  rw [pettisLinftyCLM]
  exact liftDoubleDual_dunfordLpCLM_toLp hφ

/-- The value of the Pettis integration operator at the class of $`𝟙_A` is the Pettis integral of
{lean}`f` over the null-measurable set {lean}`A`. -/
theorem pettisLinftyCLM_toLp_indicator {A : Set S} (hA : NullMeasurableSet A μ) :
    pettisLinftyCLM f hf (((memLp_top_const (1 : 𝕜)).indicator hA).toLp _) =
      pettisIntegral 𝕜 (μ.restrict A) f := by
  rw [pettisLinftyCLM]
  exact (liftDoubleDual_dunfordLpCLM_toLp_indicator hA (memLp_top_const (1 : 𝕜))).trans
    (by simp only [← Pi.one_def, one_smul])

end Pettis

end TauCeti
