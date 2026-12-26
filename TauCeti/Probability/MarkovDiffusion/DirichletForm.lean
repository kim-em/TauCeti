/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.SemiboundedForm
public import TauCeti.Probability.MarkovDiffusion.DiffusionTriple
import TauCeti.MeasureTheory.Function.L2Space
import scripts.DocRoles

set_option doc.verso true

/-!
# The closed Dirichlet form of a diffusion triple

Let $`(E, \mu, \Gamma)` be a diffusion triple with test algebra $`A_0` and generator $`L`. The
Dirichlet form $`\mathcal{E}(f, g) = \int \Gamma(f, g)\, d\mu = -\int f\, Lg\, d\mu`
({name}`TauCeti.DiffusionTriple.dirichletForm`) is defined on $`A_0`. This file closes it in
$`L^2(\mu)`.

Sending a test function to its class in $`L^2(\mu)` ({forward}`TauCeti.DiffusionTriple.toL2`) has
dense range. Since $`L f` only depends on the almost everywhere class of $`f \in A_0`, the generator
descends to a densely defined operator {forward}`TauCeti.DiffusionTriple.testGenerator` on
$`L^2(\mu)` with domain the image of $`A_0`. By integration by parts, $`-L` is symmetric and
nonnegative there, with $`\langle -L f, g \rangle = \mathcal{E}(f, g)`. So the form $`\mathcal{E}`
is closable: its completion for the norm $`(\|f\|_2^2 + \mathcal{E}(f, f))^{1/2}` injects into
$`L^2(\mu)` ({name}`LinearPMap.friedrichsInclusion_injective`). The closure is the closed
semibounded form {forward}`TauCeti.DiffusionTriple.closedDirichletForm` on $`L^2(\mu)`, whose domain
is the domain $`\mathcal{D}(\mathcal{E})` of the Dirichlet form. It is the closure
{name}`LinearPMap.friedrichsClosedForm` of the form of the symmetric operator $`-L`, so its
properties below specialize the general ones of closures of forms of symmetric operators bounded
below.

## Main definitions

* {forward}`TauCeti.DiffusionTriple.toL2`: the class in $`L^2(\mu)` of a test function.
* {forward}`TauCeti.DiffusionTriple.testGenerator`: the generator $`L` on the image of $`A_0` in
  $`L^2(\mu)`.
* {forward}`TauCeti.DiffusionTriple.closedDirichletForm`: the closure of the Dirichlet form, a
  closed semibounded form on $`L^2(\mu)`.

## Main statements

* {forward}`TauCeti.DiffusionTriple.isSymmetricBoundedBelow_neg_testGenerator`: $`-L` is a
  nonnegative symmetric operator on the image of $`A_0`.
* {forward}`TauCeti.DiffusionTriple.closedDirichletForm_form_toL2`: the closed form extends
  $`\mathcal{E}`.
* {forward}`TauCeti.DiffusionTriple.isClosed_closedDirichletForm`: it is closed, so
  $`\mathcal{D}(\mathcal{E})` with the norm $`(\|f\|_2^2 + \mathcal{E}(f, f))^{1/2}` is a Hilbert
  space.
* {forward}`TauCeti.DiffusionTriple.denseRange_toFormSpace_toL2`: $`A_0` is a form core.
* {forward}`TauCeti.DiffusionTriple.mem_domain_closedDirichletForm_iff`: $`\mathcal{D}(\mathcal{E})`
  consists of the $`L^2(\mu)` limits of sequences in $`A_0` that are Cauchy for $`\mathcal{E}`.
* {forward}`TauCeti.DiffusionTriple.tendsto_dirichletForm_closedDirichletForm_form`: along such
  sequences, the closed form is the limit of $`\mathcal{E}`.

## References

* D. Bakry, I. Gentil and M. Ledoux, _Analysis and Geometry of Markov Diffusion Operators_,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: Definition 3.1.8 and §3.1.4.
* M. Fukushima, Y. Oshima and M. Takeda, _Dirichlet Forms and Symmetric Markov Processes_,
  2nd ed., de Gruyter, 2011: §1.1 (closable forms).
-/

public section

noncomputable section

open MeasureTheory Filter LinearPMap
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E}

/-! ### Test functions in $`L^2(\mu)` -/

variable (T) in
/-- The class in $`L^2(\mu)` of a test function. -/
def toL2 : T.A₀ →ₗ[ℝ] Lp ℝ 2 T.μ where
  toFun f := (memLp_two_of_mem f.property).toLp f
  map_add' f g := MemLp.toLp_add (memLp_two_of_mem f.property) (memLp_two_of_mem g.property)
  map_smul' c f := MemLp.toLp_const_smul c (memLp_two_of_mem f.property)

/-- {name}`TauCeti.DiffusionTriple.toL2` applied to {lean}`f` is the class of {lean}`f` given by
{name}`MemLp.toLp`. -/
theorem toL2_apply (f : T.A₀) : T.toL2 f = (memLp_two_of_mem f.property).toLp f :=
  (rfl)

/-- The class of a test function is almost everywhere equal to it. -/
theorem coeFn_toL2 (f : T.A₀) : T.toL2 f =ᵐ[T.μ] f :=
  (memLp_two_of_mem f.property).coeFn_toLp

/-- The $`L^2(\mu)` inner product with the class of a test function {lean}`g` is integration against
{lean}`g`. -/
theorem inner_toL2_right (u : Lp ℝ 2 T.μ) (g : T.A₀) :
    ⟪u, T.toL2 g⟫_ℝ = ∫ x, u x * (g : E → ℝ) x ∂T.μ := by
  rw [toL2_apply, L2.inner_toLp]
  simp [mul_comm]

/-- The classes of test functions are dense in $`L^2(\mu)`. -/
theorem denseRange_toL2 : DenseRange T.toL2 := by
  refine Metric.denseRange_iff.2 fun u r hr ↦ ?_
  obtain ⟨f, hf, hfu⟩ := T.exists_mem_eLpNorm_sub_le 2 one_le_two ENNReal.ofNat_ne_top u
    (Lp.memLp u) (ENNReal.ofReal (r / 2)) (by simp [half_pos hr])
  refine ⟨⟨f, hf⟩, ?_⟩
  rw [Lp.dist_def, eLpNorm_congr_ae (EventuallyEq.rfl.sub (coeFn_toL2 ⟨f, hf⟩))]
  exact (ENNReal.toReal_le_of_le_ofReal (half_pos hr).le hfu).trans_lt (half_lt_self hr)

/-! ### The generator on test functions -/

variable (T) in
/-- The class in $`L^2(\mu)` of $`L f`, for a test function $`f`. -/
private def generatorToL2 : T.A₀ →ₗ[ℝ] Lp ℝ 2 T.μ where
  toFun f := (memLp_two_of_mem (T.L_mem f f.property)).toLp (T.L f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (L_add f.property g.property)
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (L_smul c f.property)

private theorem ker_toL2_le : LinearMap.ker T.toL2 ≤ LinearMap.ker (generatorToL2 T) := by
  intro f hf
  rw [LinearMap.mem_ker, Lp.eq_zero_iff_ae_eq_zero] at hf ⊢
  have hf0 : (f : E → ℝ) =ᵐ[T.μ] 0 := (coeFn_toL2 f).symm.trans hf
  exact (memLp_two_of_mem (T.L_mem f f.property)).coeFn_toLp.trans
    ((L_congr_ae f.property (zero_mem _) hf0).trans L_zero)

variable (T) in
/-- The generator {name}`L` as a densely defined operator on $`L^2(\mu)`, with domain the classes of
test functions. It is well defined because $`L f` depends only on the almost everywhere class of
$`f` ({name}`TauCeti.DiffusionTriple.L_congr_ae`). -/
def testGenerator : Lp ℝ 2 T.μ →ₗ.[ℝ] Lp ℝ 2 T.μ where
  domain := LinearMap.range T.toL2
  toFun := (LinearMap.ker T.toL2).liftQ (generatorToL2 T) ker_toL2_le ∘ₗ
    T.toL2.quotKerEquivRange.symm.toLinearMap

/-- The domain of {name}`TauCeti.DiffusionTriple.testGenerator` is the image of {name}`A₀` in
$`L^2(\mu)`. -/
theorem domain_testGenerator : T.testGenerator.domain = LinearMap.range T.toL2 :=
  (rfl)

/-- The class of a test function lies in the domain of the generator on test functions. -/
theorem toL2_mem_domain_testGenerator (f : T.A₀) : T.toL2 f ∈ T.testGenerator.domain :=
  LinearMap.mem_range_self _ f

/-- Every vector of the domain of {lean}`T.testGenerator` is the class of a test function. -/
theorem exists_eq_toL2 (x : T.testGenerator.domain) :
    ∃ f : T.A₀, x = ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ := by
  obtain ⟨f, hf⟩ := x.property
  exact ⟨f, Subtype.ext hf.symm⟩

/-- The generator on the class of a test function {lean}`f` is the class of $`L f`. -/
@[simp]
theorem testGenerator_toL2 (f : T.A₀) :
    T.testGenerator ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ =
      (memLp_two_of_mem (T.L_mem f f.property)).toLp (T.L f) := by
  have h := LinearMap.quotKerEquivRange_symm_apply_image T.toL2 f (LinearMap.mem_range_self _ f)
  simp only [testGenerator, LinearPMap.mk_apply, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, Function.comp_apply]
  exact (congrArg _ h).trans (Submodule.liftQ_apply _ _ _)

/-- The domain of the generator on test functions is dense in $`L^2(\mu)`. -/
theorem dense_domain_testGenerator : Dense (T.testGenerator.domain : Set (Lp ℝ 2 T.μ)) := by
  rw [domain_testGenerator, LinearMap.coe_range]
  exact denseRange_toL2

/-- Integration by parts in $`L^2(\mu)`: $`\langle -L f, g \rangle = \mathcal{E}(f, g)` for test
functions {lean}`f` and {lean}`g`. -/
theorem inner_neg_testGenerator_toL2 (f g : T.A₀) :
    ⟪(-T.testGenerator) ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩, T.toL2 g⟫_ℝ =
      T.dirichletForm f g := by
  rw [LinearPMap.neg_apply, inner_neg_left, testGenerator_toL2, inner_toL2_right,
    dirichletForm_apply, neg_eq_iff_eq_neg, ← T.integral_mul_L f f.property g g.property]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_of_mem (T.L_mem f f.property)).coeFn_toLp] with x hx
  rw [hx, mul_comm]

variable (T) in
/-- $`-L` is a nonnegative symmetric operator on the classes of test functions. -/
theorem isSymmetricBoundedBelow_neg_testGenerator :
    (-T.testGenerator).IsSymmetricBoundedBelow 0 where
  isFormalAdjoint := by
    intro x y
    obtain ⟨f, rfl⟩ := exists_eq_toL2 x
    obtain ⟨g, rfl⟩ := exists_eq_toL2 y
    have h := inner_neg_testGenerator_toL2 g f
    rw [real_inner_comm] at h
    exact (inner_neg_testGenerator_toL2 f g).trans ((T.isSymm_dirichletForm.eq f g).trans h.symm)
  mul_norm_sq_le_re_inner := by
    intro x
    obtain ⟨f, rfl⟩ := exists_eq_toL2 x
    rw [zero_mul, RCLike.re_to_real, inner_neg_testGenerator_toL2]
    exact T.isNonneg_dirichletForm.nonneg f

/-! ### The closed Dirichlet form -/

variable (T) in
/-- The *closed Dirichlet form* of a diffusion triple: the closure in $`L^2(\mu)` of the Dirichlet
form $`\mathcal{E}(f, g) = \int \Gamma(f, g)\, d\mu` on test functions, that is the closure
{name}`LinearPMap.friedrichsClosedForm` of the form of $`-L`. Its domain is the domain
$`\mathcal{D}(\mathcal{E})` of the Dirichlet form, the vectors of $`L^2(\mu)` approximated in
$`L^2(\mu)` by sequences of test functions that are Cauchy for $`\mathcal{E}`
({forward}`TauCeti.DiffusionTriple.mem_domain_closedDirichletForm_iff`), and its values are the
limits of $`\mathcal{E}` along such sequences
({forward}`TauCeti.DiffusionTriple.tendsto_dirichletForm_closedDirichletForm_form`). -/
def closedDirichletForm : SemiboundedForm ℝ (Lp ℝ 2 T.μ) :=
  friedrichsClosedForm T.isSymmetricBoundedBelow_neg_testGenerator

variable (T) in
/-- The closed Dirichlet form is the closure {name}`LinearPMap.friedrichsClosedForm` of the form of
$`-L`. -/
theorem closedDirichletForm_def :
    T.closedDirichletForm = friedrichsClosedForm T.isSymmetricBoundedBelow_neg_testGenerator :=
  (rfl)

/-- The class of a test function lies in the domain $`\mathcal{D}(\mathcal{E})` of the closed
Dirichlet form. -/
theorem toL2_mem_domain_closedDirichletForm (f : T.A₀) :
    T.toL2 f ∈ T.closedDirichletForm.domain :=
  coe_mem_domain_friedrichsClosedForm T.isSymmetricBoundedBelow_neg_testGenerator
    ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩

/-- The closed Dirichlet form extends the Dirichlet form on test functions. -/
@[simp]
theorem closedDirichletForm_form_toL2 (f g : T.A₀) :
    T.closedDirichletForm.form ⟨T.toL2 f, toL2_mem_domain_closedDirichletForm f⟩
      ⟨T.toL2 g, toL2_mem_domain_closedDirichletForm g⟩ = T.dirichletForm f g :=
  (friedrichsClosedForm_form_coe T.isSymmetricBoundedBelow_neg_testGenerator
    ⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ ⟨T.toL2 g, toL2_mem_domain_testGenerator g⟩).trans
    (inner_neg_testGenerator_toL2 f g)

/-- The closed Dirichlet form is nonnegative. -/
theorem isLowerBound_closedDirichletForm : T.closedDirichletForm.IsLowerBound 0 :=
  isLowerBound_friedrichsClosedForm _

/-- The closed Dirichlet form is nonnegative: $`0 \le \mathcal{E}(u, u)` for
$`u \in \mathcal{D}(\mathcal{E})`. -/
theorem closedDirichletForm_form_self_nonneg (u : T.closedDirichletForm.domain) :
    0 ≤ T.closedDirichletForm.form u u := by
  simpa using T.closedDirichletForm.isLowerBound_iff.1 isLowerBound_closedDirichletForm u

/-- Every positive shift is admissible for the closed Dirichlet form. -/
theorem isAdmissibleShift_closedDirichletForm {α : ℝ} (hα : 0 < α) :
    T.closedDirichletForm.IsAdmissibleShift α :=
  isAdmissibleShift_friedrichsClosedForm _ (by simpa using hα)

/-- The domain $`\mathcal{D}(\mathcal{E})` of the closed Dirichlet form is dense in $`L^2(\mu)`. -/
theorem dense_domain_closedDirichletForm :
    Dense (T.closedDirichletForm.domain : Set (Lp ℝ 2 T.μ)) :=
  dense_domain_friedrichsClosedForm _ dense_domain_testGenerator

/-- *The Dirichlet form is closable, and its closure is closed*: $`\mathcal{D}(\mathcal{E})` is
complete for the form norm $`(\mathcal{E}(u, u) + \alpha \|u\|_2^2)^{1/2}` of every admissible shift
{lean}`α`. -/
theorem isClosed_closedDirichletForm : T.closedDirichletForm.IsClosed :=
  isClosed_friedrichsClosedForm _

/-- $`\mathcal{D}(\mathcal{E})` with the norm $`(\mathcal{E}(u, u) + \alpha \|u\|_2^2)^{1/2}` of an
admissible shift {lean}`α`, for instance $`\alpha = 1`, is a Hilbert space. -/
instance {α : ℝ} (hα : T.closedDirichletForm.IsAdmissibleShift α) :
    CompleteSpace (T.closedDirichletForm.FormSpace α hα) :=
  (T.closedDirichletForm.isClosed_iff_completeSpace hα).1 isClosed_closedDirichletForm

/-- *{name}`A₀` is a form core*: the classes of test functions are dense in
$`\mathcal{D}(\mathcal{E})` for the form norm of every admissible shift. -/
theorem denseRange_toFormSpace_toL2 {α : ℝ} (hα : T.closedDirichletForm.IsAdmissibleShift α) :
    DenseRange fun f : T.A₀ ↦
      T.closedDirichletForm.toFormSpace hα ⟨T.toL2 f, toL2_mem_domain_closedDirichletForm f⟩ := by
  have hα' :
      (friedrichsClosedForm T.isSymmetricBoundedBelow_neg_testGenerator).IsAdmissibleShift α :=
    closedDirichletForm_def T ▸ hα
  refine ((isFormCore_domain T.isSymmetricBoundedBelow_neg_testGenerator).dense_toFormSpace
    hα').mono ?_
  rintro _ ⟨x, -, rfl⟩
  obtain ⟨f, rfl⟩ := exists_eq_toL2 x
  exact ⟨f, rfl⟩

/-- The Cauchy defect of $`-L` on a difference of classes of test functions is
$`\mathcal{E}(f - g, f - g)`. -/
private theorem re_inner_neg_testGenerator_sub (f g : T.A₀) :
    RCLike.re ⟪(-T.testGenerator) (⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ -
        ⟨T.toL2 g, toL2_mem_domain_testGenerator g⟩),
      ((⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ - ⟨T.toL2 g, toL2_mem_domain_testGenerator g⟩ :
        (-T.testGenerator).domain) : Lp ℝ 2 T.μ)⟫_ℝ -
      0 * ‖((⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ -
        ⟨T.toL2 g, toL2_mem_domain_testGenerator g⟩ : (-T.testGenerator).domain) :
          Lp ℝ 2 T.μ)‖ ^ 2 =
      T.dirichletForm (f - g) (f - g) := by
  have h : (⟨T.toL2 f, toL2_mem_domain_testGenerator f⟩ -
      ⟨T.toL2 g, toL2_mem_domain_testGenerator g⟩ : (-T.testGenerator).domain) =
      ⟨T.toL2 (f - g), toL2_mem_domain_testGenerator (f - g)⟩ :=
    Subtype.ext (_root_.map_sub T.toL2 f g).symm
  rw [h, zero_mul, sub_zero, RCLike.re_to_real, inner_neg_testGenerator_toL2]

/-- *The domain of the closed Dirichlet form.* A vector {lean}`u` of $`L^2(\mu)` lies in
$`\mathcal{D}(\mathcal{E})` exactly when it is the $`L^2(\mu)` limit of a sequence of test functions
$`f_n` that is Cauchy for $`\mathcal{E}`: $`\mathcal{E}(f_n - f_m, f_n - f_m) \to 0` as
$`n, m \to \infty`. -/
theorem mem_domain_closedDirichletForm_iff {u : Lp ℝ 2 T.μ} :
    u ∈ T.closedDirichletForm.domain ↔
      ∃ f : ℕ → T.A₀, Tendsto (fun n ↦ T.toL2 (f n)) atTop (𝓝 u) ∧
        Tendsto (fun p : ℕ × ℕ ↦ T.dirichletForm (f p.1 - f p.2) (f p.1 - f p.2)) atTop (𝓝 0) := by
  refine (mem_domain_friedrichsClosedForm_iff _).trans ⟨?_, ?_⟩
  · rintro ⟨s, hsu, hs⟩
    choose f hf using fun n ↦ exists_eq_toL2 (s n)
    refine ⟨f, ?_, ?_⟩
    · simpa only [hf] using hsu
    · simpa only [hf, re_inner_neg_testGenerator_sub] using hs
  · rintro ⟨f, hfu, hf⟩
    exact ⟨fun n ↦ ⟨T.toL2 (f n), toL2_mem_domain_testGenerator (f n)⟩, hfu,
      by simpa only [re_inner_neg_testGenerator_sub] using hf⟩

/-- *The values of the closed Dirichlet form.* If test functions $`f_n` and $`g_n` converge in
$`L^2(\mu)` to {lean}`u` and {lean}`v` and are Cauchy for $`\mathcal{E}`, then
$`\mathcal{E}(f_n, g_n) \to \mathcal{E}(u, v)`. -/
theorem tendsto_dirichletForm_closedDirichletForm_form {f g : ℕ → T.A₀}
    {u v : T.closedDirichletForm.domain}
    (hfu : Tendsto (fun n ↦ T.toL2 (f n)) atTop (𝓝 u))
    (hf : Tendsto (fun p : ℕ × ℕ ↦ T.dirichletForm (f p.1 - f p.2) (f p.1 - f p.2)) atTop (𝓝 0))
    (hgv : Tendsto (fun n ↦ T.toL2 (g n)) atTop (𝓝 v))
    (hg : Tendsto (fun p : ℕ × ℕ ↦ T.dirichletForm (g p.1 - g p.2) (g p.1 - g p.2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ T.dirichletForm (f n) (g n)) atTop
      (𝓝 (T.closedDirichletForm.form u v)) :=
  (tendsto_inner_friedrichsClosedForm_form T.isSymmetricBoundedBelow_neg_testGenerator
    (s := fun n ↦ ⟨T.toL2 (f n), toL2_mem_domain_testGenerator (f n)⟩)
    (t := fun n ↦ ⟨T.toL2 (g n), toL2_mem_domain_testGenerator (g n)⟩) (x := u) (y := v) hfu
    (by simpa only [re_inner_neg_testGenerator_sub] using hf) hgv
    (by simpa only [re_inner_neg_testGenerator_sub] using hg)).congr
    fun n ↦ inner_neg_testGenerator_toL2 (f n) (g n)

end TauCeti.DiffusionTriple
