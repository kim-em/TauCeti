/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Semigroups.Generation.Form
public import TauCeti.Probability.MarkovDiffusion.DirichletForm
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.Variational.Form.Operator
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Generator.Symmetric
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# The generator and the semigroup of a diffusion triple

Let $`(E, \mu, \Gamma)` be a diffusion triple with test algebra $`A_0`, generator $`L` on $`A_0` and
closed Dirichlet form $`\mathcal{E}` on $`L^2(\mu)` with domain $`\mathcal{D}(\mathcal{E})`
({name}`TauCeti.DiffusionTriple.closedDirichletForm`). The closed form represents a nonnegative
self-adjoint operator $`\mathbf{E}` on $`L^2(\mu)`, with
$`\mathcal{E}(u, v) = \langle \mathbf{E} u, v \rangle` ({name}`TauCeti.SemiboundedForm.operator`; it
is the Friedrichs extension of $`-L` on $`A_0`). The *generator* of the triple is the nonpositive
self-adjoint operator $`L = -\mathbf{E}` on $`L^2(\mu)`
({forward}`TauCeti.DiffusionTriple.generator`). It extends $`L` on the classes of test functions,
and its graph is described by testing against $`A_0` only: $`u \in \mathcal{D}(L)` with $`L u = w`
exactly when $`u \in \mathcal{D}(\mathcal{E})` and $`\mathcal{E}(u, f) = -\langle w, f \rangle` for
every $`f \in A_0`.

Being dissipative ($`\langle L u, u \rangle = -\mathcal{E}(u, u) \le 0`) with $`1 - L` surjective,
$`L` is m-dissipative, so by the Lumer–Phillips theorem it generates a strongly continuous
contraction semigroup $`P_t = e^{tL}` on $`L^2(\mu)` ({forward}`TauCeti.DiffusionTriple.semigroup`),
the semigroup of the triple. It is also the exponential shift $`e^t S_t` of the semigroup $`S_t` of
the coercive form $`\mathcal{E} + \langle \cdot, \cdot \rangle` on $`\mathcal{D}(\mathcal{E})`, the
inner product of the form space. Since $`L` is symmetric, every $`P_t` is self-adjoint.

## Main definitions

* {forward}`TauCeti.DiffusionTriple.generator`: the generator $`L`, a self-adjoint operator on
  $`L^2(\mu)`.
* {forward}`TauCeti.DiffusionTriple.semigroup`: the contraction semigroup $`P_t = e^{tL}` on
  $`L^2(\mu)`.

## Main statements

* {forward}`TauCeti.DiffusionTriple.closedDirichletForm_form_eq_neg_inner_generator`:
  $`\mathcal{E}(u, v) = -\langle L u, v \rangle` for $`u \in \mathcal{D}(L)` and
  $`v \in \mathcal{D}(\mathcal{E})`.
* {forward}`TauCeti.DiffusionTriple.isSelfAdjoint_generator`,
  {forward}`TauCeti.DiffusionTriple.inner_generator_self_nonpos`: $`L` is self-adjoint and
  nonpositive.
* {forward}`TauCeti.DiffusionTriple.mem_graph_generator_iff`,
  {forward}`TauCeti.DiffusionTriple.mem_domain_generator_iff`: the graph and the domain of $`L`,
  tested against $`A_0`.
* {forward}`TauCeti.DiffusionTriple.testGenerator_le_generator`,
  {forward}`TauCeti.DiffusionTriple.generator_toL2`: $`L` extends the generator on test functions.
* {forward}`TauCeti.DiffusionTriple.semigroup_generator`: the generator of $`P_t` is $`L`, and
  {forward}`TauCeti.DiffusionTriple.eq_semigroup_iff_generator_eq`: $`P_t` is the only strongly
  continuous semigroup with generator $`L`.
* {forward}`TauCeti.DiffusionTriple.semigroup_eq_expShift_formSemigroup`: $`P_t` is the exponential
  shift $`e^t S_t` of the semigroup $`S_t = e^{-t(1 - L)}` of the coercive form
  $`\mathcal{E} + \langle \cdot, \cdot \rangle` on $`\mathcal{D}(\mathcal{E})`
  ({name}`IsCoercive.formSemigroup`).
* {forward}`TauCeti.DiffusionTriple.isSelfAdjoint_semigroup`: every $`P_t` is self-adjoint.

## References

* D. Bakry, I. Gentil and M. Ledoux, _Analysis and Geometry of Markov Diffusion Operators_,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2014: §1.4, §3.1.4.
* M. Fukushima, Y. Oshima and M. Takeda, _Dirichlet Forms and Symmetric Markov Processes_,
  2nd ed., de Gruyter, 2011: §1.3 (the generator and the semigroup of a closed form).
-/

public section

noncomputable section

open MeasureTheory LinearPMap TauCeti.Semigroups
open scoped InnerProductSpace NNReal

namespace TauCeti.DiffusionTriple

variable {E : Type*} [MeasurableSpace E] {T : DiffusionTriple E}

/-! ### The generator -/

variable (T) in
/-- The *generator* of a diffusion triple: the nonpositive self-adjoint operator $`L = -\mathbf{E}`
on $`L^2(\mu)`, where $`\mathbf{E}` is the operator represented by the closed Dirichlet form, so
that $`\mathcal{E}(u, v) = -\langle L u, v \rangle`
({forward}`TauCeti.DiffusionTriple.closedDirichletForm_form_eq_neg_inner_generator`). It extends the
generator {name}`L` on test functions
({forward}`TauCeti.DiffusionTriple.testGenerator_le_generator`). -/
def generator : Lp ℝ 2 T.μ →ₗ.[ℝ] Lp ℝ 2 T.μ :=
  -T.closedDirichletForm.operator dense_domain_closedDirichletForm

variable (T) in
/-- The generator is minus the operator represented by the closed Dirichlet form. -/
theorem generator_def :
    T.generator = -T.closedDirichletForm.operator dense_domain_closedDirichletForm :=
  (rfl)

/-- The domain $`\mathcal{D}(L)` of the generator lies in the domain $`\mathcal{D}(\mathcal{E})` of
the closed Dirichlet form. -/
theorem domain_generator_le : T.generator.domain ≤ T.closedDirichletForm.domain :=
  T.closedDirichletForm.domain_operator_le _

/-- *Integration by parts on the generator domain*: $`\mathcal{E}(u, v) = -\langle L u, v \rangle`
for $`u \in \mathcal{D}(L)` and $`v \in \mathcal{D}(\mathcal{E})`. -/
theorem closedDirichletForm_form_eq_neg_inner_generator (u : T.generator.domain)
    (v : T.closedDirichletForm.domain) :
    T.closedDirichletForm.form ⟨u, domain_generator_le u.property⟩ v =
      -⟪T.generator u, (v : Lp ℝ 2 T.μ)⟫_ℝ := by
  have h : T.generator u = -T.closedDirichletForm.operator dense_domain_closedDirichletForm u :=
    LinearPMap.neg_apply _ u
  rw [h, inner_neg_left, neg_neg]
  exact T.closedDirichletForm.form_eq_inner_operator _ u v

/-- The generator is nonpositive: $`\langle L u, u \rangle = -\mathcal{E}(u, u) \le 0`. -/
theorem inner_generator_self_nonpos (u : T.generator.domain) :
    ⟪T.generator u, (u : Lp ℝ 2 T.μ)⟫_ℝ ≤ 0 := by
  have h := T.closedDirichletForm_form_self_nonneg ⟨u, domain_generator_le u.property⟩
  rw [closedDirichletForm_form_eq_neg_inner_generator] at h
  exact neg_nonneg.1 h

/-- The generator is symmetric: $`\langle L u, v \rangle = \langle u, L v \rangle` on its domain. -/
theorem isFormalAdjoint_generator : T.generator.IsFormalAdjoint T.generator := by
  intro u v
  have h := T.closedDirichletForm.form_apply_eq_star ⟨u, domain_generator_le u.property⟩
    ⟨v, domain_generator_le v.property⟩
  rw [closedDirichletForm_form_eq_neg_inner_generator,
    closedDirichletForm_form_eq_neg_inner_generator, star_trivial] at h
  linarith [real_inner_comm (u : Lp ℝ 2 T.μ) (T.generator v)]

/-- $`1` lies in the resolvent set of the generator: $`1 - L = 1 + \mathbf{E}` is invertible. -/
private theorem one_mem_continuousResolventSet_generator :
    (1 : ℝ) ∈ T.generator.continuousResolventSet := by
  rw [generator_def, ← neg_neg (1 : ℝ), mem_continuousResolventSet_neg_iff]
  simpa using T.closedDirichletForm.neg_ofReal_mem_continuousResolventSet_operator
    (T.isAdmissibleShift_closedDirichletForm one_pos) dense_domain_closedDirichletForm
    isClosed_closedDirichletForm

variable (T) in
/-- The generator is self-adjoint. -/
theorem isSelfAdjoint_generator : IsSelfAdjoint T.generator :=
  T.isFormalAdjoint_generator.isSelfAdjoint_of_surjective_smul_sub (c := 1) (by simp)
    (smul_sub_bijective one_mem_continuousResolventSet_generator).surjective

variable (T) in
/-- The generator is m-dissipative: $`\langle L u, u \rangle \le 0` and $`1 - L` is surjective. -/
theorem isMDissipative_generator : IsMDissipative T.generator :=
  ((isDissipative_iff_real_inner_nonpos _).2 inner_generator_self_nonpos).isMDissipative one_pos
    (smul_sub_bijective one_mem_continuousResolventSet_generator).surjective

/-- *The graph of the generator, tested against {name}`A₀`.* $`u \in \mathcal{D}(L)` with $`L u = w`
exactly when $`u \in \mathcal{D}(\mathcal{E})` and $`\mathcal{E}(u, f) = -\langle w, f \rangle` for
every test function $`f`.
-/
theorem mem_graph_generator_iff {u w : Lp ℝ 2 T.μ} :
    (u, w) ∈ T.generator.graph ↔ ∃ hu : u ∈ T.closedDirichletForm.domain, ∀ f : T.A₀,
      T.closedDirichletForm.form ⟨u, hu⟩ ⟨T.toL2 f, toL2_mem_domain_closedDirichletForm f⟩ =
        -⟪w, T.toL2 f⟫_ℝ := by
  constructor
  · rw [mem_graph_iff]
    rintro ⟨y, rfl, rfl⟩
    exact ⟨domain_generator_le y.property, fun f ↦
      closedDirichletForm_form_eq_neg_inner_generator y _⟩
  · rintro ⟨hu, h⟩
    have hα := T.isAdmissibleShift_closedDirichletForm (α := 1) one_pos
    -- Both sides of `ℰ(u, v) = ⟪-w, v⟫` are continuous in `v` for the form norm, and they agree on
    -- the classes of test functions, which are dense for the form norm.
    have heq : (fun x ↦ T.closedDirichletForm.formCLM hα
          (T.closedDirichletForm.toFormSpace hα ⟨u, hu⟩) x) =
        fun x ↦ ⟪-w, T.closedDirichletForm.inclusion hα x⟫_ℝ :=
      (denseRange_toFormSpace_toL2 hα).equalizer (ContinuousLinearMap.continuous _)
        (continuous_const.inner (T.closedDirichletForm.inclusion hα).continuous) <|
        funext fun f ↦ by
          simp only [Function.comp_apply, SemiboundedForm.formCLM_toFormSpace,
            SemiboundedForm.inclusion_toFormSpace, inner_neg_left, h f]
    have hneg : (u, -w) ∈ (T.closedDirichletForm.operator dense_domain_closedDirichletForm).graph :=
      (T.closedDirichletForm.mem_graph_operator_iff _).2 ⟨⟨u, hu⟩, rfl, fun v ↦ by
        simpa only [SemiboundedForm.formCLM_toFormSpace, SemiboundedForm.inclusion_toFormSpace]
          using congrFun heq (T.closedDirichletForm.toFormSpace hα v)⟩
    rw [generator_def, neg_graph]
    exact Submodule.mem_map.2 ⟨(u, -w), hneg, by simp⟩

/-- *The domain of the generator, tested against {name}`A₀`.* $`u \in \mathcal{D}(L)` exactly when
$`u \in \mathcal{D}(\mathcal{E})` and $`f \mapsto \mathcal{E}(u, f)` is represented on test
functions by $`-\langle w, f \rangle` for some $`w \in L^2(\mu)`. -/
theorem mem_domain_generator_iff {u : Lp ℝ 2 T.μ} :
    u ∈ T.generator.domain ↔ ∃ hu : u ∈ T.closedDirichletForm.domain, ∃ w : Lp ℝ 2 T.μ,
      ∀ f : T.A₀, T.closedDirichletForm.form ⟨u, hu⟩
        ⟨T.toL2 f, toL2_mem_domain_closedDirichletForm f⟩ = -⟪w, T.toL2 f⟫_ℝ := by
  simp_rw [LinearPMap.mem_domain_iff, mem_graph_generator_iff]
  exact exists_comm

/-- *The generator extends the generator on test functions.* -/
theorem testGenerator_le_generator : T.testGenerator ≤ T.generator := by
  refine le_of_le_graph fun ⟨a, b⟩ hp ↦ ?_
  obtain ⟨x, rfl, rfl⟩ := (mem_graph_iff _).1 hp
  obtain ⟨f, rfl⟩ := exists_eq_toL2 x
  refine mem_graph_generator_iff.2 ⟨toL2_mem_domain_closedDirichletForm f, fun g ↦ ?_⟩
  rw [closedDirichletForm_form_toL2, ← inner_neg_testGenerator_toL2, LinearPMap.neg_apply,
    inner_neg_left]

/-- The class of a test function lies in the domain of the generator. -/
theorem toL2_mem_domain_generator (f : T.A₀) : T.toL2 f ∈ T.generator.domain :=
  testGenerator_le_generator.1 (toL2_mem_domain_testGenerator f)

/-- The generator on the class of a test function {lean}`f` is the class of {lean}`T.L f`. -/
@[simp]
theorem generator_toL2 (f : T.A₀) :
    T.generator ⟨T.toL2 f, toL2_mem_domain_generator f⟩ =
      (memLp_two_of_mem (T.L_mem f f.property)).toLp (T.L f) := by
  rw [← testGenerator_toL2]
  exact (testGenerator_le_generator.2 rfl).symm

/-- The domain of the generator is dense in $`L^2(\mu)`. -/
theorem dense_domain_generator : Dense (T.generator.domain : Set (Lp ℝ 2 T.μ)) :=
  dense_domain_testGenerator.mono testGenerator_le_generator.1

/-! ### The semigroup -/

variable (T) in
/-- The *semigroup* $`P_t = e^{tL}` of a diffusion triple: the strongly continuous contraction
semigroup on $`L^2(\mu)` generated by {name}`L`
({forward}`TauCeti.DiffusionTriple.semigroup_generator`), given by the Lumer–Phillips theorem. -/
def semigroup : ContractionSemigroup (Lp ℝ 2 T.μ) :=
  (T.isMDissipative_generator).yosidaLimitSemigroup dense_domain_generator

variable (T) in
/-- The generator of the semigroup $`P_t` is {name}`L`. -/
@[simp]
theorem semigroup_generator : T.semigroup.toStronglyContinuousSemigroup.generator = T.generator :=
  (T.isMDissipative_generator).yosidaLimitSemigroup_generator dense_domain_generator

/-- $`P_t` is the only strongly continuous semigroup on $`L^2(\mu)` whose generator is {name}`L`. -/
theorem eq_semigroup_iff_generator_eq {S : StronglyContinuousSemigroup (Lp ℝ 2 T.μ)} :
    S = T.semigroup.toStronglyContinuousSemigroup ↔ S.generator = T.generator := by
  rw [← semigroup_generator]
  exact StronglyContinuousSemigroup.generator_injective.eq_iff.symm

/-- *$`P_t` is the shifted semigroup of the form $`\mathcal{E} + \langle \cdot, \cdot \rangle`.* The
inner product of the form space $`\mathcal{D}(\mathcal{E})` is the coercive form
$`\mathcal{E}(u, v) + \langle u, v \rangle`, whose semigroup along the inclusion
$`\mathcal{D}(\mathcal{E}) \to L^2(\mu)` ({name}`IsCoercive.formSemigroup`) is $`e^{-t} P_t`; so
$`P_t` is its exponential shift by $`-1`. -/
theorem semigroup_eq_expShift_formSemigroup :
    T.semigroup.toStronglyContinuousSemigroup =
      ((TauCeti.isCoercive_innerSL (V := T.closedDirichletForm.FormSpace 1
          (T.isAdmissibleShift_closedDirichletForm one_pos))).formSemigroup
        (T.closedDirichletForm.denseRange_inclusion _
          dense_domain_closedDirichletForm)).toStronglyContinuousSemigroup.expShift (-1) := by
  set hα := T.isAdmissibleShift_closedDirichletForm (α := 1) one_pos
  set hB := TauCeti.isCoercive_innerSL (V := T.closedDirichletForm.FormSpace 1 hα)
  set hJ := T.closedDirichletForm.denseRange_inclusion hα dense_domain_closedDirichletForm
  set e := T.closedDirichletForm.toFormSpace hα
  -- `ℰ`, read as a real bilinear form on the form space. `formCLM` is sesquilinear (`→L⋆[ℝ]`),
  -- so the simp lemma `formCLM_toFormSpace` does not match it at the type `→L[ℝ]` used here.
  have hQ : ∀ u v, (T.closedDirichletForm.formCLM hα : _ →L[ℝ] _ →L[ℝ] ℝ) (e u) (e v) =
      T.closedDirichletForm.form u v :=
    SemiboundedForm.formCLM_toFormSpace _ hα
  -- The inner product of the form space is `ℰ` shifted by `⟪·, ·⟫`, so the operator `𝐄`
  -- represented by `ℰ` is the form operator `-𝒜 - 1` of this coercive form.
  have hBQ : ∀ u v, innerSL ℝ u v = (T.closedDirichletForm.formCLM hα : _ →L[ℝ] _ →L[ℝ] ℝ) u v +
      1 * ⟪T.closedDirichletForm.inclusion hα u, T.closedDirichletForm.inclusion hα v⟫_ℝ := by
    intro u v
    obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨v, rfl⟩ := e.surjective v
    simp [hQ, e, SemiboundedForm.shiftedInner_def]
  have hop : T.closedDirichletForm.operator dense_domain_closedDirichletForm =
      hB.formOperator (T.closedDirichletForm.inclusion hα) 1 :=
    hB.eq_formOperator_of_mem_graph_iff hJ hBQ fun ⟨x, h⟩ ↦ by
      rw [SemiboundedForm.mem_graph_operator_iff]
      refine e.toEquiv.exists_congr fun u ↦ and_congr ?_ (e.toEquiv.forall_congr fun v ↦ ?_) <;>
        simp only [hQ, e, LinearEquiv.coe_toEquiv, SemiboundedForm.inclusion_toFormSpace]
  -- So `L = -(-𝒜 - 1) = 𝒜 + 1`, the generator of the shifted semigroup `e^{t} S_t`.
  refine (eq_semigroup_iff_generator_eq.2 ?_).symm
  rw [StronglyContinuousSemigroup.generator_expShift,
    hB.formSemigroup_generator hJ, generator_def, hop, IsCoercive.formOperator_def]
  refine LinearPMap.ext (by simp only [LinearPMap.subScalar_domain, LinearPMap.neg_domain])
    fun x hx hx' ↦ ?_
  simp only [LinearPMap.neg_apply, LinearPMap.subScalar_apply]
  module

variable (T) in
/-- *The semigroup is symmetric*: every $`P_t` is a self-adjoint operator on $`L^2(\mu)`. -/
theorem isSelfAdjoint_semigroup (t : ℝ≥0) : IsSelfAdjoint (T.semigroup t) :=
  T.semigroup.isSelfAdjoint_iff_isFormalAdjoint_generator.2
    (by rw [semigroup_generator]; exact isFormalAdjoint_generator) t

end TauCeti.DiffusionTriple
