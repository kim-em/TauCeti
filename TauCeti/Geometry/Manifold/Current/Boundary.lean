/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.TestForm
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import TauCeti.Algebra.Homology.Embedding.DownNatDownInt
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalOperator
import TauCeti.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
import scripts.DocRoles

set_option doc.verso true

/-!
# The exterior derivative of test forms and the boundary of currents

Let $`M` be a smooth boundaryless manifold, Hausdorff and Lindelöf, modelled on a finite-dimensional
real space. The exterior derivative of differential forms ({name}`TauCeti.mextDeriv`) is local and
does not enlarge supports, so it acts on the test forms of $`M` ({name}`TauCeti.TestForm`):
{forward}`TauCeti.TestForm.extDerivCLM` sends a test $`k`-form to the test $`(k + 1)`-form whose
underlying differential form ({name}`TauCeti.TestForm.formEquiv`) is the exterior derivative of the
underlying form of the original one ({forward}`TauCeti.TestForm.formEquiv_extDerivCLM_apply`). It is
continuous for the test topologies, since every local operator on sections is
({name}`TauCeti.BundleTest.localOperatorCLM`), and it squares to zero
({forward}`TauCeti.TestForm.extDerivCLM_comp_extDerivCLM`).

The *boundary* of a $`(k + 1)`-current $`T` is the $`k`-current $`\partial T = T \circ d`
({forward}`TauCeti.Current.boundaryCLM`), with no additional sign. It is a continuous linear map for
the topologies of uniform convergence on compact sets of tests, it satisfies
$`\partial \circ \partial = 0` ({forward}`TauCeti.Current.boundaryCLM_comp_boundaryCLM`), and it is
local: a current vanishing on a set has boundary vanishing there
({forward}`TauCeti.Current.isVanishingOn_boundaryCLM`), so
$`\operatorname{supp} \partial T \subseteq \operatorname{supp} T`
({forward}`TauCeti.Current.dsupport_boundaryCLM_subset`). None of this needs an orientation or a
metric. The supports of $`0`, $`T + S`, $`-T` and $`a \cdot T` are controlled as for distributions
({forward}`TauCeti.Current.dsupport_zero`, {forward}`TauCeti.Current.dsupport_add_subset`,
{forward}`TauCeti.Current.dsupport_neg`, {forward}`TauCeti.Current.dsupport_smul_subset`,
{forward}`TauCeti.Current.dsupport_smul_of_ne_zero`).

The currents and their boundaries form a native $`\mathbb{N}`-indexed chain complex
({forward}`TauCeti.Current.chainComplex`): its differential out of degree zero vanishes, so a
$`0`-current has zero boundary ({forward}`TauCeti.Current.chainComplex_d_zero`), and
$`\partial \circ \partial = 0` holds in every degree, including on $`1`-currents
({name}`HomologicalComplex.d_comp_d`). Extended by zero in negative degrees, it is the
$`\mathbb{Z}`-indexed graded current complex ({forward}`TauCeti.Current.chainComplexInt`), whose
term in degree $`-1` is zero ({forward}`TauCeti.Current.isZero_chainComplexInt_X`).

In a chart the pointwise formula reads as the flat exterior derivative of the coordinate expression,
through {name}`TauCeti.mextDeriv_eq_extDeriv_inChartAt`; in degree zero it is the manifold
derivative of the underlying function
({forward}`TauCeti.TestForm.formEquiv_extDerivCLM_apply_finZero`).

For a smooth function $`\rho`, exterior multiplication by $`d\rho` acts on test forms
({forward}`TauCeti.TestForm.extDerivWedgeCLM`), and the Leibniz rule
$`d(\rho s) = d\rho \wedge s + \rho \, ds` holds
({forward}`TauCeti.TestForm.extDerivCLM_smulLeftCLM`). Its transpose is the interior product
$`T \llcorner d\rho : s \mapsto T(d\rho \wedge s)` of a current
({forward}`TauCeti.Current.extDerivWedgeDualCLM`), and the boundary of the product $`\rho T` of a
current with $`\rho` ({name}`TauCeti.BundleTest.smulLeftDualCLM`) is
$`\partial(\rho T) = \rho \partial T - T \llcorner d\rho`
({forward}`TauCeti.Current.boundaryCLM_smulLeftDualCLM`). A $`0`-current has zero boundary
({forward}`TauCeti.Current.chainComplex_d_zero`,
{forward}`TauCeti.Current.chainComplexInt_d_zero_neg_one`) and the term of degree $`-1` of the
$`\mathbb{Z}`-indexed complex is zero, so in degree zero the weighted identity holds trivially.

## Main definitions

* {forward}`TauCeti.TestForm.extDerivCLM`: the exterior derivative of test forms.
* {forward}`TauCeti.TestForm.extDerivWedgeCLM`: exterior multiplication of test forms by $`d\rho`.
* {forward}`TauCeti.Current.boundaryCLM`: the boundary of currents, $`\partial T = T \circ d`.
* {forward}`TauCeti.Current.extDerivWedgeDualCLM`: the interior product $`T \llcorner d\rho` of a
  current.
* {forward}`TauCeti.Current.chainComplex`: the chain complex of currents, with differential the
  boundary.
* {forward}`TauCeti.Current.chainComplexInt`: the chain complex of currents extended by zero in
  negative degrees.

## References

* G. de Rham, _Variétés différentiables_, Hermann, 1955, Chapter III (the boundary of a current
  on a manifold as the transpose of the exterior derivative).
* H. Federer, _Geometric Measure Theory_, Springer, 1969, §4.1.7 (the boundary
  $`\partial T = T \circ d`, the interior product $`T \llcorner \varphi` and the formula for the
  boundary of $`\rho T`).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff Topology CompactConvergenceCLM

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

namespace TestForm

/-! ### Local operators on smooth forms acting on test forms -/

omit [FiniteDimensional ℝ E] in
/-- A linear map of smooth forms, acting on the smooth sections of the bundles of forms. -/
private def sectionMap {l : ℕ} (P : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l) :
    Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ⟯ →ₗ[ℝ]
      Cₛ^∞⟮I; E [⋀^Fin l]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ⟯ where
  toFun s := SmoothBundleForm.toContMDiffSection (P (SmoothBundleForm.ofContMDiffSection s))
  map_add' s t := by
    rw [SmoothBundleForm.ofContMDiffSection_add, map_add,
      SmoothBundleForm.add_toContMDiffSection]
  map_smul' c s := by
    rw [SmoothBundleForm.ofContMDiffSection_smul, map_smul,
      SmoothBundleForm.smul_toContMDiffSection, RingHom.id_apply]

omit [FiniteDimensional ℝ E] in
private theorem sectionMap_apply {l : ℕ} (P : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l)
    (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ⟯) (x : M) :
    sectionMap P s x = (P (SmoothBundleForm.ofContMDiffSection s)).val x := by
  rw [sectionMap, LinearMap.coe_mk, AddHom.coe_mk, SmoothBundleForm.toContMDiffSection_apply]

variable [I.Boundaryless] [T2Space M] [LindelofSpace M]

/-- A local linear map of smooth forms, acting on test forms through
{name}`TauCeti.TestForm.formEquiv` as a continuous linear map. -/
private def smoothFormOperatorCLM {l : ℕ} (P : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l)
    (hP : ∀ (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ⟯)
      (x : M), (∀ᶠ y in 𝓝 x, s y = 0) → (P (SmoothBundleForm.ofContMDiffSection s)).val x = 0) :
    TestForm I M k →L[ℝ] TestForm I M l :=
  formEquiv.symm.toContinuousLinearMap ∘L
    BundleTest.localOperatorCLM (sectionMap P)
      (fun s x hs ↦ by rw [sectionMap_apply]; exact hP s x hs) ∘L
    formEquiv.toContinuousLinearMap

private theorem formEquiv_smoothFormOperatorCLM_apply {l : ℕ}
    (P : SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ l)
    (hP : ∀ (s : Cₛ^∞⟮I; E [⋀^Fin k]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ⟯)
      (x : M), (∀ᶠ y in 𝓝 x, s y = 0) → (P (SmoothBundleForm.ofContMDiffSection s)).val x = 0)
    (s : TestForm I M k) (x : M) :
    formEquiv (smoothFormOperatorCLM P hP s) x = (P (SmoothBundleForm.ofContMDiffSection
      ((BundleTest.ofCompactlySupported _ _ _).symm (formEquiv s)).val)).val x := by
  simp [smoothFormOperatorCLM, sectionMap_apply]

/-! ### The exterior derivative of test forms -/

/-- The *exterior derivative of test forms*, as a continuous linear map from test {lean}`k`-forms to
test $`(k + 1)`-forms. The underlying differential form of {name}`TauCeti.TestForm.extDerivCLM`
applied to $`s` is the exterior derivative of the underlying form of $`s`
({forward}`TauCeti.TestForm.formEquiv_extDerivCLM_apply`).
-/
def extDerivCLM : TestForm I M k →L[ℝ] TestForm I M (k + 1) :=
  smoothFormOperatorCLM (mextDerivₗ I k) fun s x hs ↦ by
    rw [mextDerivₗ_apply, SmoothBundleForm.coe_ofContMDiffSection,
      mextDeriv_congr_of_eventuallyEq (η := 0) hs, mextDeriv_zero, Pi.zero_apply]

/-- The differential form of the exterior derivative of a test form is the exterior derivative of
its differential form. -/
@[simp]
theorem formEquiv_extDerivCLM_apply (s : TestForm I M k) (x : M) :
    formEquiv (extDerivCLM s) x = mextDeriv (I := I) (F := ℝ) (⇑(formEquiv s)) x := by
  rw [extDerivCLM, formEquiv_smoothFormOperatorCLM_apply, mextDerivₗ_apply,
    SmoothBundleForm.coe_ofContMDiffSection]

/-- The differential form of the exterior derivative of a test form, as a function, is the exterior
derivative of its differential form. -/
theorem coe_formEquiv_extDerivCLM (s : TestForm I M k) :
    ⇑(formEquiv (extDerivCLM s)) = mextDeriv (I := I) (F := ℝ) (⇑(formEquiv s)) :=
  funext (formEquiv_extDerivCLM_apply s)

/-- In degree zero, the exterior derivative of a test $`0`-form is the manifold derivative of its
underlying function. -/
theorem formEquiv_extDerivCLM_apply_finZero (s : TestForm I M 0) (x : M)
    (v : TangentSpace I x) :
    formEquiv (extDerivCLM s) x ![v] = mvfderiv I (fun y ↦ formEquiv s y 0) x v := by
  have h := mextDeriv_ofFunction_apply (I := I) (fun y ↦ formEquiv s y 0) x v
  rw [← RoughForm.eq_ofFunction] at h
  rw [formEquiv_extDerivCLM_apply, h, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]

/-- *$`d \circ d = 0`* on test forms. -/
@[simp]
theorem extDerivCLM_extDerivCLM (s : TestForm I M k) :
    extDerivCLM (extDerivCLM s) = 0 := by
  apply formEquiv.injective
  ext x : 1
  have hs : IsSmoothBundleForm (I := I) (F := ℝ) (V := Trivial M ℝ) (k := k) 2
      ⇑(formEquiv s) :=
    (isSmoothBundleForm_def 2 _).2 ((formEquiv s).contMDiff.of_le (by simp))
  rw [formEquiv_extDerivCLM_apply, coe_formEquiv_extDerivCLM, mextDeriv_mextDeriv _ hs, map_zero,
    Pi.zero_apply, BundleTest.zero_apply]

/-- *$`d \circ d = 0`* on test forms, as an identity of continuous linear maps. -/
@[simp]
theorem extDerivCLM_comp_extDerivCLM :
    (extDerivCLM ∘L extDerivCLM : TestForm I M k →L[ℝ] TestForm I M (k + 2)) = 0 := by
  ext s : 1
  exact extDerivCLM_extDerivCLM s

/-- The exterior derivative of a test form vanishes at every point near which the test form
vanishes. -/
theorem extDerivCLM_apply_eq_zero_of_eventually_eq_zero {s : TestForm I M k} {x : M}
    (hs : ∀ᶠ y in 𝓝 x, s y = 0) : extDerivCLM s x = 0 := by
  rw [← formEquiv_apply_eq_zero_iff, formEquiv_extDerivCLM_apply,
    mextDeriv_congr_of_eventuallyEq (η := 0) (hs.mono fun _ hy ↦ formEquiv_apply_eq_zero_iff.2 hy),
    mextDeriv_zero, Pi.zero_apply]

/-- The exterior derivative of the test zero-form of {lean}`χ` vanishes where {lean}`χ` is locally
constant. -/
theorem extDerivCLM_ofFunction_apply_eq_zero {χ : C^∞⟮I, M; ℝ⟯} (hχ : HasCompactSupport χ)
    {x : M} {r : ℝ} (h : ⇑χ =ᶠ[𝓝 x] fun _ ↦ r) : extDerivCLM (ofFunction χ hχ) x = 0 := by
  rw [← formEquiv_apply_eq_zero_iff, formEquiv_extDerivCLM_apply, coe_formEquiv_ofFunction]
  exact mextDeriv_ofFunction_eq_zero_of_eventuallyEq_const h

/-- The exterior derivative does not enlarge the support of a test form. -/
theorem tsupport_extDerivCLM_subset (s : TestForm I M k) :
    closure {x | extDerivCLM s x ≠ 0} ⊆ closure {x | s x ≠ 0} := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  by_contra h
  refine hx (extDerivCLM_apply_eq_zero_of_eventually_eq_zero ?_)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
  by_contra h'
  exact hy (subset_closure h')

/-- On a manifold of dimension at most {lean}`k`, the exterior derivative of every test
{lean}`k`-form vanishes, since there are no nonzero $`(k + 1)`-forms. -/
theorem extDerivCLM_eq_zero_of_finrank_le (h : Module.finrank ℝ E ≤ k) :
    (extDerivCLM : TestForm I M k →L[ℝ] TestForm I M (k + 1)) = 0 := by
  ext s : 1
  apply formEquiv.injective
  ext x : 1
  rw [formEquiv_extDerivCLM_apply, mextDeriv_eq_zero_of_finrank_le h,
    _root_.zero_apply, map_zero, Pi.zero_apply, BundleTest.zero_apply]

/-! ### Smooth multipliers and the Leibniz rule -/

/-- *Exterior multiplication by $`d\rho`* on test forms, for a smooth function {lean}`ρ`, as a
continuous linear map from test {lean}`k`-forms to test $`(k + 1)`-forms: the underlying
differential form of {name}`TauCeti.TestForm.extDerivWedgeCLM` applied to {lean}`ρ` and $`s` is
$`d\rho \wedge \alpha` for the underlying form $`\alpha` of $`s`
({forward}`TauCeti.TestForm.formEquiv_extDerivWedgeCLM_apply`). It is the commutator of the exterior
derivative with multiplication by {lean}`ρ` ({forward}`TauCeti.TestForm.extDerivCLM_smulLeftCLM`).
-/
def extDerivWedgeCLM (ρ : C^∞⟮I, M; ℝ⟯) : TestForm I M k →L[ℝ] TestForm I M (k + 1) :=
  smoothFormOperatorCLM (SmoothForm.extDerivWedgeₗ ρ k) fun s x hs ↦ by
    ext v
    rw [SmoothForm.extDerivWedgeₗ_apply, RoughForm.wedge_apply,
      SmoothBundleForm.coe_ofContMDiffSection, hs.self_of_nhds]
    simp

/-- The differential form of $`d\rho \wedge s` is the wedge product of $`d\rho` with the
differential form of {lean}`s`. The degree $`0 + 1 + k` of the wedge is identified with $`k + 1` by
{name}`Fin.cast`. -/
@[simp]
theorem formEquiv_extDerivWedgeCLM_apply (ρ : C^∞⟮I, M; ℝ⟯) (s : TestForm I M k) (x : M)
    (v : Fin (k + 1) → TangentSpace I x) :
    formEquiv (extDerivWedgeCLM ρ s) x v =
      (mextDeriv (RoughForm.ofFunction I ρ)).wedge (⇑(formEquiv s)) x
        (v ∘ Fin.cast (show 0 + 1 + k = k + 1 by omega)) := by
  rw [extDerivWedgeCLM, formEquiv_smoothFormOperatorCLM_apply, SmoothForm.extDerivWedgeₗ_apply,
    SmoothBundleForm.coe_ofContMDiffSection]

/-- $`d\rho \wedge s` vanishes wherever {lean}`s` does. -/
theorem tsupport_extDerivWedgeCLM_subset (ρ : C^∞⟮I, M; ℝ⟯) (s : TestForm I M k) :
    closure {x | extDerivWedgeCLM ρ s x ≠ 0} ⊆ closure {x | s x ≠ 0} := by
  refine closure_mono fun x hx hs ↦ hx ?_
  rw [← formEquiv_apply_eq_zero_iff]
  ext v
  rw [formEquiv_extDerivWedgeCLM_apply, RoughForm.wedge_apply,
    (formEquiv_apply_eq_zero_iff (s := s)).2 hs]
  simp

/-- *The Leibniz rule* $`d(\rho s) = d\rho \wedge s + \rho \, ds` for a smooth function {lean}`ρ`
times a test form {lean}`s`. -/
theorem extDerivCLM_smulLeftCLM (ρ : C^∞⟮I, M; ℝ⟯) (s : TestForm I M k) :
    extDerivCLM (BundleTest.smulLeftCLM ρ s) =
      extDerivWedgeCLM ρ s + BundleTest.smulLeftCLM ρ (extDerivCLM s) := by
  apply formEquiv.injective
  ext x v
  have h := mextDeriv_fun_smul (ρ.contMDiff.mdifferentiableAt (by simp))
    ((formEquiv s).contMDiff.mdifferentiableAt (by simp)) v
  rw [map_add, BundleTest.add_apply, add_apply]
  simp only [formEquiv_extDerivCLM_apply, formEquiv_smulLeftCLM, formEquiv_extDerivWedgeCLM_apply,
    BundleTest.smulLeftCLM_apply, smul_apply, smul_eq_mul]
  -- The two sides differ only in the differentiated form, `ρ s` against `y ↦ ρ y • s y`.
  rwa [funext (BundleTest.smulLeftCLM_apply ρ (formEquiv s))]

end TestForm

namespace Current

/-- The zero current has empty support. -/
theorem dsupport_zero : BundleTest.dsupport (0 : Current I M k) = ∅ := by
  rw [FunLike.coe_zero, BundleTest.dsupport_zero]

/-- The support of a sum of currents lies in the union of their supports. -/
theorem dsupport_add_subset (T S : Current I M k) :
    BundleTest.dsupport (T + S) ⊆ BundleTest.dsupport T ∪ BundleTest.dsupport S := by
  rw [FunLike.coe_add]
  exact BundleTest.dsupport_add_subset T S

/-- A scalar multiple of a current is supported in the support of the current. -/
theorem dsupport_smul_subset (a : ℝ) (T : Current I M k) :
    BundleTest.dsupport (a • T) ⊆ BundleTest.dsupport T := by
  rw [FunLike.coe_smul]
  exact BundleTest.dsupport_smul_subset a T

/-- Negating a current does not change its support. -/
theorem dsupport_neg (T : Current I M k) : BundleTest.dsupport (-T) = BundleTest.dsupport T := by
  rw [FunLike.coe_neg, BundleTest.dsupport_neg]

/-- A nonzero scalar multiple of a current has the same support as the current. -/
theorem dsupport_smul_of_ne_zero {a : ℝ} (ha : a ≠ 0) (T : Current I M k) :
    BundleTest.dsupport (a • T) = BundleTest.dsupport T := by
  rw [FunLike.coe_smul, BundleTest.dsupport_smul_of_ne_zero ha]

variable [I.Boundaryless] [T2Space M] [LindelofSpace M]

/-- The *boundary* of currents: a $`(k + 1)`-current $`T` is sent to the {lean}`k`-current
$`\partial T = T \circ d`, with $`d` the exterior derivative of test forms. It is continuous for the
topologies of uniform convergence on compact sets of tests. -/
def boundaryCLM : Current I M (k + 1) →L[ℝ] Current I M k :=
  TestForm.extDerivCLM.precompCompactConvergenceCLM ℝ

/-- The boundary of a current evaluates a test form at its exterior derivative. -/
@[simp]
theorem boundaryCLM_apply (T : Current I M (k + 1)) (s : TestForm I M k) :
    boundaryCLM T s = T (TestForm.extDerivCLM s) :=
  ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply _ _ _

/-- *$`\partial \circ \partial = 0`* on currents. -/
@[simp]
theorem boundaryCLM_boundaryCLM (T : Current I M (k + 2)) :
    boundaryCLM (boundaryCLM T) = 0 := by
  ext s
  rw [boundaryCLM_apply, boundaryCLM_apply, TestForm.extDerivCLM_extDerivCLM, map_zero]
  exact (_root_.zero_apply (F := Current I M k) s).symm

/-- *$`\partial \circ \partial = 0`* on currents, as an identity of continuous linear maps. -/
@[simp]
theorem boundaryCLM_comp_boundaryCLM :
    (boundaryCLM ∘L boundaryCLM : Current I M (k + 2) →L[ℝ] Current I M k) = 0 := by
  ext T : 1
  exact boundaryCLM_boundaryCLM T

/-- The boundary is local: if a current vanishes on a set, so does its boundary. -/
theorem isVanishingOn_boundaryCLM {T : Current I M (k + 1)} {U : Set M}
    (hT : BundleTest.IsVanishingOn T U) : BundleTest.IsVanishingOn (boundaryCLM T) U :=
  BundleTest.isVanishingOn_iff.2 fun s hs ↦ by
    rw [boundaryCLM_apply]
    exact BundleTest.isVanishingOn_iff.1 hT _ ((TestForm.tsupport_extDerivCLM_subset s).trans hs)

/-- The boundary of a current is supported in the support of the current. -/
theorem dsupport_boundaryCLM_subset (T : Current I M (k + 1)) :
    BundleTest.dsupport (boundaryCLM T) ⊆ BundleTest.dsupport T := by
  intro x hx
  by_contra h
  obtain ⟨U, hU, hxU, hTU⟩ := BundleTest.notMem_dsupport_iff.1 h
  exact BundleTest.notMem_dsupport_iff.2 ⟨U, hU, hxU, isVanishingOn_boundaryCLM hTU⟩ hx

/-- The *interior product* $`T \llcorner d\rho` of a $`(k + 1)`-current $`T` with the differential
of a smooth function {lean}`ρ`: the {lean}`k`-current $`s \mapsto T(d\rho \wedge s)`, the transpose
of exterior multiplication by $`d\rho`. It is continuous for the topologies of uniform convergence
on compact sets of tests. -/
def extDerivWedgeDualCLM (ρ : C^∞⟮I, M; ℝ⟯) : Current I M (k + 1) →L[ℝ] Current I M k :=
  (TestForm.extDerivWedgeCLM ρ).precompCompactConvergenceCLM ℝ

/-- The interior product $`T \llcorner d\rho` evaluates a test form {lean}`s` as
$`T(d\rho \wedge s)`. -/
@[simp]
theorem extDerivWedgeDualCLM_apply (ρ : C^∞⟮I, M; ℝ⟯) (T : Current I M (k + 1))
    (s : TestForm I M k) :
    extDerivWedgeDualCLM ρ T s = T (TestForm.extDerivWedgeCLM ρ s) :=
  ContinuousLinearMap.precompCompactConvergenceCLM_apply_apply _ _ _

/-- *The boundary of a product with a smooth function*:
$`\partial(\rho T) = \rho \partial T - T \llcorner d\rho`. -/
theorem boundaryCLM_smulLeftDualCLM (ρ : C^∞⟮I, M; ℝ⟯) (T : Current I M (k + 1)) :
    boundaryCLM (BundleTest.smulLeftDualCLM ρ T) =
      BundleTest.smulLeftDualCLM ρ (boundaryCLM T) - extDerivWedgeDualCLM ρ T := by
  ext s
  simp [TestForm.extDerivCLM_smulLeftCLM]

/-! ### The chain complex of currents -/

open CategoryTheory

variable (I M) in
/-- The *chain complex of currents*: the $`\mathbb{N}`-indexed native chain complex whose term in
degree $`k` is the space of $`k`-currents and whose differential is the boundary. Its differential
out of degree zero vanishes ({forward}`TauCeti.Current.chainComplex_d_zero`); its extension by zero
in negative degrees is {forward}`TauCeti.Current.chainComplexInt`.

The body is exposed so that the terms of the complex are definitionally the spaces of currents. -/
@[expose] def chainComplex : ChainComplex (ModuleCat ℝ) ℕ :=
  ChainComplex.of (fun k ↦ ModuleCat.of ℝ (Current I M k))
    (fun k ↦ ModuleCat.ofHom (boundaryCLM : Current I M (k + 1) →L[ℝ] Current I M k).toLinearMap)
    fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun T ↦ boundaryCLM_boundaryCLM T)

/-- The terms of the chain complex of currents are the spaces of currents. -/
@[simp]
theorem chainComplex_X (k : ℕ) : (chainComplex I M).X k = ModuleCat.of ℝ (Current I M k) :=
  (rfl)

/-- The differential of the chain complex of currents is the boundary. -/
@[simp]
theorem chainComplex_d_apply (T : Current I M (k + 1)) :
    ((chainComplex I M).d (k + 1) k).hom T = boundaryCLM T := by
  simp only [chainComplex, ChainComplex.of_d]
  rfl

/-- *A $`0`-current has zero boundary*: the differential of the chain complex of currents out of
degree zero vanishes. -/
theorem chainComplex_d_zero (j : ℕ) : (chainComplex I M).d 0 j = 0 :=
  (chainComplex I M).shape 0 j (by simp)

variable (I M) in
/-- The *chain complex of currents in integer degrees*: the chain complex of currents
{name}`TauCeti.Current.chainComplex` extended by zero in negative degrees. Its term in degree
$`k \ge 0` is the space of $`k`-currents ({forward}`TauCeti.Current.chainComplexIntXIso`), its terms
in negative degrees are zero ({forward}`TauCeti.Current.isZero_chainComplexInt_X`), and its
differential is the boundary ({forward}`TauCeti.Current.chainComplexInt_d_apply`). -/
def chainComplexInt : ChainComplex (ModuleCat ℝ) ℤ :=
  (chainComplex I M).extend ComplexShape.embeddingDownNatDownInt

variable (I M) in
/-- The term of degree $`k \ge 0` of the chain complex of currents in integer degrees is the space
of {lean}`k`-currents. -/
def chainComplexIntXIso (k : ℕ) :
    (chainComplexInt I M).X k ≅ ModuleCat.of ℝ (Current I M k) :=
  (chainComplex I M).extendXIso _ rfl

/-- The terms of negative degree of the chain complex of currents in integer degrees are zero. -/
theorem isZero_chainComplexInt_X {n : ℤ} (hn : n < 0) :
    Limits.IsZero ((chainComplexInt I M).X n) :=
  (chainComplex I M).isZero_extend_embeddingDownNatDownInt_X hn

/-- In nonnegative degrees, the differential of the chain complex of currents in integer degrees
is the boundary. -/
theorem chainComplexInt_d_apply (T : Current I M (k + 1)) :
    ((chainComplexInt I M).d (k + 1 : ℕ) k).hom ((chainComplexIntXIso I M (k + 1)).inv T) =
      (chainComplexIntXIso I M k).inv (boundaryCLM T) := by
  have h : (chainComplexInt I M).d (k + 1 : ℕ) k = (chainComplexIntXIso I M (k + 1)).hom ≫
      (chainComplex I M).d (k + 1) k ≫ (chainComplexIntXIso I M k).inv :=
    HomologicalComplex.extend_d_eq _ _ rfl rfl
  rw [h]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Iso.inv_hom_id_apply]
  exact congrArg (ConcreteCategory.hom (chainComplexIntXIso I M k).inv) (chainComplex_d_apply T)

/-- *A $`0`-current has zero boundary into degree $`-1`*: the differential of the chain complex of
currents in integer degrees from degree $`0` to degree $`-1` vanishes. -/
theorem chainComplexInt_d_zero_neg_one : (chainComplexInt I M).d 0 (-1) = 0 :=
  (isZero_chainComplexInt_X (by norm_num)).eq_of_tgt _ _

end Current

end TauCeti
