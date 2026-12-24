/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.W1p.Localization
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
public import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Lipschitz.Basic
import TauCeti.MeasureTheory.Function.Lp.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Sobolev functions vanishing on a part of the boundary

For an open set $`\Omega`, a set $`\Gamma` and $`1 \le p \le \infty`, this file defines
$`W^{1,p}_{\Gamma}(\Omega)`, the closure in $`W^{1,p}(\Omega)` of the restrictions to $`\Omega` of
the smooth compactly supported functions on the whole space whose support stays away from
$`\operatorname{closure}(\Gamma)`. For a boundary part
$`\Gamma \subseteq \operatorname{frontier}(\Omega)` it is the space of the mixed boundary value
problem: a Dirichlet condition is imposed on $`\operatorname{closure}(\Gamma)`, which may be larger
than $`\Gamma`, and nothing on the rest
$`\operatorname{frontier}(\Omega) \setminus \operatorname{closure}(\Gamma)` of the boundary, where
the weak formulation produces the natural (Neumann) condition. No regularity of $`\Omega` or of
$`\Gamma` is assumed in the definition.

The two extreme cases are the familiar ones. At $`\Gamma = \operatorname{frontier}(\Omega)` every
generator restricts to a test function supported in $`\Omega`, and conversely, so
$`W^{1,p}_{\Gamma}(\Omega) = W^{1,p}_0(\Omega)` for every open $`\Omega` and every $`p`
({forward}`TauCeti.w1pVanishingOnSubmodule_frontier`). At $`\Gamma = \emptyset` the generators are
all restrictions of test functions, so $`W^{1,p}_{\emptyset}(\Omega) = W^{1,p}(\Omega)` exactly when
these are dense ({forward}`TauCeti.w1pVanishingOnSubmodule_empty_eq_top_iff`), as on bounded
Lipschitz domains for finite $`p`.

The space shrinks as $`\Gamma` grows and depends on $`\Gamma` only through its closure. When
$`\Gamma` misses $`\Omega`, as a boundary part does, it contains $`W^{1,p}_0(\Omega)`; this can fail
when $`\Gamma` meets $`\Omega`, for instance when $`\Gamma` contains a nonempty open subset of
$`\Omega`. Multiplication by a smooth function bounded together with its gradient preserves it, as
for $`W^{1,p}_0(\Omega)`, and when the support of the function misses
$`\operatorname{closure}(\Gamma)` it carries $`W^{1,p}_{\Gamma'}(\Omega)` into
$`W^{1,p}_{\Gamma' \cup \Gamma}(\Omega)`. Its invariance under changes of variables is in
{module -checked}`TauCeti.Analysis.Sobolev.W1p.BoundaryPart.ChangeOfVariables`.

For finite $`p` the generators need not be smooth: a function on the whole space vanishing outside a
compact set disjoint from $`\operatorname{closure}(\Gamma)` lies in $`W^{1,p}_{\Gamma}(\Omega)` as
soon as it lies in $`W^{1,p}`, in particular when it is locally Lipschitz. A cutoff equal to one on
the compact set and supported away from $`\operatorname{closure}(\Gamma)` turns the test functions
approximating it on the whole space into generators. This is what transports $`W^{1,p}_{\Gamma}`
along Lipschitz changes of variables, whose composites with test functions are only Lipschitz.

## Main declarations

* {forward}`TauCeti.w1pVanishingOnSubmodule`: the closed subspace $`W^{1,p}_{\Gamma}(\Omega)` of
  $`W^{1,p}(\Omega)`, and {forward}`TauCeti.W1pVanishingOn`, the same space as a complete normed
  space.
* {forward}`TauCeti.W1p.restrictL_ofTestFunctionₗ_mem_w1pVanishingOnSubmodule` and
  {forward}`TauCeti.w1pVanishingOnSubmodule_subset_of_isClosed`: the generators lie in it, and a
  closed set containing them contains all of it.
* {forward}`TauCeti.W1p.apply_ae_eq_zero_of_mem_w1pVanishingOnSubmodule`: every trace operator, a
  continuous linear map sending each generator to its boundary values, vanishes on $`\Gamma` on it.
* {forward}`TauCeti.mem_w1pVanishingOnSubmodule_iff_exists_seq_tendsto`: its elements are the limits
  of sequences of generators.
* {forward}`TauCeti.w1pVanishingOnSubmodule_antitone` and
  {forward}`TauCeti.w1pVanishingOnSubmodule_closure`: it is antitone in $`\Gamma` and depends only
  on $`\operatorname{closure}(\Gamma)`.
* {forward}`TauCeti.w1pVanishingOnSubmodule_empty_eq_top_iff`: at $`\Gamma = \emptyset` it is
  everything exactly when the restricted test functions are dense.
* {forward}`TauCeti.w1p0Submodule_le_w1pVanishingOnSubmodule`: it contains $`W^{1,p}_0(\Omega)` when
  $`\Gamma` misses $`\Omega`, and more generally
  {forward}`TauCeti.W1p.restrictL_mem_w1pVanishingOnSubmodule`: restriction from a larger open set
  $`U` maps $`W^{1,p}_0(U)` into it when $`\Gamma` misses $`U`.
* {forward}`TauCeti.w1pVanishingOnSubmodule_frontier`: at
  $`\Gamma = \operatorname{frontier}(\Omega)` it is $`W^{1,p}_0(\Omega)`.
* {forward}`TauCeti.W1p.restrictL_mem_w1pVanishingOnSubmodule_of_mem_w1pVanishingOnSubmodule` and
  {forward}`TauCeti.W1p.localizeL_mem_w1pVanishingOnSubmodule`: restriction to a smaller open set
  preserves it, and so does localization by a cutoff $`\psi` to a larger one
  ({name}`TauCeti.W1p.localizeL`), where only the part of $`\Gamma` on
  $`\operatorname{tsupport}(\psi)` matters.
* {forward}`TauCeti.W1pVanishingOn.valueL`: its value map into $`L^p(\Omega)`, injective
  ({forward}`TauCeti.W1pVanishingOn.valueL_injective`), with dense range for $`p = 2` when $`\Gamma`
  misses $`\Omega` ({forward}`TauCeti.W1pVanishingOn.denseRange_valueL_two`), nonzero on a nonempty
  $`\Omega` when $`\Gamma` misses $`\Omega` ({forward}`TauCeti.W1pVanishingOn.valueL_ne_zero`), and
  compact when the value map of $`W^{1,p}(\Omega)` is
  ({forward}`TauCeti.W1pVanishingOn.isCompactOperator_valueL`).
* {forward}`TauCeti.W1p.contDiffSMul_mem_w1pVanishingOnSubmodule`: it is stable under multiplication
  by smooth functions bounded with their gradients, and
  {forward}`TauCeti.W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_union`: a cutoff whose support
  misses $`\operatorname{closure}(\Gamma)` carries $`W^{1,p}_{\Gamma'}(\Omega)` into
  $`W^{1,p}_{\Gamma' \cup \Gamma}(\Omega)`.
* {forward}`TauCeti.W1p.restrictL_contDiffSMul_mem_w1pVanishingOnSubmodule`: a whole-space Sobolev
  function times a cutoff supported away from $`\operatorname{closure}(\Gamma)`, restricted to
  $`\Omega`, lies in it.
* {forward}`TauCeti.W1p.restrictL_mem_w1pVanishingOnSubmodule_of_isCompact` and
  {forward}`TauCeti.W1p.mem_w1pVanishingOnSubmodule_of_locallyLipschitz`: for finite $`p` it
  contains the restrictions of the Sobolev, in particular of the locally Lipschitz, functions on the
  whole space vanishing outside a compact set disjoint from $`\operatorname{closure}(\Gamma)`; in
  particular {forward}`TauCeti.W1p.const_mem_w1pVanishingOnSubmodule_empty`: on a bounded $`\Omega`
  it contains the constants for $`\Gamma = \emptyset`.
* {forward}`TauCeti.W1pVanishingOn.instNormedAddCommGroup` and
  {forward}`TauCeti.W1pVanishingOn.instInnerProductSpace`: shortcut instances, registered locally by
  files applying abstract Hilbert space results to $`W^{1,2}_{\Gamma}(\Omega)`.

## References

* S. Bauer, D. Pauly, M. Schomburg, *The Maxwell compactness property in bounded weak Lipschitz
  domains with mixed boundary conditions*, SIAM J. Math. Anal. 48 (2016), §2 (the spaces of
  functions vanishing on a boundary part, defined as closures of test functions supported away
  from it).
* P. Grisvard, _Elliptic Problems in Nonsmooth Domains_, §1.5 (mixed boundary conditions).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology Gradient ContDiff

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Γ : Set E}

/-! ### The definition -/

/-- *The space $`W^{1,p}_{\Gamma}(\Omega)` of Sobolev functions vanishing on {lean}`Γ`*: the closure
in $`W^{1,p}(\Omega)` of the restrictions to $`\Omega` of the smooth compactly supported functions
on the whole space whose topological support is disjoint from {lean}`closure Γ`. These generators
are the test functions supported in the open set {lean}`(closure Γ)ᶜ`, viewed as test functions on
the whole space. No regularity of $`\Omega` or {lean}`Γ` is assumed. -/
def w1pVanishingOnSubmodule (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (Γ : Set E) : ClosedSubmodule ℝ (W1p mu Omega p) :=
  (LinearMap.range ((W1p.restrictL (le_top : Omega ≤ ⊤)).toLinearMap ∘ₗ
    W1p.ofTestFunctionₗ mu ⊤ p ∘ₗ ContinuousLinearMap.toLinearMap
      (TestFunction.monoCLM ℝ : 𝓓((Closeds.closure Γ).compl, ℝ) →L[ℝ] 𝓓((⊤ : Opens E), ℝ)))).closure

/-- $`W^{1,p}_{\Gamma}(\Omega)` is the closure of the set of restrictions to $`\Omega` of the test
functions on the whole space whose support is disjoint from {lean}`closure Γ`. -/
theorem coe_w1pVanishingOnSubmodule :
    (w1pVanishingOnSubmodule mu Omega p Γ : Set (W1p mu Omega p)) =
      closure ((fun φ : 𝓓((⊤ : Opens E), ℝ) =>
          W1p.restrictL (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p φ)) ''
        {φ | Disjoint (tsupport φ) (closure Γ)}) := by
  rw [w1pVanishingOnSubmodule, Submodule.coe_closure, LinearMap.coe_range]
  congr 1
  ext u
  simp only [mem_range, mem_image, LinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_coe]
  -- The inclusion of test functions supported in `(closure Γ)ᶜ` does not change the function.
  have hmono (φ : 𝓓((Closeds.closure Γ).compl, ℝ)) :
      ⇑(TestFunction.monoCLM ℝ φ : 𝓓((⊤ : Opens E), ℝ)) = φ := by
    simp [TestFunction.monoCLM_apply]
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨TestFunction.monoCLM ℝ φ, ?_, rfl⟩
    rw [mem_ofPred, hmono]
    exact subset_compl_iff_disjoint_right.1 φ.tsupport_subset
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, subset_compl_iff_disjoint_right.2 hφ⟩, ?_⟩
    congr 2
    exact DFunLike.coe_injective (hmono _)

/-- *The generators lie in $`W^{1,p}_{\Gamma}(\Omega)`*: the restriction to $`\Omega` of a test
function on the whole space whose support is disjoint from {lean}`closure Γ`. -/
theorem W1p.restrictL_ofTestFunctionₗ_mem_w1pVanishingOnSubmodule {φ : 𝓓((⊤ : Opens E), ℝ)}
    (hφ : Disjoint (tsupport φ) (closure Γ)) :
    W1p.restrictL (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p φ) ∈
      w1pVanishingOnSubmodule mu Omega p Γ := by
  rw [← SetLike.mem_coe, coe_w1pVanishingOnSubmodule]
  exact subset_closure ⟨φ, hφ, rfl⟩

/-- *Minimality of the closure*: a closed set containing the restriction to $`\Omega` of every test
function whose support is disjoint from {lean}`closure Γ` contains all of
$`W^{1,p}_{\Gamma}(\Omega)`. -/
theorem w1pVanishingOnSubmodule_subset_of_isClosed {s : Set (W1p mu Omega p)} (hs : IsClosed s)
    (h : ∀ φ : 𝓓((⊤ : Opens E), ℝ), Disjoint (tsupport φ) (closure Γ) →
      W1p.restrictL (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p φ) ∈ s) :
    (w1pVanishingOnSubmodule mu Omega p Γ : Set (W1p mu Omega p)) ⊆ s := by
  rw [coe_w1pVanishingOnSubmodule]
  exact closure_minimal (by rintro _ ⟨φ, hφ, rfl⟩; exact h φ hφ) hs

/-- *Functions vanishing on {lean}`Γ` have zero boundary values on {lean}`Γ`, for any trace
operator.* Let $`T : W^{1,p}(\Omega) \to L^p(\sigma)` be a continuous linear map that sends the
restriction to $`\Omega` of every test function $`\varphi` on the whole space to $`\varphi` itself,
{lean}`σ`-almost everywhere. Then {lean}`T u` vanishes {lean}`σ`-almost everywhere on {lean}`Γ` for
every $`u \in W^{1,p}_{\Gamma}(\Omega)`. No regularity of $`\Omega` or of {lean}`Γ` is assumed; the
traces on a Lipschitz domain are the main examples. -/
theorem W1p.apply_ae_eq_zero_of_mem_w1pVanishingOnSubmodule {σ : Measure E}
    {T : W1p mu Omega p →L[ℝ] Lp ℝ p σ}
    (hT : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      T (W1p.restrictL (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p φ)) =ᵐ[σ] φ)
    {u : W1p mu Omega p} (hu : u ∈ w1pVanishingOnSubmodule mu Omega p Γ) :
    T u =ᵐ[σ.restrict Γ] 0 := by
  -- Vanishing on `Γ` is the kernel of a continuous linear map, hence a closed condition.
  let R := (LpToLpRestrictCLM E ℝ ℝ σ p Γ).comp T
  have hclosed : IsClosed {v : W1p mu Omega p | R v = 0} := isClosed_eq R.continuous
    continuous_const
  have h := w1pVanishingOnSubmodule_subset_of_isClosed hclosed (fun φ hφ => ?_) hu
  · exact (LpToLpRestrictCLM_eq_zero_iff (𝕜 := ℝ) Γ _).1 h
  -- The boundary values of a generator are the generator itself, which is zero on `closure Γ`.
  rw [mem_ofPred, ContinuousLinearMap.comp_apply, LpToLpRestrictCLM_eq_zero_iff (𝕜 := ℝ)]
  filter_upwards [ae_restrict_of_ae (hT φ), ae_restrict_of_ae_restrict_of_subset subset_closure
      (ae_restrict_mem (μ := σ) isClosed_closure.measurableSet)] with x hx hxΓ
  rw [hx, Pi.zero_apply]
  exact image_eq_zero_of_notMem_tsupport (hφ.notMem_of_mem_right hxΓ)

/-- *The Sobolev space $`W^{1,p}_{\Gamma}(\Omega)`* as a type: the subspace
{name}`w1pVanishingOnSubmodule`, with the normed structure inherited from $`W^{1,p}(\Omega)`. For
$`p = 2` it is a Hilbert space, the test space of the mixed boundary value problem. -/
abbrev W1pVanishingOn (mu : Measure E) [mu.IsAddHaarMeasure] (Omega : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (Γ : Set E) := (w1pVanishingOnSubmodule mu Omega p Γ).toSubmodule

/-- Shortcut instance for the norm $`W^{1,p}_{\Gamma}(\Omega)` inherits through the nested Sobolev
subspaces; instance search does not find the dual-space norm on its own without it. -/
noncomputable instance instSeminormedAddCommGroupW1pVanishingOn :
    SeminormedAddCommGroup (W1pVanishingOn mu Omega p Γ) := inferInstance

/-- Shortcut instance for the scalar action $`W^{1,p}_{\Gamma}(\Omega)` inherits through the nested
Sobolev subspaces. -/
noncomputable instance instNormedSpaceW1pVanishingOn :
    NormedSpace ℝ (W1pVanishingOn mu Omega p Γ) := inferInstance

/-- $`W^{1,p}_{\Gamma}(\Omega)` is complete: it is a closed subspace of the complete space
$`W^{1,p}(\Omega)`. -/
instance : CompleteSpace (W1pVanishingOn mu Omega p Γ) :=
  (w1pVanishingOnSubmodule mu Omega p Γ).isClosed.completeSpace_coe

/-- *Sequential characterization of $`W^{1,p}_{\Gamma}(\Omega)`*: an element of $`W^{1,p}(\Omega)`
lies in $`W^{1,p}_{\Gamma}(\Omega)` exactly when it is the limit of the restrictions to $`\Omega` of
a sequence of test functions on the whole space whose supports are disjoint from {lean}`closure Γ`.
-/
theorem mem_w1pVanishingOnSubmodule_iff_exists_seq_tendsto {u : W1p mu Omega p} :
    u ∈ w1pVanishingOnSubmodule mu Omega p Γ ↔
      ∃ φ : ℕ → 𝓓((⊤ : Opens E), ℝ), (∀ k, Disjoint (tsupport (φ k)) (closure Γ)) ∧
        Tendsto (fun k => W1p.restrictL (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p (φ k)))
          atTop (𝓝 u) := by
  rw [← SetLike.mem_coe, coe_w1pVanishingOnSubmodule, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨w, hw, hlim⟩
    choose φ hφ hφw using hw
    exact ⟨φ, hφ, by simpa only [hφw] using hlim⟩
  · rintro ⟨φ, hφ, hlim⟩
    exact ⟨_, fun k => ⟨φ k, hφ k, rfl⟩, hlim⟩

/-! ### Dependence on $`\Gamma` -/

/-- *$`W^{1,p}_{\Gamma}(\Omega)` shrinks as $`\Gamma` grows*: if $`\Gamma \subseteq \Gamma'`, every
generator for $`\Gamma'` is a generator for $`\Gamma`, so
$`W^{1,p}_{\Gamma'}(\Omega) \le W^{1,p}_{\Gamma}(\Omega)`. -/
theorem w1pVanishingOnSubmodule_antitone :
    Antitone (w1pVanishingOnSubmodule mu Omega p) := fun Γ _ hΓ _ hu =>
  w1pVanishingOnSubmodule_subset_of_isClosed (w1pVanishingOnSubmodule mu Omega p Γ).isClosed
    (fun _ hφ => W1p.restrictL_ofTestFunctionₗ_mem_w1pVanishingOnSubmodule
      (hφ.mono_right (closure_mono hΓ))) hu

/-- $`W^{1,p}_{\Gamma}(\Omega)` depends on {lean}`Γ` only through its closure. -/
@[simp]
theorem w1pVanishingOnSubmodule_closure :
    w1pVanishingOnSubmodule mu Omega p (closure Γ) = w1pVanishingOnSubmodule mu Omega p Γ :=
  le_antisymm (w1pVanishingOnSubmodule_antitone subset_closure) fun _ hu =>
    w1pVanishingOnSubmodule_subset_of_isClosed
      (w1pVanishingOnSubmodule mu Omega p (closure Γ)).isClosed
      (fun _ hφ => W1p.restrictL_ofTestFunctionₗ_mem_w1pVanishingOnSubmodule
        (by rwa [closure_closure])) hu

/-! ### The empty boundary part -/

/-- *$`W^{1,p}_{\emptyset}(\Omega)` is all of $`W^{1,p}(\Omega)` exactly when restricted test
functions are dense.* At $`\Gamma = \emptyset` every restriction to $`\Omega` of a test function on
the whole space is a generator, so $`W^{1,p}_{\emptyset}(\Omega)` is the closure of their range. -/
theorem w1pVanishingOnSubmodule_empty_eq_top_iff :
    w1pVanishingOnSubmodule mu Omega p ∅ = ⊤ ↔
      DenseRange fun φ : 𝓓((⊤ : Opens E), ℝ) =>
        W1p.restrictL (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p φ) := by
  refine ⟨fun h u => ?_, fun h => eq_top_iff.2 fun u _ => h.induction_on u
    (w1pVanishingOnSubmodule mu Omega p ∅).isClosed fun _ =>
      W1p.restrictL_ofTestFunctionₗ_mem_w1pVanishingOnSubmodule (by simp)⟩
  have hu : u ∈ w1pVanishingOnSubmodule mu Omega p ∅ := h ▸ ClosedSubmodule.mem_top
  rw [← SetLike.mem_coe, coe_w1pVanishingOnSubmodule] at hu
  simpa only [closure_empty, disjoint_empty, ofPred_true, image_univ] using hu

/-! ### Comparison with $`W^{1,p}_0(\Omega)` -/

/-- *Restriction maps $`W^{1,p}_0(U)` into $`W^{1,p}_{\Gamma}(\Omega)` when $`\Omega \subseteq U`
and {lean}`Γ` misses {lean}`U`.* A test function supported in {lean}`U`, extended by zero to the
whole space, has support disjoint from {lean}`closure Γ`, since an open set disjoint from {lean}`Γ`
is disjoint from its closure, so its restriction to $`\Omega` is a generator. -/
theorem W1p.restrictL_mem_w1pVanishingOnSubmodule {U : Opens E} (hΩU : Omega ≤ U)
    (hΓ : Disjoint Γ U) {u : W1p mu U p} (hu : u ∈ w1p0Submodule mu U p) :
    W1p.restrictL hΩU u ∈ w1pVanishingOnSubmodule mu Omega p Γ := by
  refine w1p0Submodule_subset_of_isClosed ((w1pVanishingOnSubmodule mu Omega p Γ).isClosed.preimage
    (W1p.restrictL hΩU).continuous) (fun ψ => ?_) hu
  -- `ψ`, viewed as a test function on the whole space, is a generator.
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝓓((⊤ : Opens E), ℝ), ⇑φ = ψ :=
    ⟨⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩, rfl⟩
  have h := W1p.restrictL_ofTestFunctionₗ_mem_w1pVanishingOnSubmodule (mu := mu) (p := p)
    (Omega := Omega) (φ := φ)
    (hφ ▸ (hΓ.closure_left U.isOpen).symm.mono_left ψ.tsupport_subset)
  rwa [← W1p.restrictL_restrictL (le_top : U ≤ ⊤) hΩU,
    W1p.restrictL_ofTestFunctionₗ_eq_of_eqOn le_top (ψ := ψ) (hφ ▸ eqOn_refl _ _)] at h

/-- *$`W^{1,p}_0(\Omega) \le W^{1,p}_{\Gamma}(\Omega)` when {lean}`Γ` misses $`\Omega`.* A test
function supported in $`\Omega` has support disjoint from {lean}`closure Γ`, since an open set
disjoint from {lean}`Γ` is disjoint from its closure. In particular this holds for every
$`\Gamma \subseteq \operatorname{frontier}(\Omega)`. -/
theorem w1p0Submodule_le_w1pVanishingOnSubmodule (hΓ : Disjoint Γ Omega) :
    w1p0Submodule mu Omega p ≤ w1pVanishingOnSubmodule mu Omega p Γ := fun u hu => by
  simpa only [W1p.restrictL_self] using W1p.restrictL_mem_w1pVanishingOnSubmodule le_rfl hΓ hu

/-- *At the whole frontier, $`W^{1,p}_{\Gamma}(\Omega)` is $`W^{1,p}_0(\Omega)`*, for every open
$`\Omega` and every $`1 \le p \le \infty`. A test function on the whole space whose support misses
the frontier agrees on $`\Omega` with its indicator along $`\Omega`, which is a test function
supported in $`\Omega`; conversely a test function supported in $`\Omega` has support disjoint from
the frontier. -/
@[simp]
theorem w1pVanishingOnSubmodule_frontier :
    w1pVanishingOnSubmodule mu Omega p (frontier (Omega : Set E)) = w1p0Submodule mu Omega p := by
  refine le_antisymm (fun u hu => ?_)
    (w1p0Submodule_le_w1pVanishingOnSubmodule (disjoint_frontier_iff_isOpen.2 Omega.isOpen))
  refine w1pVanishingOnSubmodule_subset_of_isClosed (w1p0Submodule mu Omega p).isClosed
    (fun φ hφ => ?_) hu
  rw [isClosed_frontier.closure_eq] at hφ
  -- The indicator of `φ` along `Ω` is supported in `closure Ω ∩ tsupport φ`, which misses the
  -- frontier, hence lies in `Ω`.
  have hsupp : tsupport ((Omega : Set E).indicator φ) ⊆ Omega := fun x hx => by
    have hx' := closure_inter_subset_inter_closure _ _
      ((closure_mono (support_indicator (s := (Omega : Set E)) (f := φ)).le) hx)
    by_contra hxO
    exact hφ.notMem_of_mem_left hx'.2
      ⟨hx'.1, fun hxi => hxO (Omega.isOpen.interior_eq ▸ hxi)⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝓓(Omega, ℝ), ⇑ψ = (Omega : Set E).indicator φ :=
    ⟨⟨(Omega : Set E).indicator φ, φ.contDiff.indicator_of_disjoint_frontier hφ,
      φ.hasCompactSupport.mono fun x hx => by
        rw [support_indicator] at hx
        exact hx.2, hsupp⟩, rfl⟩
  rw [W1p.restrictL_ofTestFunctionₗ_eq_of_eqOn le_top (ψ := ψ) fun x hx => by
    rw [hψ, indicator_of_mem hx]]
  exact W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ

/-! ### Restriction and localization -/

/-- *Restriction preserves vanishing on {lean}`Γ`*: for open sets $`U \le \Omega`, the restriction
to {lean}`U` of an element of $`W^{1,p}_{\Gamma}(\Omega)` lies in $`W^{1,p}_{\Gamma}(U)`. -/
theorem W1p.restrictL_mem_w1pVanishingOnSubmodule_of_mem_w1pVanishingOnSubmodule {U : Opens E}
    (hU : U ≤ Omega) {u : W1p mu Omega p} (hu : u ∈ w1pVanishingOnSubmodule mu Omega p Γ) :
    W1p.restrictL hU u ∈ w1pVanishingOnSubmodule mu U p Γ := by
  refine w1pVanishingOnSubmodule_subset_of_isClosed
    ((w1pVanishingOnSubmodule mu U p Γ).isClosed.preimage (W1p.restrictL hU).continuous)
    (fun φ hφ => ?_) hu
  rw [mem_preimage, W1p.restrictL_restrictL]
  exact W1p.restrictL_ofTestFunctionₗ_mem_w1pVanishingOnSubmodule hφ

/-- *Localization by a cutoff moves vanishing on {lean}`Γ'` to vanishing on {lean}`Γ`.* For open
sets $`U \le \Omega` and a smooth $`\psi` with
$`\Omega \cap \operatorname{tsupport}(\psi) \subseteq U`, the cutoff product $`\psi u` of
$`u \in W^{1,p}_{\Gamma'}(U)`, extended by zero to $`\Omega` ({name}`TauCeti.W1p.localizeL`), lies
in $`W^{1,p}_{\Gamma}(\Omega)` as soon as {lean}`closure Γ` and {lean}`closure Γ'` agree on
$`\operatorname{tsupport}(\psi)` in the sense
$`\operatorname{closure}(\Gamma) \cap \operatorname{tsupport}(\psi) \subseteq \operatorname{closure}(\Gamma')`.
Only the part of {lean}`Γ` where $`\psi` may be nonzero matters; for $`\Gamma = \Gamma'` the
condition holds trivially. -/
theorem W1p.localizeL_mem_w1pVanishingOnSubmodule {U : Opens E} (hU : U ≤ Omega) {psi : E → ℝ}
    {M : ℝ} (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M) (hpsiM : ∀ x ∈ U, |psi x| ≤ M)
    (hgradM : ∀ x ∈ U, ‖∇ psi x‖ ≤ M) (hs : (Omega : Set E) ∩ tsupport psi ⊆ U) {Γ' : Set E}
    (hΓ : closure Γ ∩ tsupport psi ⊆ closure Γ') {u : W1p mu U p}
    (hu : u ∈ w1pVanishingOnSubmodule mu U p Γ') :
    W1p.localizeL hU psi hpsi hM hpsiM hgradM hs u ∈ w1pVanishingOnSubmodule mu Omega p Γ := by
  refine w1pVanishingOnSubmodule_subset_of_isClosed
    ((w1pVanishingOnSubmodule mu Omega p Γ).isClosed.preimage
      (W1p.localizeL hU psi hpsi hM hpsiM hgradM hs).continuous) (fun φ hφ => ?_) hu
  -- The product `ψ φ` is a test function on the whole space with support inside those of `ψ`
  -- and `φ`.
  obtain ⟨Φ, hΦφ⟩ : ∃ Φ : 𝓓((⊤ : Opens E), ℝ), ⇑Φ = fun x => psi x * φ x :=
    ⟨⟨fun x => psi x * φ x, hpsi.mul φ.contDiff, φ.hasCompactSupport.mul_left, subset_univ _⟩,
      rfl⟩
  -- Localizing the generator `φ` gives the generator `ψ φ`: off `U`, `ψ` vanishes on `Ω`.
  have hΦ : W1p.localizeL hU psi hpsi hM hpsiM hgradM hs
      (W1p.restrictL (le_top : U ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p φ)) =
      W1p.restrictL (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p Φ) := by
    refine W1p.ext_value (Lp.ext ?_)
    have hφU := (ae_restrict_iff' U.isOpen.measurableSet).1
      (W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : U ≤ ⊤) φ)
    filter_upwards [W1p.value_localizeL_ae hU hpsi hM hpsiM hgradM hs
        (W1p.restrictL (le_top : U ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p φ)),
      ae_restrict_of_ae hφU,
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : Omega ≤ ⊤) Φ,
      ae_restrict_mem Omega.isOpen.measurableSet] with x hx hφx hΦx hxΩ
    rw [hx, hΦx, hΦφ]
    by_cases hxU : x ∈ (U : Set E)
    · rw [indicator_of_mem hxU, hφx hxU, smul_eq_mul]
    · simp [indicator_of_notMem hxU,
        image_eq_zero_of_notMem_tsupport (fun hxs => hxU (hs ⟨hxΩ, hxs⟩))]
  rw [mem_preimage, hΦ]
  refine W1p.restrictL_ofTestFunctionₗ_mem_w1pVanishingOnSubmodule
    (disjoint_left.2 fun x hxΦ hxΓ => ?_)
  rw [hΦφ] at hxΦ
  exact disjoint_left.1 hφ (tsupport_mul_subset_right hxΦ)
    (hΓ ⟨hxΓ, tsupport_mul_subset_left hxΦ⟩)

/-! ### The value map -/

/-- *The value map of $`W^{1,p}_{\Gamma}(\Omega)`*, the value component of the Sobolev jet, as a
continuous linear map into $`L^p(\Omega)`. -/
def W1pVanishingOn.valueL :
    W1pVanishingOn mu Omega p Γ →L[ℝ] Lp ℝ p (mu.restrict Omega) :=
  W1p.value.comp (W1pVanishingOn mu Omega p Γ).subtypeL

@[simp]
theorem W1pVanishingOn.valueL_apply (u : W1pVanishingOn mu Omega p Γ) :
    W1pVanishingOn.valueL u = W1p.value (u : W1p mu Omega p) := by
  simp [W1pVanishingOn.valueL]

/-- The value map of $`W^{1,p}_{\Gamma}(\Omega)` is injective: an element is determined by its
value. -/
theorem W1pVanishingOn.valueL_injective :
    Function.Injective (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := p) (Γ := Γ)) :=
  fun _ _ h ↦ Subtype.ext (W1p.value_injective (by
    simpa only [W1pVanishingOn.valueL_apply] using h))

/-- The value map $`W^{1,2}_{\Gamma}(\Omega) \to L^2(\Omega)` has dense range when {lean}`Γ` misses
$`\Omega`, since $`W^{1,2}_{\Gamma}(\Omega)` contains $`W^{1,2}_0(\Omega)`, whose value map has
dense range. -/
theorem W1pVanishingOn.denseRange_valueL_two (hΓ : Disjoint Γ Omega) :
    DenseRange (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := 2) (Γ := Γ)) :=
  W1p0.denseRange_valueL_two.mono <| by
    rintro _ ⟨w, rfl⟩
    exact ⟨⟨w, w1p0Submodule_le_w1pVanishingOnSubmodule hΓ w.property⟩, by
      simp only [W1pVanishingOn.valueL_apply, W1p0.valueL_apply]⟩

/-- The value map of $`W^{1,p}_{\Gamma}(\Omega)` is nonzero on a nonempty open set $`\Omega` when
{lean}`Γ` misses $`\Omega`, since $`W^{1,p}_{\Gamma}(\Omega)` then contains $`W^{1,p}_0(\Omega)`. -/
theorem W1pVanishingOn.valueL_ne_zero (hΓ : Disjoint Γ Omega) (hOmega : (Omega : Set E).Nonempty) :
    W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := p) (Γ := Γ) ≠ 0 := by
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero (mu := mu) (p := p) hOmega
  intro h
  apply hw
  simpa only [W1pVanishingOn.valueL_apply, zero_apply] using DFunLike.congr_fun h
    ⟨(w : W1p mu Omega p), w1p0Submodule_le_w1pVanishingOnSubmodule hΓ w.property⟩

/-- The value map $`W^{1,p}_{\Gamma}(\Omega) \to L^p(\Omega)` is compact when the value map of
$`W^{1,p}(\Omega)` is, as for a bounded Lipschitz domain by Rellich--Kondrachov. -/
theorem W1pVanishingOn.isCompactOperator_valueL
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := p))) :
    IsCompactOperator (W1pVanishingOn.valueL (mu := mu) (Omega := Omega) (p := p) (Γ := Γ)) :=
  hK.comp_clm _

/-! ### Multiplication by smooth functions -/

/-- *Multiplying by a cutoff that vanishes near a second set.* If $`\psi` is smooth and bounded
together with its gradient on $`\Omega`, and its support misses {lean}`closure Γ`, then
multiplication by $`\psi` carries $`W^{1,p}_{\Gamma'}(\Omega)` into
$`W^{1,p}_{\Gamma' \cup \Gamma}(\Omega)`. The product of $`\psi` with a generator for {lean}`Γ'` is
a test function supported in both supports, so it is a generator for $`\Gamma' \cup \Gamma`, and
continuity extends this to the closure. -/
theorem W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_union {psi : E → ℝ} {M : ℝ}
    (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M) (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M)
    (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M) (hΓ : Disjoint (tsupport psi) (closure Γ))
    {Γ' : Set E} {u : W1p mu Omega p} (hu : u ∈ w1pVanishingOnSubmodule mu Omega p Γ') :
    W1p.contDiffSMul psi hpsi hM hpsiM hgradM u ∈ w1pVanishingOnSubmodule mu Omega p (Γ' ∪ Γ) := by
  have hclosed : IsClosed (W1p.contDiffSMulL psi hpsi hM hpsiM hgradM ⁻¹'
      (w1pVanishingOnSubmodule mu Omega p (Γ' ∪ Γ) : Set (W1p mu Omega p))) :=
    (w1pVanishingOnSubmodule mu Omega p (Γ' ∪ Γ)).isClosed.preimage
      (W1p.contDiffSMulL psi hpsi hM hpsiM hgradM).continuous
  have h := w1pVanishingOnSubmodule_subset_of_isClosed hclosed (fun φ hφ => ?_) hu
  · simpa only [mem_preimage, SetLike.mem_coe, W1p.contDiffSMulL_apply] using h
  -- The product `ψ φ` is a test function on the whole space with support inside both supports.
  obtain ⟨Φ, hΦφ⟩ : ∃ Φ : 𝓓((⊤ : Opens E), ℝ), ⇑Φ = fun x => psi x * φ x :=
    ⟨⟨fun x => psi x * φ x, hpsi.mul φ.contDiff, φ.hasCompactSupport.mul_left, subset_univ _⟩,
      rfl⟩
  have hΦ : W1p.contDiffSMul psi hpsi hM hpsiM hgradM
      (W1p.restrictL (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p φ)) =
      W1p.restrictL (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p Φ) := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM
        (W1p.restrictL (le_top : Omega ≤ ⊤) (W1p.ofTestFunctionₗ mu ⊤ p φ)),
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : Omega ≤ ⊤) φ,
      W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) (le_top : Omega ≤ ⊤) Φ]
      with x h h₁ h₂
    rw [h, h₁, h₂, smul_eq_mul, hΦφ]
  simp only [mem_preimage, SetLike.mem_coe, W1p.contDiffSMulL_apply, hΦ]
  refine W1p.restrictL_ofTestFunctionₗ_mem_w1pVanishingOnSubmodule ?_
  rw [closure_union, disjoint_union_right, hΦφ]
  exact ⟨hφ.mono_left (tsupport_mul_subset_right (f := psi) (g := φ)),
    hΓ.mono_left (tsupport_mul_subset_left (f := psi) (g := φ))⟩

/-- *$`W^{1,p}_{\Gamma}(\Omega)` is stable under multiplication by a smooth function* $`\psi`
bounded together with its gradient on $`\Omega`. -/
theorem W1p.contDiffSMul_mem_w1pVanishingOnSubmodule {psi : E → ℝ} {M : ℝ}
    (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M) (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M)
    (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M) {u : W1p mu Omega p}
    (hu : u ∈ w1pVanishingOnSubmodule mu Omega p Γ) :
    W1p.contDiffSMul psi hpsi hM hpsiM hgradM u ∈ w1pVanishingOnSubmodule mu Omega p Γ := by
  simpa only [union_empty] using
    W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_union hpsi hM hpsiM hgradM
      (Γ := ∅) (by simp) hu

/-! ### Whole-space Sobolev functions supported away from $`\operatorname{closure}(\Gamma)` -/

/-- *A whole-space Sobolev function cut off away from {lean}`closure Γ` vanishes on {lean}`Γ`.* Let
$`w \in W^{1,p}(\mathbb{R}^n)`, $`1 \le p < \infty`, and let $`\psi` be smooth with $`|\psi| \le M`,
$`\|\nabla\psi\| \le M` and $`\operatorname{tsupport}(\psi)` disjoint from {lean}`closure Γ`. Then
the restriction of $`\psi w` to $`\Omega` lies in $`W^{1,p}_{\Gamma}(\Omega)`, for every open
$`\Omega`.

Neither $`\psi` nor {lean}`w` is assumed compactly supported: {lean}`w` is a limit of test functions
on the whole space, and the cutoff carries each of them to a generator of
$`W^{1,p}_{\Gamma}(\Omega)`. This is the analogue of
{name}`TauCeti.W1p.restrictL_contDiffSMul_mem_w1p0Submodule`, which asks
$`\operatorname{tsupport}(\psi) \subseteq \Omega` instead. -/
theorem W1p.restrictL_contDiffSMul_mem_w1pVanishingOnSubmodule (hp : p ≠ (∞ : ℝ≥0∞)) {psi : E → ℝ}
    (hpsi : ContDiff ℝ ∞ psi) {M : ℝ} (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ (⊤ : Opens E), |psi x| ≤ M) (hgradM : ∀ x ∈ (⊤ : Opens E), ‖∇ psi x‖ ≤ M)
    (hts : Disjoint (tsupport psi) (closure Γ)) (w : W1p mu ⊤ p) :
    W1p.restrictL (le_top : Omega ≤ ⊤) (W1p.contDiffSMul psi hpsi hM hpsiM hgradM w) ∈
      w1pVanishingOnSubmodule mu Omega p Γ := by
  -- The functions with this property form a closed set containing every test function.
  have hclosed : IsClosed {v : W1p mu ⊤ p | W1p.restrictL (le_top : Omega ≤ ⊤)
      (W1p.contDiffSMulL psi hpsi hM hpsiM hgradM v) ∈ w1pVanishingOnSubmodule mu Omega p Γ} :=
    (w1pVanishingOnSubmodule mu Omega p Γ).isClosed.preimage
      ((W1p.restrictL le_top).comp (W1p.contDiffSMulL psi hpsi hM hpsiM hgradM)).continuous
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun phi => ?_)
    (W1p.mem_w1p0Submodule_top hp w)
  · simpa only [mem_ofPred_eq, W1p.contDiffSMulL_apply] using hmem
  -- The product `ψ φ` is a test function on the whole space with support inside that of `ψ`.
  obtain ⟨Phi, hPhi⟩ : ∃ Phi : 𝓓((⊤ : Opens E), ℝ), ⇑Phi = psi * (phi : E → ℝ) :=
    ⟨⟨psi * (phi : E → ℝ), hpsi.mul phi.contDiff, phi.hasCompactSupport.mul_left,
      subset_univ _⟩, rfl⟩
  rw [mem_ofPred_eq, W1p.contDiffSMulL_apply,
    W1p.contDiffSMul_ofTestFunctionₗ hpsi hM hpsiM hgradM phi Phi hPhi]
  exact W1p.restrictL_ofTestFunctionₗ_mem_w1pVanishingOnSubmodule
    (hPhi ▸ hts.mono_left tsupport_mul_subset_left)

/-! ### Compactly supported functions vanishing near $`\Gamma` -/

/-- *A compactly supported Sobolev function vanishing near {lean}`Γ` restricts into
$`W^{1,p}_{\Gamma}(\Omega)`.* Let $`1 \le p < \infty`. If $`w \in W^{1,p}(E)` vanishes almost
everywhere outside a compact set {lean}`K` disjoint from {lean}`closure Γ`, then the restriction of
{lean}`w` to any open $`\Omega` lies in $`W^{1,p}_{\Gamma}(\Omega)`. No relation between $`\Omega`
and {lean}`Γ` is assumed: a smooth cutoff equal to one on {lean}`K` and supported away from
{lean}`closure Γ` leaves {lean}`w` unchanged. This is the analogue for $`W^{1,p}_{\Gamma}` of
{name}`TauCeti.W1p.mem_w1p0Submodule_of_isCompact`. -/
theorem W1p.restrictL_mem_w1pVanishingOnSubmodule_of_isCompact (hp : p ≠ (∞ : ℝ≥0∞)) {K : Set E}
    (hK : IsCompact K) (hKΓ : Disjoint K (closure Γ)) {w : W1p mu ⊤ p}
    (hw : ∀ᵐ x ∂mu, x ∉ K → W1p.value w x = 0) :
    W1p.restrictL (le_top : Omega ≤ ⊤) w ∈ w1pVanishingOnSubmodule mu Omega p Γ := by
  -- A cutoff `χ`, equal to one near `K` and supported away from `closure Γ`.
  obtain ⟨chi, M, hchi, -, hchi_one, -, hchi_ts, hM0, hchiM, hgradM⟩ :=
    hK.exists_contDiff_cutoff_with_bounds isClosed_closure.isOpen_compl
      (subset_compl_iff_disjoint_right.2 hKΓ)
  -- Since `χ = 1` on `K`, outside of which `w` vanishes, `χ w = w`.
  have hcw : W1p.contDiffSMul chi hchi hM0 (fun x _ => hchiM x) (fun x _ => hgradM x) w = w := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_contDiffSMul_ae hchi hM0 (fun x _ => hchiM x)
      (fun x _ => hgradM x) w, ae_restrict_of_ae hw] with x h1 h2
    rw [h1]
    by_cases hxK : x ∈ K
    · have hx1 : chi x = 1 := interior_subset (hchi_one hxK)
      rw [hx1, one_smul]
    · rw [h2 hxK, smul_zero]
  rw [← hcw]
  exact W1p.restrictL_contDiffSMul_mem_w1pVanishingOnSubmodule hp hchi hM0 _ _
    (subset_compl_iff_disjoint_right.1 hchi_ts) w

/-- *A compactly supported locally Lipschitz function vanishing near {lean}`Γ` lies in
$`W^{1,p}_{\Gamma}(\Omega)`.* Let $`1 \le p < \infty`. If {lean}`G` is locally Lipschitz with
compact support disjoint from {lean}`closure Γ`, then every $`u \in W^{1,p}(\Omega)` whose value
agrees with {lean}`G` almost everywhere on $`\Omega` lies in $`W^{1,p}_{\Gamma}(\Omega)`. Unlike the
generators of $`W^{1,p}_{\Gamma}(\Omega)`, {lean}`G` need not be smooth: composites of test
functions with Lipschitz changes of variables are of this form. -/
theorem W1p.mem_w1pVanishingOnSubmodule_of_locallyLipschitz (hp : p ≠ (∞ : ℝ≥0∞)) {G : E → ℝ}
    (hG : LocallyLipschitz G) (hGc : HasCompactSupport G)
    (hGΓ : Disjoint (tsupport G) (closure Γ)) {u : W1p mu Omega p}
    (hu : W1p.value u =ᵐ[mu.restrict Omega] G) :
    u ∈ w1pVanishingOnSubmodule mu Omega p Γ := by
  have hμ : mu.restrict ((⊤ : Opens E) : Set E) = mu := by simp
  -- `G` is Lipschitz on a compact neighbourhood of its support, so its gradient is bounded.
  obtain ⟨K', hK', hGK'⟩ := exists_compact_superset hGc.isCompact
  obtain ⟨L, hL⟩ := hG.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK'
  have hbound (x : E) : ‖∇ G x‖ ≤ L := by
    rw [_root_.gradient, LinearIsometryEquiv.norm_map]
    by_cases hx : x ∈ tsupport G
    · exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.1 (hGK' hx)) hL
    · rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]
      exact L.coe_nonneg
  have hgrad : MemLp (∇ G) p mu :=
    ((hGc.fderiv ℝ).comp_left (map_zero (InnerProductSpace.toDual ℝ E).symm)).memLp_of_bound
      ((InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
        (measurable_fderiv ℝ G)).aestronglyMeasurable L (ae_of_all _ hbound)
  -- `G` is the value of some `w ∈ W^{1,p}(E)`, whose restriction to `Ω` is `u`.
  obtain ⟨w, hw, -⟩ := W1p.exists_value_gradient_ae_eq_of_locallyLipschitzOn (mu := mu) (p := p)
    (Omega := ⊤) hG.locallyLipschitzOn
    (by rw [hμ]; exact hG.continuous.memLp_of_hasCompactSupport hGc) (by rwa [hμ])
  replace hw : ⇑(W1p.value w) =ᵐ[mu] G :=
    ((ae_restrict_iff' (⊤ : Opens E).isOpen.measurableSet).1 hw).mono fun x hx => hx trivial
  have h := W1p.restrictL_mem_w1pVanishingOnSubmodule_of_isCompact (Omega := Omega) hp
    hGc.isCompact hGΓ (w := w) (hw.mono fun x hx hxK => by
      rw [hx]
      exact image_eq_zero_of_notMem_tsupport hxK)
  rwa [W1p.restrictL_eq_of_value_ae_eq le_top ((hw.filter_mono ae_restrict_le).trans hu.symm)] at h

/-- *Constants lie in $`W^{1,p}_{\emptyset}(\Omega)` on a bounded set.* For $`1 \le p < \infty` and
a bounded open set $`\Omega`, every constant function lies in $`W^{1,p}_{\emptyset}(\Omega)`. -/
theorem W1p.const_mem_w1pVanishingOnSubmodule_empty (hp : p ≠ (∞ : ℝ≥0∞))
    (hb : Bornology.IsBounded (Omega : Set E)) [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    (c : ℝ) : (W1p.const c : W1p mu Omega p) ∈ w1pVanishingOnSubmodule mu Omega p ∅ := by
  -- A multiple of a smooth bump equal to `1` on a ball containing `Ω` agrees with `c` on `Ω`.
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  let φ : ContDiffBump (0 : E) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  refine W1p.mem_w1pVanishingOnSubmodule_of_locallyLipschitz (G := fun x => c * φ x) hp
    (contDiff_const.mul (φ.contDiff (n := 1))).locallyLipschitz φ.hasCompactSupport.mul_left
    (by simp) ?_
  filter_upwards [W1p.value_const_ae (mu := mu) (Omega := Omega) (p := p) c,
    ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
  rw [hx, φ.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left R 1)
    (hR hxΩ)), mul_one]

/-! ### Shortcut instances for the Hilbert space $`W^{1,2}_{\Gamma}(\Omega)`

The instances below are {lit}`local`, so they take part in instance search only in a file that
registers them with {lit}`attribute [local instance]`, as for $`W^{1,2}_0(\Omega)`. -/

/-- Shortcut instance for the normed group structure of $`W^{1,p}_{\Gamma}(\Omega)`, the separated
form of {name}`instSeminormedAddCommGroupW1pVanishingOn`. Instance search can time out on it while
elaborating the arguments of an abstract Hilbert space lemma. -/
noncomputable local instance W1pVanishingOn.instNormedAddCommGroup :
    NormedAddCommGroup (W1pVanishingOn mu Omega p Γ) := inferInstance

/-- Shortcut instance for the Hilbert space structure of $`W^{1,2}_{\Gamma}(\Omega)`, inherited from
$`W^{1,2}(\Omega)`. A file that applies abstract Hilbert space results to
$`W^{1,2}_{\Gamma}(\Omega)` registers it together with
{name}`W1pVanishingOn.instNormedAddCommGroup`. -/
noncomputable local instance W1pVanishingOn.instInnerProductSpace :
    InnerProductSpace ℝ (W1pVanishingOn mu Omega 2 Γ) := inferInstance

end TauCeti
