/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cauchy–Riemann operator of a holomorphic vector bundle

Let $`V` be a holomorphic vector bundle over a complex manifold $`M`: a complex vector bundle with
finite-dimensional model fibre $`F` whose trivializations have holomorphic transition functions
($`\operatorname{ContMDiffVectorBundle}(1, F, V, \mathcal{I}(\mathbb{C}, E))`). Its Cauchy–Riemann
operator $`\bar{\partial}` sends a section $`\sigma` to a $`V`-valued $`(0,1)`-form. At each point
$`x` it is defined as the flat real Cauchy–Riemann operator of the frame of
$`\operatorname{trivializationAt}(F, V, x)` ({forward}`TauCeti.dbarSection`). At a point $`x` where
$`\sigma` is real differentiable, in a trivialization $`e` of the atlas, it is the $`\bar{\partial}`
of the coordinates $`z \mapsto \operatorname{pr}_2(e(z, \sigma(z)))` read back into the fibre:

$`\bar{\partial}\sigma = e^{-1} \circ \bar{\partial}(e(\sigma))`.

Two trivializations of the atlas differ by the holomorphic transition the map
$`z \mapsto \operatorname{coordChangeL}_{\mathbb{C}}(e, e', z)`
({name}`Bundle.Trivialization.coordChangeL`), and
$`\bar{\partial}(z \mapsto A(z)(g(z))) = A \circ \bar{\partial} g` for a holomorphic family $`A` of
complex linear maps
({name}`TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_clm_apply`), so for
sections real differentiable at $`x` the same formula holds in every trivialization of the atlas
({forward}`TauCeti.dbarSection_eq_symmL_comp_dbarFunction`). This is where holomorphy of the
transitions is used: for a merely smooth complex bundle the formula depends on the trivialization.

$`\bar{\partial}` is a complex linear real Cauchy–Riemann operator on $`V` for the almost complex
structure of $`M` ({forward}`TauCeti.isRealCauchyRiemannOperator_dbarSection`,
{forward}`TauCeti.isComplexLinearOperator_dbarSection`). At a point where a section is real
differentiable, $`\bar{\partial}` vanishes there exactly when the section is complex differentiable
there ({forward}`TauCeti.dbarSection_eq_zero_iff`). $`\bar{\partial}` is smooth
({forward}`TauCeti.contMDiffCovariantDerivativeOn_dbarSection`). On sections real differentiable at
$`x`, it is the flat real Cauchy–Riemann operator of any local frame around $`x`
({forward}`TauCeti.dbarSection_eq_frameCauchyRiemannOperator`). On the trivial bundle, for functions
real differentiable at $`x`, it is $`\bar{\partial}` on functions
({forward}`TauCeti.dbarSection_trivial`).

This is the converse of the holomorphic structure of a complex linear Cauchy–Riemann operator on a
line bundle
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.LineBundle")}`TauCeti.IsComplexCauchyRiemannLineOperator`):
every holomorphic bundle, such as the point twists $`L(x)` of a holomorphic line bundle
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Basic")}`TauCeti.pointTwistCore`)
and the divisor bundles $`\mathcal{O}(D)`
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Divisor")}`TauCeti.divisorCore`),
carries a smooth complex linear real Cauchy–Riemann operator, so the Fredholm theory of real
Cauchy–Riemann operators on closed Riemann surfaces applies to it. Twisting at a point and comparing
the indices of these operators is the induction step of the Riemann–Roch formula for real
Cauchy–Riemann operators (McDuff–Salamon, Theorem C.1.10).

## Main definitions

* {forward}`TauCeti.dbarSection`: the Cauchy–Riemann operator $`\bar{\partial}` of a holomorphic
  vector bundle.

## Main results

* {forward}`TauCeti.dbarSection_eq_symmL_comp_dbarFunction`:
  $`\bar{\partial}\sigma = e^{-1} \circ \bar{\partial}(e(\sigma))` at points where $`\sigma` is real
  differentiable, in every trivialization $`e` of the atlas.
* {forward}`TauCeti.isRealCauchyRiemannOperator_dbarSection` and
  {forward}`TauCeti.isComplexLinearOperator_dbarSection`: $`\bar{\partial}` is a complex linear real
  Cauchy–Riemann operator.
* {forward}`TauCeti.dbarSection_eq_zero_iff`: at a point where a section is real differentiable,
  $`\bar{\partial}` vanishes exactly when the section is complex differentiable at that point.
* {forward}`TauCeti.contMDiffCovariantDerivativeOn_dbarSection`: $`\bar{\partial}` sends
  $`C^{n + 1}` sections to $`C^n` one-forms.

## References

* D. McDuff, D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52 (2012), Appendix C.1.
* D. Huybrechts, _Complex Geometry: An Introduction_, Universitext, Springer, 2005, Section 2.6
  (the operator $`\bar{\partial}` of a holomorphic vector bundle).
-/

public section

open Bundle Filter Module Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

section Bundle

variable {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] {σ : Π x : M, V x} {x : M}

variable [∀ x, IsScalarTower ℝ ℂ (V x)] [ContMDiffVectorBundle 1 F V 𝓘(ℂ, E)]

/-- The underlying real $`C^1` vector bundle of the holomorphic vector bundle {lean}`V`. -/
local instance : ContMDiffVectorBundle 1 F V 𝓘(ℝ, E) :=
  ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ
    (inferInstance : ContMDiffVectorBundle 1 F V 𝓘(ℂ, E))

/-- *Holomorphic transitions preserve $`\bar{\partial}`.* For two trivializations of the atlas of a
holomorphic vector bundle, the $`\bar{\partial}` of the coordinates of a section, read back into the
bundle, agree at common points of their base sets: the coordinates differ by the holomorphic
transition the map $`z \mapsto \operatorname{coordChangeL}_{\mathbb{C}}(e, e', z)`
({name}`Bundle.Trivialization.coordChangeL`), whose variation has no $`(0,1)`-part. -/
theorem _root_.Bundle.Trivialization.symmL_comp_dbarFunction_eq (e e' : Trivialization F (π F V))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet)
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    (e'.symmL ℝ x).comp ((ofComplexManifold E M).dbarFunction (fun z ↦ (e' ⟨z, σ z⟩).2) x) =
      (e.symmL ℝ x).comp ((ofComplexManifold E M).dbarFunction (fun z ↦ (e ⟨z, σ z⟩).2) x) := by
  set C : M → F →L[ℂ] F := fun z ↦ (e.coordChangeL ℂ e' z : F →L[ℂ] F)
  have hU : e.baseSet ∩ e'.baseSet ∈ 𝓝 x :=
    (e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hx, hx'⟩
  have hC : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F →L[ℂ] F) C x :=
    ((contMDiffOn_coordChangeL (IB := 𝓘(ℂ, E)) (n := 1) e e').contMDiffAt hU).mdifferentiableAt
      one_ne_zero
  -- Near `x`, the coordinates in `e'` are the transition applied to the coordinates in `e`.
  have heq : (fun z ↦ C z ((e ⟨z, σ z⟩).2)) =ᶠ[𝓝 x] fun z ↦ (e' ⟨z, σ z⟩).2 :=
    eventually_of_mem hU fun z hz ↦ by
      simp only [C, ContinuousLinearEquiv.coe_coe, e.coordChangeL_apply e' hz,
        e.symm_apply_apply_mk hz.1]
  rw [← heq.dbarFunction_eq,
    dbarFunction_ofComplexManifold_clm_apply hC
      ((e.mdifferentiableAt_section_iff 𝓘(ℝ, E) σ hx).1 hσ)]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', C,
    ContinuousLinearEquiv.coe_coe, e.coordChangeL_apply e' ⟨hx, hx'⟩, e'.symmL_apply hx',
    e.symmL_apply hx, e'.symm_apply_apply_mk hx']

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]

variable [FiniteDimensional ℂ F]

variable (E F) in
/-- *The Cauchy–Riemann operator $`\bar{\partial}` of a holomorphic vector bundle.* At each point
{lean}`x` it is the flat real Cauchy–Riemann operator of the frame of {lean}`trivializationAt F V x`
for the basis {lean}`Module.finBasis ℝ F`. Where the section is real differentiable at {lean}`x`, it
is the $`\bar{\partial}` of the coordinates of the section in {lean}`trivializationAt F V x`, read
back into the fibre {lean}`V x`
({forward}`TauCeti.dbarSection_eq_symmL_comp_dbarFunction_trivializationAt`). Since the transitions
of the atlas are holomorphic, the same formula then holds in every trivialization of the atlas whose
base set contains {lean}`x` ({forward}`TauCeti.dbarSection_eq_symmL_comp_dbarFunction`).
-/
def dbarSection (σ : Π x : M, V x) (x : M) : TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x :=
  Manifold.frameCauchyRiemannOperator (ofComplexManifold E M) (Module.finBasis ℝ F)
    (trivializationAt F V x) σ x

variable (E F) in
/-- At {lean}`x`, $`\bar{\partial}` is the flat real Cauchy–Riemann operator of the frame of
{lean}`trivializationAt F V x` for the basis {lean}`Module.finBasis ℝ F`. -/
theorem dbarSection_def (σ : Π x : M, V x) (x : M) :
    dbarSection E F σ x = Manifold.frameCauchyRiemannOperator (ofComplexManifold E M)
      (Module.finBasis ℝ F) (trivializationAt F V x) σ x :=
  (rfl)

/-- At a point {lean}`x` where the section is real differentiable, $`\bar{\partial}` is the
$`\bar{\partial}` of the coordinates of the section in {lean}`trivializationAt F V x`, read back
into the fibre. -/
theorem dbarSection_eq_symmL_comp_dbarFunction_trivializationAt
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    dbarSection E F σ x = ((trivializationAt F V x).symmL ℝ x).comp
      ((ofComplexManifold E M).dbarFunction (fun z ↦ (trivializationAt F V x ⟨z, σ z⟩).2) x) := by
  rw [dbarSection_def]
  exact Manifold.frameCauchyRiemannOperator_eq_symmL_comp_dbarFunction _ _
    (FiberBundle.mem_baseSet_trivializationAt' x) hσ

/-- $`\bar{\partial}` of a holomorphic vector bundle is a real Cauchy–Riemann operator: at each
point it is the flat real Cauchy–Riemann operator of the frame of
$`\operatorname{trivializationAt}(F, V, x)`. -/
theorem isRealCauchyRiemannOperator_dbarSection :
    IsRealCauchyRiemannOperator F (ofComplexManifold E M) (dbarSection E F (V := V)) where
  isZeroOneForm _ _ := Manifold.isZeroOneForm_frameCauchyRiemannOperator _
  add hσ hσ' := Manifold.frameCauchyRiemannOperator_add _
    (FiberBundle.mem_baseSet_trivializationAt' _) hσ hσ'
  leibniz hσ hg := Manifold.frameCauchyRiemannOperator_leibniz _
    (FiberBundle.mem_baseSet_trivializationAt' _) hσ hg

/-- $`\bar{\partial}` of a holomorphic vector bundle is complex linear. -/
theorem isComplexLinearOperator_dbarSection :
    IsComplexLinearOperator F (dbarSection E F (V := V)) := by
  refine isRealCauchyRiemannOperator_dbarSection.isComplexLinearOperator fun σ x hσ ↦ ?_
  have hx : x ∈ (trivializationAt F V x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  -- On the base set, the coordinates of `i • σ` are `i` times those of `σ`.
  have hcoord : (fun z ↦ (trivializationAt F V x ⟨z, (Complex.I • σ) z⟩).2) =ᶠ[𝓝 x]
      Complex.I • fun z ↦ (trivializationAt F V x ⟨z, σ z⟩).2 :=
    eventually_of_mem ((trivializationAt F V x).open_baseSet.mem_nhds hx) fun z hz ↦ by
      have h := ((trivializationAt F V x).linearMapAt ℂ z).map_smul Complex.I (σ z)
      rw [(trivializationAt F V x).coe_linearMapAt_of_mem hz] at h
      exact h
  -- Multiplication by `i` is a real linear map of `F`, so it preserves real differentiability.
  have hIg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F)
      (Complex.I • fun z ↦ (trivializationAt F V x ⟨z, σ z⟩).2) x :=
    ((Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ).mdifferentiableAt.comp x
      (((trivializationAt F V x).mdifferentiableAt_section_iff 𝓘(ℝ, E) σ hx).1 hσ)
  have hIσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% (Complex.I • σ)) x :=
    ((trivializationAt F V x).mdifferentiableAt_section_iff 𝓘(ℝ, E) _ hx).2
      (hIg.congr_of_eventuallyEq hcoord)
  rw [dbarSection_eq_symmL_comp_dbarFunction_trivializationAt hσ,
    dbarSection_eq_symmL_comp_dbarFunction_trivializationAt hIσ, hcoord.dbarFunction_eq,
    dbarFunction_const_smul]
  ext v
  simp [(trivializationAt F V x).symmL_apply_smul hx]

/-- *The kernel of $`\bar{\partial}` at a point.* At a point where a section is real differentiable,
$`\bar{\partial}` vanishes there exactly when the section is complex differentiable there. -/
theorem dbarSection_eq_zero_iff
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    dbarSection E F σ x = 0 ↔
      MDifferentiableAt 𝓘(ℂ, E) (𝓘(ℂ, E).prod 𝓘(ℂ, F)) (T% σ) x := by
  have hx : x ∈ (trivializationAt F V x).baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  rw [dbarSection_eq_symmL_comp_dbarFunction_trivializationAt hσ,
    (trivializationAt F V x).mdifferentiableAt_section_iff 𝓘(ℂ, E) σ hx,
    ← dbarFunction_ofComplexManifold_eq_zero_iff
      (((trivializationAt F V x).mdifferentiableAt_section_iff 𝓘(ℝ, E) σ hx).1 hσ)]
  -- `e.symmL ℝ x` is injective, with left inverse `e.continuousLinearMapAt ℝ x`.
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ContinuousLinearMap.comp_zero]⟩
  ext v
  have hv := congrArg ((trivializationAt F V x).continuousLinearMapAt ℝ x)
    (DFunLike.congr_fun h v)
  simpa [(trivializationAt F V x).continuousLinearMapAt_symmL hx] using hv

/-- *$`\bar{\partial}` in any trivialization.* On a holomorphic vector bundle, at a point {lean}`x`
of the base set of any trivialization {lean}`e` of the atlas where the section is real
differentiable, $`\bar{\partial}` is the $`\bar{\partial}` of the coordinates of the section in
{lean}`e`, read back into the fibre. -/
theorem dbarSection_eq_symmL_comp_dbarFunction (e : Trivialization F (π F V))
    [MemTrivializationAtlas e] (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    dbarSection E F σ x =
      (e.symmL ℝ x).comp ((ofComplexManifold E M).dbarFunction (fun z ↦ (e ⟨z, σ z⟩).2) x) := by
  rw [dbarSection_eq_symmL_comp_dbarFunction_trivializationAt hσ,
    e.symmL_comp_dbarFunction_eq _ hx (FiberBundle.mem_baseSet_trivializationAt' x) hσ]

/-- *$`\bar{\partial}` in any local frame.* On a holomorphic vector bundle, at a point {lean}`x` of
the base set of any trivialization {lean}`e` of the atlas where the section is real differentiable,
$`\bar{\partial}` is the flat real Cauchy–Riemann operator of the frame of {lean}`e` and of any real
basis of the model fibre. -/
theorem dbarSection_eq_frameCauchyRiemannOperator {ι : Type*} [Fintype ι] (b : Basis ι ℝ F)
    (e : Trivialization F (π F V)) [MemTrivializationAtlas e] (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) x) :
    dbarSection E F σ x = Manifold.frameCauchyRiemannOperator (ofComplexManifold E M) b e σ x := by
  rw [dbarSection_eq_symmL_comp_dbarFunction e hx hσ,
    Manifold.frameCauchyRiemannOperator_eq_symmL_comp_dbarFunction b e hx hσ]

/-- *$`\bar{\partial}` of a holomorphic vector bundle is smooth*: on a $`C^k` holomorphic vector
bundle with $`n + 1 \le k`, it sends $`C^{n + 1}` sections to $`C^n` one-forms. -/
theorem contMDiffCovariantDerivativeOn_dbarSection [FiniteDimensional ℂ E] {n k : ℕ∞ω}
    [hV : ContMDiffVectorBundle k F V 𝓘(ℂ, E)] (hn : n + 1 ≤ ∞) (hk : n + 1 ≤ k) :
    ContMDiffCovariantDerivativeOn F n (dbarSection E F (V := V)) univ := by
  have : ContMDiffVectorBundle k F V 𝓘(ℝ, E) :=
    ContMDiffVectorBundle.restrictScalars_modelWithCornersSelf ℝ hV
  have hn' : n ≤ ∞ := le_self_add.trans hn
  refine ⟨fun {σ} hσ x₀ _ ↦ ?_⟩
  have hx₀ : x₀ ∈ (trivializationAt F V x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x₀
  -- On the base set of `trivializationAt F V x₀`, `∂bar` is the flat operator of its frame.
  have hfr := ((Manifold.contMDiffCovariantDerivativeOn_frameCovariantDerivative
    (I := 𝓘(ℝ, E)) (Module.finBasis ℝ F) (e := trivializationAt F V x₀) hn hk).zeroOnePart
    (ofComplexManifold E M) hn').contMDiff (hσ.mono (subset_univ _))
  refine ((hfr.congr fun y hy ↦ ?_).contMDiffAt
    ((trivializationAt F V x₀).open_baseSet.mem_nhds hx₀)).contMDiffWithinAt
  have hσy : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% σ) y :=
    ((hσ y (mem_univ y)).contMDiffAt univ_mem).mdifferentiableAt
      (by simp)
  rw [dbarSection_eq_frameCauchyRiemannOperator (Module.finBasis ℝ F) _ hy hσy,
    Manifold.frameCauchyRiemannOperator_apply]

end Bundle

/-- *The trivial bundle.* On the trivial bundle $`M \times F`, whose sections are the functions
$`M \to F`, at a point {lean}`x` where the function is real differentiable, $`\bar{\partial}` is the
operator $`\bar{\partial}` on functions. -/
theorem dbarSection_trivial [FiniteDimensional ℂ F] {σ : M → F} {x : M}
    (hσ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) σ x) :
    dbarSection E F (V := Bundle.Trivial M F) σ x =
      (ofComplexManifold E M).dbarFunction σ x := by
  rw [dbarSection_eq_symmL_comp_dbarFunction_trivializationAt
    (Trivial.mdifferentiableAt_section_iff.2 hσ)]
  ext v
  simp [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply]

end TauCeti
