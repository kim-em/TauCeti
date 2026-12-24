/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Embedding
public import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# The homogeneous Sobolev space $`D^{1,p}_0(\Omega)`

This file constructs the homogeneous Sobolev space $`D^{1,p}_0(\Omega)`: the completion of the test
functions $`C_c^{\infty}(\Omega)` for the gradient norm $`\|\nabla\varphi\|_p` alone, with no $`L^p`
norm of $`\varphi` itself. On the whole space $`\Omega = E`, with $`p = 2` and $`n = \dim E \ge 3`,
this is the space $`D^{1,2}(\mathbb{R}^n)` on which the sharp Sobolev inequality
$`a_n \int |\nabla u|^2 \ge Y(S^n) \|u\|^2_{2n/(n-2)}` of the Yamabe problem is stated, and on which
its extremals, the bubbles, are classified. It is the natural domain of that inequality rather than
$`W^{1,2}(\mathbb{R}^n)`: neither side involves $`\|u\|_2`, both are invariant under the dilations
$`u \mapsto \lambda^{(n-2)/2} u(\lambda \cdot)`, and the bubbles are not square integrable in
dimensions $`3` and $`4`.

## The construction

The space is realized concretely as the closure {forward}`TauCeti.d1p0Submodule` of the gradients
$`\nabla\varphi` of test functions in $`L^p(\Omega, E)`. An element is therefore recorded by its
gradient field, the norm of {forward}`TauCeti.D1p0` is exactly the $`L^p` norm of that gradient, the
space is complete, and for $`p = 2` it is a Hilbert space with inner product
$`\langle u, v\rangle = \int_\Omega \langle \nabla u, \nabla v\rangle`, inherited from
$`L^2(\Omega, E)`. The construction only assumes the measure finite on compact sets, for which
$`\|\nabla\varphi\|_p` is merely a seminorm on $`C_c^{\infty}(\Omega)`. When the measure has full
support, for instance a Haar measure, and $`E` has positive dimension, it is a norm, and the closure
is the completion of $`C_c^{\infty}(\Omega)` for it. In general the closure is the completion of the
quotient of $`C_c^{\infty}(\Omega)` by the kernel of the seminorm.

## The Sobolev embedding

That an element of the completion is a function at all is the content of the
Gagliardo--Nirenberg--Sobolev inequality $`\|\varphi\|_{p^\star} \le C \|\nabla\varphi\|_p`, for
$`1 \le p` and the Sobolev conjugate $`1/p^\star + 1/n = 1/p` with $`p^\star \ne \infty`. It extends
$`\varphi \mapsto \varphi` to a continuous $`\mathbb{R}`-linear map
{forward}`TauCeti.D1p0.sobolevEmbeddingL` from $`D^{1,p}_0(\Omega)` to $`L^{p^\star}(\Omega)`. The
extension is not formal in one respect: injectivity. An $`L^{p^\star}` limit of test functions
whose gradients converge in $`L^p` has the limit of the gradients as its weak gradient
({forward}`TauCeti.D1p0.hasWeakFDerivOn_sobolevEmbeddingL`), because the integration-by-parts
identities against a fixed test function pass to the limit in both exponents at once. Since weak
gradients are unique, a vanishing image forces a vanishing gradient, so the map is injective
({forward}`TauCeti.D1p0.sobolevEmbeddingL_injective`): $`D^{1,p}_0(\Omega)` is a space of
$`L^{p^\star}` functions with $`L^p` weak gradients, not merely an abstract completion.

## Main declarations

* {forward}`TauCeti.d1p0Submodule` and {forward}`TauCeti.D1p0`: the space $`D^{1,p}_0(\Omega)`,
  complete for the gradient norm, with the dense linear map {forward}`TauCeti.D1p0.ofTestFunctionₗ`
  from the test functions ({forward}`TauCeti.D1p0.denseRange_ofTestFunctionₗ`,
  {forward}`TauCeti.D1p0.norm_ofTestFunctionₗ`).
* {forward}`TauCeti.mapsTo_d1p0Submodule` and {forward}`TauCeti.D1p0.ofLpEquiv`: a linear isometric
  equivalence of $`L^p(\Omega, E)` that maps test-function gradients to test-function gradients, as
  does its inverse, restricts to $`D^{1,p}_0(\Omega)`. Translations and dilations of the whole space
  act this way.
* {forward}`TauCeti.D1p0.inner_def` and {forward}`TauCeti.D1p0.inner_ofTestFunctionₗ`: the Hilbert
  space structure of $`D^{1,2}_0(\Omega)`.
* {forward}`TauCeti.D1p0.sobolevEmbeddingL`: the Sobolev embedding
  $`D^{1,p}_0(\Omega) \to L^{p^\star}(\Omega)`, continuous and $`\mathbb{R}`-linear, with
  {forward}`TauCeti.D1p0.sobolevEmbeddingL_ofTestFunctionₗ` (it is the identity on test functions),
  {forward}`TauCeti.D1p0.norm_sobolevEmbeddingL_le` (the Gagliardo--Nirenberg--Sobolev bound),
  {forward}`TauCeti.D1p0.hasWeakFDerivOn_sobolevEmbeddingL` (the element is the weak gradient of its
  image) and {forward}`TauCeti.D1p0.sobolevEmbeddingL_injective`.

## References

* E. H. Lieb and M. Loss, _Analysis_, 2nd ed., Graduate Studies in Mathematics 14, AMS (2001),
  Sections 8.2 and 8.3, for the homogeneous space $`D^1(\mathbb{R}^n)` of functions vanishing at
  infinity with square-integrable gradient, and Sobolev's inequality on it.
* M. Struwe, _Variational Methods_, 4th ed., Springer (2008), for $`D^{1,2}_0(\Omega)` as the
  completion of $`C_c^{\infty}(\Omega)` in the Dirichlet norm.
* J. M. Lee and T. H. Parker, _The Yamabe problem_, Bull. Amer. Math. Soc. 17 (1987), 37–91, for
  the role of this space in the Yamabe problem.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} {Omega : Opens E} {p : ENNReal}
  [Fact (1 ≤ p)]

/-! ### The space $`D^{1,p}_0(\Omega)` -/

section Space

variable [IsFiniteMeasureOnCompacts mu]

/-- *The homogeneous Sobolev space $`D^{1,p}_0(\Omega)`*, as a closed subspace of $`L^p(\Omega, E)`:
the closure of the gradients $`\nabla\varphi` of the test functions
$`\varphi \in C_c^{\infty}(\Omega)`, each element being recorded by its gradient field. When
{lean}`mu` has full support, for instance a Haar measure, and {lean}`E` has positive dimension, it
is the completion of $`C_c^{\infty}(\Omega)` for the gradient norm. -/
def d1p0Submodule (mu : Measure E) [IsFiniteMeasureOnCompacts mu] (Omega : Opens E) (p : ENNReal)
    [Fact (1 ≤ p)] : ClosedSubmodule ℝ (Lp E p (mu.restrict Omega)) :=
  (LinearMap.range (gradientTestFunctionLpₗ mu Omega p)).closure

/-- $`D^{1,p}_0(\Omega)` is the closure of the set of gradients of test functions. -/
theorem coe_d1p0Submodule :
    (d1p0Submodule mu Omega p : Set (Lp E p (mu.restrict Omega))) =
      closure (Set.range (gradientTestFunctionLp (mu := mu) (Omega := Omega) p)) := by
  rw [d1p0Submodule, Submodule.coe_closure, LinearMap.coe_range]
  congr 2
  exact funext (gradientTestFunctionLpₗ_apply p)

/-- *The homogeneous Sobolev space $`D^{1,p}_0(\Omega)`*, the closure in $`L^p(\Omega, E)` of the
gradients of the test functions $`C_c^{\infty}(\Omega)`, which is their completion for the gradient
norm $`\|\nabla\varphi\|_p` when {lean}`mu` has full support and {lean}`E` has positive dimension.
An element is its gradient field in $`L^p(\Omega, E)`. For a Haar measure {lean}`mu` and a Sobolev
conjugate $`p^\star \ne \infty`, the function it represents is its image under
{forward}`TauCeti.D1p0.sobolevEmbeddingL`. -/
abbrev D1p0 (mu : Measure E) [IsFiniteMeasureOnCompacts mu] (Omega : Opens E) (p : ENNReal)
    [Fact (1 ≤ p)] := (d1p0Submodule mu Omega p).toSubmodule

/-- Shortcut instance for the norm of $`D^{1,p}_0(\Omega)`, inherited from $`L^p(\Omega, E)`.
Instance search can time out on it while the measure and the open set are still metavariables. -/
instance D1p0.instNormedAddCommGroup : NormedAddCommGroup (D1p0 mu Omega p) := inferInstance

/-- Shortcut instance for the scalar action of $`D^{1,p}_0(\Omega)`, inherited from
$`L^p(\Omega, E)`. -/
instance D1p0.instNormedSpace : NormedSpace ℝ (D1p0 mu Omega p) := inferInstance

/-- $`D^{1,p}_0(\Omega)` is complete: it is a closed subspace of the complete space
$`L^p(\Omega, E)`. -/
instance : CompleteSpace (D1p0 mu Omega p) :=
  (d1p0Submodule mu Omega p).isClosed.completeSpace_coe

/-- *The test functions inside $`D^{1,p}_0(\Omega)`*: the dense linear map sending
$`\varphi \in C_c^{\infty}(\Omega)` to its gradient $`\nabla\varphi`. It is injective when the
gradient seminorm is a norm, for instance when {lean}`mu` has full support and {lean}`E` has
positive dimension. -/
def D1p0.ofTestFunctionₗ (mu : Measure E) [IsFiniteMeasureOnCompacts mu] (Omega : Opens E)
    (p : ENNReal) [Fact (1 ≤ p)] : 𝓓(Omega, ℝ) →ₗ[ℝ] D1p0 mu Omega p where
  toFun phi := ⟨gradientTestFunctionLp p phi,
    Submodule.mem_closure_iff.2
      (Submodule.le_topologicalClosure _ ⟨phi, gradientTestFunctionLpₗ_apply p phi⟩)⟩
  map_add' phi psi := Subtype.ext (gradientTestFunctionLp_add p phi psi)
  map_smul' c phi := Subtype.ext (gradientTestFunctionLp_smul p c phi)

@[simp]
theorem D1p0.coe_ofTestFunctionₗ (phi : 𝓓(Omega, ℝ)) :
    (D1p0.ofTestFunctionₗ mu Omega p phi : Lp E p (mu.restrict Omega)) =
      gradientTestFunctionLp p phi := by
  simp [D1p0.ofTestFunctionₗ]

/-- *Test gradients restrict into $`D^{1,p}_0(\Omega)`.* A class $`f \in L^p(\mu; E)` equal on
$`\Omega` to the gradient of a test function $`\varphi \in C_c^{\infty}(\Omega)` lies in
$`D^{1,p}_0(\Omega)` once moved to $`L^p(\Omega, E)`, where that space lives. -/
theorem LpToLpRestrictCLM_mem_d1p0Submodule_of_ae_eq_gradient {f : Lp E p mu}
    (phi : 𝓓(Omega, ℝ)) (hf : f =ᵐ[mu.restrict Omega] ∇ (phi : E → ℝ)) :
    LpToLpRestrictCLM E E ℝ mu p (Omega : Set E) f ∈ d1p0Submodule mu Omega p := by
  have heq : LpToLpRestrictCLM E E ℝ mu p (Omega : Set E) f =
      (D1p0.ofTestFunctionₗ mu Omega p phi : Lp E p (mu.restrict Omega)) := by
    rw [D1p0.coe_ofTestFunctionₗ]
    refine Lp.ext ?_
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (Omega : Set E) f, hf,
      gradientTestFunctionLp_apply_ae p phi] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃]
  rw [heq]
  exact (D1p0.ofTestFunctionₗ mu Omega p phi).property

/-- The norm of a test function in $`D^{1,p}_0(\Omega)` is the $`L^p` norm of its derivative. -/
theorem D1p0.norm_ofTestFunctionₗ (phi : 𝓓(Omega, ℝ)) :
    ‖D1p0.ofTestFunctionₗ mu Omega p phi‖ = (eLpNorm (fderiv ℝ (phi : E → ℝ)) p mu).toReal := by
  rw [← Submodule.norm_coe, D1p0.coe_ofTestFunctionₗ, ← toReal_eNorm,
    enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]

/-- The test functions are dense in $`D^{1,p}_0(\Omega)`. -/
theorem D1p0.denseRange_ofTestFunctionₗ : DenseRange (D1p0.ofTestFunctionₗ mu Omega p) := by
  intro u
  have hu : (u : Lp E p (mu.restrict Omega)) ∈ (d1p0Submodule mu Omega p : Set _) := u.property
  rw [coe_d1p0Submodule] at hu
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage,
    ← Set.range_comp]
  convert hu using 3
  exact funext D1p0.coe_ofTestFunctionₗ

/-- A continuous map of $`L^p(\Omega, E)` that sends the gradient of every test function to the
gradient of a test function preserves $`D^{1,p}_0(\Omega)`. -/
theorem mapsTo_d1p0Submodule {T : Lp E p (mu.restrict Omega) → Lp E p (mu.restrict Omega)}
    (hT : Continuous T)
    (hgrad : ∀ phi : 𝓓(Omega, ℝ), ∃ psi : 𝓓(Omega, ℝ),
      T (gradientTestFunctionLp p phi) = gradientTestFunctionLp p psi) :
    MapsTo T (d1p0Submodule mu Omega p : Set _) (d1p0Submodule mu Omega p : Set _) := by
  rw [coe_d1p0Submodule]
  refine MapsTo.closure ?_ hT
  rintro _ ⟨phi, rfl⟩
  obtain ⟨psi, h⟩ := hgrad phi
  exact h ▸ mem_range_self psi

/-- A linear isometric equivalence of $`L^p(\Omega, E)` which, together with its inverse, preserves
$`D^{1,p}_0(\Omega)` restricts to a linear isometric equivalence of $`D^{1,p}_0(\Omega)`. -/
def D1p0.ofLpEquiv (T : Lp E p (mu.restrict Omega) ≃ₗᵢ[ℝ] Lp E p (mu.restrict Omega))
    (hT : MapsTo T (d1p0Submodule mu Omega p : Set _) (d1p0Submodule mu Omega p : Set _))
    (hT' : MapsTo T.symm (d1p0Submodule mu Omega p : Set _) (d1p0Submodule mu Omega p : Set _)) :
    D1p0 mu Omega p ≃ₗᵢ[ℝ] D1p0 mu Omega p where
  toFun u := ⟨T u, hT u.property⟩
  invFun u := ⟨T.symm u, hT' u.property⟩
  left_inv u := Subtype.ext (T.symm_apply_apply (u : Lp E p (mu.restrict Omega)))
  right_inv u := Subtype.ext (T.apply_symm_apply (u : Lp E p (mu.restrict Omega)))
  map_add' _ _ := Subtype.ext (map_add T _ _)
  map_smul' _ _ := Subtype.ext (map_smul T _ _)
  norm_map' u := T.norm_map (u : Lp E p (mu.restrict Omega))

/-- The restriction {name}`TauCeti.D1p0.ofLpEquiv` acts on the recorded gradient by the original
equivalence. -/
@[simp]
theorem D1p0.coe_ofLpEquiv (T : Lp E p (mu.restrict Omega) ≃ₗᵢ[ℝ] Lp E p (mu.restrict Omega))
    (hT : MapsTo T (d1p0Submodule mu Omega p : Set _) (d1p0Submodule mu Omega p : Set _))
    (hT' : MapsTo T.symm (d1p0Submodule mu Omega p : Set _) (d1p0Submodule mu Omega p : Set _))
    (u : D1p0 mu Omega p) :
    (D1p0.ofLpEquiv T hT hT' u : Lp E p (mu.restrict Omega)) = T u :=
  (rfl)

/-- The inverse of the restriction {name}`TauCeti.D1p0.ofLpEquiv` acts on the recorded gradient by
the inverse of the original equivalence. -/
@[simp]
theorem D1p0.coe_ofLpEquiv_symm
    (T : Lp E p (mu.restrict Omega) ≃ₗᵢ[ℝ] Lp E p (mu.restrict Omega))
    (hT : MapsTo T (d1p0Submodule mu Omega p : Set _) (d1p0Submodule mu Omega p : Set _))
    (hT' : MapsTo T.symm (d1p0Submodule mu Omega p : Set _) (d1p0Submodule mu Omega p : Set _))
    (u : D1p0 mu Omega p) :
    ((D1p0.ofLpEquiv T hT hT').symm u : Lp E p (mu.restrict Omega)) = T.symm u :=
  (rfl)

/-! ### The Hilbert space $`D^{1,2}_0(\Omega)` -/

/-- The inner product of $`D^{1,2}_0(\Omega)` is the Dirichlet inner product
$`\int_\Omega \langle \nabla u, \nabla v\rangle`. -/
theorem D1p0.inner_def (u v : D1p0 mu Omega 2) :
    ⟪u, v⟫_ℝ = ∫ x in Omega, ⟪(u : Lp E 2 (mu.restrict Omega)) x,
      (v : Lp E 2 (mu.restrict Omega)) x⟫_ℝ ∂mu := by
  rw [Submodule.coe_inner, L2.inner_def]

/-- On test functions, the inner product of $`D^{1,2}_0(\Omega)` is
$`\int \langle \nabla\varphi, \nabla\psi\rangle`. -/
theorem D1p0.inner_ofTestFunctionₗ (phi psi : 𝓓(Omega, ℝ)) :
    ⟪D1p0.ofTestFunctionₗ mu Omega 2 phi, D1p0.ofTestFunctionₗ mu Omega 2 psi⟫_ℝ =
      ∫ x, ⟪∇ (phi : E → ℝ) x, ∇ (psi : E → ℝ) x⟫_ℝ ∂mu := by
  rw [D1p0.inner_def]
  refine (integral_congr_ae ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_)
  · filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 phi,
      gradientTestFunctionLp_apply_ae (mu := mu) 2 psi] with x hphi hpsi
    rw [D1p0.coe_ofTestFunctionₗ, D1p0.coe_ofTestFunctionₗ, hphi, hpsi]
  · rw [Function.notMem_support.1 fun h => hx (support_gradient_testFunction_subset phi h),
      inner_zero_left]

end Space

/-! ### The Sobolev embedding $`D^{1,p}_0(\Omega) \hookrightarrow L^{p^\star}(\Omega)` -/

variable [mu.IsAddHaarMeasure] {pstar : ENNReal}

/-- *The Sobolev embedding $`D^{1,p}_0(\Omega) \to L^{p^\star}(\Omega)`*, for $`1 \le p` and the
Sobolev conjugate $`1/p^\star + 1/n = 1/p`: the extension by continuity of
$`\varphi \mapsto \varphi` from the test functions, along the Gagliardo--Nirenberg--Sobolev
inequality. It sends an element of $`D^{1,p}_0(\Omega)` to the function whose weak gradient it is
({forward}`TauCeti.D1p0.hasWeakFDerivOn_sobolevEmbeddingL`), and it is injective
({forward}`TauCeti.D1p0.sobolevEmbeddingL_injective`). The results about it assume
$`p^\star \ne \infty`, the hypothesis of Mathlib's
{name}`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`; for $`p^\star = \infty` the definition takes
an unspecified value. -/
def D1p0.sobolevEmbeddingL (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    D1p0 mu Omega p →L[ℝ] Lp ℝ pstar (mu.restrict Omega) :=
  letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  (testFunctionLpₗ mu Omega pstar).extendOfNorm (D1p0.ofTestFunctionₗ mu Omega p)

/-- The Gagliardo--Nirenberg--Sobolev bound in the form consumed by
{name}`LinearMap.extendOfNorm`. -/
private theorem D1p0.norm_testFunctionLp_le (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (phi : 𝓓(Omega, ℝ)) :
    ‖testFunctionLpₗ mu Omega pstar phi‖ ≤
      SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖D1p0.ofTestFunctionₗ mu Omega p phi‖ := by
  rw [testFunctionLpₗ_apply, ← Submodule.norm_coe, D1p0.coe_ofTestFunctionₗ]
  exact norm_testFunctionLp_le_mul_norm_gradientTestFunctionLp hpstar hexp phi

/-- The Sobolev embedding is the identity on test functions: it sends the gradient $`\nabla\varphi`
of a test function to the class of $`\varphi` itself. -/
@[simp]
theorem D1p0.sobolevEmbeddingL_ofTestFunctionₗ (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (phi : 𝓓(Omega, ℝ)) :
    D1p0.sobolevEmbeddingL hexp (D1p0.ofTestFunctionₗ mu Omega p phi) =
      testFunctionLp pstar phi := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  exact (LinearMap.extendOfNorm_eq (D1p0.denseRange_ofTestFunctionₗ (mu := mu) (Omega := Omega))
    ⟨_, D1p0.norm_testFunctionLp_le hpstar hexp⟩ phi).trans (testFunctionLpₗ_apply pstar phi)

/-- Simultaneous $`L^{p^\star}` convergence of test functions to {lean}`f` and $`L^p` convergence of
their gradients to {lean}`g` represent {lean}`f` by an element of $`D^{1,p}_0(\Omega)` with recorded
gradient {lean}`g`. No classical differentiability of {lean}`f` is required. -/
theorem D1p0.exists_sobolevEmbeddingL_ae_eq_of_tendsto (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {f : E → ℝ} {g : E → E} (hf : MemLp f pstar (mu.restrict Omega))
    (hg : MemLp g p (mu.restrict Omega)) (phi : ℕ → 𝓓(Omega, ℝ))
    (hfun : Filter.Tendsto (fun n ↦ eLpNorm ((phi n : E → ℝ) - f)
      pstar (mu.restrict Omega)) Filter.atTop (𝓝 0))
    (hgrad : Filter.Tendsto (fun n ↦ eLpNorm (∇ (phi n : E → ℝ) - g)
      p (mu.restrict Omega)) Filter.atTop (𝓝 0)) :
    ∃ u : D1p0 mu Omega p,
      (D1p0.sobolevEmbeddingL hexp u : E → ℝ) =ᵐ[mu.restrict Omega] f ∧
      (u : Lp E p (mu.restrict Omega)) =ᵐ[mu.restrict Omega] g := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  let G := hg.toLp g
  have hseq : Filter.Tendsto (fun n ↦ gradientTestFunctionLp (mu := mu) p (phi n))
      Filter.atTop (𝓝 G) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hg).mpr
    convert hgrad using 1
    funext n
    exact eLpNorm_congr_ae (by
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) p (phi n)] with x hx
      exact congrArg (· - g x) hx)
  -- The limiting gradient lies in the closed space generated by test-function gradients.
  have hG : G ∈ (d1p0Submodule mu Omega p : Set _) := by
    rw [coe_d1p0Submodule]
    exact isClosed_closure.mem_of_tendsto hseq
      (Filter.Eventually.of_forall fun n ↦ subset_closure ⟨phi n, rfl⟩)
  let u : D1p0 mu Omega p := ⟨G, hG⟩
  refine ⟨u, ?_, hg.coeFn_toLp⟩
  have huseq : Filter.Tendsto (fun n ↦ D1p0.ofTestFunctionₗ mu Omega p (phi n))
      Filter.atTop (𝓝 u) := by
    apply tendsto_subtype_rng.mpr
    simpa only [D1p0.coe_ofTestFunctionₗ] using hseq
  have hfseq : Filter.Tendsto (fun n ↦ testFunctionLp (mu := mu) pstar (phi n))
      Filter.atTop (𝓝 (hf.toLp f)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ hf).mpr
    convert hfun using 1
    funext n
    exact eLpNorm_congr_ae (by
      filter_upwards [testFunctionLp_apply_ae (mu := mu) pstar (phi n)] with x hx
      exact congrArg (· - f x) hx)
  -- Continuity of the embedding identifies its image with the limit of the functions.
  have hemb := ((D1p0.sobolevEmbeddingL (mu := mu) (Omega := Omega) hexp).continuous.tendsto
    u).comp huseq
  simp only [Function.comp_def, D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar] at hemb
  rw [tendsto_nhds_unique hemb hfseq]
  exact hf.coeFn_toLp

/-- *The Gagliardo--Nirenberg--Sobolev inequality on $`D^{1,p}_0(\Omega)`*:
$`\|u\|_{p^\star} \le C \|\nabla u\|_p`, with Mathlib's constant
{name}`MeasureTheory.SNormLESNormFDerivOfEqConst`, which depends only on {lean}`E`, {lean}`mu` and
{lean}`p`. -/
theorem D1p0.norm_sobolevEmbeddingL_le (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    ‖D1p0.sobolevEmbeddingL hexp u‖ ≤ SNormLESNormFDerivOfEqConst ℝ mu p.toReal * ‖u‖ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  exact LinearMap.norm_extendOfNorm_apply_le
    (D1p0.denseRange_ofTestFunctionₗ (mu := mu) (Omega := Omega)) _
    (D1p0.norm_testFunctionLp_le hpstar hexp) u

/-- The pairing of $`u \in D^{1,p}_0(\Omega)` against a test function $`\varphi` in a direction
{lean}`w` that expresses the weak-derivative identity
$`\int (\partial_w \varphi) u = -\int \varphi \langle \nabla u, w\rangle` is a continuous function
of $`u`, once $`u` is read in $`L^{p^\star}(\Omega)` through the Sobolev embedding. -/
private theorem D1p0.continuous_weakDerivPairing (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (phi : 𝓓(Omega, ℝ)) (w : E) :
    Continuous fun u : D1p0 mu Omega p =>
      (∫ x in Omega, lineDeriv ℝ (phi : E → ℝ) x w * D1p0.sobolevEmbeddingL hexp u x ∂mu) +
        ∫ x in Omega, phi x * ⟪(u : Lp E p (mu.restrict Omega)) x, w⟫_ℝ ∂mu := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  let q := ENNReal.conjExponent p
  let qstar := ENNReal.conjExponent pstar
  let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  let _ : qstar.HolderConjugate pstar := ENNReal.HolderConjugate.symm
  let _ : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let _ : Fact (1 ≤ qstar) := ⟨ENNReal.HolderConjugate.one_le _ pstar⟩
  let dphi : 𝓓(Omega, ℝ) := TestFunction.lineDerivCLM ℝ w phi
  have hdphi : (dphi : E → ℝ) = fun x => lineDeriv ℝ (phi : E → ℝ) x w :=
    funext fun _ => TestFunction.lineDerivCLM_apply_of_le le_top
  let B : ℝ →L[ℝ] E →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ w)
  let Φ : D1p0 mu Omega p →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (mu.restrict Omega) qstar pstar
        (testFunctionLp qstar dphi)).comp (D1p0.sobolevEmbeddingL hexp) +
      (B.lpPairing (mu.restrict Omega) q p (testFunctionLp q phi)).comp
        (D1p0 mu Omega p).subtypeL
  refine Φ.continuous.congr fun u => ?_
  simp only [Φ, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lpPairing_eq_integral, Submodule.subtypeL_apply]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := mu) qstar dphi] with x hx
    rw [ContinuousLinearMap.mul_apply', hx, hdphi]
  · refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := mu) q phi] with x hx
    simp [B, hx, real_inner_comm]

/-- *An element of $`D^{1,p}_0(\Omega)` is the weak gradient of its image under the Sobolev
embedding.* For $`u \in D^{1,p}_0(\Omega)`, the function {lean}`u` in $`L^{p^\star}(\Omega)` has the
recorded gradient field $`\nabla u \in L^p(\Omega, E)` as its weak gradient on $`\Omega`. -/
theorem D1p0.hasWeakFDerivOn_sobolevEmbeddingL (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) (u : D1p0 mu Omega p) :
    HasWeakFDerivOn mu Omega (D1p0.sobolevEmbeddingL hexp u)
      fun x => innerSL ℝ ((u : Lp E p (mu.restrict Omega)) x) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  -- The integration-by-parts identities hold on the dense set of test functions, and are closed.
  have hibp : ∀ (phi : 𝓓(Omega, ℝ)) (w : E),
      (∫ x in Omega, lineDeriv ℝ (phi : E → ℝ) x w * D1p0.sobolevEmbeddingL hexp u x ∂mu) +
        ∫ x in Omega, phi x * ⟪(u : Lp E p (mu.restrict Omega)) x, w⟫_ℝ ∂mu = 0 := by
    intro phi w
    refine (D1p0.denseRange_ofTestFunctionₗ (mu := mu) (Omega := Omega)).induction_on u
      (isClosed_eq (D1p0.continuous_weakDerivPairing hexp phi w) continuous_const) fun psi => ?_
    have h := ((hasWeakFDerivOn_testFunction (μ := mu) psi).hasWeakLineDerivOn
      w).integral_lineDeriv_smul_eq_neg_integral_smul phi
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← setIntegral_smul_eq_integral_smul] at h
    rw [D1p0.sobolevEmbeddingL_ofTestFunctionₗ hpstar hexp, D1p0.coe_ofTestFunctionₗ,
      ← eq_neg_iff_add_eq_zero]
    convert h using 1
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet,
        testFunctionLp_apply_ae (mu := mu) pstar psi] with x _ hx
      rw [hx, smul_eq_mul]
    · congr 1
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) p psi] with x hx
      rw [hx, innerSL_apply_apply, smul_eq_mul]
  rw [hasWeakFDerivOn_iff]
  intro w
  rw [hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, Lp.locallyIntegrableOn _ Fact.out, ?_, fun phi => ?_⟩
  · apply locallyIntegrableOn_of_locallyIntegrable_restrict
    exact ((Lp.memLp (u : Lp E p (mu.restrict Omega))).continuousLinearMap_comp
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (innerSL ℝ))).locallyIntegrable Fact.out
  · rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← setIntegral_smul_eq_integral_smul, eq_neg_iff_add_eq_zero]
    simpa only [smul_eq_mul, innerSL_apply_apply] using hibp phi w

/-- *The Sobolev embedding of $`D^{1,p}_0(\Omega)` is injective*: an element of the completion is
determined by the $`L^{p^\star}` function it represents. So $`D^{1,p}_0(\Omega)` is a space of
functions, those $`u \in L^{p^\star}(\Omega)` arising as limits of test functions whose gradients
converge in $`L^p`. -/
theorem D1p0.sobolevEmbeddingL_injective (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) :
    Function.Injective (D1p0.sobolevEmbeddingL (mu := mu) (Omega := Omega) (p := p) hexp) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have hzero : (D1p0.sobolevEmbeddingL hexp u : E → ℝ) =ᵐ[mu.restrict Omega] 0 := by
    rw [hu]
    exact Lp.coeFn_zero _ _ _
  have hae := ((D1p0.hasWeakFDerivOn_sobolevEmbeddingL hpstar hexp u).congr_ae hzero).ae_eq
    (hasWeakFDerivOn_zero (μ := mu) (Ω := Omega))
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hae, Lp.coeFn_zero E p (mu.restrict Omega)] with x hx h0
  -- `innerSL ℝ` is an isometry, so `innerSL ℝ (u x) = 0` forces `u x = 0`.
  have hux : (u : Lp E p (mu.restrict Omega)) x = 0 := by
    simpa [innerSL_apply_norm] using congrArg norm hx
  rw [hux, Submodule.coe_zero, h0, Pi.zero_apply]

end TauCeti
