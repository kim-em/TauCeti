/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenspace
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich
import scripts.DocRoles

set_option doc.verso true

/-!
# The eigenfunction expansion of the Laplacian on a closed manifold

Let $`M` be a closed manifold with a Riemannian metric, its Riemannian volume $`dV`, the Sobolev
space $`H^1(M)` ({name}`TauCeti.Manifold.SobolevH1`) and the weak eigenspaces
({name}`TauCeti.Manifold.SobolevH1.weakEigenspace`) of the nonnegative Laplacian
$`\Delta^+ = -\operatorname{div} \operatorname{grad}`. This file proves the spectral theorem for
$`\Delta^+`: $`L^2(M)` has a Hilbert basis of eigenfunctions, the eigenvalues are nonnegative, only
finitely many basis vectors have eigenvalue below any bound, and the multiplicity of each eigenvalue
in the basis is the dimension of its eigenspace.

* *Existence* ({forward}`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_mem_weakEigenspace`): there
  is a Hilbert basis of $`L^2(M)` each of whose vectors is the value in $`L^2(M)` of a weak
  eigenfunction in $`H^1(M)`. For a smooth metric the eigenfunctions are smooth functions $`u` with
  $`\Delta u = -\mu u`, where $`\Delta = \operatorname{div} \operatorname{grad}`
  ({forward}`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul`), and
  the eigenspaces of $`\Delta` on smooth functions have the same dimensions
  ({forward}`TauCeti.Manifold.SobolevH1.finrank_eigenspace_smoothLaplaceBeltrami_eq_ncard`).
* *Properties of every such basis.* Its eigenvalues are nonnegative
  ({name}`TauCeti.Manifold.SobolevH1.nonneg_of_mem_weakEigenspace_of_toLp_ne_zero`) and only
  finitely many of them lie below any bound
  ({forward}`TauCeti.Manifold.SobolevH1.finite_setOf_le_of_orthonormal`). The values of the weak
  $`\nu`-eigenspace are spanned by the basis vectors of eigenvalue $`\nu`
  ({forward}`TauCeti.Manifold.SobolevH1.map_toLp_weakEigenspace_eq_span`), so the weak eigenspaces
  are finite dimensional ({forward}`TauCeti.Manifold.SobolevH1.finiteDimensional_weakEigenspace`)
  and the dimension of each is the number of basis vectors with that eigenvalue
  ({forward}`TauCeti.Manifold.SobolevH1.finrank_weakEigenspace_eq_ncard`). So a weak eigenspace is
  nonzero exactly when its eigenvalue occurs in the basis, as $`0` does for the constants:
  $`\Delta^+` has pure point spectrum with finite multiplicities.
* *$`H^1(M)` in an eigenbasis.* With $`c_i = \langle b_i, f \rangle_{L^2}` the coordinates of
  $`f \in L^2(M)` in such a basis, $`f` lies in $`H^1(M)` exactly when
  $`\sum (\mu_i + 1) c_i^2 < \infty`
  ({forward}`TauCeti.Manifold.SobolevH1.mem_range_toLp_iff_summable`), that is, exactly when it lies
  in the domain of the diagonal operator $`S` with entries $`\sqrt{\mu_i + 1}` in the basis
  ({forward}`TauCeti.Manifold.SobolevH1.range_toLp_eq_diagonalPMap_sqrt_domain`). For a $`C^1`
  metric, the eigenfunction expansion $`w = \sum c_i u_i` of $`w \in H^1(M)` converges in $`H^1(M)`
  ({forward}`TauCeti.Manifold.SobolevH1.hasSum_inner_toLp_smul`), and the $`H^1` norm and the
  Dirichlet form are diagonal: $`\|w\|^2_{H^1} = \sum (\mu_i + 1) c_i^2 = \|S w\|^2_{L^2}` and
  $`D(w, v) = \sum \mu_i c_i(w) c_i(v)` ({forward}`TauCeti.Manifold.SobolevH1.hasSum_norm_sq`,
  {forward}`TauCeti.Manifold.SobolevH1.norm_diagonalPMap_sqrt`,
  {forward}`TauCeti.Manifold.SobolevH1.hasSum_dirichletForm`). Informally, $`S` is
  $`(\Delta^+ + 1)^{1/2}`, so these say that $`H^1(M)` is the form domain of $`\Delta^+` with the
  same norm; the identification of $`S` with a power of
  {name (scope := "TauCeti.Geometry.Manifold.Riemannian.Sobolev.Laplacian")}`TauCeti.Manifold.SobolevH1.negLaplacian`
  is not proved here.

## The argument

The $`H^1` inner product is the shifted energy form $`D(w, v) + \langle w, v \rangle_{L^2}`, which
is coercive on $`H^1(M)`. By the Rellich–Kondrachov theorem
({name}`TauCeti.Manifold.SobolevH1.isCompactOperator_toLp`) the value map $`J : H^1(M) \to L^2(M)`
is compact, and its range is dense ({name}`TauCeti.Manifold.SobolevH1.denseRange_toLp`). So the
variational spectral theorem ({name}`IsCoercive.exists_hilbertBasis_forall_apply_eq_smul_inner`)
gives a Hilbert basis of $`L^2(M)` of values $`J(u)` of solutions of
$`\langle u, v \rangle_{H^1} = \kappa \langle J(u), J(v) \rangle_{L^2}`, that is of weak
eigenfunctions with eigenvalue $`\mu = \kappa - 1`. The description of $`H^1(M)` in the basis is the
abstract one of the energy space of a coercive form
({name}`IsCoercive.mem_range_iff_summable_mul_inner_sq`,
{name}`IsCoercive.hasSum_mul_inner_mul_inner`). For a smooth metric, weak eigenfunctions are smooth
({name}`TauCeti.Manifold.SobolevH1.weakEigenspaceEquiv`). Weak eigenfunctions of distinct
eigenvalues are orthogonal in $`L^2(M)`
({forward}`TauCeti.Manifold.SobolevH1.inner_toLp_eq_zero_of_mem_weakEigenspace`), since $`D` is
symmetric, so the basis expansion of the value of a weak $`\nu`-eigenfunction only involves the
basis vectors of eigenvalue $`\nu`.

These are the properties of the variational eigenspaces of an abstract compact form pair
({name (scope := "TauCeti.Analysis.InnerProductSpace.Variational.Form.Eigenspace")}`TauCeti.CompactFormPair.formEigenspace`),
whose inclusion is assumed injective. They are proved here directly for the weak eigenspaces, where
the value map is injective on each eigenspace because $`\|w\|^2_{H^1} = (\mu + 1) \|w\|^2_{L^2}`
there
({forward (full := TauCeti.Manifold.SobolevH1.norm_sq_eq_of_mem_weakEigenspace)}`norm_sq_eq_of_mem_weakEigenspace`),
so that they hold for a continuous metric, for which injectivity of
{name (full := TauCeti.Manifold.SobolevH1.toLp)}`toLp` on all of $`H^1(M)` is not available.

## References

* I. Chavel, _Eigenvalues in Riemannian Geometry_, Academic Press, 1984, Chapter I (the
  discrete spectrum of the Laplacian of a closed manifold).
* L. C. Evans, _Partial Differential Equations_, 2nd ed., §6.5.1, Theorem 1 (the same variational
  argument for symmetric elliptic operators on a bounded domain).
-/

public section

open Bundle MeasureTheory Module Set
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.Manifold.SobolevH1

section Continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-! ### Orthogonality and the shifted energy form -/

/-- *Weak eigenfunctions of distinct eigenvalues are orthogonal in $`L^2(M)`.* -/
theorem inner_toLp_eq_zero_of_mem_weakEigenspace {μ μ' : ℝ} {w w' : SobolevH1 I M}
    (hw : w ∈ weakEigenspace I M μ) (hw' : w' ∈ weakEigenspace I M μ') (hμ : μ ≠ μ') :
    ⟪toLp w, toLp w'⟫_ℝ = 0 := by
  have h := mem_weakEigenspace_iff.1 hw w'
  have h' := mem_weakEigenspace_iff.1 hw' w
  rw [dirichletForm_comm, real_inner_comm (toLp w)] at h'
  have h₀ : (μ - μ') * ⟪toLp w, toLp w'⟫_ℝ = 0 := by linear_combination h.symm.trans h'
  exact (mul_eq_zero.1 h₀).resolve_left (sub_ne_zero.2 hμ)

/-- A weak {lean}`μ`-eigenfunction is a variational eigenfunction of the $`H^1` inner product, with
eigenvalue $`\mu + 1`. -/
theorem inner_eq_mul_inner_toLp_of_mem_weakEigenspace {μ : ℝ} {w : SobolevH1 I M}
    (hw : w ∈ weakEigenspace I M μ) (v : SobolevH1 I M) :
    ⟪w, v⟫_ℝ = (μ + 1) * ⟪toLp w, toLp v⟫_ℝ := by
  have h := mem_weakEigenspace_iff.1 hw v
  rw [dirichletForm_apply] at h
  linear_combination h

/-- The $`H^1` norm of a weak {lean}`μ`-eigenfunction {lean}`w` is determined by its $`L^2` norm:
$`\|w\|^2_{H^1} = (\mu + 1) \|w\|^2_{L^2}`. -/
theorem norm_sq_eq_of_mem_weakEigenspace {μ : ℝ} {w : SobolevH1 I M}
    (hw : w ∈ weakEigenspace I M μ) : ‖w‖ ^ 2 = (μ + 1) * ‖toLp w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_eq_mul_inner_toLp_of_mem_weakEigenspace hw]

/-- The value map is injective on each weak eigenspace, whatever the regularity of the metric. -/
theorem toLp_domRestrict_weakEigenspace_injective (μ : ℝ) :
    Function.Injective
      ((toLp : SobolevH1 I M →L[ℝ] _).toLinearMap.domRestrict (weakEigenspace I M μ)) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ Subtype.ext ?_
  have h := norm_sq_eq_of_mem_weakEigenspace w.property
  rw [LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe] at hw
  rw [hw] at h
  simpa using h

/-! ### Orthonormal families of weak eigenfunctions -/

section Orthonormal

variable {ι : Type*} {u : ι → SobolevH1 I M} {μ : ι → ℝ}

variable [I.Boundaryless]

/-- *Finitely many eigenvalues below any bound.* In an orthonormal family of weak
eigenfunctions, only finitely many members have eigenvalue at most {lean}`C`. This is the
Rellich–Kondrachov theorem: the family is bounded in $`H^1(M)` below any eigenvalue bound. -/
theorem finite_setOf_le_of_orthonormal (hu : Orthonormal ℝ (toLp ∘ u))
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) (C : ℝ) : {i | μ i ≤ C}.Finite := by
  have h := isCoercive_innerSL.finite_setOf_le_of_orthonormal isCompactOperator_toLp hu
    (κ := fun i ↦ μ i + 1)
    (fun i ↦ by linarith [nonneg_of_mem_weakEigenspace_of_toLp_ne_zero (hμ i) (hu.ne_zero i)])
    (fun _ ↦ rfl)
    (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans
      (inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hμ i) v)) (C + 1)
  simpa only [add_le_add_iff_right] using h

/-- Only finitely many members of an orthonormal family of weak eigenfunctions have a given
eigenvalue. -/
private theorem finite_setOf_eq_of_orthonormal (hu : Orthonormal ℝ (toLp ∘ u))
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) (ν : ℝ) : {i | μ i = ν}.Finite :=
  (finite_setOf_le_of_orthonormal hu hμ ν).subset fun _ hi ↦ le_of_eq hi

end Orthonormal

/-! ### Hilbert bases of weak eigenfunctions -/

section HilbertBasis

variable [I.Boundaryless] {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M)))
  {u : ι → SobolevH1 I M} {μ : ι → ℝ}

omit [I.Boundaryless] in
/-- Functions in $`H^1(M)` whose values form a Hilbert basis of $`L^2(M)` have orthonormal values.
-/
private theorem orthonormal_toLp_of_hilbertBasis (hu : ∀ i, toLp (u i) = b i) :
    Orthonormal ℝ (toLp ∘ u) := by
  simpa only [Function.comp_def, hu] using b.orthonormal

/-- *The weak eigenspaces in an eigenbasis.* If a Hilbert basis {lean}`b` of $`L^2(M)` consists of
the values of weak eigenfunctions $`u_i` with eigenvalues $`\mu_i`, then the values of the weak
{lean}`ν`-eigenspace are spanned by the $`b_i` with $`\mu_i = \nu`. -/
theorem map_toLp_weakEigenspace_eq_span (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) (ν : ℝ) :
    (weakEigenspace I M ν).map (toLp : SobolevH1 I M →L[ℝ] _).toLinearMap =
      Submodule.span ℝ (b '' {i | μ i = ν}) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨w, hw, rfl⟩
    have hS := finite_setOf_eq_of_orthonormal (orthonormal_toLp_of_hilbertBasis b hu) hμ ν
    -- The basis coefficients of `toLp w` vanish off the eigenvalue `ν`.
    have hzero : ∀ i ∉ hS.toFinset, b.repr (toLp w) i • b i = 0 := fun i hi ↦ by
      rw [Finite.mem_toFinset, mem_ofPred_eq] at hi
      rw [b.repr_apply_apply, ← hu i,
        inner_toLp_eq_zero_of_mem_weakEigenspace (hμ i) hw hi, zero_smul]
    rw [ContinuousLinearMap.coe_coe,
      ← (hasSum_sum_of_ne_finset_zero hzero).unique (b.hasSum_repr (toLp w))]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, hS.mem_toFinset.1 hi, rfl⟩)
  · rintro _ ⟨i, rfl, rfl⟩
    exact ⟨u i, hμ i, hu i⟩

/-- *Multiplicities in an eigenbasis.* If a Hilbert basis {lean}`b` of $`L^2(M)` consists of the
values of weak eigenfunctions $`u_i` with eigenvalues $`\mu_i`, then the dimension of the weak
{lean}`ν`-eigenspace is the number of indices $`i` with $`\mu_i = \nu`. -/
theorem finrank_weakEigenspace_eq_ncard (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) (ν : ℝ) :
    finrank ℝ (weakEigenspace I M ν) = {i | μ i = ν}.ncard := by
  rw [(LinearEquiv.ofInjective _ (toLp_domRestrict_weakEigenspace_injective ν)).finrank_eq,
    LinearMap.range_domRestrict, map_toLp_weakEigenspace_eq_span b hu hμ, b.finrank_span_image]

end HilbertBasis

/-! ### $`H^1(M)` in an eigenbasis -/

section EnergySpace

variable {ι : Type*} {b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M))}
  {u : ι → SobolevH1 I M} {μ : ι → ℝ}

/-- *$`H^1(M)` in an eigenbasis.* If a Hilbert basis {lean}`b` of $`L^2(M)` consists of the values
of weak eigenfunctions $`u_i` with eigenvalues $`\mu_i`, then $`f \in L^2(M)` is the value of some
$`w \in H^1(M)` if and only if its coordinates satisfy
$`\sum (\mu_i + 1) \langle b_i, f \rangle^2 < \infty`. -/
theorem mem_range_toLp_iff_summable (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) {f : Lp ℝ 2 (riemannianVolume I M)} :
    f ∈ Set.range (toLp (I := I) (M := M)) ↔
      Summable fun i ↦ (μ i + 1) * ⟪b i, f⟫_ℝ ^ 2 :=
  isCoercive_innerSL.mem_range_iff_summable_mul_inner_sq
    (fun v w ↦ real_inner_comm w v) hu fun i v ↦
      (innerSL_apply_apply ℝ _ _).trans (inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hμ i) v)

/-- *$`H^1(M)` is the domain of the diagonal operator $`\sqrt{\mu_i + 1}`.* If a Hilbert basis
{lean}`b` of $`L^2(M)` consists of the values of weak eigenfunctions $`u_i` with eigenvalues
$`\mu_i`, then the values of $`H^1(M)` form the domain of the diagonal operator with entries
$`\sqrt{\mu_i + 1}` in the basis {lean}`b`. -/
theorem range_toLp_eq_diagonalPMap_sqrt_domain (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) :
    Set.range (toLp (I := I) (M := M)) = (b.diagonalPMap fun i ↦ √(μ i + 1)).domain :=
  isCoercive_innerSL.range_eq_diagonalPMap_sqrt_domain
    (fun v w ↦ real_inner_comm w v) hu fun i v ↦
      (innerSL_apply_apply ℝ _ _).trans (inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hμ i) v)

section C1

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- *The eigenfunction expansion converges in $`H^1(M)`.* For a $`C^1` metric, if a Hilbert basis
{lean}`b` of $`L^2(M)` consists of the values of weak eigenfunctions $`u_i`, then every
$`w \in H^1(M)` is the sum $`\sum \langle b_i, w \rangle_{L^2} u_i`, converging in $`H^1(M)`. -/
theorem hasSum_inner_toLp_smul (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) (w : SobolevH1 I M) :
    HasSum (fun i ↦ ⟪b i, toLp w⟫_ℝ • u i) w :=
  isCoercive_innerSL.hasSum_inner_smul (fun v w ↦ real_inner_comm w v) toLp_injective hu
    (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans
      (inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hμ i) v)) w

/-- *The $`H^1` norm in an eigenbasis.* For a $`C^1` metric, if a Hilbert basis {lean}`b` of
$`L^2(M)` consists of the values of weak eigenfunctions $`u_i` with eigenvalues $`\mu_i`, then
$`\|w\|^2_{H^1} = \sum (\mu_i + 1) \langle b_i, w \rangle^2_{L^2}` for every $`w \in H^1(M)`. -/
theorem hasSum_norm_sq (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) (w : SobolevH1 I M) :
    HasSum (fun i ↦ (μ i + 1) * ⟪b i, toLp w⟫_ℝ ^ 2) (‖w‖ ^ 2) := by
  have h := isCoercive_innerSL.hasSum_mul_inner_sq (fun v w ↦ real_inner_comm w v)
    toLp_injective hu (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans
      (inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hμ i) v)) w
  rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h

/-- *The Dirichlet form in an eigenbasis.* For a $`C^1` metric, if a Hilbert basis {lean}`b` of
$`L^2(M)` consists of the values of weak eigenfunctions $`u_i` with eigenvalues $`\mu_i`, then
$`D(w, v) = \sum \mu_i \langle b_i, w \rangle_{L^2} \langle b_i, v \rangle_{L^2}` for all
$`w, v \in H^1(M)`. -/
theorem hasSum_dirichletForm (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) (w v : SobolevH1 I M) :
    HasSum (fun i ↦ μ i * ⟪b i, toLp w⟫_ℝ * ⟪b i, toLp v⟫_ℝ) (dirichletForm w v) := by
  have h := (isCoercive_innerSL.hasSum_mul_inner_mul_inner (fun v w ↦ real_inner_comm w v)
    toLp_injective hu (fun i x ↦ (innerSL_apply_apply ℝ _ _).trans
      (inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hμ i) x)) w v).sub
    (b.hasSum_inner_mul_inner (toLp w) (toLp v))
  rw [innerSL_apply_apply, ← dirichletForm_apply] at h
  convert h using 2 with i
  rw [real_inner_comm (b i)]
  ring

/-- *The diagonal operator $`\sqrt{\mu_i + 1}` measures the $`H^1` norm.* For a $`C^1` metric, if a
Hilbert basis {lean}`b` of $`L^2(M)` consists of the values of weak eigenfunctions $`u_i` with
eigenvalues $`\mu_i`, then the diagonal operator with entries $`\sqrt{\mu_i + 1}` in the basis
{lean}`b` sends the value of $`w \in H^1(M)` to a vector of norm $`\|w\|_{H^1}`. -/
theorem norm_diagonalPMap_sqrt (hu : ∀ i, toLp (u i) = b i)
    (hμ : ∀ i, u i ∈ weakEigenspace I M (μ i)) (w : SobolevH1 I M)
    (hw : toLp w ∈ (b.diagonalPMap fun i ↦ √(μ i + 1)).domain) :
    ‖b.diagonalPMap (fun i ↦ √(μ i + 1)) ⟨toLp w, hw⟩‖ = ‖w‖ := by
  have h := isCoercive_innerSL.norm_diagonalPMap_sqrt_sq (fun v w ↦ real_inner_comm w v)
    toLp_injective hu (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans
      (inner_eq_mul_inner_toLp_of_mem_weakEigenspace (hμ i) v)) w hw
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

end C1

end EnergySpace

/-! ### Existence of an eigenbasis -/

section Existence

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

/-- *The spectral theorem for the Laplacian on a closed manifold.* $`L^2(M)` has a Hilbert basis
$`b` each of whose vectors $`x` is the value of a weak eigenfunction $`u x \in H^1(M)` of
$`\Delta^+`, with eigenvalue $`\mu x`. Every such basis has nonnegative eigenvalues
({name}`nonneg_of_mem_weakEigenspace_of_toLp_ne_zero`), only finitely many of them below any bound
({name}`finite_setOf_le_of_orthonormal`), and the values of each weak eigenspace are spanned by its
basis vectors ({name}`map_toLp_weakEigenspace_eq_span`). As in {name}`exists_hilbertBasis`,
$`L^2(M)` is not assumed separable and the basis is indexed by a set of vectors of $`L^2(M)`. -/
theorem exists_hilbertBasis_mem_weakEigenspace :
    ∃ (s : Set (Lp ℝ 2 (riemannianVolume I M)))
      (b : HilbertBasis s ℝ (Lp ℝ 2 (riemannianVolume I M))) (μ : s → ℝ) (u : s → SobolevH1 I M),
      ⇑b = ((↑) : s → Lp ℝ 2 (riemannianVolume I M)) ∧ (∀ x, toLp (u x) = x) ∧
        ∀ x, u x ∈ weakEigenspace I M (μ x) := by
  obtain ⟨s, b, κ, u, hb, -, -, hJu, heq, -⟩ :=
    isCoercive_innerSL.exists_hilbertBasis_forall_apply_eq_smul_inner
      (isCompactOperator_toLp (I := I) (M := M)) denseRange_toLp fun v w ↦ real_inner_comm w v
  refine ⟨s, b, fun x ↦ κ x - 1, u, hb, hJu, fun x ↦ mem_weakEigenspace_iff.2 fun v ↦ ?_⟩
  have h := heq x v
  rw [innerSL_apply_apply] at h
  rw [dirichletForm_apply]
  linear_combination h

/-- The weak eigenspaces of $`\Delta^+` are finite dimensional. -/
instance finiteDimensional_weakEigenspace (ν : ℝ) :
    FiniteDimensional ℝ (weakEigenspace I M ν) := by
  obtain ⟨s, b, μ, u, hb, hu, hμ⟩ := exists_hilbertBasis_mem_weakEigenspace (I := I) (M := M)
  have hu' (x : s) : toLp (u x) = b x := by rw [hu, hb]
  have hspan := FiniteDimensional.span_of_finite ℝ
    ((finite_setOf_eq_of_orthonormal (orthonormal_toLp_of_hilbertBasis b hu') hμ ν).image b)
  rw [← map_toLp_weakEigenspace_eq_span b hu' hμ, ← LinearMap.range_domRestrict] at hspan
  exact (LinearEquiv.ofInjective _
    (toLp_domRestrict_weakEigenspace_injective ν)).symm.finiteDimensional

end Existence

end Continuous

/-! ### Smooth metrics: smooth eigenfunctions -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- *The eigenfunction expansion of the Laplacian on a closed manifold.* For a smooth metric,
$`L^2(M)` has a Hilbert basis $`b` each of whose vectors $`x` is the class of a smooth function
$`u(x)` with $`\Delta(u(x)) = -\mu(x) \cdot u(x)`, where
$`\Delta = \operatorname{div} \operatorname{grad}` is the Laplace–Beltrami operator. The eigenvalues
$`\mu x` of $`-\Delta` are nonnegative, and only finitely many of them lie below any bound. The
multiplicity of each eigenvalue is the dimension of its eigenspace
({forward}`finrank_eigenspace_smoothLaplaceBeltrami_eq_ncard`). -/
theorem exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul :
    ∃ (s : Set (Lp ℝ 2 (riemannianVolume I M)))
      (b : HilbertBasis s ℝ (Lp ℝ 2 (riemannianVolume I M))) (μ : s → ℝ) (u : s → C^∞⟮I, M; ℝ⟯),
      ⇑b = ((↑) : s → Lp ℝ 2 (riemannianVolume I M)) ∧ (∀ x, toLp (ofSmooth (u x)) = x) ∧
        (∀ x, smoothLaplaceBeltrami I M (u x) = -μ x • u x) ∧ (∀ x, 0 ≤ μ x) ∧
        ∀ C, {x | μ x ≤ C}.Finite := by
  obtain ⟨s, b, μ, w, hb, hw, hμ⟩ := exists_hilbertBasis_mem_weakEigenspace (I := I) (M := M)
  have hon := orthonormal_toLp_of_hilbertBasis b fun x ↦ by rw [hw, hb]
  let v (x : s) := (weakEigenspaceEquiv I M (μ x)).symm ⟨w x, hμ x⟩
  refine ⟨s, b, μ, fun x ↦ v x, hb, fun x ↦ ?_,
    fun x ↦ Module.End.mem_eigenspace_iff.1 (v x).property,
    fun x ↦ nonneg_of_mem_weakEigenspace_of_toLp_ne_zero (hμ x) (hon.ne_zero x),
    finite_setOf_le_of_orthonormal hon hμ⟩
  rw [ofSmooth_weakEigenspaceEquiv_symm_apply, hw]

/-- *Multiplicities of the eigenvalues of the Laplacian.* If a Hilbert basis {lean}`b` of $`L^2(M)`
consists of the classes of smooth functions $`u_i` with $`\Delta u_i = -\mu_i u_i`, then the
dimension of the $`(-\nu)`-eigenspace of $`\Delta` on smooth functions is the number of indices $`i`
with $`\mu_i = \nu`. -/
theorem finrank_eigenspace_smoothLaplaceBeltrami_eq_ncard {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M))) {u : ι → C^∞⟮I, M; ℝ⟯} {μ : ι → ℝ}
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i)
    (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i) (ν : ℝ) :
    finrank ℝ (Module.End.eigenspace (smoothLaplaceBeltrami I M) (-ν)) =
      {i | μ i = ν}.ncard := by
  rw [(weakEigenspaceEquiv I M ν).finrank_eq]
  exact finrank_weakEigenspace_eq_ncard b hu
    (fun i ↦ ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (hμ i)) ν

/-- The eigenspaces of the Laplace–Beltrami operator on the smooth functions of a closed manifold
are finite dimensional. -/
instance finiteDimensional_eigenspace_smoothLaplaceBeltrami (ν : ℝ) :
    FiniteDimensional ℝ (Module.End.eigenspace (smoothLaplaceBeltrami I M) ν) := by
  rw [← neg_neg ν]
  exact (weakEigenspaceEquiv I M (-ν)).symm.finiteDimensional

/-- *The eigenvalues of the Laplacian are those of any eigenbasis.* If a Hilbert basis {lean}`b` of
$`L^2(M)` consists of the classes of smooth functions $`u_i` with $`\Delta u_i = -\mu_i u_i`, then
$`-\nu` is an eigenvalue of $`\Delta` on smooth functions exactly when $`\nu = \mu_i` for some $`i`.
-/
theorem hasEigenvalue_smoothLaplaceBeltrami_iff_exists_eq {ι : Type*}
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (riemannianVolume I M))) {u : ι → C^∞⟮I, M; ℝ⟯} {μ : ι → ℝ}
    (hu : ∀ i, toLp (ofSmooth (u i)) = b i)
    (hμ : ∀ i, smoothLaplaceBeltrami I M (u i) = -μ i • u i) (ν : ℝ) :
    Module.End.HasEigenvalue (smoothLaplaceBeltrami I M) (-ν) ↔ ∃ i, μ i = ν := by
  refine ⟨fun h ↦ Set.nonempty_of_ncard_ne_zero (s := {i | μ i = ν}) ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · rw [← finrank_eigenspace_smoothLaplaceBeltrami_eq_ncard b hu hμ]
    exact Submodule.finrank_eq_zero.not.2 (Module.End.hasEigenvalue_iff.1 h)
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := u i)
      (Module.End.hasEigenvector_iff.2 ⟨?_, fun h ↦ b.orthonormal.ne_zero i ?_⟩)
    · rw [Module.End.mem_eigenspace_iff, hμ i, hi]
    · rw [← hu i, h, map_zero, map_zero]

end Smooth

end TauCeti.Manifold.SobolevH1
