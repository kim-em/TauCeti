/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar distributions and distribution densities

On a manifold $`M` there are two kinds of scalar generalized functions. The *scalar distributions*
$`\operatorname{BundleDistribution}(I, M, \mathbb{R}, \operatorname{Trivial}(M, \mathbb{R}))` are
the functionals on the tests with values in the dual densities $`\mathbb{R} \to L |\Lambda|`: a
locally integrable function $`u` acts on such a test $`\sigma` by integrating the density
$`x \mapsto \sigma(x)(u(x))`, with no choice of measure
({name}`TauCeti.BundleDistribution.ofSection`). The *distribution densities* are the functionals on
the scalar tests $`\operatorname{BundleTest}(I, \mathbb{R}, \operatorname{Trivial}(M, \mathbb{R}))`,
the compactly supported smooth functions: a smooth density $`u \mu` acts on a scalar test $`s` by
$`\int s u \mu`. Pullbacks and products of distributions are taken in the first convention,
pushforwards and external tensor products in the second.

A smooth density $`\mu` without zeros, for instance a positive one such as a Riemannian density,
identifies the two. The scalar test $`s` gives the dual-density test $`r \mapsto r s \mu`, and this
is an isomorphism of the test spaces ({forward}`TauCeti.BundleTest.smulDensityCLE`), with inverse
$`\sigma \mapsto \sigma(1) / \mu`. Its transpose identifies scalar distributions with distribution
densities ({forward}`TauCeti.BundleDistribution.smulDensityCLE`), sending $`T` to
$`s \mapsto T(s \mu)`.
Under this identification:

* a locally integrable function $`u` goes to the distribution density $`s \mapsto \int u s \mu`
  ({forward}`TauCeti.BundleDistribution.smulDensityCLE_ofSection`);
* the support does not change ({forward}`TauCeti.BundleDistribution.dsupport_smulDensityCLE`);
* a point mass $`\delta_x \mathcal{l}` goes to the point mass
  $`\delta_x (\mathcal{l} \circ \varphi_x)`, where $`\varphi_x t = (r \mapsto r t \mu_x)`
  ({forward}`TauCeti.BundleDistribution.smulDensityCLE_delta`);
* another density $`\nu = f \mu`, with $`f` a smooth function (which exists by
  {name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.LineTrivialization")}`TauCeti.VectorBundle.exists_contMDiffMap_forall_eq_smul`),
  changes the identification by multiplication by $`f`
  ({forward}`TauCeti.BundleDistribution.smulDensityCLE_eq_smulLeftDualCLM`).

## Construction

The fibre isomorphism between $`\mathbb{R}` and the continuous linear maps from $`\mathbb{R}` to
$`|\Lambda|_x`, $`t \mapsto (r \mapsto r t \mu_x)` ({forward}`TauCeti.scalarDualDensityEquiv`), is
read in the preferred frames of the trivial line and of the dual densities at $`a` as multiplication
by the coefficient of $`\mu` in the preferred frame of the density line at $`a`, a smooth function
without zeros on the base set. So it is a smooth bundle isomorphism, and native transport of bundle
tests ({name}`TauCeti.BundleTest.mapCLE`) makes it an isomorphism of the test spaces.

## Main declarations

* {forward}`TauCeti.scalarDualDensityEquiv`: the fibre isomorphism
  $`t \mapsto (r \mapsto r t \mu_x)`, smooth on total spaces
  ({forward}`TauCeti.contMDiff_scalarDualDensityEquiv`).
* {forward}`TauCeti.BundleTest.smulDensityCLE`: the scalar tests are the dual-density tests of the
  trivial line, $`s \mapsto (r \mapsto r s \mu)`, with the inverse characterized by
  {forward}`TauCeti.BundleTest.smulDensityCLE_symm_apply_smul`; it preserves supports exactly
  ({forward}`TauCeti.BundleTest.tsupport_smulDensityCLE`).
* {forward}`TauCeti.BundleDistribution.smulDensityCLE`: scalar distributions are distribution
  densities, $`T \mapsto (s \mapsto T(s \mu))`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §6.3 (distributions and distribution densities on manifolds).
* J. J. Duistermaat, J. A. C. Kolk, _Distributions: Theory and Applications_, Birkhäuser, 2010,
  §§16, 19 (densities and distributional sections on manifolds).
-/

public noncomputable section

open Bundle Set
open scoped Manifold ContDiff CompactConvergenceCLM

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {μ : Cₛ^∞⟮I; ℝ, DensityBundle I M⟯}

variable (μ) in
/-- A density {lean}`μ` without zeros identifies the fibre of the trivial line with the dual
densities (the continuous linear maps from $`\mathbb{R}` to $`|\Lambda|_x`): a scalar $`t` goes to
$`r \mapsto r t \mu_x`. -/
def scalarDualDensityEquiv (hμ : ∀ x, μ x ≠ 0) (x : M) :
    Trivial M ℝ x ≃L[ℝ] (Trivial M ℝ x →L[ℝ] DensityBundle I M x) :=
  (VectorBundle.lineCoord (F := ℝ) (Module.finrank_self ℝ) (hμ x)).symm.trans
    ContinuousLinearMap.toSpanSingletonCLE

@[simp]
theorem scalarDualDensityEquiv_apply_apply (hμ : ∀ x, μ x ≠ 0) (x : M) (t r : Trivial M ℝ x) :
    scalarDualDensityEquiv μ hμ x t r = (r * t) • μ x := by
  simp [scalarDualDensityEquiv, mul_smul, smul_comm t r]

/-- The inverse fibre isomorphism sends a dual density {lean}`L` to the scalar $`t` with
$`t \mu_x = L 1`. -/
@[simp]
theorem scalarDualDensityEquiv_symm_apply_smul (hμ : ∀ x, μ x ≠ 0) (x : M)
    (L : Trivial M ℝ x →L[ℝ] DensityBundle I M x) :
    (scalarDualDensityEquiv μ hμ x).symm L • μ x = L 1 := by
  have h := scalarDualDensityEquiv_apply_apply hμ x ((scalarDualDensityEquiv μ hμ x).symm L) 1
  rwa [ContinuousLinearEquiv.apply_symm_apply, one_mul, eq_comm] at h

-- The preferred frames of the trivial line, of its dual densities and of the density line.
local notation "𝒯₁" => trivializationAt ℝ (Trivial M ℝ)
local notation "𝒯" => trivializationAt (ℝ →L[ℝ] ℝ)
  (fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x)
local notation "𝒟" => trivializationAt ℝ (DensityBundle I M)

private theorem baseSet_trivializationAt_scalarDualDensity_subset (a : M) :
    (𝒯 a).baseSet ⊆ (𝒟 a).baseSet := by
  rw [hom_trivializationAt_baseSet]
  exact inter_subset_right

/-- In the preferred frames at {lean}`a`, a dual density $`L`, a continuous linear map from
$`\mathbb{R}` to $`|\Lambda|_x`, reads as multiplication by the coefficient of {lean}`L 1` in the
preferred frame of the density line. -/
private theorem trivializationAt_scalarDualDensity_apply {a x : M} (hx : x ∈ (𝒯 a).baseSet)
    (L : Trivial M ℝ x →L[ℝ] DensityBundle I M x) :
    (𝒯 a ⟨x, L⟩).2 = ContinuousLinearMap.toSpanSingleton ℝ (𝒟 a ⟨x, L 1⟩).2 := by
  have hx' : x ∈ (extChartAt I a).source := by
    rw [extChartAt_source, ← DensityBundle.baseSet_trivializationAt (I := I)]
    exact baseSet_trivializationAt_scalarDualDensity_subset a hx
  ext
  simpa using trivializationAt_scalarDensity_apply_one hx' L

/-- In the preferred frames at {lean}`a`, the fibre isomorphism is multiplication by the coefficient
of {lean}`μ` in the preferred frame of the density line. -/
private theorem trivializationAt_scalarDualDensityEquiv_apply (hμ : ∀ x, μ x ≠ 0) {a x : M}
    (hx : x ∈ (𝒯 a).baseSet) (t : Trivial M ℝ x) :
    (𝒯 a ⟨x, scalarDualDensityEquiv μ hμ x t⟩).2 =
      ((𝒟 a ⟨x, μ x⟩).2 • ContinuousLinearMap.lsmul ℝ ℝ) (𝒯₁ a ⟨x, t⟩).2 := by
  rw [trivializationAt_scalarDualDensity_apply hx, scalarDualDensityEquiv_apply_apply,
    (𝒟 a).snd_apply_mk_smul (baseSet_trivializationAt_scalarDualDensity_subset a hx)]
  ext
  simp [mul_comm]

/-- In the preferred frames at {lean}`a`, the inverse fibre isomorphism evaluates at $`1` and
divides by the coefficient of {lean}`μ` in the preferred frame of the density line. -/
private theorem trivializationAt_scalarDualDensityEquiv_symm_apply (hμ : ∀ x, μ x ≠ 0) {a x : M}
    (hx : x ∈ (𝒯 a).baseSet) (L : Trivial M ℝ x →L[ℝ] DensityBundle I M x) :
    (𝒯₁ a ⟨x, (scalarDualDensityEquiv μ hμ x).symm L⟩).2 =
      ((𝒟 a ⟨x, μ x⟩).2⁻¹ • ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (𝒯 a ⟨x, L⟩).2 := by
  have hρ : (𝒟 a ⟨x, μ x⟩).2 ≠ 0 :=
    ((𝒟 a).snd_apply_ne_zero_iff ℝ (v := ⟨x, μ x⟩)
      (baseSet_trivializationAt_scalarDualDensity_subset a hx)).2 (hμ x)
  have h := trivializationAt_scalarDualDensityEquiv_apply hμ hx
    ((scalarDualDensityEquiv μ hμ x).symm L)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h]
  simp [hρ]

/-- The fibre isomorphism $`t \mapsto (r \mapsto r t \mu_x)` is smooth on total spaces. -/
theorem contMDiff_scalarDualDensityEquiv (hμ : ∀ x, μ x ≠ 0) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞
      (fun p : TotalSpace ℝ (Trivial M ℝ) ↦
        TotalSpace.mk' (ℝ →L[ℝ] ℝ) (E := fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x)
          p.proj (scalarDualDensityEquiv μ hμ p.proj p.snd)) := by
  refine contMDiff_bundleMap_of_contMDiffOn_coordinates (IB := I)
    (fun x ↦ scalarDualDensityEquiv μ hμ x) fun a ↦
      ⟨fun x ↦ (𝒟 a ⟨x, μ x⟩).2 • ContinuousLinearMap.lsmul ℝ ℝ, ?_,
        fun x (hx : x ∈ (𝒯₁ a).baseSet ∩ (𝒯 a).baseSet) v ↦
          trivializationAt_scalarDualDensityEquiv_apply hμ hx.2 v⟩
  -- The coefficient of `μ` in the preferred frame of the density line is smooth on its base set.
  have h := (𝒟 a).contMDiffOn_section_baseSet_iff.1 (μ.contMDiff.contMDiffOn (s := (𝒟 a).baseSet))
  -- Without this cached instance, the smoothness of the scalar action exhausts heartbeats.
  let _ : SMul ℝ (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := inferInstance
  exact (h.mono fun x (hx : x ∈ (𝒯₁ a).baseSet ∩ (𝒯 a).baseSet) ↦
    baseSet_trivializationAt_scalarDualDensity_subset a hx.2).smul contMDiffOn_const

/-- The inverse fibre isomorphism $`L \mapsto L(1) / \mu_x` is smooth on total spaces. It is stated
through {name}`ContinuousLinearEquiv.toLinearEquiv`, the form {name}`BundleTest.mapCLE` expects. -/
theorem contMDiff_scalarDualDensityEquiv_symm (hμ : ∀ x, μ x ≠ 0) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : TotalSpace (ℝ →L[ℝ] ℝ) (fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle I M x) ↦
        TotalSpace.mk' ℝ (E := Trivial M ℝ) p.proj
          ((scalarDualDensityEquiv μ hμ p.proj).toLinearEquiv.symm p.snd)) :=
  contMDiff_bundle_symm (scalarDualDensityEquiv μ hμ) (contMDiff_scalarDualDensityEquiv hμ)

variable (μ) in
/-- *Scalar tests are dual-density tests.* A density {lean}`μ` without zeros identifies the scalar
tests with the tests of the dual densities of the trivial line, as topological vector spaces: a
scalar test $`s` goes to $`r \mapsto r s \mu`
({forward}`TauCeti.BundleTest.smulDensityCLE_apply_apply`), and a dual-density test $`\sigma` goes
back to $`\sigma(1) / \mu` ({forward}`TauCeti.BundleTest.smulDensityCLE_symm_apply_smul`). -/
def BundleTest.smulDensityCLE (hμ : ∀ x, μ x ≠ 0) :
    BundleTest I ℝ (Trivial M ℝ) ≃L[ℝ] DualDensityTest I M ℝ (Trivial M ℝ) := by
  let U : M → TopologicalSpace.Opens M := fun a ↦
    ⟨(𝒯₁ a).baseSet ∩ (𝒯 a).baseSet, (𝒯₁ a).open_baseSet.inter (𝒯 a).open_baseSet⟩
  have hU (a : M) : (U a : Set M) ⊆ (𝒟 a).baseSet := fun x hx ↦
    baseSet_trivializationAt_scalarDualDensity_subset a hx.2
  -- The coefficient of `μ` in the preferred frame of the density line at `a`, smooth and without
  -- zeros on `U a`.
  let ρ (a : M) : C^∞⟮I, U a; 𝓘(ℝ, ℝ), ℝ⟯ := (𝒟 a).frameCoordinates (hU a) μ
  have hρ (a : M) (x : U a) : ρ a x ≠ 0 := by
    simpa only [ρ, Trivialization.frameCoordinates_apply] using
      ((𝒟 a).snd_apply_ne_zero_iff ℝ (v := ⟨x, μ x⟩) (hU a x.property)).2 (hμ x)
  refine BundleTest.mapCLE (I := I) (fun a ↦ 𝒯₁ a) (fun a ↦ 𝒯 a) U (fun _ _ hx ↦ hx.1)
    (fun _ _ hx ↦ hx.2)
    (fun x ↦ ⟨x, mem_baseSet_trivializationAt _ _ x, mem_baseSet_trivializationAt _ _ x⟩)
    (fun x ↦ (scalarDualDensityEquiv μ hμ x).toLinearEquiv) (contMDiff_scalarDualDensityEquiv hμ)
    (contMDiff_scalarDualDensityEquiv_symm hμ)
    (fun a ↦ ⟨fun x ↦ ρ a x • ContinuousLinearMap.lsmul ℝ ℝ, by
      let _ : SMul ℝ (ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := inferInstance
      exact (ρ a).contMDiff.smul contMDiff_const⟩)
    (fun a ↦ ⟨fun x ↦ (ρ a x)⁻¹ • ContinuousLinearMap.apply ℝ ℝ (1 : ℝ),
      ((ρ a).contMDiff.inv₀ (hρ a)).smul contMDiff_const⟩) ?_ ?_
  -- In the frames at `a`, the fibre isomorphism is multiplication by the coefficient of `μ`.
  · intro a s x
    refine (Trivialization.frameCoordinates_apply _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (Trivialization.frameCoordinates_apply _ _ _ _).symm)
    rw [ContMDiffSection.mapEquiv_apply]
    refine (trivializationAt_scalarDualDensityEquiv_apply hμ x.property.2 (s x)).trans ?_
    simp [ρ]
  -- In the same frames, its inverse is evaluation at `1` divided by that coefficient.
  · intro a s x
    refine (Trivialization.frameCoordinates_apply _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (Trivialization.frameCoordinates_apply _ _ _ _).symm)
    rw [ContMDiffSection.mapEquiv_symm, ContMDiffSection.mapEquiv_apply]
    refine (trivializationAt_scalarDualDensityEquiv_symm_apply hμ x.property.2 (s x)).trans ?_
    simp [ρ]

namespace BundleTest

variable (hμ : ∀ x, μ x ≠ 0)

/-- The dual-density test of a scalar test {lean}`s` is the fibre isomorphism applied to its values.
-/
theorem smulDensityCLE_apply (s : BundleTest I ℝ (Trivial M ℝ)) (x : M) :
    smulDensityCLE μ hμ s x = scalarDualDensityEquiv μ hμ x (s x) :=
  mapCLE_apply ..

/-- The dual-density test of a scalar test {lean}`s` is $`r \mapsto r s \mu`. -/
@[simp]
theorem smulDensityCLE_apply_apply (s : BundleTest I ℝ (Trivial M ℝ)) (x : M)
    (r : Trivial M ℝ x) : smulDensityCLE μ hμ s x r = (r * s x) • μ x := by
  rw [smulDensityCLE_apply, scalarDualDensityEquiv_apply_apply]

/-- The scalar test of a dual-density test is the inverse fibre isomorphism applied to its
values. -/
theorem smulDensityCLE_symm_apply (σ : DualDensityTest I M ℝ (Trivial M ℝ)) (x : M) :
    (smulDensityCLE μ hμ).symm σ x = (scalarDualDensityEquiv μ hμ x).symm (σ x) :=
  mapCLE_symm_apply ..

/-- The scalar test of a dual-density test {lean}`σ` is $`\sigma(1) / \mu`. -/
@[simp]
theorem smulDensityCLE_symm_apply_smul (σ : DualDensityTest I M ℝ (Trivial M ℝ)) (x : M) :
    (smulDensityCLE μ hμ).symm σ x • μ x = σ x 1 := by
  rw [smulDensityCLE_symm_apply, scalarDualDensityEquiv_symm_apply_smul]

@[simp]
theorem smulDensityCLE_apply_eq_zero_iff {s : BundleTest I ℝ (Trivial M ℝ)} {x : M} :
    smulDensityCLE μ hμ s x = 0 ↔ s x = 0 := by
  rw [smulDensityCLE_apply, ContinuousLinearEquiv.map_eq_zero_iff]

@[simp]
theorem smulDensityCLE_symm_apply_eq_zero_iff {σ : DualDensityTest I M ℝ (Trivial M ℝ)} {x : M} :
    (smulDensityCLE μ hμ).symm σ x = 0 ↔ σ x = 0 := by
  rw [smulDensityCLE_symm_apply, ContinuousLinearEquiv.map_eq_zero_iff]

/-- The identification of scalar tests with dual-density tests preserves supports. -/
theorem tsupport_smulDensityCLE (s : BundleTest I ℝ (Trivial M ℝ)) :
    closure {x | smulDensityCLE μ hμ s x ≠ 0} = closure {x | s x ≠ 0} :=
  tsupport_mapCLE ..

/-- The identification of dual-density tests with scalar tests preserves supports. -/
theorem tsupport_smulDensityCLE_symm (σ : DualDensityTest I M ℝ (Trivial M ℝ)) :
    closure {x | (smulDensityCLE μ hμ).symm σ x ≠ 0} = closure {x | σ x ≠ 0} := by
  simp only [ne_eq, smulDensityCLE_symm_apply_eq_zero_iff]

/-- *Change of density.* If $`\nu = f \mu` for a smooth function {lean}`f`, the dual-density test of
{lean}`s` for {lean}`ν` is that of $`f s` for {lean}`μ`. -/
theorem smulDensityCLE_eq_smulDensityCLE_smulLeftCLM {ν : Cₛ^∞⟮I; ℝ, DensityBundle I M⟯}
    (hν : ∀ x, ν x ≠ 0) {f : C^∞⟮I, M; ℝ⟯} (hf : ∀ x, ν x = f x • μ x)
    (s : BundleTest I ℝ (Trivial M ℝ)) :
    smulDensityCLE ν hν s = smulDensityCLE μ hμ (smulLeftCLM f s) := by
  refine BundleTest.ext fun x ↦ ContinuousLinearMap.ext fun r ↦ ?_
  rw [smulDensityCLE_apply_apply, smulDensityCLE_apply_apply, smulLeftCLM_apply, hf, smul_smul]
  congr 1
  ring

end BundleTest

namespace BundleDistribution

variable (μ) in
/-- *Scalar distributions are distribution densities.* A density {lean}`μ` without zeros identifies
the scalar distributions, the functionals on the dual-density tests, with the distribution
densities, the functionals on the scalar tests, as topological vector spaces: $`T` goes to
$`s \mapsto T(s \mu)`. -/
def smulDensityCLE (hμ : ∀ x, μ x ≠ 0) :
    BundleDistribution I M ℝ (Trivial M ℝ) ≃L[ℝ] (BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ) :=
  (BundleTest.smulDensityCLE μ hμ).symm.compactConvergenceCLMCongr (.refl ℝ ℝ)

variable (hμ : ∀ x, μ x ≠ 0)

@[simp]
theorem smulDensityCLE_apply (T : BundleDistribution I M ℝ (Trivial M ℝ))
    (s : BundleTest I ℝ (Trivial M ℝ)) :
    smulDensityCLE μ hμ T s = T (BundleTest.smulDensityCLE μ hμ s) := by
  simp [smulDensityCLE, ContinuousLinearEquiv.compactConvergenceCLMCongr_apply]

@[simp]
theorem smulDensityCLE_symm_apply (S : BundleTest I ℝ (Trivial M ℝ) →L_c[ℝ] ℝ)
    (σ : DualDensityTest I M ℝ (Trivial M ℝ)) :
    (smulDensityCLE μ hμ).symm S σ = S ((BundleTest.smulDensityCLE μ hμ).symm σ) := by
  simp [smulDensityCLE, ContinuousLinearEquiv.compactConvergenceCLMCongr_symm_apply]

/-- A locally integrable function {lean}`u`, as a scalar distribution, is the distribution density
$`s \mapsto \int u s \mu`. -/
theorem smulDensityCLE_ofSection [T2Space M] [I.Boundaryless] [SigmaCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] {u : M → ℝ}
    (hu : LocallyIntegrableSection I ℝ (W := Trivial M ℝ) u) (s : BundleTest I ℝ (Trivial M ℝ)) :
    smulDensityCLE μ hμ (ofSection I ℝ u) s = integralDensity fun x ↦ (u x * s x) • μ x := by
  rw [smulDensityCLE_apply, ofSection_apply hu]
  simp

/-- A scalar distribution and its distribution density vanish on the same sets. -/
theorem isVanishingOn_smulDensityCLE_iff {T : BundleDistribution I M ℝ (Trivial M ℝ)}
    {U : Set M} :
    BundleTest.IsVanishingOn (smulDensityCLE μ hμ T) U ↔ BundleTest.IsVanishingOn T U := by
  simp only [BundleTest.isVanishingOn_iff]
  refine ⟨fun hT σ hσ ↦ ?_, fun hT s hs ↦ ?_⟩
  · rw [← ContinuousLinearEquiv.apply_symm_apply (BundleTest.smulDensityCLE μ hμ) σ,
      ← smulDensityCLE_apply]
    exact hT _ ((BundleTest.tsupport_smulDensityCLE_symm hμ σ).trans_subset hσ)
  · rw [smulDensityCLE_apply]
    exact hT _ ((BundleTest.tsupport_smulDensityCLE hμ s).trans_subset hs)

/-- A scalar distribution and its distribution density have the same support. -/
@[simp]
theorem dsupport_smulDensityCLE (T : BundleDistribution I M ℝ (Trivial M ℝ)) :
    BundleTest.dsupport (smulDensityCLE μ hμ T) = BundleTest.dsupport T := by
  ext x
  rw [← not_iff_not, BundleTest.notMem_dsupport_iff, BundleTest.notMem_dsupport_iff]
  simp only [isVanishingOn_smulDensityCLE_iff]

/-- The point mass $`\delta_x \mathcal{l}` goes to the point mass at {lean}`x` of
$`t \mapsto \ell(r \mapsto r t \mu_x)`. -/
@[simp]
theorem smulDensityCLE_delta (x : M) (ℓ : (Trivial M ℝ x →L[ℝ] DensityBundle I M x) →L[ℝ] ℝ) :
    smulDensityCLE μ hμ (BundleTest.delta x ℓ) =
      BundleTest.delta x (ℓ.comp (scalarDualDensityEquiv μ hμ x : Trivial M ℝ x →L[ℝ] _)) := by
  ext s
  simp [BundleTest.delta_apply, BundleTest.smulDensityCLE_apply]

/-- *Change of density.* If $`\nu = f \mu` for a smooth function {lean}`f`, the distribution density
of {lean}`T` for {lean}`ν` is {lean}`f` times its distribution density for {lean}`μ`. -/
theorem smulDensityCLE_eq_smulLeftDualCLM {ν : Cₛ^∞⟮I; ℝ, DensityBundle I M⟯}
    (hν : ∀ x, ν x ≠ 0) {f : C^∞⟮I, M; ℝ⟯} (hf : ∀ x, ν x = f x • μ x)
    (T : BundleDistribution I M ℝ (Trivial M ℝ)) :
    smulDensityCLE ν hν T = BundleTest.smulLeftDualCLM f (smulDensityCLE μ hμ T) := by
  ext s
  rw [smulDensityCLE_apply, BundleTest.smulLeftDualCLM_apply, smulDensityCLE_apply,
    BundleTest.smulDensityCLE_eq_smulDensityCLE_smulLeftCLM hμ hν hf]

end BundleDistribution

end TauCeti
