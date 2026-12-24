/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical
import Mathlib.Analysis.Calculus.Deriv.Inv
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical bundle of the projective line is $`\mathcal{O}(-2)`

Let $`\mathbb{k}` be a complete nontrivially normed field and
$`\mathbb{P}^1 = \mathbb{P}(\mathbb{k}, \operatorname{Fin}(2) \to \mathbb{k})` the projective line,
with its two affine charts: the chart $`0` has the coordinate $`w = v_1 / v_0` and the chart $`1`
the coordinate $`z = v_0 / v_1`. This file identifies the canonical bundle $`K_{\mathbb{P}}^1`
({name}`TauCeti.CanonicalBundle`, the bundle of top-degree forms) with the line bundle
$`\mathcal{O}(-2)` ({name}`Projectivization.twistCore` in degree $`-2`), as analytic line bundles.
For $`\mathbb{k} = \mathbb{C}` this is the holomorphic isomorphism
$`K_{\mathbb{C}}\mathbb{P}^1 \simeq \mathcal{O}(-2)`.

*Transition functions.* On the overlap of the two charts $`z = 1 / w`, so $`dz = -w^{-2} dw`. More
precisely, the derivative of the change from the chart $`i` to the chart $`j \ne i` is
multiplication by $`-(v j / v i)^{-2}`
({forward}`Projectivization.hasFDerivAt_affineChart_symm_trans`), and the Jacobian determinant of
{name}`tangentCoordChange` is $`\varepsilon_i \varepsilon_j (v j / v i)^{-2}`
({forward}`Projectivization.det_tangentCoordChange_fin_two`). Here
$`\varepsilon_i = \operatorname{eulerFormSign}(i)` is $`1` for the chart $`0` and $`-1` for the
chart $`1`. Since the transitions of the canonical bundle are these Jacobian determinants
({name}`TauCeti.CanonicalBundle.trivializationAt_apply_snd_basis_eq_det_mul`), and those of
$`\mathcal{O}(-2)` are $`(v j / v i)^{-2}` ({name}`Projectivization.twistTransition`), the two
cocycles agree up to the coboundary of the locally constant signs $`\varepsilon_i`.

*The isomorphism.* The fibre map {forward}`Projectivization.twistEquivCanonicalBundle` at $`x` sends
a vector of $`\mathcal{O}(-2)` at $`x` with coordinate $`c` in the frame of the preferred chart $`i`
at $`x` to the form $`c \varepsilon_i dz_i`, where $`dz_i` is the coordinate form of that chart
({name}`TauCeti.CanonicalBundle.coordForm`). Thus the frame of the chart $`0` goes to $`dw` and the
frame of the chart $`1` goes to $`-dz`. Read in the trivializations of any chart $`i_0`, the
isomorphism is multiplication by the constant $`\varepsilon_{i0}`
({forward}`Projectivization.trivializationAt_twistEquivCanonicalBundle` and
{forward}`Projectivization.trivializationAt_twistEquivCanonicalBundle_symm`), so the maps of total
spaces in both directions are analytic
({forward}`Projectivization.contMDiff_twistEquivCanonicalBundle`,
{forward}`Projectivization.contMDiff_twistEquivCanonicalBundle_symm`), and together they form an
analytic diffeomorphism of total spaces over $`\mathbb{P}^1`
({forward}`Projectivization.twistDiffeomorphCanonicalBundle`). In homogeneous coordinates the
isomorphism is multiplication by the Euler form $`v_0 dv_1 - v_1 dv_0`, which is homogeneous of
degree $`2` and reads $`dw` in the chart $`0` and $`-dz` in the chart $`1`.

Combined with Serre duality, $`H^1(\mathbb{C}\mathbb{P}^1, \mathcal{O}(k))` is dual to
$`H^0(\mathbb{C}\mathbb{P}^1, K \otimes \mathcal{O}(-k)) = H^0(\mathbb{C}\mathbb{P}^1, \mathcal{O}(-2-k))`,
which vanishes for $`k \ge -1`
({name (scope := "TauCeti.Geometry.Manifold.Projectivization.LineBundle.Sections")}`Projectivization.holomorphicTwistSections_eq_bot`).
This is the vanishing that makes the lines of $`\mathbb{C}P^n`, whose normal bundles are sums of
$`\mathcal{O}(1)`, regular holomorphic spheres.

## Main declarations

* {forward}`Projectivization.eulerFormSign`: the sign $`\varepsilon_i` of the Euler form in the
  chart $`i`.
* {forward}`Projectivization.det_tangentCoordChange_fin_two`: the Jacobian determinants of the
  coordinate changes of $`\mathbb{P}^1`, $`dz = -w^{-2} dw`.
* {forward}`Projectivization.twistEquivCanonicalBundle`: the fibrewise isomorphism
  $`\mathcal{O}(-2) \simeq K_{\mathbb{P}}^1`.
* {forward}`Projectivization.contMDiff_twistEquivCanonicalBundle` and
  {forward}`Projectivization.contMDiff_twistEquivCanonicalBundle_symm`: it is analytic in both
  directions.
* {forward}`Projectivization.twistDiffeomorphCanonicalBundle`: the analytic diffeomorphism of total
  spaces.

## References

* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 1, §1
  (the canonical bundle of $`\mathbb{P}^n` is $`\mathcal{O}(-n-1)`, through the Euler form).
* Daniel Huybrechts, _Complex Geometry: An Introduction_, Springer, 2005, Section 2.4.
-/

public noncomputable section

open Bundle Set TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization Topology

namespace Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-! ### The coordinate changes of the projective line -/

section Transition

/-- The sign of the Euler form $`v_0 dv_1 - v_1 dv_0` in the affine charts of the projective line:
it reads $`dw` in the chart $`0`, with coordinate $`w = v_1 / v_0`, and $`-dz` in the chart $`1`,
with coordinate $`z = v_0 / v_1`. -/
def eulerFormSign (i : Fin 2) : 𝕜 :=
  if i = 0 then 1 else -1

@[simp]
theorem eulerFormSign_zero : eulerFormSign (𝕜 := 𝕜) 0 = 1 :=
  ite_eq_left rfl

@[simp]
theorem eulerFormSign_one : eulerFormSign (𝕜 := 𝕜) 1 = -1 :=
  ite_eq_right Fin.zero_ne_one.symm

@[simp]
theorem eulerFormSign_mul_self (i : Fin 2) : eulerFormSign (𝕜 := 𝕜) i * eulerFormSign i = 1 := by
  fin_cases i <;> simp

/-- The Euler form has opposite signs in the two charts. -/
theorem eulerFormSign_mul_of_ne {i j : Fin 2} (h : i ≠ j) :
    eulerFormSign (𝕜 := 𝕜) i * eulerFormSign j = -1 := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- *$`dz = -w^{-2} dw`.* The derivative of the change from the affine chart {lean}`i` to the affine
chart {lean}`j` of the projective line, at a point {lean}`z` of the chart {lean}`i` with homogeneous
coordinates {forward_lean}`v = Fin.insertNth i 1 z`, is multiplication by
$`\varepsilon_i \varepsilon_j (v j)^{-2}`: the identity for $`i = j`, and $`-(z 0)^{-2}` for
$`i \ne j`. -/
theorem hasFDerivAt_affineChart_symm_trans (i j : Fin 2) {z : Fin 1 → 𝕜}
    (hz : Fin.insertNth (α := fun _ ↦ 𝕜) i 1 z j ≠ 0) :
    HasFDerivAt ((affineChart (K := 𝕜) i).symm.trans (affineChart j))
      ((eulerFormSign i * eulerFormSign j * Fin.insertNth (α := fun _ ↦ 𝕜) i 1 z j ^ (-2 : ℤ)) •
        ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜)) z := by
  rcases eq_or_ne i j with rfl | h
  · have hid : ⇑((affineChart (K := 𝕜) i).symm.trans (affineChart i)) = id := by
      funext z k
      rw [affineChart_symm_trans_apply]
      simp
    rw [hid, Fin.insertNth_apply_same, eulerFormSign_mul_self]
    simpa using hasFDerivAt_id (𝕜 := 𝕜) z
  · -- In the chart `i`, the homogeneous coordinate `j ≠ i` is the affine coordinate.
    rw [Fin.insertNth_apply_of_ne_fin_two h] at hz ⊢
    rw [affineChart_symm_trans_eq_inv_of_ne h, eulerFormSign_mul_of_ne h]
    have h0 := (hasDerivAt_inv hz).hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := 𝕜) 0 z)
    refine hasFDerivAt_pi'' fun k ↦ h0.congr_fderiv ?_
    ext v
    fin_cases k
    simp [zpow_neg]
    ring

/-- *The Jacobian determinants of the projective line.* The determinant of the derivative of the
change from the coordinates of the chart at {lean}`x₁` to those of the chart at {lean}`x₀`, at a
point {lean}`x` of both charts, is $`\varepsilon_{i0} \varepsilon_{i1} (v i_0 / v i_1)^{-2}`, where
$`i_0` and $`i_1` are the indices of the two charts and $`[v] = x`. Up to the signs, this is the
transition function of $`\mathcal{O}(-2)` from the chart $`i_0` to the chart $`i_1`. -/
theorem det_tangentCoordChange_fin_two {x₀ x₁ x : ℙ 𝕜 (Fin 2 → 𝕜)}
    (hx₀ : x ∈ (chartAt (Fin 1 → 𝕜) x₀).source) (hx₁ : x ∈ (chartAt (Fin 1 → 𝕜) x₁).source) :
    LinearMap.det (tangentCoordChange 𝓘(𝕜, Fin 1 → 𝕜) x₁ x₀ x :
        (Fin 1 → 𝕜) →ₗ[𝕜] Fin 1 → 𝕜) =
      eulerFormSign ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x₀) *
        eulerFormSign ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x₁) *
        twistTransition (-2) ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x₀)
          ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x₁) x := by
  set i₀ := (twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x₀
  set i₁ := (twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x₁
  have h₀ : x ∈ affineOpen i₀ := by
    simpa [chartAt_eq_affineOpenPartialHomeomorph_twistCore_indexAt (-2) x₀] using hx₀
  have h₁ : x ∈ affineOpen i₁ := by
    simpa [chartAt_eq_affineOpenPartialHomeomorph_twistCore_indexAt (-2) x₁] using hx₁
  have hz : Fin.insertNth (α := fun _ ↦ 𝕜) i₁ 1 (affineChart i₁ x) i₀ ≠ 0 := by
    rw [← rep_div_rep_eq_insertNth_affineChart i₀ h₁]
    exact div_ne_zero ((mem_affineOpen_iff i₀ x).1 h₀) ((mem_affineOpen_iff i₁ x).1 h₁)
  have hd := (hasFDerivAt_affineChart_symm_trans i₁ i₀ hz).fderiv
  rw [PartialEquiv.coe_trans] at hd
  -- With the trivial model, `tangentCoordChange` is the derivative of the change of affine charts.
  have hchart : tangentCoordChange 𝓘(𝕜, Fin 1 → 𝕜) x₁ x₀ x =
      fderiv 𝕜 (affineChart i₀ ∘ (affineChart i₁).symm) (affineChart i₁ x) := by
    simp [chartAt_eq_affineOpenPartialHomeomorph_twistCore_indexAt (-2) x₀,
      chartAt_eq_affineOpenPartialHomeomorph_twistCore_indexAt (-2) x₁, i₀, i₁]
  rw [hchart, hd, ← rep_div_rep_eq_insertNth_affineChart i₀ h₁, twistTransition_def]
  simp [LinearMap.det_smul, mul_comm]

end Transition

/-! ### The isomorphism $`\mathcal{O}(-2) \simeq K_{\mathbb{P}}^1` -/

section Equiv

/-- The standard basis of the model space {lean}`Fin 1 → 𝕜` of the affine charts of the projective
line, indexed by {lean}`Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))` as the canonical bundle requires. Its
coordinate form in a chart ({name}`TauCeti.CanonicalBundle.coordForm`) is the differential $`dw` of
the affine coordinate $`w` of that chart. -/
def projectiveLineChartBasis : Module.Basis (Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))) 𝕜 (Fin 1 → 𝕜) :=
  (Pi.basisFun 𝕜 (Fin 1)).reindex (finCongr (Module.finrank_fin_fun 𝕜).symm)

/-- The basis {name}`Projectivization.projectiveLineChartBasis` consists of the single vector $`1`.
-/
@[simp]
theorem projectiveLineChartBasis_apply (i : Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))) :
    projectiveLineChartBasis (𝕜 := 𝕜) i = Pi.single 0 1 := by
  simp [projectiveLineChartBasis, Subsingleton.elim _ (0 : Fin 1)]

variable [CompleteSpace 𝕜]

/-- *The fibres of $`\mathcal{O}(-2)` and of the canonical bundle of the projective line.* At
{lean}`x`, with preferred chart $`i`, a vector of $`\mathcal{O}(-2)` with coordinate $`c` in the
frame of the chart $`i` goes to the form $`c \varepsilon_i dw_i`, where $`dw_i` is the coordinate
form of the chart $`i`: the frame of the chart $`0` goes to $`dw` and the frame of the chart $`1` to
$`-dz`. The inverse reads the coefficient of a form in the frame $`dw_i` and multiplies it by
$`\varepsilon_i`. -/
def twistEquivCanonicalBundle (x : ℙ 𝕜 (Fin 2 → 𝕜)) :
    (twistCore (𝕜 := 𝕜) (n := 1) (-2)).Fiber x ≃ₗ[𝕜]
      CanonicalBundle 𝓘(𝕜, Fin 1 → 𝕜) (ℙ 𝕜 (Fin 2 → 𝕜)) x :=
  -- The fibre of a vector bundle core is its model fibre `𝕜`, by definition.
  (LinearEquiv.refl 𝕜 𝕜 : (twistCore (𝕜 := 𝕜) (n := 1) (-2)).Fiber x ≃ₗ[𝕜] 𝕜).trans
  { LinearMap.toSpanSingleton 𝕜 (CanonicalBundle 𝓘(𝕜, Fin 1 → 𝕜) (ℙ 𝕜 (Fin 2 → 𝕜)) x)
      (eulerFormSign (𝕜 := 𝕜) ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x) •
        CanonicalBundle.coordForm 𝓘(𝕜, Fin 1 → 𝕜) x projectiveLineChartBasis x) with
    invFun α := eulerFormSign (𝕜 := 𝕜) ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x) *
      (trivializationAt ((Fin 1 → 𝕜) [⋀^Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))]→L[𝕜] 𝕜)
        (CanonicalBundle 𝓘(𝕜, Fin 1 → 𝕜) (ℙ 𝕜 (Fin 2 → 𝕜))) x ⟨x, α⟩).2
          projectiveLineChartBasis
    left_inv c := by
      simp only [LinearMap.toFun_eq_coe, LinearMap.toSpanSingleton_apply]
      rw [smul_smul,
        CanonicalBundle.trivializationAt_apply_snd_smul_coordForm (mem_chart_source _ x)]
      simp [Module.Basis.det_self, mul_left_comm]
    right_inv α := by
      simp only [LinearMap.toFun_eq_coe, LinearMap.toSpanSingleton_apply]
      rw [smul_smul, mul_right_comm, eulerFormSign_mul_self, one_mul]
      exact (CanonicalBundle.eq_smul_coordForm (mem_chart_source _ x) α).symm }

@[simp]
theorem twistEquivCanonicalBundle_apply (x : ℙ 𝕜 (Fin 2 → 𝕜)) (c : 𝕜) :
    twistEquivCanonicalBundle x c =
      c • eulerFormSign (𝕜 := 𝕜) ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x) •
        CanonicalBundle.coordForm 𝓘(𝕜, Fin 1 → 𝕜) x projectiveLineChartBasis x :=
  (rfl)

theorem twistEquivCanonicalBundle_symm_apply (x : ℙ 𝕜 (Fin 2 → 𝕜))
    (α : CanonicalBundle 𝓘(𝕜, Fin 1 → 𝕜) (ℙ 𝕜 (Fin 2 → 𝕜)) x) :
    ((twistEquivCanonicalBundle x).symm α : 𝕜) =
      eulerFormSign (𝕜 := 𝕜) ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x) *
        (trivializationAt ((Fin 1 → 𝕜) [⋀^Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))]→L[𝕜] 𝕜)
          (CanonicalBundle 𝓘(𝕜, Fin 1 → 𝕜) (ℙ 𝕜 (Fin 2 → 𝕜))) x ⟨x, α⟩).2
            projectiveLineChartBasis :=
  (rfl)

/-- *The isomorphism in the trivializations of a chart.* Read in the trivializations of the chart
$`i_0` at {lean}`x₀`, the isomorphism $`\mathcal{O}(-2) \simeq K_{\mathbb{P}}^1` sends the
coordinate $`c'` of a vector of $`\mathcal{O}(-2)` to $`\varepsilon_{i0} c'` times the determinant
form, the coordinate of $`dw_{i0}`. -/
theorem trivializationAt_twistEquivCanonicalBundle (x₀ : ℙ 𝕜 (Fin 2 → 𝕜))
    {x : ℙ 𝕜 (Fin 2 → 𝕜)} (hx : x ∈ (chartAt (Fin 1 → 𝕜) x₀).source) (c : 𝕜) :
    (trivializationAt ((Fin 1 → 𝕜) [⋀^Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))]→L[𝕜] 𝕜)
        (CanonicalBundle 𝓘(𝕜, Fin 1 → 𝕜) (ℙ 𝕜 (Fin 2 → 𝕜))) x₀
        ⟨x, twistEquivCanonicalBundle x c⟩).2 =
      (eulerFormSign (𝕜 := 𝕜) ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x₀) *
        (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := 1) (-2)).Fiber x₀ ⟨x, c⟩).2) •
          projectiveLineChartBasis.continuousDet := by
  -- `dwₓ = det (tangentCoordChange) dwₓ₀`, and the determinant is the transition of `𝒪(-2)` up to
  -- the signs of the Euler form.
  rw [twistEquivCanonicalBundle_apply,
    CanonicalBundle.coordForm_eq_det_smul_coordForm (mem_chart_source _ x) hx,
    det_tangentCoordChange_fin_two (mem_chart_source _ x) hx, smul_smul, smul_smul,
    CanonicalBundle.trivializationAt_apply_snd_smul_coordForm hx,
    twistCore_trivializationAt_apply_snd]
  congr 1
  linear_combination (c * eulerFormSign ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x₀) *
    twistTransition (-2) ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x)
      ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x₀) x) *
    eulerFormSign_mul_self (𝕜 := 𝕜) ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x)

/-- *The inverse isomorphism in the trivializations of a chart.* Read in the trivializations of the
chart $`i_0` at {lean}`x₀`, the inverse isomorphism $`K_{\mathbb{P}}^1 \simeq \mathcal{O}(-2)` sends
a form to $`\varepsilon_{i0}` times its coefficient in the frame $`dw_{i0}`. -/
theorem trivializationAt_twistEquivCanonicalBundle_symm (x₀ : ℙ 𝕜 (Fin 2 → 𝕜))
    {x : ℙ 𝕜 (Fin 2 → 𝕜)} (hx : x ∈ (chartAt (Fin 1 → 𝕜) x₀).source)
    (α : CanonicalBundle 𝓘(𝕜, Fin 1 → 𝕜) (ℙ 𝕜 (Fin 2 → 𝕜)) x) :
    (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := 1) (-2)).Fiber x₀
        ⟨x, (twistEquivCanonicalBundle x).symm α⟩).2 =
      eulerFormSign (𝕜 := 𝕜) ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt x₀) *
        (trivializationAt ((Fin 1 → 𝕜) [⋀^Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))]→L[𝕜] 𝕜)
          (CanonicalBundle 𝓘(𝕜, Fin 1 → 𝕜) (ℙ 𝕜 (Fin 2 → 𝕜))) x₀ ⟨x, α⟩).2
            projectiveLineChartBasis := by
  have h := congrArg (fun β ↦ β projectiveLineChartBasis)
    (trivializationAt_twistEquivCanonicalBundle x₀ hx ((twistEquivCanonicalBundle x).symm α))
  simp only [LinearEquiv.apply_symm_apply, _root_.smul_apply,
    Module.Basis.continuousDet_apply, Module.Basis.det_self, smul_eq_mul, mul_one] at h
  rw [h, ← mul_assoc, eulerFormSign_mul_self, one_mul]

/-- *The isomorphism $`\mathcal{O}(-2) \simeq K_{\mathbb{P}}^1` is analytic.* The map of total
spaces from $`\mathcal{O}(-2)` to the canonical bundle of the projective line is analytic; for
$`\mathbb{k} = \mathbb{C}` it is holomorphic. -/
theorem contMDiff_twistEquivCanonicalBundle :
    ContMDiff (𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜))
      (𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, (Fin 1 → 𝕜) [⋀^Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))]→L[𝕜] 𝕜)) ω
      (fun p : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := 1) (-2)).Fiber ↦
        (⟨p.proj, twistEquivCanonicalBundle p.proj p.snd⟩ :
          TotalSpace ((Fin 1 → 𝕜) [⋀^Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))]→L[𝕜] 𝕜)
            (CanonicalBundle 𝓘(𝕜, Fin 1 → 𝕜) (ℙ 𝕜 (Fin 2 → 𝕜))))) := by
  intro p₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_proj _, ?_⟩
  -- Near `p₀` the fibre coordinate is a constant multiple of the coordinate of `𝒪(-2)`.
  have hO := ((contMDiffAt_totalSpace_iff (n := ω) (IB := 𝓘(𝕜, Fin 1 → 𝕜))
    (IM := 𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜))).1 (contMDiffAt_id (x := p₀))).2
  have hsrc : ∀ᶠ p : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := 1) (-2)).Fiber in 𝓝 p₀,
      p.proj ∈ (chartAt (Fin 1 → 𝕜) p₀.proj).source :=
    (FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds
      ((chartAt (Fin 1 → 𝕜) p₀.proj).open_source.mem_nhds (mem_chart_source _ _))
  refine ((ContinuousLinearMap.toSpanSingleton 𝕜
    (eulerFormSign (𝕜 := 𝕜) ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt p₀.proj) •
      projectiveLineChartBasis.continuousDet)).contMDiff.contMDiffAt.comp p₀
        hO).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with p hp
  rw [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_smul, mul_comm]
  exact trivializationAt_twistEquivCanonicalBundle _ hp p.snd

/-- *The inverse isomorphism $`K_{\mathbb{P}}^1 \simeq \mathcal{O}(-2)` is analytic.* The map of
total spaces from the canonical bundle of the projective line to $`\mathcal{O}(-2)` is analytic; for
$`\mathbb{k} = \mathbb{C}` it is holomorphic. -/
theorem contMDiff_twistEquivCanonicalBundle_symm :
    ContMDiff
      (𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, (Fin 1 → 𝕜) [⋀^Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))]→L[𝕜] 𝕜))
      (𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜)) ω
      (fun q : TotalSpace ((Fin 1 → 𝕜) [⋀^Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))]→L[𝕜] 𝕜)
          (CanonicalBundle 𝓘(𝕜, Fin 1 → 𝕜) (ℙ 𝕜 (Fin 2 → 𝕜))) ↦
        (⟨q.proj, (twistEquivCanonicalBundle q.proj).symm q.snd⟩ :
          TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := 1) (-2)).Fiber)) := by
  intro q₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_proj _, ?_⟩
  -- Near `q₀` the fibre coordinate is a constant multiple of the value of the form on the basis.
  have hK := ((contMDiffAt_totalSpace_iff (n := ω) (IB := 𝓘(𝕜, Fin 1 → 𝕜))
    (IM := 𝓘(𝕜, Fin 1 → 𝕜).prod
      𝓘(𝕜, (Fin 1 → 𝕜) [⋀^Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))]→L[𝕜] 𝕜))).1
        (contMDiffAt_id (x := q₀))).2
  have hsrc : ∀ᶠ q : TotalSpace ((Fin 1 → 𝕜) [⋀^Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))]→L[𝕜] 𝕜)
      (CanonicalBundle 𝓘(𝕜, Fin 1 → 𝕜) (ℙ 𝕜 (Fin 2 → 𝕜))) in 𝓝 q₀,
      q.proj ∈ (chartAt (Fin 1 → 𝕜) q₀.proj).source :=
    (FiberBundle.continuous_proj _ _).continuousAt.preimage_mem_nhds
      ((chartAt (Fin 1 → 𝕜) q₀.proj).open_source.mem_nhds (mem_chart_source _ _))
  refine ((eulerFormSign (𝕜 := 𝕜) ((twistCore (𝕜 := 𝕜) (n := 1) (-2)).indexAt q₀.proj) •
    ContinuousAlternatingMap.apply 𝕜 (Fin 1 → 𝕜) 𝕜
      projectiveLineChartBasis).contMDiff.contMDiffAt.comp q₀ hK).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with q hq
  rw [Function.comp_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.apply_apply,
    smul_eq_mul]
  exact trivializationAt_twistEquivCanonicalBundle_symm _ hq q.snd

/-- *The canonical bundle of the projective line is $`\mathcal{O}(-2)`.* The fibrewise isomorphisms
{name}`Projectivization.twistEquivCanonicalBundle` form an analytic diffeomorphism from the total
space of $`\mathcal{O}(-2)` to that of the canonical bundle of $`\mathbb{P}^1`, covering the
identity of $`\mathbb{P}^1`. For $`\mathbb{k} = \mathbb{C}` it is the holomorphic isomorphism
$`\mathcal{O}(-2) \simeq K_{\mathbb{C}}\mathbb{P}^1`. -/
def twistDiffeomorphCanonicalBundle :
    TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := 1) (-2)).Fiber ≃ₘ^ω⟮𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜),
      𝓘(𝕜, Fin 1 → 𝕜).prod 𝓘(𝕜, (Fin 1 → 𝕜) [⋀^Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))]→L[𝕜] 𝕜)⟯
      TotalSpace ((Fin 1 → 𝕜) [⋀^Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))]→L[𝕜] 𝕜)
        (CanonicalBundle 𝓘(𝕜, Fin 1 → 𝕜) (ℙ 𝕜 (Fin 2 → 𝕜))) where
  toFun p := ⟨p.proj, twistEquivCanonicalBundle p.proj p.snd⟩
  invFun q := ⟨q.proj, (twistEquivCanonicalBundle q.proj).symm q.snd⟩
  left_inv p := by simp
  right_inv q := by simp
  contMDiff_toFun := contMDiff_twistEquivCanonicalBundle
  contMDiff_invFun := contMDiff_twistEquivCanonicalBundle_symm

@[simp]
theorem twistDiffeomorphCanonicalBundle_apply
    (p : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := 1) (-2)).Fiber) :
    twistDiffeomorphCanonicalBundle (𝕜 := 𝕜) p = ⟨p.proj, twistEquivCanonicalBundle p.proj p.snd⟩ :=
  (rfl)

@[simp]
theorem twistDiffeomorphCanonicalBundle_symm_apply
    (q : TotalSpace ((Fin 1 → 𝕜) [⋀^Fin (Module.finrank 𝕜 (Fin 1 → 𝕜))]→L[𝕜] 𝕜)
      (CanonicalBundle 𝓘(𝕜, Fin 1 → 𝕜) (ℙ 𝕜 (Fin 2 → 𝕜)))) :
    (twistDiffeomorphCanonicalBundle (𝕜 := 𝕜)).symm q =
      ⟨q.proj, (twistEquivCanonicalBundle q.proj).symm q.snd⟩ :=
  (rfl)

end Equiv

end Projectivization
