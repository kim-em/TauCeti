/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Fourier
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Lp
public import TauCeti.Analysis.Sobolev.D1p0.Basic
import TauCeti.Analysis.Sobolev.D1p0.LerayProjection
import scripts.DocRoles

set_option doc.verso true

/-!
# The Laplacian with a divergence datum on the whole space

Let $`E` be a finite-dimensional real inner product space, let $`1 < p < \infty` and let
$`G \in L^p(E; E)`. This file solves

$`-\Delta u = -\operatorname{div} G` on $`E`, that is
$`\int \langle \nabla u, \nabla \varphi \rangle = \int \langle G, \nabla \varphi \rangle` for every
test function $`\varphi`,

in the homogeneous Sobolev space $`D^{1,p}_0(E)` ({name}`TauCeti.D1p0`), the closure in $`L^p(E; E)`
of the gradients of test functions, an element being recorded by its gradient. For $`p = 2` and
$`E = \mathbb{R}^n` this is the problem with coefficient $`a = 1` solved by
{name (scope := "TauCeti.Analysis.PDE.DirichletProblem.HomogeneousSobolev")}`TauCeti.PDE.existsUnique_forall_integral_matrixBilinearForm_eq_integral_inner`,
whose bilinear form is then the dot product
({name (scope := "TauCeti.Analysis.PDE.Ellipticity.BilinearForm")}`TauCeti.PDE.matrixBilinearForm_one_apply`).

The solution operator $`G \mapsto \nabla u` is $`1 - \mathbb{P}`, with $`\mathbb{P}` the Leray
projection ({name}`TauCeti.lerayProjectionLp`):

* {forward}`TauCeti.PDE.forall_integral_inner_eq_iff_ae_eq_sub_lerayProjectionLp`:
  $`u \in D^{1,p}_0(E)` solves the equation exactly when $`\nabla u = G - \mathbb{P} G`.
* {forward}`TauCeti.PDE.existsUnique_forall_integral_inner_eq_integral_inner`: the equation has
  exactly one solution in $`D^{1,p}_0(E)` for every $`G \in L^p(E; E)`, and
  {forward}`TauCeti.PDE.norm_le_of_forall_integral_inner_eq_integral_inner` bounds it by
  $`\|\nabla u\|_p \le (1 + \|\mathbb{P}\|) \|G\|_p`.
* {forward}`TauCeti.PDE.ae_eq_of_forall_integral_inner_eq_integral_inner`: the solutions for two
  exponents agree when their data agree. With the existence theorem, the gradient of the solution in
  $`D^{1,2}_0(E)` therefore lies in every $`L^p` that contains $`G`.
* {forward}`TauCeti.PDE.ofReal_inner_ae_eq_neg_sum_rieszTransform`: for $`p = 2`, in every
  orthonormal basis $`e_k`, the component of $`\nabla u` along $`v` is
  $`\langle v, \nabla u \rangle = -\sum_k R_v R_k G_k`, with $`R_v` the Riesz transform in the
  direction $`v` and $`G_k = \langle e_k, G \rangle`.

For $`v = e_j` the last formula reads $`\partial_j u = -\sum_k R_j R_k G_k`. Written for
$`-\Delta u = \operatorname{div} F`, that is for $`F = -G`, the solution operator
$`F \mapsto \nabla u` is the matrix $`(R_j R_k)` of Riesz transforms. Its boundedness on every
$`L^p`, $`1 < p < \infty`, is the Calderón–Zygmund theorem, here through the bound on the Leray
projection, which rests on the $`L^p` bounds for the Riesz transforms
({name}`TauCeti.exists_eLpNorm_rieszTransform_le`). This is the identity-coefficient case of the
$`W^{1,p}` estimates for coefficients of vanishing mean oscillation.

Two facts from {module}`TauCeti.Analysis.Sobolev.D1p0.LerayProjection` relate $`D^{1,p}_0(E)` to the
kernel of $`\mathbb{P}`, the closure in $`L^p` of the test gradients:
{name}`TauCeti.lerayProjectionLp_eq_zero_of_ae_eq_d1p0` ($`\mathbb{P}` annihilates $`D^{1,p}_0(E)`)
and {name}`TauCeti.ker_lerayProjectionLp_le_comap_d1p0Submodule` (the kernel lies in
$`D^{1,p}_0(E)`).

## The argument

The equation says that $`\nabla u - G` annihilates every test gradient, that is, it is solenoidal
({name}`TauCeti.mem_solenoidalLp_iff_integral_inner_eq_zero`), so
$`\mathbb{P} (\nabla u - G) = \nabla u - G`. Every element of $`D^{1,p}_0(E)` is a weak gradient on
the whole space
({name (scope := "TauCeti.Analysis.Sobolev.D1p0.Restriction")}`TauCeti.D1p0.exists_hasWeakFDerivOn`),
so $`\mathbb{P} \nabla u = 0` ({name}`TauCeti.HasWeakFDerivOn.lerayProjectionLp_eq_zero`). Together,
$`\nabla u = G - \mathbb{P} G`. Conversely $`G - \mathbb{P} G` lies in the kernel of $`\mathbb{P}`,
which is the closure in $`L^p` of the test gradients ({name}`TauCeti.ker_lerayProjectionLp`), hence
in $`D^{1,p}_0(E)`, and it solves the equation because $`\mathbb{P} G` is solenoidal. The Leray
projections for different exponents agree ({name}`TauCeti.lerayProjectionLp_ae_eq`), and for
$`p = 2` the Riesz-transform formula for $`\mathbb{P}`
({name}`TauCeti.compLp_lerayProjection_eq_add_sum_rieszTransform`) gives that of $`\nabla u`.

## References

* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Princeton
  University Press, 1970, Chapter III, §1.
* G. P. Galdi, _An Introduction to the Mathematical Theory of the Navier–Stokes Equations_,
  2nd ed., Springer, 2011, Section III.1 (the Helmholtz decomposition of $`L^p`).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal Distributions Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- On the whole space the restricted measure is {name}`volume` itself. -/
private theorem volume_restrict_top :
    (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
  rw [Opens.coe_top, Measure.restrict_univ]

/-- The gradient of an element of $`D^{1,p}_0(E)` lies in $`L^p` for {name}`volume`. -/
private theorem memLp_coe_d1p0 (u : D1p0 (volume : Measure E) ⊤ p) :
    MemLp (u : Lp E p (volume.restrict ((⊤ : Opens E) : Set E))) p volume :=
  (Lp.memLp _).mono_measure volume_restrict_top.ge

namespace PDE

/-! ### The Laplacian with a divergence datum -/

/-- *The solution operator is $`1 - \mathbb{P}`.* Let $`1 < p < \infty` and $`G \in L^p(E; E)`. An
element {lean}`u` of the homogeneous Sobolev space $`D^{1,p}_0(E)` solves
$`-\Delta u = -\operatorname{div} G` weakly, that is
$`\int \langle \nabla u, \nabla \varphi \rangle = \int \langle G, \nabla \varphi \rangle` for every
test function $`\varphi`, exactly when its gradient is $`G - \mathbb{P} G`, with $`\mathbb{P}` the
Leray projection on $`L^p`. -/
theorem forall_integral_inner_eq_iff_ae_eq_sub_lerayProjectionLp (hp₁ : 1 < p) (hp : p ≠ ∞)
    (u : D1p0 (volume : Measure E) ⊤ p) (G : Lp E p (volume : Measure E)) :
    (∀ φ : 𝓓((⊤ : Opens E), ℝ),
        ∫ x, ⟪(u : Lp E p (volume.restrict ((⊤ : Opens E) : Set E))) x, ∇ (φ : E → ℝ) x⟫ =
          ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫) ↔
      (u : Lp E p (volume.restrict ((⊤ : Opens E) : Set E))) =ᵐ[volume]
        (G - lerayProjectionLp hp₁ hp G : Lp E p (volume : Measure E)) := by
  set w : Lp E p (volume : Measure E) := (memLp_coe_d1p0 u).toLp
  have hw : w =ᵐ[volume] (u : Lp E p (volume.restrict ((⊤ : Opens E) : Set E))) :=
    (memLp_coe_d1p0 u).coeFn_toLp
  -- The equation says that `w - G` is solenoidal.
  have hsol : (∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, ⟪(u : Lp E p (volume.restrict ((⊤ : Opens E) : Set E))) x, ∇ (φ : E → ℝ) x⟫ =
        ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫) ↔ w - G ∈ solenoidalLp E p volume := by
    rw [mem_solenoidalLp_iff_testGradientPairingCLM_eq_zero]
    refine forall_congr' fun φ ↦ ?_
    rw [map_sub, sub_eq_zero, testGradientPairingCLM_apply, testGradientPairingCLM_apply]
    refine Eq.congr_left (integral_congr_ae ?_)
    filter_upwards [hw] with x hx
    rw [hx]
  rw [hsol]
  constructor
  · intro h
    -- `ℙ (w - G) = w - G` and `ℙ w = 0`, so `w = G - ℙ G`.
    have hP := (lerayProjectionLp_eq_self_iff hp₁ hp).2 h
    rw [map_sub, lerayProjectionLp_eq_zero_of_ae_eq_d1p0 hp₁ hp u hw, zero_sub] at hP
    have hwG : w = G - lerayProjectionLp hp₁ hp G := by
      rw [sub_eq_add_neg, hP]
      abel
    rw [← hwG]
    exact hw.symm
  · intro h
    -- `w - G = -ℙ G`, which is solenoidal.
    have hwG : w = G - lerayProjectionLp hp₁ hp G := Lp.ext (hw.trans h)
    rw [hwG, sub_sub_cancel_left]
    refine (ClosedSubmodule.mem_toSubmodule_iff _ _).1 ?_
    exact (solenoidalLp E p volume).toSubmodule.neg_mem
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 (lerayProjectionLp_apply_mem hp₁ hp G))

/-- *Existence and uniqueness for the Laplacian with a divergence datum in $`L^p`.* For
$`1 < p < \infty` and every $`G \in L^p(E; E)` there is exactly one $`u` in the homogeneous Sobolev
space $`D^{1,p}_0(E)` solving $`-\Delta u = -\operatorname{div} G` weakly, that is
$`\int \langle \nabla u, \nabla \varphi \rangle = \int \langle G, \nabla \varphi \rangle` for every
test function $`\varphi`. Its gradient is $`G - \mathbb{P} G`
({name}`TauCeti.PDE.forall_integral_inner_eq_iff_ae_eq_sub_lerayProjectionLp`). -/
theorem existsUnique_forall_integral_inner_eq_integral_inner (hp₁ : 1 < p) (hp : p ≠ ∞)
    (G : Lp E p (volume : Measure E)) :
    ∃! u : D1p0 (volume : Measure E) ⊤ p, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, ⟪(u : Lp E p (volume.restrict ((⊤ : Opens E) : Set E))) x, ∇ (φ : E → ℝ) x⟫ =
        ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫ := by
  set w := G - lerayProjectionLp hp₁ hp G
  have hw : lerayProjectionLp hp₁ hp w = 0 := by
    rw [map_sub, lerayProjectionLp_lerayProjectionLp, sub_self]
  refine ⟨⟨_, Submodule.mem_comap.1
      (ker_lerayProjectionLp_le_comap_d1p0Submodule hp₁ hp (LinearMap.mem_ker.2 hw))⟩,
    (forall_integral_inner_eq_iff_ae_eq_sub_lerayProjectionLp hp₁ hp _ G).2 ?_,
    fun u hu ↦ Subtype.ext (Lp.ext ?_)⟩
  · exact (LpToLpRestrictCLM_coeFn ℝ _ w).filter_mono (ae_mono volume_restrict_top.ge)
  · -- Both are `G - ℙ G` almost everywhere.
    have h₁ := (forall_integral_inner_eq_iff_ae_eq_sub_lerayProjectionLp hp₁ hp u G).1 hu
    exact Filter.EventuallyEq.trans (ae_restrict_of_ae h₁) (LpToLpRestrictCLM_coeFn ℝ _ w).symm

/-- *The $`L^p` bound for the Laplacian with a divergence datum.* For $`1 < p < \infty`, the
solution $`u \in D^{1,p}_0(E)` of $`-\Delta u = -\operatorname{div} G`, that is
$`\int \langle \nabla u, \nabla \varphi \rangle = \int \langle G, \nabla \varphi \rangle` for every
test function $`\varphi`, satisfies $`\|\nabla u\|_p \le (1 + \|\mathbb{P}\|) \|G\|_p`, with
$`\mathbb{P}` the Leray projection on $`L^p`. -/
theorem norm_le_of_forall_integral_inner_eq_integral_inner (hp₁ : 1 < p) (hp : p ≠ ∞)
    {u : D1p0 (volume : Measure E) ⊤ p} {G : Lp E p (volume : Measure E)}
    (hu : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, ⟪(u : Lp E p (volume.restrict ((⊤ : Opens E) : Set E))) x, ∇ (φ : E → ℝ) x⟫ =
        ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫) :
    ‖u‖ ≤ (1 + ‖lerayProjectionLp (E := E) hp₁ hp‖) * ‖G‖ := by
  have h := (forall_integral_inner_eq_iff_ae_eq_sub_lerayProjectionLp hp₁ hp u G).1 hu
  set f := ⇑(u : Lp E p (volume.restrict ((⊤ : Opens E) : Set E)))
  have hμ : eLpNorm f p (volume.restrict ((⊤ : Opens E) : Set E)) = eLpNorm f p volume :=
    congrArg (fun μ : Measure E ↦ eLpNorm f p μ) volume_restrict_top
  have hnorm : ‖u‖ = ‖G - lerayProjectionLp hp₁ hp G‖ := by
    rw [← Submodule.norm_coe, Lp.norm_def, Lp.norm_def, hμ, eLpNorm_congr_ae h]
  rw [hnorm, add_mul, one_mul]
  exact (norm_sub_le _ _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)

/-- *The solutions for different exponents agree.* Let $`1 < p, q < \infty`, and let
$`u \in D^{1,p}_0(E)` and $`u' \in D^{1,q}_0(E)` solve $`-\Delta u = -\operatorname{div} G` and
$`-\Delta u' = -\operatorname{div} G'` weakly, with $`G \in L^p` and $`G' \in L^q` equal almost
everywhere. Then $`\nabla u = \nabla u'` almost everywhere. Combined with
{name}`TauCeti.PDE.existsUnique_forall_integral_inner_eq_integral_inner`, the gradient of the
solution in $`D^{1,2}_0(E)` therefore lies in every $`L^p` that contains the datum, where
{name}`TauCeti.PDE.norm_le_of_forall_integral_inner_eq_integral_inner` bounds it. -/
theorem ae_eq_of_forall_integral_inner_eq_integral_inner (hp₁ : 1 < p) (hp : p ≠ ∞)
    (hq₁ : 1 < q) (hq : q ≠ ∞) {u : D1p0 (volume : Measure E) ⊤ p}
    {u' : D1p0 (volume : Measure E) ⊤ q} {G : Lp E p (volume : Measure E)}
    {G' : Lp E q (volume : Measure E)} (hGG' : G =ᵐ[volume] G')
    (hu : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, ⟪(u : Lp E p (volume.restrict ((⊤ : Opens E) : Set E))) x, ∇ (φ : E → ℝ) x⟫ =
        ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫)
    (hu' : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, ⟪(u' : Lp E q (volume.restrict ((⊤ : Opens E) : Set E))) x, ∇ (φ : E → ℝ) x⟫ =
        ∫ x, ⟪G' x, ∇ (φ : E → ℝ) x⟫) :
    (u : Lp E p (volume.restrict ((⊤ : Opens E) : Set E))) =ᵐ[volume]
      (u' : Lp E q (volume.restrict ((⊤ : Opens E) : Set E))) := by
  filter_upwards [(forall_integral_inner_eq_iff_ae_eq_sub_lerayProjectionLp hp₁ hp u G).1 hu,
    (forall_integral_inner_eq_iff_ae_eq_sub_lerayProjectionLp hq₁ hq u' G').1 hu',
    Lp.coeFn_sub G (lerayProjectionLp hp₁ hp G), Lp.coeFn_sub G' (lerayProjectionLp hq₁ hq G'),
    lerayProjectionLp_ae_eq hp₁ hp hq₁ hq hGG', hGG'] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, Pi.sub_apply, Pi.sub_apply, h₅, h₆]

/-- *The solution operator is the matrix of Riesz transforms.* Let $`G \in L^2(E; E)` and let
$`u \in D^{1,2}_0(E)` solve $`-\Delta u = -\operatorname{div} G` weakly, that is
$`\int \langle \nabla u, \nabla \varphi \rangle = \int \langle G, \nabla \varphi \rangle` for every
test function $`\varphi`. In every orthonormal basis $`e_k`, the component of $`\nabla u` along
{lean}`v` is

$`\langle v, \nabla u \rangle = -\sum_k R_v R_k \langle e_k, G \rangle`,

with $`R_v` the Riesz transform in the direction {lean}`v` and $`R_k = R_{e_k}`; for $`v = e_j` this
reads $`\partial_j u = -\sum_k R_j R_k G_k`. The components are regarded as complex functions. -/
theorem ofReal_inner_ae_eq_neg_sum_rieszTransform {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (v : E) {u : D1p0 (volume : Measure E) ⊤ 2}
    {G : Lp E 2 (volume : Measure E)}
    (hu : ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      ∫ x, ⟪(u : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x, ∇ (φ : E → ℝ) x⟫ =
        ∫ x, ⟪G x, ∇ (φ : E → ℝ) x⟫) :
    (fun x ↦ (⟪v, (u : Lp E 2 (volume.restrict ((⊤ : Opens E) : Set E))) x⟫ : ℂ)) =ᵐ[volume]
      ⇑(-∑ k, rieszTransform ℂ v
        (rieszTransform ℂ (b k) ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp G))) := by
  set L : E →L[ℝ] ℂ := Complex.ofRealCLM ∘L innerSL ℝ v
  have h := (forall_integral_inner_eq_iff_ae_eq_sub_lerayProjectionLp ENNReal.one_lt_two
    ENNReal.ofNat_ne_top u G).1 hu
  rw [lerayProjectionLp_two] at h
  -- `-∑ₖ R_v Rₖ Gₖ = L G - L (ℙ G)` by the Riesz-transform formula for `ℙ`.
  have hP : -∑ k, rieszTransform ℂ v
      (rieszTransform ℂ (b k) ((Complex.ofRealCLM ∘L innerSL ℝ (b k)).compLp G)) =
      L.compLp G - L.compLp (lerayProjection volume G) := by
    rw [compLp_lerayProjection_eq_add_sum_rieszTransform b v G, sub_add_cancel_left]
  rw [hP]
  filter_upwards [h, Lp.coeFn_sub (L.compLp G) (L.compLp (lerayProjection volume G)),
    L.coeFn_compLp G, L.coeFn_compLp (lerayProjection volume G),
    Lp.coeFn_sub G (lerayProjection volume G)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, Pi.sub_apply, h₃, h₄, h₅, Pi.sub_apply]
  simp [L, inner_sub_right]

end PDE

end TauCeti
