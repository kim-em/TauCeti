/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.EnergyForm.Integrated.Symmetry
import TauCeti.MeasureTheory.Function.Lp.Duality
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy form across Hölder conjugate exponents

For $`u \in W^{1,p}(\Omega)` and $`v \in W^{1,q}(\Omega)` the drift- and mass-free energy form
$`a(u, v) = \int_\Omega \langle \nabla v, a \nabla u \rangle` is defined for any exponents. When
$`p` and $`q` are Hölder conjugate and $`a` is uniformly elliptic, its density is integrable, so the
form is additive in $`u` and continuous in $`v \in W^{1,q}(\Omega)`.

Continuity in $`v` lets an equation $`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` with
$`F \in L^p(\Omega)` pass from the test functions $`v \in C_c^{\infty}(\Omega)` to their closure
$`W^{1,q}_0(\Omega)`: a weak solution of $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i` in the
usual sense, tested against $`C_c^{\infty}(\Omega)`, is a solution tested against all of
$`W^{1,q}_0(\Omega)`. This is how the $`W^{1,p}` theory of the Dirichlet problem below the exponent
$`2`, where $`u` need not lie in $`H^1(\Omega)`, compares its solutions with the usual weak
solutions.

## Main declarations

* {forward}`TauCeti.PDE.energyFormIntegral_jetField_eq_setIntegral`: the drift- and mass-free energy
  form of $`u \in W^{1,p}(\Omega)` against $`v \in W^{1,q}(\Omega)` is the set integral of
  $`\langle \nabla v, a \nabla u \rangle`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.energyFormIntegral_jetField_sub_left`: for Hölder
  conjugate $`p` and $`q` and uniformly elliptic $`a`, the form is additive in $`u`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.continuous_energyFormIntegral_jetField_right`: it is
  continuous in $`v \in W^{1,q}(\Omega)`.
* {forward}`TauCeti.PDE.UniformlyEllipticOn.forall_energyFormIntegral_eq_iff_forall_testFunction`:
  the equation $`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` holds for every
  $`v \in W^{1,q}_0(\Omega)` exactly when it holds for every $`v \in C_c^{\infty}(\Omega)`.
* {forward}`TauCeti.PDE.forall_energyFormIntegral_eq_iff_of_forall_exists_gradient_ae_eq`: for
  $`2 \le q`, on a domain of finite measure, it holds for every $`v \in W^{1,q}_0(\Omega)` exactly
  when it holds for every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)`, provided every
  such $`v` has the gradient of an element of $`W^{1,q}_0(\Omega)`.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Distributions Gradient

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The drift- and mass-free energy form of $`u \in W^{1,p}(\Omega)` against
$`v \in W^{1,q}(\Omega)` is the integral of $`\langle \nabla v, a \nabla u \rangle` over $`\Omega`.
-/
theorem energyFormIntegral_jetField_eq_setIntegral (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (u : W1p mu Omega p) (v : W1p mu Omega q) :
    energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u) (jetField v) =
      ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu := by
  rw [energyFormIntegral_zero_zero_eq_integral]
  simp only [jetField_apply]

/-- *Additivity of the energy form across Hölder conjugate exponents.* For Hölder conjugate
{lean}`p` and {lean}`q` and a measurable uniformly elliptic {lean}`a`, the drift- and mass-free
energy form $`a(u, v) = \int_\Omega \langle \nabla v, a \nabla u \rangle` of
$`u \in W^{1,p}(\Omega)` against $`v \in W^{1,q}(\Omega)` satisfies
$`a(u_1 - u_2, v) = a(u_1, v) - a(u_2, v)`. -/
theorem UniformlyEllipticOn.energyFormIntegral_jetField_sub_left [DecidableEq ι]
    [p.HolderConjugate q] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (u₁ u₂ : W1p mu Omega p)
    (v : W1p mu Omega q) :
    energyFormIntegral (mu.restrict Omega) a 0 0 (jetField (u₁ - u₂)) (jetField v) =
      energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u₁) (jetField v) -
        energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u₂) (jetField v) := by
  have hG := h.memLp_matrixBilinearForm_gradient ha v
  have hint (u : W1p mu Omega p) : Integrable
      (fun x => matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x))
      (mu.restrict Omega) :=
    memLp_one_iff_integrable.1 <| (ContinuousLinearMap.id ℝ
      (EuclideanSpace ℝ ι →L[ℝ] ℝ)).memLp_of_bilin 1 hG (Lp.memLp (W1p.gradient u))
  simp only [energyFormIntegral_jetField_eq_setIntegral]
  rw [← integral_sub (hint u₁) (hint u₂)]
  refine integral_congr_ae ((W1p.gradient_sub_ae u₁ u₂).mono fun x hx => ?_)
  dsimp only
  rw [hx]
  simp only [Pi.sub_apply, map_sub]

/-- *Continuity of the energy form in the test function.* For Hölder conjugate {lean}`p` and
{lean}`q`, a measurable uniformly elliptic {lean}`a` and $`u \in W^{1,p}(\Omega)`, the drift- and
mass-free energy form $`v \mapsto a(u, v) = \int_\Omega \langle \nabla v, a \nabla u \rangle` is
continuous on $`W^{1,q}(\Omega)`: it is the form of the transposed coefficient with its arguments
exchanged, continuous in its first argument
({name}`TauCeti.PDE.UniformlyEllipticOn.continuous_energyFormIntegral_jetField_left`). -/
theorem UniformlyEllipticOn.continuous_energyFormIntegral_jetField_right [DecidableEq ι]
    [p.HolderConjugate q] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) (u : W1p mu Omega p) :
    Continuous fun v : W1p mu Omega q =>
      energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u) (jetField v) := by
  have hcont := h.transpose.continuous_energyFormIntegral_jetField_left (p := q) (q := p)
    (continuous_id.matrix_transpose.comp_aestronglyMeasurable ha) u
  refine hcont.congr fun v => ?_
  exact energyFormIntegral_zero_drift_transpose_apply (μ := mu.restrict Omega) (a := a)
    (c := 0) (U := jetField v) (V := jetField u)

/-- *Weak solutions tested against $`C_c^{\infty}(\Omega)` are tested against $`W^{1,q}_0(\Omega)`.*
Let {lean}`p` and {lean}`q` be Hölder conjugate, let {lean}`a` be measurable and uniformly elliptic
on $`\Omega`, let $`F \in L^p(\Omega; \mathbb{R}^n)` and $`u \in W^{1,p}(\Omega)`. Then
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)` exactly
when

$`\int_\Omega \langle \nabla \varphi, a \nabla u \rangle = -\int_\Omega \langle F, \nabla \varphi \rangle`
for every $`\varphi \in C_c^{\infty}(\Omega)`,

that is, when {lean}`u` is a weak solution of $`-\partial_i(a^{ij} \partial_j u) = \partial_i F^i`
in the usual sense. Both sides of the equation are continuous in $`v \in W^{1,q}(\Omega)`, and
$`W^{1,q}_0(\Omega)` is the closure of $`C_c^{\infty}(\Omega)`. -/
theorem UniformlyEllipticOn.forall_energyFormIntegral_eq_iff_forall_testFunction
    [DecidableEq ι] [p.HolderConjugate q] {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hF : MemLp F p (mu.restrict Omega)) (u : W1p mu Omega p) :
    (∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u)
        (jetField (v : W1p mu Omega q)) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu) ↔
      ∀ φ : 𝓓(Omega, ℝ), ∫ x in Omega, matrixBilinearForm (a x)
          (∇ (φ : EuclideanSpace ℝ ι → ℝ) x) (W1p.gradient u x) ∂mu =
        -∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
  -- On the jet of a test function, the two sides are the integrals against its gradient.
  have hφ (φ : 𝓓(Omega, ℝ)) :
      energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u)
          (jetField (W1p.ofTestFunctionₗ mu Omega q φ)) =
        ∫ x in Omega, matrixBilinearForm (a x) (∇ (φ : EuclideanSpace ℝ ι → ℝ) x)
          (W1p.gradient u x) ∂mu ∧
      ∫ x in Omega, ⟪F x, W1p.gradient (W1p.ofTestFunctionₗ mu Omega q φ) x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪F x, ∇ (φ : EuclideanSpace ℝ ι → ℝ) x⟫_ℝ ∂mu := by
    have hgrad := gradientTestFunctionLp_apply_ae (mu := mu) q φ
    rw [energyFormIntegral_jetField_eq_setIntegral, W1p.gradient_ofTestFunctionₗ]
    exact ⟨integral_congr_ae (hgrad.mono fun x hx => by simp only [hx]),
      integral_congr_ae (hgrad.mono fun x hx => by simp only [hx])⟩
  refine ⟨fun hu φ => ?_, fun hu v => ?_⟩
  · rw [← (hφ φ).1, ← (hφ φ).2]
    exact hu ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  · -- The equation defines a closed set of `W^{1,q}(Ω)` containing the test functions.
    have hR : Continuous fun w : W1p mu Omega q =>
        -∫ x in Omega, ⟪F x, W1p.gradient w x⟫_ℝ ∂mu := by
      refine (-((hF.innerLpCLM ℝ (q' := q)).comp W1p.gradient)).continuous.congr fun w => ?_
      simp only [neg_apply, ContinuousLinearMap.comp_apply,
        MemLp.innerLpCLM_apply]
    have hsub := w1p0Submodule_subset_of_isClosed
      (isClosed_eq (h.continuous_energyFormIntegral_jetField_right ha u) hR) fun φ => by
        simp only [Set.mem_ofPred_eq, (hφ φ).1, (hφ φ).2]
        exact hu φ
    exact hsub v.property

/-- *The $`W^{1,q}_0(\Omega)` test class.* Let $`\Omega` have finite measure and $`2 \le q`, and
suppose that every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)` has the gradient of an
element of $`W^{1,q}_0(\Omega)`. A function $`u \in W^{1,p}(\Omega)` satisfies
$`a(u, v) = -\int_\Omega \langle F, \nabla v \rangle` for every $`v \in W^{1,q}_0(\Omega)` exactly
when it satisfies
$`\int_\Omega \langle \nabla v, a \nabla u \rangle = -\int_\Omega \langle F, \nabla v \rangle` for
every $`v \in H^1_0(\Omega)` with $`\nabla v \in L^q(\Omega)`. The first is the usual weak
formulation; below the exponent $`2`, the second is the one in which solutions are constructed by
density and estimated by duality. -/
theorem forall_energyFormIntegral_eq_iff_of_forall_exists_gradient_ae_eq
    (hfin : mu Omega ≠ ∞) (h2q : 2 ≤ q)
    (hW : ∀ v : W1p0 mu Omega 2, MemLp (W1p.gradient (v : W1p mu Omega 2)) q (mu.restrict Omega) →
      ∃ w : W1p0 mu Omega q, W1p.gradient (w : W1p mu Omega q) =ᵐ[mu.restrict Omega]
        W1p.gradient (v : W1p mu Omega 2))
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (u : W1p mu Omega p) :
    (∀ v : W1p0 mu Omega q, energyFormIntegral (mu.restrict Omega) a 0 0 (jetField u)
        (jetField (v : W1p mu Omega q)) =
          -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega q) x⟫_ℝ ∂mu) ↔
      ∀ v : W1p0 mu Omega 2, MemLp (W1p.gradient (v : W1p mu Omega 2)) q (mu.restrict Omega) →
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient (v : W1p mu Omega 2) x)
          (W1p.gradient u x) ∂mu =
            -∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict.2 hfin
  -- Two test functions with the same gradient give the same equation.
  have key {r t : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ t)] (v : W1p mu Omega r) (w : W1p mu Omega t)
      (hvw : W1p.gradient v =ᵐ[mu.restrict Omega] W1p.gradient w)
      (hw : ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient u x) ∂mu =
        -∫ x in Omega, ⟪F x, W1p.gradient w x⟫_ℝ ∂mu) :
      ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu =
        -∫ x in Omega, ⟪F x, W1p.gradient v x⟫_ℝ ∂mu := by
    have h1 : ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient v x) (W1p.gradient u x) ∂mu =
        ∫ x in Omega, matrixBilinearForm (a x) (W1p.gradient w x) (W1p.gradient u x) ∂mu :=
      integral_congr_ae (hvw.mono fun x hx => by simp only [hx])
    have h2 : ∫ x in Omega, ⟪F x, W1p.gradient v x⟫_ℝ ∂mu =
        ∫ x in Omega, ⟪F x, W1p.gradient w x⟫_ℝ ∂mu :=
      integral_congr_ae (hvw.mono fun x hx => by simp only [hx])
    rw [h1, h2, hw]
  simp only [energyFormIntegral_jetField_eq_setIntegral]
  refine ⟨fun hu v hvq => ?_, fun hu v => ?_⟩
  · obtain ⟨w, hw⟩ := hW v hvq
    exact key _ _ hw.symm (hu w)
  · -- `v ∈ W^{1,q}_0(Ω)` lies in `H¹₀(Ω)`, with the same gradient.
    have hv2 := hu ⟨_, W1p.ofExponentLE_mem_w1p0Submodule h2q v.property⟩
      (by rw [W1p.coeFn_gradient_ofExponentLE]; exact Lp.memLp _)
    exact key _ (W1p.ofExponentLE h2q (v : W1p mu Omega q))
      (by rw [W1p.coeFn_gradient_ofExponentLE]) hv2

end PDE

end TauCeti
