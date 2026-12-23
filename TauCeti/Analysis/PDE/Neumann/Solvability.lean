/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.MeasureTheory.Function.L2Space.Pairing
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The pure Neumann problem

Let $`\Omega \subseteq \mathbb{R}^n` be open, preconnected and of finite measure, and let $`a` be a
principal coefficient with essentially bounded energy density and an almost-everywhere lower
quadratic bound $`\lambda \|\xi\|^2 \le \xi \cdot a(x) \xi`, $`\lambda > 0`; no symmetry of $`a` is
assumed. The weak form of the Neumann problem

$`-\partial_i(a^{ij} \partial_j u) = f` in $`\Omega`, with conormal derivative
$`a^{ij} \partial_j u \, \nu_i = 0` on $`\partial\Omega`,

asks for $`u \in H^1(\Omega)` with
$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle = \int_{\Omega} f v` for *every*
$`v \in H^1(\Omega)`. Testing against all of $`H^1(\Omega)`, rather than $`H^1_0(\Omega)` as for the
Dirichlet problem, is what imposes the natural boundary condition; no trace and no boundary
regularity is needed to state it. More generally the right-hand side is any
$`\mathcal{l} \in H^1(\Omega)^*`.

Testing with the constant $`1`, whose gradient vanishes, shows that a solution can only exist when
$`\mathcal{l}(1) = 0`; for $`\mathcal{l} = \int_{\Omega} f \cdot` this is the compatibility
condition $`\int_{\Omega} f = 0`. When the value map $`H^1(\Omega) \to L^2(\Omega)` is compact
(Rellich), the condition is also sufficient, and solutions are unique up to an additive constant.
With $`m(u) = \int_{\Omega} u`, the perturbed form

$`B'(u, v) = \int_{\Omega} \langle a \nabla u, \nabla v\rangle + m(u) m(v)`

is coercive on all of $`H^1(\Omega)`: the map $`u \mapsto (\nabla u, m(u))` is injective, since on a
preconnected domain a function with vanishing gradient is constant and a constant of mean zero
vanishes, and together with the compact value map it controls the $`H^1` norm, so Peetre's
compact-error estimate {name}`ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate` bounds
it below. This is the Poincaré–Wirtinger inequality in the form the Lax–Milgram theorem needs. The
Lax–Milgram solution $`u` of $`B'(u, \cdot) = \mathcal{l}` has
$`m(u) |\Omega| = \mathcal{l}(1) = 0`, obtained by testing with $`1`, so it solves the Neumann
problem and has mean zero.

On a bounded Lipschitz domain the compactness hypothesis is Rellich–Kondrachov
({name}`TauCeti.W1p.isCompactOperator_value_of_isLipschitzDomainWith`). Lipschitz domains are set in
the product $`\mathbb{R} \times E` of their boundary charts while the energy form lives on
{forward_lean}`EuclideanSpace ℝ ι`; as in
{module -checked}`TauCeti.Analysis.PDE.DirichletProblem.Trace` the two are matched by an affine
isometry, along which compactness transfers
({name}`TauCeti.W1p.isCompactOperator_value_of_affineIsometryEquiv`).

Connectedness cannot be dropped: on $`\Omega = (0, 1) \cup (2, 3)` the function equal to $`0` on the
first interval and $`1` on the second solves the homogeneous problem, so solutions are not unique up
to one constant, and the datum $`f` equal to $`1` on the first interval and $`-1` on the second has
$`\int_{\Omega} f = 0` but no solution, since testing with the locally constant $`f` itself gives
$`0 = 2`.

## Main declarations

* {forward}`TauCeti.PDE.exists_eq_add_const_of_forall_energyFormH1_eq`: two solutions of the Neumann
  problem with the same datum differ by a constant.
* {forward}`TauCeti.PDE.existsUnique_setIntegral_eq_zero_forall_energyFormH1_eq`: under
  $`\mathcal{l}(1) = 0` there is exactly one solution of mean zero.
* {forward}`TauCeti.PDE.exists_forall_energyFormH1_eq_iff`: the Neumann problem with datum
  $`\mathcal{l} \in H^1(\Omega)^*` is solvable exactly when $`\mathcal{l}(1) = 0`.
* {forward}`TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_iff`: with an $`L^2` datum $`f`,
  it is solvable exactly when $`\int_{\Omega} f = 0`.
* {forward}`TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_iff_of_isLipschitzDomainWith`: the
  same on a bounded connected Lipschitz domain.
* {forward}`TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_add_frontierTrace_iff`: with a
  boundary datum $`h` for the conormal derivative, the condition is
  $`\int_{\Omega} f + \int_{\partial\Omega} h = 0`.

## References

* H. Brezis, _Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
  Proposition 9.24 (the weak Neumann problem for $`-\Delta u + u = f`) and Problem 47, part B (the
  compatibility condition $`\int f = 0` for $`-u'' = f` with Neumann conditions).
* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.8.1, Theorem 1 (the
  Poincaré–Wirtinger inequality by compactness).
-/

public section

noncomputable section

open Bornology MeasureTheory Module Set TopologicalSpace
open scoped InnerProductSpace Matrix NNReal

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam : ℝ}

section FiniteMeasure

variable [IsFiniteMeasure (mu.restrict (Omega : Set (EuclideanSpace ℝ ι)))]

private theorem pairingL_valueL_const_one (f : Lp ℝ 2 (mu.restrict Omega)) :
    Lp.pairingL f W1p.value (W1p.const 1) = ∫ x in Omega, f x ∂mu := by
  rw [Lp.pairingL_apply]
  refine integral_congr_ae ?_
  filter_upwards [W1p.value_const_ae (mu := mu) (Omega := Omega) (p := 2) 1] with x hx
  rw [hx, mul_one]

-- The shortcut instances of the energy-form file, to aid instance search for continuous bilinear
-- forms on `W^{1,2}(Ω)`.
attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

/-- *Coercivity of the mean-corrected energy form.* If the value map $`H^1(\Omega) \to L^2(\Omega)`
is compact and $`\Omega` is preconnected, the form
$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle + (\int_{\Omega} u)(\int_{\Omega} v)` is
coercive on $`H^1(\Omega)`. -/
private theorem isCoercive_energyFormH1L_add_integralL
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega)) (hlam : 0 < lam)
    (ha : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ)) :
    IsCoercive (energyFormH1L (b := 0) (c := 0) hcoeff +
      (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
        (W1p.integralL (mu := mu) (Omega := Omega) (p := 2))
        (W1p.integralL (mu := mu) (Omega := Omega) (p := 2))) := by
  -- The gradient together with the mean is injective on a preconnected domain.
  let T := (W1p.gradient (mu := mu) (Omega := Omega) (p := 2)).prod
    (W1p.integralL (mu := mu) (Omega := Omega) (p := 2))
  have hdisj : Disjoint T.ker (⊤ : Submodule ℝ (W1p mu Omega 2)) := by
    rw [Submodule.disjoint_def]
    intro u hu _
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      Prod.mk_eq_zero] at hu
    exact W1p.eq_zero_of_gradient_eq_zero_of_integralL_eq_zero hconn hu.1 hu.2
  -- With the compact value map it bounds the `H¹` norm below (Peetre).
  obtain ⟨c, hc, hcT⟩ := T.exists_pos_mul_norm_le_of_compact_estimate (C := 1) hK
    (fun u => by
      have h1 := W1p.norm_le_norm_value_add_norm_gradient u
      have h2 : ‖W1p.gradient u‖ ≤ ‖T u‖ := by simp [T, Prod.norm_def]
      rw [one_mul]
      linarith)
    (by simp) hdisj
  refine ⟨min lam 1 * c ^ 2, by positivity, fun u => ?_⟩
  have hT : c * ‖u‖ ≤ max ‖W1p.gradient u‖ |W1p.integralL u| := by
    simpa [T, Prod.norm_def] using hcT u Submodule.mem_top
  have hsq : (c * ‖u‖) ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 + W1p.integralL u ^ 2 := by
    have h0 : 0 ≤ c * ‖u‖ := by positivity
    rcases le_total ‖W1p.gradient u‖ |W1p.integralL u| with hle | hle
    · rw [max_eq_right hle] at hT
      nlinarith [sq_abs (W1p.integralL u), sq_nonneg ‖W1p.gradient u‖]
    · rw [max_eq_left hle] at hT
      nlinarith [sq_nonneg (W1p.integralL u)]
  have hE := mul_norm_gradient_sq_le_energyFormH1_self (b := 0) (c := 0) hcoeff .rfl ha
    (ae_of_all _ fun _ => le_rfl) u
  have hmin : min lam 1 * (‖W1p.gradient u‖ ^ 2 + W1p.integralL u ^ 2) ≤
      lam * ‖W1p.gradient u‖ ^ 2 + W1p.integralL u ^ 2 := by
    nlinarith [min_le_left lam 1, min_le_right lam 1, sq_nonneg ‖W1p.gradient u‖,
      sq_nonneg (W1p.integralL u)]
  simp only [add_apply, energyFormH1L_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply']
  nlinarith [mul_le_mul_of_nonneg_left hsq (le_min hlam.le zero_le_one)]

/-- *Uniqueness for the Neumann problem up to constants.* Let $`\Omega` be preconnected and of
finite measure, and let {lean}`a` have essentially bounded energy density and satisfy
$`\lambda \|\xi\|^2 \le \xi \cdot a(x) \xi` almost everywhere on $`\Omega`, with $`\lambda > 0`. If
$`\int_{\Omega} \langle a \nabla u_1, \nabla v\rangle = \int_{\Omega} \langle a \nabla u_2, \nabla v\rangle`
for every $`v \in H^1(\Omega)`, then $`u_1 - u_2` is a constant. No compactness is needed. -/
theorem exists_eq_add_const_of_forall_energyFormH1_eq
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega)) (hlam : 0 < lam)
    (ha : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    {u₁ u₂ : W1p mu Omega 2}
    (h : ∀ v : W1p mu Omega 2, energyFormH1 a 0 0 u₁ v = energyFormH1 a 0 0 u₂ v) :
    ∃ δ : ℝ, u₁ = u₂ + W1p.const δ := by
  have hE := mul_norm_gradient_sq_le_energyFormH1_self (b := 0) (c := 0) hcoeff .rfl ha
    (ae_of_all _ fun _ => le_rfl) (u₁ - u₂)
  rw [energyFormH1_sub_left (b := 0) (c := 0) hcoeff, h, sub_self] at hE
  have hg : W1p.gradient (u₁ - u₂) = 0 := by
    have hsq : ‖W1p.gradient (u₁ - u₂)‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hE hlam) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)
  obtain ⟨δ, hδ⟩ := W1p.exists_eq_const_of_gradient_eq_zero hconn hg
  exact ⟨δ, by rw [← hδ, add_sub_cancel]⟩

/-- *The Neumann problem: existence and uniqueness of the solution of mean zero.* Let $`\Omega` be
preconnected and of finite measure with compact value map $`H^1(\Omega) \to L^2(\Omega)`, and let
{lean}`a` have essentially bounded energy density and satisfy
$`\lambda \|\xi\|^2 \le \xi \cdot a(x) \xi` almost everywhere on $`\Omega`, with $`\lambda > 0`. If
$`\mathcal{l} \in H^1(\Omega)^*` vanishes on the constant $`1`, there is exactly one
$`u \in H^1(\Omega)` with $`\int_{\Omega} u = 0` and

$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle = \mathcal{l} v` for every $`v \in H^1(\Omega)`,

the weak Neumann problem with datum {lean}`ℓ`. The boundary part of {lean}`ℓ`, if any, prescribes
the conormal derivative: for $`\mathcal{l} = \int_{\Omega} f \cdot` it is the homogeneous condition
$`a^{ij} \partial_j u \, \nu_i = 0` on $`\partial\Omega`. -/
theorem existsUnique_setIntegral_eq_zero_forall_energyFormH1_eq
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega)) (hlam : 0 < lam)
    (ha : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    {ℓ : StrongDual ℝ (W1p mu Omega 2)} (hℓ : ℓ (W1p.const 1) = 0) :
    ∃! u : W1p mu Omega 2, ∫ x in Omega, W1p.value u x ∂mu = 0 ∧
      ∀ v : W1p mu Omega 2, energyFormH1 a 0 0 u v = ℓ v := by
  obtain ⟨u, hu⟩ :=
    (isCoercive_energyFormH1L_add_integralL hK hconn hcoeff hlam ha).exists_forall_eq ℓ
  have hB (v : W1p mu Omega 2) :
      energyFormH1 a 0 0 u v + W1p.integralL u * W1p.integralL v = ℓ v := by
    simpa using hu v
  -- Testing with the constant `1` shows that `u` has mean zero.
  have hm : W1p.integralL u = 0 := by
    have h1 := hB (W1p.const 1)
    rw [energyFormH1_const_right, zero_add, hℓ, W1p.integralL_const, mul_one] at h1
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact h0
    · rw [W1p.integralL_apply]
      exact setIntegral_measure_zero _
        ((measureReal_eq_zero_iff (isFiniteMeasure_restrict.1 inferInstance)).1 h0)
  refine ⟨u, ⟨(W1p.integralL_apply u).symm.trans hm, fun v => ?_⟩, fun w hw => ?_⟩
  · simpa [hm] using hB v
  -- Two solutions of mean zero differ by a constant of mean zero, which vanishes.
  obtain ⟨δ, hδ⟩ := exists_eq_add_const_of_forall_energyFormH1_eq hconn hcoeff hlam ha
    (u₁ := w) (u₂ := u) fun v => (hw.2 v).trans (by simpa [hm] using (hB v).symm)
  have hint : W1p.integralL (W1p.const δ : W1p mu Omega 2) = 0 := by
    have h := congrArg W1p.integralL hδ
    rw [map_add, hm, W1p.integralL_apply, hw.1, zero_add] at h
    exact h.symm
  rw [hδ, W1p.eq_zero_of_gradient_eq_zero_of_integralL_eq_zero hconn (W1p.gradient_const δ) hint,
    add_zero]

/-- *Solvability of the Neumann problem.* Under the hypotheses of
{name}`TauCeti.PDE.existsUnique_setIntegral_eq_zero_forall_energyFormH1_eq`, the problem
$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle = \mathcal{l} v` for every $`v \in H^1(\Omega)`
has a solution $`u \in H^1(\Omega)` exactly when {lean}`ℓ` vanishes on the constant $`1`. Necessity
holds because constants have zero gradient. -/
theorem exists_forall_energyFormH1_eq_iff
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega)) (hlam : 0 < lam)
    (ha : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (ℓ : StrongDual ℝ (W1p mu Omega 2)) :
    (∃ u : W1p mu Omega 2, ∀ v : W1p mu Omega 2, energyFormH1 a 0 0 u v = ℓ v) ↔
      ℓ (W1p.const 1) = 0 :=
  ⟨fun ⟨u, hu⟩ => (hu _).symm.trans (energyFormH1_const_right a u 1), fun hℓ =>
    (existsUnique_setIntegral_eq_zero_forall_energyFormH1_eq hK hconn hcoeff hlam ha
      hℓ).exists.imp fun _ h => h.2⟩

/-- *The compatibility condition of the Neumann problem.* Under the hypotheses of
{name}`TauCeti.PDE.existsUnique_setIntegral_eq_zero_forall_energyFormH1_eq`, for
$`f \in L^2(\Omega)` the weak Neumann problem $`-\partial_i(a^{ij} \partial_j u) = f` in $`\Omega`,
$`a^{ij} \partial_j u \, \nu_i = 0` on $`\partial\Omega`, that is

$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle = \int_{\Omega} f v` for every
$`v \in H^1(\Omega)`,

has a solution $`u \in H^1(\Omega)` exactly when $`\int_{\Omega} f = 0`. -/
theorem exists_forall_energyFormH1_eq_setIntegral_iff
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := Omega) (p := 2)))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega)) (hlam : 0 < lam)
    (ha : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (f : Lp ℝ 2 (mu.restrict Omega)) :
    (∃ u : W1p mu Omega 2, ∀ v : W1p mu Omega 2,
        energyFormH1 a 0 0 u v = ∫ x in Omega, f x * W1p.value v x ∂mu) ↔
      ∫ x in Omega, f x ∂mu = 0 := by
  have key := exists_forall_energyFormH1_eq_iff hK hconn hcoeff hlam ha (Lp.pairingL f W1p.value)
  rw [pairingL_valueL_const_one] at key
  simpa only [Lp.pairingL_apply] using key

end FiniteMeasure

section LipschitzDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {Ω : Opens (EuclideanSpace ℝ ι)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An affine-isometric copy {lean}`Ω` of a bounded set {lean}`V` has finite volume. -/
private theorem isFiniteMeasure_volume_restrict_of_eq_symm_preimage
    (hVb : IsBounded (V : Set (WithLp 2 (ℝ × E))))
    (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hVΩ : (V : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' Ω) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
  simpa [hVΩ, Set.preimage_preimage] using e.isFiniteMeasure_volume_restrict_preimage hVb

/-- *The Neumann problem on a bounded Lipschitz domain.* Let an affine isometry {lean}`e` carry
{lean}`(Ω : Set (EuclideanSpace ℝ ι))` onto a bounded Lipschitz domain {lean}`V`, and let {lean}`Ω`
be connected. Let {lean}`a` have essentially bounded energy density and satisfy
$`\lambda \|\xi\|^2 \le \xi \cdot a(x) \xi` almost everywhere on {lean}`Ω`, with $`\lambda > 0`, as
an inverse-coercive coefficient does
({name (scope := "TauCeti.Analysis.PDE.Ellipticity.InverseCoercive")}`TauCeti.PDE.IsUniformlyEllipticAE`).
For $`f \in L^2(\Omega)` the weak Neumann problem

$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle = \int_{\Omega} f v` for every
$`v \in H^1(\Omega)`

has a solution $`u \in H^1(\Omega)` exactly when $`\int_{\Omega} f = 0`; by
{name}`TauCeti.PDE.exists_eq_add_const_of_forall_energyFormH1_eq` it is then unique up to an
additive constant. -/
theorem exists_forall_energyFormH1_eq_setIntegral_iff_of_isLipschitzDomainWith
    (hV : (V : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hVb : IsBounded (V : Set (WithLp 2 (ℝ × E))))
    (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hVΩ : (V : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' Ω)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ ι)))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω))
    (hlam : 0 < lam)
    (ha : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    (∃ u : W1p volume Ω 2, ∀ v : W1p volume Ω 2,
        energyFormH1 a 0 0 u v = ∫ x in Ω, f x * W1p.value v x) ↔
      ∫ x in Ω, f x = 0 := by
  have := isFiniteMeasure_volume_restrict_of_eq_symm_preimage hVb e hVΩ
  have hK := W1p.isCompactOperator_value_of_isLipschitzDomainWith_of_affineIsometryEquiv
    (p := 2) hV hVb e hVΩ
  exact exists_forall_energyFormH1_eq_setIntegral_iff hK hconn hcoeff hlam ha f

/-- *The Neumann problem with a boundary datum.* Under the hypotheses of
{name}`TauCeti.PDE.exists_forall_energyFormH1_eq_setIntegral_iff_of_isLipschitzDomainWith`, let
$`f \in L^2(\Omega)` and let $`h \in L^2(\partial V)` for the surface measure $`\mu_{\mathrm{HE}}`
of the frontier of {lean}`V`. Writing $`T` for the trace on $`\partial V`
({name}`TauCeti.W1p.frontierTrace`), the problem

$`\int_{\Omega} \langle a \nabla u, \nabla v\rangle = \int_{\Omega} f v + \int_{\partial V} h \cdot T(v \circ e^{-1}) \, d\mu_{\mathrm{HE}}`
for every $`v \in H^1(\Omega)`,

the weak form of $`-\partial_i(a^{ij} \partial_j u) = f` in {lean}`Ω` with conormal derivative
$`a^{ij} \partial_j u \, \nu_i = h \circ e` on $`\partial\Omega` for the outer normal $`\nu`, has a
solution $`u \in H^1(\Omega)` exactly when
$`\int_{\Omega} f + \int_{\partial V} h \, d\mu_{\mathrm{HE}} = 0`. The constant $`1` has trace
$`1`, which gives the boundary term. -/
theorem exists_forall_energyFormH1_eq_setIntegral_add_frontierTrace_iff
    (hV : (V : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hVb : IsBounded (V : Set (WithLp 2 (ℝ × E))))
    (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hVΩ : (V : Set (WithLp 2 (ℝ × E))) = e.symm ⁻¹' Ω)
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ ι)))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (volume.restrict Ω))
    (hlam : 0 < lam)
    (ha : ∀ᵐ x ∂volume.restrict Ω, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (f : Lp ℝ 2 (volume.restrict Ω))
    (h : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (V : Set (WithLp 2 (ℝ × E)))))) :
    (∃ u : W1p volume Ω 2, ∀ v : W1p volume Ω 2,
        energyFormH1 a 0 0 u v = (∫ x in Ω, f x * W1p.value v x) +
          ∫ y in frontier (V : Set (WithLp 2 (ℝ × E))), h y *
            W1p.frontierTrace ENNReal.ofNat_ne_top hV hVb
              (W1p.compAffineIsometryEquivL e.symm hVΩ v) y ∂μHE[finrank ℝ E]) ↔
      (∫ x in Ω, f x) +
        ∫ y in frontier (V : Set (WithLp 2 (ℝ × E))), h y ∂μHE[finrank ℝ E] = 0 := by
  have := isFiniteMeasure_volume_restrict_of_eq_symm_preimage hVb e hVΩ
  have hK := W1p.isCompactOperator_value_of_isLipschitzDomainWith_of_affineIsometryEquiv
    (p := 2) hV hVb e hVΩ
  let ℓ : StrongDual ℝ (W1p volume Ω 2) := Lp.pairingL f W1p.value +
    Lp.pairingL h ((W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hV hVb).comp
      (W1p.compAffineIsometryEquivL e.symm hVΩ))
  have hℓ (v : W1p volume Ω 2) : ℓ v = (∫ x in Ω, f x * W1p.value v x) +
      ∫ y in frontier (V : Set (WithLp 2 (ℝ × E))), h y *
        W1p.frontierTrace ENNReal.ofNat_ne_top hV hVb
          (W1p.compAffineIsometryEquivL e.symm hVΩ v) y ∂μHE[finrank ℝ E] := by
    simp only [ℓ, add_apply, Lp.pairingL_apply, ContinuousLinearMap.comp_apply]
  -- The constant `1` has value `1` on `V` after the change of coordinates, hence trace `1`.
  have hv1 : W1p.value (W1p.compAffineIsometryEquivL e.symm hVΩ (W1p.const 1 : W1p volume Ω 2))
      =ᵐ[volume.restrict (V : Set (WithLp 2 (ℝ × E)))] fun _ => (1 : ℝ) := by
    have hmp : MeasurePreserving e.symm (volume.restrict (V : Set (WithLp 2 (ℝ × E))))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
      hVΩ ▸ e.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae e.symm hVΩ
      (W1p.const 1 : W1p volume Ω 2),
      hmp.quasiMeasurePreserving.ae (W1p.value_const_ae (Omega := Ω) (p := 2) 1)] with y h1 h2
    rw [h1, h2]
  have hT1 := W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hV hVb
    continuousOn_const hv1
  have h1 : ℓ (W1p.const 1) = (∫ x in Ω, f x) +
      ∫ y in frontier (V : Set (WithLp 2 (ℝ × E))), h y ∂μHE[finrank ℝ E] := by
    rw [add_apply, pairingL_valueL_const_one, Lp.pairingL_apply]
    exact congrArg _ (integral_congr_ae (hT1.mono fun y hy => by
      simp only [ContinuousLinearMap.comp_apply, hy, mul_one]))
  have key := exists_forall_energyFormH1_eq_iff hK hconn hcoeff hlam ha ℓ
  rw [h1] at key
  simpa only [hℓ] using key

end LipschitzDomain

end PDE

end TauCeti
