/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Analysis.PDE.Viscosity.Basic
import TauCeti.Analysis.PDE.Viscosity.Consistency
import scripts.DocRoles

set_option doc.verso true

/-!
# Viscosity solutions of the Hamilton–Jacobi equation $`-\partial_t u + H(x, D_x u) = 0`

For $`\varphi` on $`\mathbb{R} \times E`, we use
$`\operatorname{timeFDeriv}(\varphi, t, x) = D\varphi(t, x)(1, 0)` and
$`\operatorname{spatialFDeriv}(\varphi, x, t) = D\varphi(t, x) \circ (v \mapsto (0, v))` from
{module}`TauCeti.Analysis.Calculus.ParametricFDeriv`. For a Hamiltonian $`H` taking a point of $`E`
and a continuous $`\mathbb{R}`-linear functional on $`E` to a real number, a set
$`\Omega \subseteq \mathbb{R} \times E` and $`u : \mathbb{R} \times E \to \mathbb{R}`, the function
$`u` is a viscosity subsolution of $`-\partial_t u + H(x, D_x u) = 0` on $`\Omega` when
$`-\partial_t \varphi(z) + H(x, D_x \varphi(z)) \le 0` for every $`C^1` function $`\varphi` and
every $`z = (t, x) \in \Omega` at which $`u - \varphi` has a local maximum relative to $`\Omega`. It
is a viscosity supersolution when $`0 \le -\partial_t \varphi(z) + H(x, D_x \varphi(z))` at local
minima, and a viscosity solution when it is both. This is the equation solved by the value function
of a finite-horizon optimal control problem, which is given at the final time.

No regularity of $`u` is assumed in these definitions. On an open set, a viscosity subsolution
(supersolution) of the general first-order equation $`F(z, u, Du) = 0` of
{module}`TauCeti.Analysis.PDE.Viscosity.Basic`, with
$`F(z, r, p) = -p(1, 0) + H(x, p \circ (v \mapsto (0, v)))`, is one of
$`-\partial_t u + H(x, D_x u) = 0`. For $`u` of class $`C^1` and $`\Omega` open the definitions
reduce to the pointwise equation and inequalities: testing with $`\varphi = u` gives one direction,
and the other is the consistency of the general predicates
({module}`TauCeti.Analysis.PDE.Viscosity.Consistency`) transported along this bridge.

## Main definitions

* {forward}`TauCeti.IsHamiltonJacobiViscositySubsolution`,
  {forward}`TauCeti.IsHamiltonJacobiViscositySupersolution` and
  {forward}`TauCeti.IsHamiltonJacobiViscositySolution`: viscosity sub-, super- and solutions of
  $`-\partial_t u + H(x, D_x u) = 0` on $`\Omega`.

## Main statements

* {forward}`TauCeti.IsViscositySubsolution.isHamiltonJacobiViscositySubsolution` and its
  supersolution and solution counterparts: on an open set, a viscosity sub- (super-) solution of the
  general first-order equation with the evolution operator is one of
  $`-\partial_t u + H(x, D_x u) = 0`.
* {forward}`TauCeti.IsHamiltonJacobiViscositySubsolution.neg_timeFDeriv_add_le_zero` and its
  supersolution counterpart: a $`C^1` viscosity subsolution (supersolution) is a classical one.
* {forward}`TauCeti.isHamiltonJacobiViscositySubsolution_of_differentiableOn` and its supersolution
  counterpart: on an open set, a function differentiable there that satisfies the inequality
  pointwise is a viscosity subsolution (supersolution).
* {forward}`TauCeti.isHamiltonJacobiViscositySolution_iff_of_contDiff`: on an open set, a $`C^1`
  function is a viscosity solution exactly when it is a classical solution.

## Provenance

Adapted to the terminal-value convention from PDEAtlas (https://github.com/lean-dojo/PDEAtlas),
commit [69b65dd][PDEAtlas-69b65dd],
[PDE/Hyperbolic/HamiltonJacobi/Control/Viscosity.lean][Viscosity], Apache-2.0.

## References

* D. Liberzon, _Calculus of Variations and Optimal Control Theory: A Concise Introduction_,
  Princeton University Press, 2012, §5.3.2, p. 140, and §5.3.3, p. 141.
* M. G. Crandall, L. C. Evans and P.-L. Lions, *Some properties of viscosity solutions of
  Hamilton–Jacobi equations*, Trans. Amer. Math. Soc. 282 (1984), 487–502.
* J. Calder, _Lecture notes on viscosity solutions_, University of Minnesota, 2018, Definition 2.1.

[PDEAtlas-69b65dd]: https://github.com/lean-dojo/PDEAtlas/tree/69b65dd04186182aa355898ce14a82f2ba3a8834
[Viscosity]: https://github.com/lean-dojo/PDEAtlas/blob/69b65dd04186182aa355898ce14a82f2ba3a8834/PDE/Hyperbolic/HamiltonJacobi/Control/Viscosity.lean
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- {lean}`u` is a viscosity subsolution of $`-\partial_t u + H(x, D_x u) = 0` on {lean}`Ω`:
whenever $`\varphi` is $`C^1` and $`u - \varphi` has a local maximum relative to {lean}`Ω` at
$`z \in \Omega`, $`-\partial_t \varphi(z) + H(x, D_x \varphi(z)) \le 0`, where $`x` is the state
coordinate of $`z`. -/
structure IsHamiltonJacobiViscositySubsolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop where
  /-- The viscosity inequality at a local maximum of $`u - \varphi` relative to {lean}`Ω`. -/
  le_zero ⦃φ : ℝ × E → ℝ⦄ (hφ : ContDiff ℝ 1 φ) ⦃z : ℝ × E⦄ (hz : z ∈ Ω)
    (hmax : IsLocalMaxOn (fun w ↦ u w - φ w) Ω z) :
    -timeFDeriv φ z.1 z.2 + H z.2 (spatialFDeriv φ z.2 z.1) ≤ 0

/-- {lean}`u` is a viscosity supersolution of $`-\partial_t u + H(x, D_x u) = 0` on {lean}`Ω`:
whenever $`\varphi` is $`C^1` and $`u - \varphi` has a local minimum relative to {lean}`Ω` at
$`z \in \Omega`, $`0 \le -\partial_t \varphi(z) + H(x, D_x \varphi(z))`, where $`x` is the state
coordinate of $`z`. -/
structure IsHamiltonJacobiViscositySupersolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop where
  /-- The viscosity inequality at a local minimum of $`u - \varphi` relative to {lean}`Ω`. -/
  zero_le ⦃φ : ℝ × E → ℝ⦄ (hφ : ContDiff ℝ 1 φ) ⦃z : ℝ × E⦄ (hz : z ∈ Ω)
    (hmin : IsLocalMinOn (fun w ↦ u w - φ w) Ω z) :
    0 ≤ -timeFDeriv φ z.1 z.2 + H z.2 (spatialFDeriv φ z.2 z.1)

/-- A viscosity solution of $`-\partial_t u + H(x, D_x u) = 0` on {lean}`Ω` is both a viscosity
subsolution and a viscosity supersolution. -/
structure IsHamiltonJacobiViscositySolution (H : E → (E →L[ℝ] ℝ) → ℝ) (Ω : Set (ℝ × E))
    (u : ℝ × E → ℝ) : Prop
    extends IsHamiltonJacobiViscositySubsolution H Ω u,
      IsHamiltonJacobiViscositySupersolution H Ω u

section Properties

variable {H : E → (E →L[ℝ] ℝ) → ℝ} {Ω Ω' : Set (ℝ × E)} {u : ℝ × E → ℝ}

/-- A viscosity subsolution on {lean}`Ω` is one on every open subset of {lean}`Ω`. -/
theorem IsHamiltonJacobiViscositySubsolution.mono (h : IsHamiltonJacobiViscositySubsolution H Ω u)
    (hΩ' : IsOpen Ω') (hΩ'Ω : Ω' ⊆ Ω) : IsHamiltonJacobiViscositySubsolution H Ω' u :=
  ⟨fun _ hφ _ hz hmax ↦
    h.le_zero hφ (hΩ'Ω hz) ((hmax.isLocalMax (hΩ'.mem_nhds hz)).isLocalMaxOn Ω)⟩

/-- A viscosity supersolution on {lean}`Ω` is one on every open subset of {lean}`Ω`. -/
theorem IsHamiltonJacobiViscositySupersolution.mono
    (h : IsHamiltonJacobiViscositySupersolution H Ω u) (hΩ' : IsOpen Ω') (hΩ'Ω : Ω' ⊆ Ω) :
    IsHamiltonJacobiViscositySupersolution H Ω' u :=
  ⟨fun _ hφ _ hz hmin ↦
    h.zero_le hφ (hΩ'Ω hz) ((hmin.isLocalMin (hΩ'.mem_nhds hz)).isLocalMinOn Ω)⟩

/-- A viscosity solution on {lean}`Ω` is one on every open subset of {lean}`Ω`. -/
theorem IsHamiltonJacobiViscositySolution.mono (h : IsHamiltonJacobiViscositySolution H Ω u)
    (hΩ' : IsOpen Ω') (hΩ'Ω : Ω' ⊆ Ω) : IsHamiltonJacobiViscositySolution H Ω' u :=
  { toIsHamiltonJacobiViscositySubsolution :=
      h.toIsHamiltonJacobiViscositySubsolution.mono hΩ' hΩ'Ω
    toIsHamiltonJacobiViscositySupersolution :=
      h.toIsHamiltonJacobiViscositySupersolution.mono hΩ' hΩ'Ω }

/-! ### Classical solutions -/

/-- A $`C^1` viscosity subsolution satisfies $`-\partial_t u + H(x, D_x u) \le 0` at every point of
{lean}`Ω`: test with $`\varphi = u`. -/
theorem IsHamiltonJacobiViscositySubsolution.neg_timeFDeriv_add_le_zero
    (h : IsHamiltonJacobiViscositySubsolution H Ω u) (hu : ContDiff ℝ 1 u) {z : ℝ × E}
    (hz : z ∈ Ω) : -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) ≤ 0 :=
  h.le_zero hu hz (by simpa only [sub_self] using isLocalMaxOn_const)

/-- A $`C^1` viscosity supersolution satisfies $`0 \le -\partial_t u + H(x, D_x u)` at every point
of {lean}`Ω`: test with $`\varphi = u`. -/
theorem IsHamiltonJacobiViscositySupersolution.zero_le_neg_timeFDeriv_add
    (h : IsHamiltonJacobiViscositySupersolution H Ω u) (hu : ContDiff ℝ 1 u) {z : ℝ × E}
    (hz : z ∈ Ω) : 0 ≤ -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) :=
  h.zero_le hu hz (by simpa only [sub_self] using isLocalMinOn_const)

/-- A $`C^1` viscosity solution satisfies $`-\partial_t u + H(x, D_x u) = 0` at every point of
{lean}`Ω`. -/
theorem IsHamiltonJacobiViscositySolution.neg_timeFDeriv_add_eq_zero
    (h : IsHamiltonJacobiViscositySolution H Ω u) (hu : ContDiff ℝ 1 u) {z : ℝ × E}
    (hz : z ∈ Ω) : -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) = 0 :=
  le_antisymm (h.toIsHamiltonJacobiViscositySubsolution.neg_timeFDeriv_add_le_zero hu hz)
    (h.toIsHamiltonJacobiViscositySupersolution.zero_le_neg_timeFDeriv_add hu hz)

/-- On an open set {lean}`Ω`, a viscosity subsolution of the general first-order equation
$`F(z, u, Du) = 0` with $`F(z, r, p) = -p(1, 0) + H(x, p \circ (v \mapsto (0, v)))` is a viscosity
subsolution of $`-\partial_t u + H(x, D_x u) = 0` on {lean}`Ω`. -/
theorem IsViscositySubsolution.isHamiltonJacobiViscositySubsolution (hΩ : IsOpen Ω)
    (h : IsViscositySubsolution
      (fun z _ p ↦ -p (1, 0) + H z.2 (p.comp (ContinuousLinearMap.inr ℝ ℝ E))) Ω u) :
    IsHamiltonJacobiViscositySubsolution H Ω u :=
  ⟨fun _ hφ _ hz hmax ↦ by
    simpa only [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta] using
      h.le_zero hz hφ.contDiffAt (hmax.isLocalMax (hΩ.mem_nhds hz))⟩

/-- On an open set {lean}`Ω`, a viscosity supersolution of the general first-order equation
$`F(z, u, Du) = 0` with $`F(z, r, p) = -p(1, 0) + H(x, p \circ (v \mapsto (0, v)))` is a viscosity
supersolution of $`-\partial_t u + H(x, D_x u) = 0` on {lean}`Ω`. -/
theorem IsViscositySupersolution.isHamiltonJacobiViscositySupersolution (hΩ : IsOpen Ω)
    (h : IsViscositySupersolution
      (fun z _ p ↦ -p (1, 0) + H z.2 (p.comp (ContinuousLinearMap.inr ℝ ℝ E))) Ω u) :
    IsHamiltonJacobiViscositySupersolution H Ω u :=
  ⟨fun _ hφ _ hz hmin ↦ by
    simpa only [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta] using
      h.zero_le hz hφ.contDiffAt (hmin.isLocalMin (hΩ.mem_nhds hz))⟩

/-- On an open set {lean}`Ω`, a viscosity solution of the general first-order equation
$`F(z, u, Du) = 0` with $`F(z, r, p) = -p(1, 0) + H(x, p \circ (v \mapsto (0, v)))` is a viscosity
solution of $`-\partial_t u + H(x, D_x u) = 0` on {lean}`Ω`. -/
theorem IsViscositySolution.isHamiltonJacobiViscositySolution (hΩ : IsOpen Ω)
    (h : IsViscositySolution
      (fun z _ p ↦ -p (1, 0) + H z.2 (p.comp (ContinuousLinearMap.inr ℝ ℝ E))) Ω u) :
    IsHamiltonJacobiViscositySolution H Ω u :=
  { toIsHamiltonJacobiViscositySubsolution :=
      h.toIsViscositySubsolution.isHamiltonJacobiViscositySubsolution hΩ
    toIsHamiltonJacobiViscositySupersolution :=
      h.toIsViscositySupersolution.isHamiltonJacobiViscositySupersolution hΩ }

/-- On an open set {lean}`Ω`, a function differentiable on {lean}`Ω` with
$`-\partial_t u + H(x, D_x u) \le 0` at every point of {lean}`Ω` is a viscosity subsolution there.
-/
theorem isHamiltonJacobiViscositySubsolution_of_differentiableOn (hΩ : IsOpen Ω)
    (hu : DifferentiableOn ℝ u Ω)
    (h : ∀ z ∈ Ω, -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) ≤ 0) :
    IsHamiltonJacobiViscositySubsolution H Ω u :=
  IsViscositySubsolution.isHamiltonJacobiViscositySubsolution hΩ <|
    isViscositySubsolution_of_forall_le_zero (fun z hz ↦ hu.differentiableAt (hΩ.mem_nhds hz))
      (by simpa only [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta] using h)

/-- On an open set {lean}`Ω`, a function differentiable on {lean}`Ω` with
$`0 \le -\partial_t u + H(x, D_x u)` at every point of {lean}`Ω` is a viscosity supersolution there.
-/
theorem isHamiltonJacobiViscositySupersolution_of_differentiableOn (hΩ : IsOpen Ω)
    (hu : DifferentiableOn ℝ u Ω)
    (h : ∀ z ∈ Ω, 0 ≤ -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1)) :
    IsHamiltonJacobiViscositySupersolution H Ω u :=
  IsViscositySupersolution.isHamiltonJacobiViscositySupersolution hΩ <|
    isViscositySupersolution_of_forall_zero_le (fun z hz ↦ hu.differentiableAt (hΩ.mem_nhds hz))
      (by simpa only [timeFDeriv_apply, spatialFDeriv_def, Prod.mk.eta] using h)

/-- On an open set {lean}`Ω`, a function differentiable on {lean}`Ω` with
$`-\partial_t u + H(x, D_x u) = 0` at every point of {lean}`Ω` is a viscosity solution there. -/
theorem isHamiltonJacobiViscositySolution_of_differentiableOn (hΩ : IsOpen Ω)
    (hu : DifferentiableOn ℝ u Ω)
    (h : ∀ z ∈ Ω, -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) = 0) :
    IsHamiltonJacobiViscositySolution H Ω u :=
  { toIsHamiltonJacobiViscositySubsolution :=
      isHamiltonJacobiViscositySubsolution_of_differentiableOn hΩ hu fun z hz ↦ (h z hz).le
    toIsHamiltonJacobiViscositySupersolution :=
      isHamiltonJacobiViscositySupersolution_of_differentiableOn hΩ hu fun z hz ↦ (h z hz).ge }

/-- On an open set, a $`C^1` function is a viscosity subsolution of
$`-\partial_t u + H(x, D_x u) = 0` exactly when it is a classical one. -/
theorem isHamiltonJacobiViscositySubsolution_iff_of_contDiff (hΩ : IsOpen Ω)
    (hu : ContDiff ℝ 1 u) :
    IsHamiltonJacobiViscositySubsolution H Ω u ↔
      ∀ z ∈ Ω, -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) ≤ 0 :=
  ⟨fun h _ hz ↦ h.neg_timeFDeriv_add_le_zero hu hz,
    isHamiltonJacobiViscositySubsolution_of_differentiableOn hΩ
      (hu.differentiable one_ne_zero).differentiableOn⟩

/-- On an open set, a $`C^1` function is a viscosity supersolution of
$`-\partial_t u + H(x, D_x u) = 0` exactly when it is a classical one. -/
theorem isHamiltonJacobiViscositySupersolution_iff_of_contDiff (hΩ : IsOpen Ω)
    (hu : ContDiff ℝ 1 u) :
    IsHamiltonJacobiViscositySupersolution H Ω u ↔
      ∀ z ∈ Ω, 0 ≤ -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) :=
  ⟨fun h _ hz ↦ h.zero_le_neg_timeFDeriv_add hu hz,
    isHamiltonJacobiViscositySupersolution_of_differentiableOn hΩ
      (hu.differentiable one_ne_zero).differentiableOn⟩

/-- On an open set, a $`C^1` function is a viscosity solution of $`-\partial_t u + H(x, D_x u) = 0`
exactly when it is a classical solution. -/
theorem isHamiltonJacobiViscositySolution_iff_of_contDiff (hΩ : IsOpen Ω) (hu : ContDiff ℝ 1 u) :
    IsHamiltonJacobiViscositySolution H Ω u ↔
      ∀ z ∈ Ω, -timeFDeriv u z.1 z.2 + H z.2 (spatialFDeriv u z.2 z.1) = 0 :=
  ⟨fun h _ hz ↦ h.neg_timeFDeriv_add_eq_zero hu hz,
    isHamiltonJacobiViscositySolution_of_differentiableOn hΩ
      (hu.differentiable one_ne_zero).differentiableOn⟩

end Properties

end TauCeti
