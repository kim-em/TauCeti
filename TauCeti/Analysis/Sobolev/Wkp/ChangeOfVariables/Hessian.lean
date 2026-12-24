/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
public import TauCeti.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.ClosedGraph
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# The weak Hessian under a change of variables with Lipschitz derivative

Let $`\Phi` be a change of variables of order one from an open set $`U` into an open set $`V`
({name}`TauCeti.Wkp.IsChangeOfVariables` with order $`1`): $`C^1`, injective on $`U`, mapping $`U`
into $`V`, with $`\|D\Phi\| \le L` and $`|\det D\Phi| \ge c > 0` on $`U`. Let $`1 \le p < \infty`
and $`u \in W^{2,p}(V)`. Precomposition with $`\Phi` keeps $`u \circ \Phi` in $`W^{1,p}(U)`, with
weak gradient $`D\Phi^\dagger \nabla u(\Phi \cdot)`. This file shows that $`u \circ \Phi` keeps its
second weak derivatives as soon as $`D\Phi` is Lipschitz on $`U`, with no second classical
derivative of $`\Phi`:

* if $`D\Phi` is $`M`-Lipschitz on $`U`, that is $`\Phi` is of class $`C^{1,1}`, then
  $`u \circ \Phi \in W^{2,p}(U)`, and precomposition with $`\Phi` is a bounded operator from
  $`W^{2,p}(V)` to $`W^{2,p}(U)`, continuous and $`\mathbb{R}`-linear
  ({forward}`TauCeti.Wkp.compOfLipschitzFDerivL`);
* if $`D\Phi` is locally Lipschitz on $`U`, then the weak Hessian of every element of $`W^{2,p}(U)`
  whose value is $`u \circ \Phi` is given by the chain rule

  $`\langle D^2(u \circ \Phi)(x) f, g\rangle = \langle D^2u(\Phi(x)) (D\Phi(x) f), D\Phi(x) g\rangle + \langle \nabla u(\Phi(x)), D^2\Phi(x) f g\rangle`

  for almost every $`x \in U`
  ({forward}`TauCeti.Wkp.inner_iteratedGradient_ae_of_firstOrder_eq_w1pCompL`). Here
  $`D^2\Phi(x) = \operatorname{fderiv}(\mathbb{R}, \operatorname{fderiv}(\mathbb{R}, \Phi), x)` is
  the classical derivative of $`D\Phi`, which exists at almost every point of $`U` by Rademacher's
  theorem, and is bounded by $`M` when $`D\Phi` is $`M`-Lipschitz.

A change of variables of order two has a $`C^1`, hence locally Lipschitz, derivative, so the chain
rule for the weak Hessian along it ({forward}`TauCeti.Wkp.inner_iteratedGradient_compL_ae`) is a
special case. Changes of variables of class $`C^{1,1}` are the ones that flatten the boundary of a
domain of class $`C^{1,1}`, the boundary regularity of the global $`W^{2,p}` theory of the Dirichlet
problem (Gilbarg–Trudinger, Theorem 9.15).

## The argument

In an orthonormal basis $`(b_i)`, each component of the weak gradient of $`u \circ \Phi` is
$`\langle D\Phi^\dagger \nabla u(\Phi \cdot), c_0\rangle = \sum_i \langle b_i, D\Phi c_0\rangle \langle \nabla u(\Phi \cdot), b_i\rangle`.
The functions $`\langle \nabla u(\Phi \cdot), b_i\rangle` lie in $`W^{1,p}(U)` by the first-order
change of variables, and the coefficients $`\langle b_i, D\Phi c_0\rangle` are locally Lipschitz, so
the Leibniz rule with a locally Lipschitz factor
({name}`TauCeti.HasWeakLineDerivOn.locallyLipschitzOn_smul`) differentiates the sum weakly; at the
points where $`D\Phi` is differentiable, the directional derivative of the coefficient is
$`\langle b_i, D^2\Phi f c_0\rangle`. When $`D\Phi` is $`M`-Lipschitz, these derivatives are bounded
by $`M`, so they are in $`L^p(U)`, and the components of the weak gradient lie in $`W^{1,p}(U)`;
this places $`u \circ \Phi` in $`W^{2,p}(U)`
({name}`TauCeti.W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn`). Uniqueness of weak
derivatives identifies the weak Hessian. Boundedness of the operator is the closed graph theorem
({name}`TauCeti.Wkp.exists_norm_le_of_forall_exists_value_ae_eq`).

## Main declarations

* {forward}`TauCeti.Wkp.inner_iteratedGradient_ae_of_firstOrder_eq_w1pCompL`: the chain rule for the
  weak Hessian along a change of variables with locally Lipschitz derivative.
* {forward}`TauCeti.Wkp.inner_iteratedGradient_compL_ae`: its case of a change of variables of order
  two.
* {forward}`TauCeti.Wkp.exists_holderOnWith_gradient_firstOrder_compL`: along a change of variables
  with Hölder derivative, if the weak gradient of $`u` has a Hölder representative $`P`, then the
  weak gradient of $`u \circ \Phi` agrees almost everywhere with the field
  $`D\Phi^\dagger P(\Phi \cdot)`, which is Hölder.
* {forward}`TauCeti.Wkp.exists_holderOnWith_iteratedGradient_compL`: along a change of variables of
  order two with Hölder derivatives, if the weak Hessian and weak gradient of $`u` have Hölder
  representatives $`G` and $`P`, then the weak Hessian of $`u \circ \Phi` agrees almost everywhere
  with the field
  $`D\Phi^\dagger \circ G(\Phi \cdot) \circ D\Phi + (h \mapsto (D^2\Phi h)^\dagger P(\Phi \cdot))`,
  which is Hölder on any bounded set.
* {forward}`TauCeti.Wkp.compOfLipschitzFDerivL`: precomposition with a change of variables of class
  $`C^{1,1}` as a bounded operator on $`W^{2,p}`, with
  {forward}`TauCeti.Wkp.firstOrder_compOfLipschitzFDerivL`,
  {forward}`TauCeti.Wkp.value_compOfLipschitzFDerivL_ae`,
  {forward}`TauCeti.Wkp.compOfLipschitzFDerivL_eq_iff`, the chain rules
  {forward}`TauCeti.Wkp.gradient_firstOrder_compOfLipschitzFDerivL_ae` and
  {forward}`TauCeti.Wkp.inner_iteratedGradient_compOfLipschitzFDerivL_ae`, and the inverse
  {forward}`TauCeti.Wkp.compOfLipschitzFDerivL_compOfLipschitzFDerivL_of_rightInvOn`.
* {forward}`TauCeti.Wkp.compOfLipschitzFDerivL_eq_compL`: for a change of variables of order two it
  is {name}`TauCeti.Wkp.compL`.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 9.15 (the $`W^{2,p}` Dirichlet problem on $`C^{1,1}` domains).
* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.8.3 (Rademacher's theorem).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped InnerProductSpace ENNReal NNReal

namespace TauCeti.Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {U V : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {Φ : E → E} {L c : ℝ}

/-- At almost every point, the weak gradient of $`d \in W^{1,p}(V)` pairs with every direction $`f`
as $`\langle D^2u f, c\rangle` once it does so with the vectors of an orthonormal basis. -/
private theorem ae_forall_inner_gradient_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (u : Wkp mu V p 2) (c : E) (d : W1p mu V p)
    (hd : ∀ i, (fun y => ⟪W1p.gradient d y, b i⟫_ℝ) =ᵐ[mu.restrict V]
      fun y => ⟪iteratedGradient 1 u y (b i), c⟫_ℝ) :
    ∀ᵐ y ∂mu.restrict V, ∀ f : E,
      ⟪W1p.gradient d y, f⟫_ℝ = ⟪iteratedGradient 1 u y f, c⟫_ℝ := by
  filter_upwards [ae_all_iff.2 hd] with y hy f
  have hL : (innerSL ℝ (W1p.gradient d y) : E →L[ℝ] ℝ) =
      (innerSL ℝ c).comp (iteratedGradient 1 u y) :=
    ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => by
      simpa [real_inner_comm c] using hy i)
  simpa [real_inner_comm c] using congrArg (fun T => T f) hL

/-- For $`u \in W^{2,p}(V)` and a direction {lean}`c₀`, the function
$`\langle \nabla u(\Phi \cdot), c_0\rangle` lies in $`W^{1,p}(U)`, with weak gradient components
$`\langle D^2u(\Phi(x)) (D\Phi(x) f), c_0\rangle`. -/
private theorem exists_w1p_value_eq_inner_gradient_comp (h : IsChangeOfVariables 1 U V Φ L c)
    (hp : p ≠ ⊤) (u : Wkp mu V p 2) (c₀ : E) :
    ∃ w : W1p mu U p, ∀ᵐ x ∂mu.restrict U,
      W1p.value w x = ⟪iteratedGradient 0 (lowerOrder 1 u) (Φ x), c₀⟫_ℝ ∧ ∀ f : E,
        ⟪W1p.gradient w x, f⟫_ℝ = ⟪iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x f), c₀⟫_ℝ := by
  obtain ⟨d, hdv, hdg⟩ := exists_w1p_value_eq_inner_gradient u c₀
  have hdg' := ae_forall_inner_gradient_eq (stdOrthonormalBasis ℝ E) u c₀ d fun i => hdg _
  refine ⟨h.w1pCompL hp d, ?_⟩
  filter_upwards [h.value_w1pCompL_ae hp d, W1p.gradient_compL_ae Φ hp h.differentiableOn h.injOn
    h.mapsTo h.norm_fderiv_le h.pos h.le_abs_det d, h.ae_comp hdv, h.ae_comp hdg']
    with x h1 h2 h3 h4
  refine ⟨h1.trans h3, fun f => ?_⟩
  rw [h2, ContinuousLinearMap.adjoint_inner_left, h4]

/-- Each component $`\langle \nabla(u \circ \Phi), c_0\rangle` of the weak gradient of
$`u \circ \Phi` is weakly differentiable in every direction {lean}`f`, with derivative
$`\langle D^2u(\Phi(x)) (D\Phi(x) f), D\Phi(x) c_0\rangle + \langle \nabla u(\Phi(x)), D^2\Phi(x) f c_0\rangle`,
when $`D\Phi` is locally Lipschitz on {lean}`U`. -/
private theorem hasWeakLineDerivOn_inner_gradient_w1pCompL (h : IsChangeOfVariables 1 U V Φ L c)
    (hΦ : LocallyLipschitzOn (U : Set E) (fderiv ℝ Φ)) (hp : p ≠ ⊤) (u : Wkp mu V p 2)
    (c₀ f : E) :
    HasWeakLineDerivOn mu U (fun x => ⟪W1p.gradient (h.w1pCompL hp (firstOrder 1 u)) x, c₀⟫_ℝ)
      (fun x => ⟪iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x f), fderiv ℝ Φ x c₀⟫_ℝ +
        ⟪iteratedGradient 0 (lowerOrder 1 u) (Φ x), fderiv ℝ (fderiv ℝ Φ) x f c₀⟫_ℝ) f := by
  set b := stdOrthonormalBasis ℝ E
  set G := iteratedGradient 0 (lowerOrder 1 u)
  -- The weak gradient of `u ∘ Φ` is `DΦ(x)† ∇u(Φ x)`.
  have hgrad : ∀ᵐ x ∂mu.restrict U,
      W1p.gradient (h.w1pCompL hp (firstOrder 1 u)) x = (fderiv ℝ Φ x).adjoint (G (Φ x)) := by
    filter_upwards [W1p.gradient_compL_ae Φ hp h.differentiableOn h.injOn h.mapsTo
      h.norm_fderiv_le h.pos h.le_abs_det (firstOrder 1 u)] with x hx
    rw [hx, gradient_firstOrder_one]
  -- In the basis `(bᵢ)`, `⟪∇(u ∘ Φ), c₀⟫ = ∑ᵢ ⟪bᵢ, DΦ c₀⟫ wᵢ` with `wᵢ = ⟪∇u(Φ ·), bᵢ⟫` in
  -- `W^{1,p}(U)`, and the coefficients `⟪bᵢ, DΦ c₀⟫` are locally Lipschitz on `U`.
  choose w hw using fun i => exists_w1p_value_eq_inner_gradient_comp h hp u (b i)
  set ℓ : Fin _ → (E →L[ℝ] E) →L[ℝ] ℝ := fun i =>
    (innerSL ℝ (b i)).comp (ContinuousLinearMap.apply ℝ E c₀)
  have hψ (i : Fin _) : LocallyLipschitzOn (U : Set E) (fun x => ⟪b i, fderiv ℝ Φ x c₀⟫_ℝ) :=
    fun x hx => by
      obtain ⟨K, t, ht, hK⟩ := hΦ hx
      exact ⟨‖ℓ i‖₊ * K, t, ht, (ℓ i).lipschitzWith.comp_lipschitzOnWith hK⟩
  -- Where `DΦ` is differentiable, the directional derivatives of the coefficients involve `D²Φ`.
  have hψd : ∀ᵐ x ∂mu.restrict U, ∀ i, lineDeriv ℝ (fun x => ⟪b i, fderiv ℝ Φ x c₀⟫_ℝ) x f =
      ⟪b i, fderiv ℝ (fderiv ℝ Φ) x f c₀⟫_ℝ := by
    filter_upwards [ae_restrict_of_ae (hΦ.ae_differentiableAt_of_mem (μ := mu) U.isOpen),
      ae_restrict_mem U.isOpen.measurableSet] with x hx hxU i
    exact (((ℓ i).hasFDerivAt.comp x (hx hxU).hasFDerivAt).hasLineDerivAt f).lineDeriv
  have hsum := HasWeakLineDerivOn.sum (μ := mu) (Ω := U) Finset.univ fun i _ =>
    ((W1p.hasWeakFDerivOn (w i)).hasWeakLineDerivOn f).locallyLipschitzOn_smul (hψ i)
  refine (hsum.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [hgrad, ae_all_iff.2 hw] with x h1 h2
    rw [h1, ContinuousLinearMap.adjoint_inner_left, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(h2 i).1, smul_eq_mul, mul_comm]
  · filter_upwards [hψd, ae_all_iff.2 hw] with x h1 h2
    simp only [innerSL_apply_apply, smul_eq_mul, h1, (h2 _).1, (h2 _).2, Finset.sum_add_distrib]
    rw [← b.sum_inner_mul_inner (iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x f)),
      ← b.sum_inner_mul_inner (G (Φ x))]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-- *The chain rule for the weak Hessian, for a locally Lipschitz derivative.* Let {lean}`Φ` be a
change of variables of order one from {lean}`U` into {lean}`V` whose derivative $`D\Phi` is locally
Lipschitz on {lean}`U`, and let $`1 \le p < \infty`. If $`u \in W^{2,p}(V)` and $`w \in W^{2,p}(U)`
has the first-order part $`u \circ \Phi`, then

$`\langle D^2w(x) f, g\rangle = \langle D^2u(\Phi(x)) (D\Phi(x) f), D\Phi(x) g\rangle + \langle \nabla u(\Phi(x)), D^2\Phi(x) f g\rangle`

for almost every $`x \in U` and all directions $`f` and $`g`. Here $`D^2u` is the weak Hessian
{lean}`TauCeti.Wkp.iteratedGradient 1 u`, $`\nabla u` the weak gradient
{lean}`TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)`, and $`D\Phi`, $`D^2\Phi` are
classical derivatives; $`D^2\Phi(x)` exists at almost every $`x \in U` by Rademacher's theorem. -/
theorem inner_iteratedGradient_ae_of_firstOrder_eq_w1pCompL (h : IsChangeOfVariables 1 U V Φ L c)
    (hΦ : LocallyLipschitzOn (U : Set E) (fderiv ℝ Φ)) (hp : p ≠ ⊤) (u : Wkp mu V p 2)
    {w : Wkp mu U p 2} (hw : firstOrder 1 w = h.w1pCompL hp (firstOrder 1 u)) :
    ∀ᵐ x ∂mu.restrict U, ∀ f g : E,
      ⟪iteratedGradient 1 w x f, g⟫_ℝ =
        ⟪iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x f), fderiv ℝ Φ x g⟫_ℝ +
          ⟪iteratedGradient 0 (lowerOrder 1 u) (Φ x), fderiv ℝ (fderiv ℝ Φ) x f g⟫_ℝ := by
  set b := stdOrthonormalBasis ℝ E
  set G := iteratedGradient 0 (lowerOrder 1 u)
  -- Uniqueness of weak derivatives identifies the entries `⟪D²w f, c₀⟫`.
  have hentry (c₀ f : E) : (fun x => ⟪iteratedGradient 1 w x f, c₀⟫_ℝ)
      =ᵐ[mu.restrict U] fun x => ⟪iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x f), fderiv ℝ Φ x c₀⟫_ℝ +
        ⟪G (Φ x), fderiv ℝ (fderiv ℝ Φ) x f c₀⟫_ℝ := by
    have h' := ((hasWeakFDerivOn_iteratedGradient 0 w).clm_comp
      (innerSL ℝ c₀)).hasWeakLineDerivOn f
    rw [← gradient_firstOrder_one, hw] at h'
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm _ c₀] at h'
    exact h'.ae_eq (hasWeakLineDerivOn_inner_gradient_w1pCompL h hΦ hp u c₀ f)
  -- Both sides are bilinear in `(f, g)`, so they agree once they agree on a basis: the right side
  -- is `⟪N x f, g⟫` for the operator `N x` below.
  set N : E → E →L[ℝ] E := fun x => (fderiv ℝ Φ x).adjoint ∘L iteratedGradient 1 u (Φ x) ∘L
    fderiv ℝ Φ x + InnerProductSpace.continuousLinearMapOfBilin
      ((ContinuousLinearMap.compL ℝ E E ℝ (innerSL ℝ (G (Φ x)))) ∘L fderiv ℝ (fderiv ℝ Φ) x)
  have hN (x f g : E) : ⟪N x f, g⟫_ℝ =
      ⟪iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x f), fderiv ℝ Φ x g⟫_ℝ +
        ⟪G (Φ x), fderiv ℝ (fderiv ℝ Φ) x f g⟫_ℝ := by
    simp [N, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      InnerProductSpace.continuousLinearMapOfBilin_apply]
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => hentry (b j) (b i)] with x hx f g
  have hxN : iteratedGradient 1 w x = N x :=
    ContinuousLinearMap.coe_injective (b.toBasis.ext fun i =>
      InnerProductSpace.ext_inner_right_basis b.toBasis fun j => by simpa [hN] using hx i j)
  rw [hxN, hN]

/-- *The chain rule for the weak Hessian.* Let {lean}`Φ` be a change of variables of order two from
{lean}`U` into {lean}`V`, and $`1 \le p < \infty`. For $`u \in W^{2,p}(V)`, the weak Hessian of
$`u \circ \Phi \in W^{2,p}(U)` is

$`\langle D^2(u \circ \Phi)(x) f, g\rangle = \langle D^2u(\Phi(x)) (D\Phi(x) f), D\Phi(x) g\rangle + \langle \nabla u(\Phi(x)), D^2\Phi(x) f g\rangle`

for almost every $`x \in U` and all directions $`f` and $`g`. Here $`D^2u` is the weak Hessian
{lean}`TauCeti.Wkp.iteratedGradient 1 u` and $`\nabla u` the weak gradient
{lean}`TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)`; $`D\Phi` and $`D^2\Phi` are the
classical derivatives. For a linear {lean}`Φ` the last term vanishes
({name}`TauCeti.Wkp.exists_value_ae_eq_comp_continuousLinearEquiv`). -/
theorem inner_iteratedGradient_compL_ae (h : IsChangeOfVariables 2 U V Φ L c) (hp : p ≠ ⊤)
    (u : Wkp mu V p 2) :
    ∀ᵐ x ∂mu.restrict U, ∀ f g : E,
      ⟪iteratedGradient 1 (compL h u) x f, g⟫_ℝ =
        ⟪iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x f), fderiv ℝ Φ x g⟫_ℝ +
          ⟪iteratedGradient 0 (lowerOrder 1 u) (Φ x), fderiv ℝ (fderiv ℝ Φ) x f g⟫_ℝ := by
  -- `DΦ` is `C¹` on the open set `U`, hence locally Lipschitz there.
  exact inner_iteratedGradient_ae_of_firstOrder_eq_w1pCompL (h.mono one_le_two)
    (h.contDiffOn_fderiv.locallyLipschitzOn_of_isOpen U.isOpen) hp u (firstOrder_compL h hp u)

/-- *A Hölder weak gradient along a change of variables.* Let {lean}`Φ` be a change of variables of
order $`k + 1` from {lean}`U` into {lean}`V` and let $`u \in W^{k+1,p}(V)` have the weak gradient of
its first-order part equal almost everywhere on {lean}`V` to a field {lean}`P` that is
{lean}`α`-Hölder on a set {lean}`S`. If {lean}`Φ` maps a bounded set {lean}`K` into {lean}`S`, is
Lipschitz on {lean}`K` and has {lean}`α`-Hölder derivative on {lean}`K`, then the field
$`D\Phi^\dagger P(\Phi \cdot)` is {lean}`α`-Hölder on {lean}`K`, and by the chain rule
{name}`gradient_firstOrder_compL_ae` the weak gradient of the first-order part of $`u \circ \Phi`
agrees with it almost everywhere on {lean}`U`. -/
theorem exists_holderOnWith_gradient_firstOrder_compL {α : ℝ≥0} {k : ℕ}
    (h : IsChangeOfVariables (k + 1) U V Φ L c) (u : Wkp mu V p (k + 1)) {S K : Set E}
    (hK : Bornology.IsBounded K) (hΦK : MapsTo Φ K S) {LΦ : ℝ≥0} (hΦL : LipschitzOnWith LΦ Φ K)
    {CD : ℝ≥0} (hDΦ : HolderOnWith CD α (fderiv ℝ Φ) K) {P : E → E} {CP : ℝ≥0}
    (hP : HolderOnWith CP α P S)
    (hPae : (W1p.gradient (firstOrder k u) : E → E) =ᵐ[mu.restrict V] P) :
    (∃ C : ℝ≥0, HolderOnWith C α (fun x => (fderiv ℝ Φ x).adjoint (P (Φ x))) K) ∧
      (W1p.gradient (firstOrder k (compL h u)) : E → E) =ᵐ[mu.restrict U]
        fun x => (fderiv ℝ Φ x).adjoint (P (Φ x)) := by
  refine ⟨(ContinuousLinearMap.id ℝ (E →L[ℝ] E)).exists_holderOnWith_comp₂_of_isBounded hK
    (ContinuousLinearMap.adjoint.isometry.comp_holderOnWith hDΦ)
    (hP.comp_lipschitzOnWith hΦL hΦK), ?_⟩
  filter_upwards [gradient_firstOrder_compL_ae h u, h.ae_comp hPae] with x h1 h2
  rw [h1, h2]

/-- *A Hölder weak Hessian along a change of variables.* Let {lean}`Φ` be a change of variables of
order two from {lean}`U` into {lean}`V`, $`1 \le p < \infty`, and let $`u \in W^{2,p}(V)` have weak
Hessian and weak gradient equal almost everywhere on {lean}`V` to fields {lean}`G` and {lean}`P`
that are {lean}`α`-Hölder on a set {lean}`S`. If {lean}`Φ` maps a bounded set {lean}`K` into
{lean}`S`, is Lipschitz on {lean}`K` and has {lean}`α`-Hölder first and second derivatives on
{lean}`K`, then the field

$`D\Phi^\dagger \circ G(\Phi \cdot) \circ D\Phi + (h \mapsto (D^2\Phi h)^\dagger P(\Phi \cdot))`

is {lean}`α`-Hölder on {lean}`K`, and by the chain rule {name}`inner_iteratedGradient_compL_ae` the
weak Hessian of $`u \circ \Phi` agrees with it almost everywhere on {lean}`U`. The second term is
written with the real-linear adjoint {name}`ContinuousLinearMap.adjointRealCLM` and
{name}`ContinuousLinearMap.flip`. -/
theorem exists_holderOnWith_iteratedGradient_compL {α : ℝ≥0}
    (h : IsChangeOfVariables 2 U V Φ L c) (hp : p ≠ ⊤) (u : Wkp mu V p 2) {S K : Set E}
    (hK : Bornology.IsBounded K) (hΦK : MapsTo Φ K S) {LΦ : ℝ≥0} (hΦL : LipschitzOnWith LΦ Φ K)
    {CD : ℝ≥0} (hDΦ : HolderOnWith CD α (fderiv ℝ Φ) K)
    {KT : ℝ≥0} (hD2 : HolderOnWith KT α (fderiv ℝ (fderiv ℝ Φ)) K)
    {G : E → E →L[ℝ] E} {P : E → E} {CG CP : ℝ≥0} (hG : HolderOnWith CG α G S)
    (hP : HolderOnWith CP α P S)
    (hGae : (iteratedGradient 1 u : E → E →L[ℝ] E) =ᵐ[mu.restrict V] G)
    (hPae : (W1p.gradient (lowerOrder 1 u) : E → E) =ᵐ[mu.restrict V] P) :
    (∃ C : ℝ≥0, HolderOnWith C α (fun x => (fderiv ℝ Φ x).adjoint ∘L G (Φ x) ∘L fderiv ℝ Φ x +
        (ContinuousLinearMap.adjointRealCLM ∘L fderiv ℝ (fderiv ℝ Φ) x).flip (P (Φ x))) K) ∧
      (iteratedGradient 1 (compL h u) : E → E →L[ℝ] E) =ᵐ[mu.restrict U]
        fun x => (fderiv ℝ Φ x).adjoint ∘L G (Φ x) ∘L fderiv ℝ Φ x +
          (ContinuousLinearMap.adjointRealCLM ∘L fderiv ℝ (fderiv ℝ Φ) x).flip (P (Φ x)) := by
  -- The first term `DΦ† ∘ G(Φ ·) ∘ DΦ` is `α`-Hölder on `K`.
  obtain ⟨C₁, h₁⟩ := (ContinuousLinearMap.compL ℝ E E E).exists_holderOnWith_comp₂_of_isBounded hK
    (hG.comp_lipschitzOnWith hΦL hΦK) hDΦ
  obtain ⟨C₂, h₂⟩ := (ContinuousLinearMap.compL ℝ E E E).exists_holderOnWith_comp₂_of_isBounded hK
    (ContinuousLinearMap.adjoint.isometry.comp_holderOnWith hDΦ) h₁
  -- The second term `h ↦ (D²Φ h)† P(Φ ·)`: composing with the adjoint is a linear isometry.
  have hA : HolderOnWith KT α
      (fun x => ContinuousLinearMap.adjointRealCLM ∘L fderiv ℝ (fderiv ℝ Φ) x) K := by
    convert (ContinuousLinearMap.adjointRealLinearIsometryEquiv (𝕜 := ℝ) (V := E) (W := E)
      |>.toLinearIsometry.postcomp (E := E)).isometry.comp_holderOnWith hD2 using 1
    ext x h : 2
    simp [LinearIsometry.postcomp, ContinuousLinearMap.adjointRealLinearIsometryEquiv_apply]
  -- `holderOnWith_flip_apply` rather than `exists_holderOnWith_comp₂_of_isBounded`: the latter
  -- does not elaborate for the identity of the space of bilinear maps `E →L[ℝ] E →L[ℝ] E`.
  have hPΦ := hP.comp_lipschitzOnWith hΦL hΦK
  obtain ⟨MA, hMA⟩ := (hA.isBounded_image hK).exists_nnreal_forall_norm_le
  obtain ⟨MP, hMP⟩ := (hPΦ.isBounded_image hK).exists_nnreal_forall_norm_le
  have h₃ := ContinuousLinearMap.holderOnWith_flip_apply hA hPΦ hMA hMP
  refine ⟨⟨_, h₂.add h₃⟩, ?_⟩
  filter_upwards [inner_iteratedGradient_compL_ae h hp u, h.ae_comp hGae, h.ae_comp hPae]
    with x h1 h2 h3
  refine ContinuousLinearMap.ext fun f => ext_inner_right ℝ fun g => ?_
  rw [h1 f g, iteratedGradient_zero, h2, h3]
  simp [ContinuousLinearMap.adjoint_inner_left, inner_add_left]

/-! ### Changes of variables of class $`C^{1,1}` -/

section LipschitzFDeriv

variable {M : ℝ≥0}

/-- The second weak derivatives of $`u \circ \Phi` given by the chain rule lie in $`L^p(U)` when
$`D\Phi` is {lean}`M`-Lipschitz: they are dominated by $`L^2 \|D^2u(\Phi \cdot)\|` and
$`M \|\nabla u(\Phi \cdot)\|`. -/
private theorem memLp_inner_iteratedGradient_comp_add_inner (h : IsChangeOfVariables 1 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (u : Wkp mu V p 2) (c₀ f : E) :
    MemLp (fun x => ⟪iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x f), fderiv ℝ Φ x c₀⟫_ℝ +
      ⟪iteratedGradient 0 (lowerOrder 1 u) (Φ x), fderiv ℝ (fderiv ℝ Φ) x f c₀⟫_ℝ) p
      (mu.restrict U) := by
  set H := iteratedGradient 1 u
  set G := iteratedGradient 0 (lowerOrder 1 u)
  have hU : MeasurableSet (U : Set E) := U.isOpen.measurableSet
  -- Precomposition with `Φ` keeps the derivatives of `u` in `Lᵖ(U)`.
  have hV : mu.restrict (Φ '' U) ≤ mu.restrict V :=
    Measure.restrict_mono h.mapsTo.image_subset le_rfl
  have hH : MemLp (fun x => H (Φ x)) p (mu.restrict U) :=
    ((Lp.memLp H).mono_measure hV).comp_restrict_of_le_abs_det U.isOpen h.differentiableOn h.injOn
      subset_rfl hU h.pos h.le_abs_det
  have hG : MemLp (fun x => G (Φ x)) p (mu.restrict U) :=
    ((Lp.memLp G).mono_measure hV).comp_restrict_of_le_abs_det U.isOpen h.differentiableOn h.injOn
      subset_rfl hU h.pos h.le_abs_det
  have hDΦ : AEStronglyMeasurable (fderiv ℝ Φ) (mu.restrict U) :=
    (measurable_fderiv ℝ Φ).aestronglyMeasurable
  have hD2Φ : AEStronglyMeasurable (fderiv ℝ (fderiv ℝ Φ)) (mu.restrict U) :=
    (measurable_fderiv ℝ (fderiv ℝ Φ)).aestronglyMeasurable
  refine MemLp.add (hH.of_le_mul (c := L ^ 2 * ‖f‖ * ‖c₀‖)
    (((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
      hH.aestronglyMeasurable (hDΦ.apply_continuousLinearMap f)).inner
        (hDΦ.apply_continuousLinearMap c₀)) ?_)
    (hG.of_le_mul (c := M * ‖f‖ * ‖c₀‖) (hG.aestronglyMeasurable.inner
      ((hD2Φ.apply_continuousLinearMap f).apply_continuousLinearMap c₀)) ?_)
  · filter_upwards [ae_restrict_mem hU] with x hx
    have hL := h.norm_fderiv_le x hx
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖H (Φ x) (fderiv ℝ Φ x f)‖ * ‖fderiv ℝ Φ x c₀‖
        ≤ (‖H (Φ x)‖ * (‖fderiv ℝ Φ x‖ * ‖f‖)) * (‖fderiv ℝ Φ x‖ * ‖c₀‖) := by
          gcongr
          · exact (H (Φ x)).le_opNorm_of_le ((fderiv ℝ Φ x).le_opNorm f)
          · exact (fderiv ℝ Φ x).le_opNorm c₀
      _ = ‖fderiv ℝ Φ x‖ ^ 2 * ‖f‖ * ‖c₀‖ * ‖H (Φ x)‖ := by ring
      _ ≤ L ^ 2 * ‖f‖ * ‖c₀‖ * ‖H (Φ x)‖ := by gcongr
  · filter_upwards [ae_restrict_mem hU] with x hx
    have hD2 : ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ M := norm_fderiv_le_of_lipschitzOn ℝ
      (U.isOpen.mem_nhds hx) hM
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖G (Φ x)‖ * ‖fderiv ℝ (fderiv ℝ Φ) x f c₀‖
        ≤ ‖G (Φ x)‖ * (‖fderiv ℝ (fderiv ℝ Φ) x‖ * ‖f‖ * ‖c₀‖) := by
          gcongr
          exact (fderiv ℝ (fderiv ℝ Φ) x).le_opNorm₂ f c₀
      _ ≤ ‖G (Φ x)‖ * (M * ‖f‖ * ‖c₀‖) := by gcongr
      _ = M * ‖f‖ * ‖c₀‖ * ‖G (Φ x)‖ := by ring

/-- A change of variables of class $`C^{1,1}` keeps $`u \circ \Phi` in $`W^{2,p}`. -/
private theorem exists_firstOrder_eq_w1pCompL (h : IsChangeOfVariables 1 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (u : Wkp mu V p 2) :
    ∃ w : Wkp mu U p 2, firstOrder 1 w = h.w1pCompL hp (firstOrder 1 u) := by
  have hmem := memLp_inner_iteratedGradient_comp_add_inner h hM u
  have hΦ : LocallyLipschitzOn (U : Set E) (fderiv ℝ Φ) := hM.locallyLipschitzOn
  obtain ⟨w, hw⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn
    (h.w1pCompL hp (firstOrder 1 u)) (stdOrthonormalBasis ℝ E) fun i j =>
      ⟨(hmem _ _).toLp _, (hasWeakLineDerivOn_inner_gradient_w1pCompL h hΦ hp u _ _).congr_ae_deriv
        (hmem _ _).coeFn_toLp.symm⟩
  exact ⟨w, by rw [firstOrder_one, hw]⟩

/-- Precomposition with a change of variables of class $`C^{1,1}` is bounded on $`W^{2,p}`. -/
private theorem exists_bound_firstOrder_eq_w1pCompL (h : IsChangeOfVariables 1 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) :
    ∃ C : ℝ, ∀ u : Wkp mu V p 2, ∀ w : Wkp mu U p 2,
      firstOrder 1 w = h.w1pCompL hp (firstOrder 1 u) → ‖w‖ ≤ C * ‖u‖ := by
  set T : Wkp mu V p 2 →L[ℝ] Lp ℝ p (mu.restrict (U : Set E)) :=
    W1p.value.comp ((h.w1pCompL hp).comp (firstOrderL 1))
  have hT {u : Wkp mu V p 2} {w : Wkp mu U p 2}
      (hw : firstOrder 1 w = h.w1pCompL hp (firstOrder 1 u)) : value 2 w = T u := by
    rw [← value_firstOrder 1 w, hw, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      firstOrderL_apply]
  obtain ⟨C, hC⟩ := exists_norm_le_of_forall_exists_value_ae_eq (mu := mu) (k := 2) T fun u => by
    obtain ⟨w, hw⟩ := exists_firstOrder_eq_w1pCompL h hM hp u
    exact ⟨w, Filter.EventuallyEq.of_eq (by rw [hT hw])⟩
  refine ⟨C, fun u w hw => ?_⟩
  obtain ⟨v, hv, hvC⟩ := hC u
  rwa [Wkp.ext 2 (Lp.ext (hv.trans (Filter.EventuallyEq.of_eq (by rw [hT hw]))))] at hvC

/-- The element of $`W^{2,p}(U)` whose first-order part is that of $`u \circ \Phi`. -/
private def compOfLipschitzFDerivFun (h : IsChangeOfVariables 1 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (u : Wkp mu V p 2) : Wkp mu U p 2 :=
  (exists_firstOrder_eq_w1pCompL h hM hp u).choose

private theorem firstOrder_compOfLipschitzFDerivFun (h : IsChangeOfVariables 1 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (u : Wkp mu V p 2) :
    firstOrder 1 (compOfLipschitzFDerivFun h hM hp u) = h.w1pCompL hp (firstOrder 1 u) :=
  (exists_firstOrder_eq_w1pCompL h hM hp u).choose_spec

private theorem compOfLipschitzFDerivFun_add (h : IsChangeOfVariables 1 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (u v : Wkp mu V p 2) :
    compOfLipschitzFDerivFun h hM hp (u + v) =
      compOfLipschitzFDerivFun h hM hp u + compOfLipschitzFDerivFun h hM hp v := by
  refine ext_lowerOrder 1 ?_
  rw [← firstOrder_one, ← firstOrder_one]
  have hU := map_add (firstOrderL (mu := mu) (Omega := U) (p := p) 1)
    (compOfLipschitzFDerivFun h hM hp u) (compOfLipschitzFDerivFun h hM hp v)
  have hV := map_add (firstOrderL (mu := mu) (Omega := V) (p := p) 1) u v
  rw [firstOrderL_apply, firstOrderL_apply, firstOrderL_apply] at hU hV
  rw [hU, firstOrder_compOfLipschitzFDerivFun, firstOrder_compOfLipschitzFDerivFun,
    firstOrder_compOfLipschitzFDerivFun, hV, map_add]

private theorem compOfLipschitzFDerivFun_smul (h : IsChangeOfVariables 1 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (a : ℝ) (u : Wkp mu V p 2) :
    compOfLipschitzFDerivFun h hM hp (a • u) =
      RingHom.id ℝ a • compOfLipschitzFDerivFun h hM hp u := by
  refine ext_lowerOrder 1 ?_
  rw [← firstOrder_one, ← firstOrder_one]
  have hU := map_smul (firstOrderL (mu := mu) (Omega := U) (p := p) 1) a
    (compOfLipschitzFDerivFun h hM hp u)
  have hV := map_smul (firstOrderL (mu := mu) (Omega := V) (p := p) 1) a u
  rw [firstOrderL_apply, firstOrderL_apply] at hU hV
  rw [RingHom.id_apply, hU, firstOrder_compOfLipschitzFDerivFun,
    firstOrder_compOfLipschitzFDerivFun, hV, map_smul]

/-- *Precomposition with a change of variables of class $`C^{1,1}` in $`W^{2,p}`.* Let {lean}`Φ` be
a change of variables of order one from {lean}`U` into {lean}`V` whose derivative is
{lean}`M`-Lipschitz on {lean}`U`, and let $`1 \le p < \infty`. Precomposition with {lean}`Φ` is a
bounded linear operator from $`W^{2,p}(V)` to $`W^{2,p}(U)`, continuous and $`\mathbb{R}`-linear:
its value is $`u \circ \Phi` ({forward}`TauCeti.Wkp.value_compOfLipschitzFDerivL_ae`), its
first-order part is the first-order change of variables of that of $`u`
({forward}`TauCeti.Wkp.firstOrder_compOfLipschitzFDerivL`), and its weak Hessian obeys the chain
rule {forward}`TauCeti.Wkp.inner_iteratedGradient_compOfLipschitzFDerivL_ae`. For a change of
variables of order two it is {name}`TauCeti.Wkp.compL`
({forward}`TauCeti.Wkp.compOfLipschitzFDerivL_eq_compL`). -/
def compOfLipschitzFDerivL (h : IsChangeOfVariables 1 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) :
    Wkp mu V p 2 →L[ℝ] Wkp mu U p 2 :=
  LinearMap.mkContinuous
    { toFun := compOfLipschitzFDerivFun h hM hp
      map_add' := compOfLipschitzFDerivFun_add h hM hp
      map_smul' := compOfLipschitzFDerivFun_smul h hM hp }
    (exists_bound_firstOrder_eq_w1pCompL h hM hp).choose
    fun u => (exists_bound_firstOrder_eq_w1pCompL h hM hp).choose_spec u _
      (firstOrder_compOfLipschitzFDerivFun h hM hp u)

/-- The first-order part of {lean}`compOfLipschitzFDerivL h hM hp u` is the first-order change of
variables of the first-order part of {lean}`u`. -/
theorem firstOrder_compOfLipschitzFDerivL (h : IsChangeOfVariables 1 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (u : Wkp mu V p 2) :
    firstOrder 1 (compOfLipschitzFDerivL h hM hp u) = h.w1pCompL hp (firstOrder 1 u) :=
  firstOrder_compOfLipschitzFDerivFun h hM hp u

/-- The value of {lean}`compOfLipschitzFDerivL h hM hp u` is $`u \circ \Phi`, almost everywhere on
{lean}`U`. -/
theorem value_compOfLipschitzFDerivL_ae (h : IsChangeOfVariables 1 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (u : Wkp mu V p 2) :
    value 2 (compOfLipschitzFDerivL h hM hp u) =ᵐ[mu.restrict U] fun x => value 2 u (Φ x) := by
  rw [← value_firstOrder, firstOrder_compOfLipschitzFDerivL]
  filter_upwards [h.value_w1pCompL_ae hp (firstOrder 1 u)] with x hx
  rw [hx, value_firstOrder]

/-- {lean}`compOfLipschitzFDerivL h hM hp u` is the only element of $`W^{2,p}(U)` whose value is
$`u \circ \Phi` almost everywhere on {lean}`U`. -/
theorem compOfLipschitzFDerivL_eq_iff (h : IsChangeOfVariables 1 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (u : Wkp mu V p 2) (w : Wkp mu U p 2) :
    compOfLipschitzFDerivL h hM hp u = w ↔
      value 2 w =ᵐ[mu.restrict U] fun x => value 2 u (Φ x) := by
  refine ⟨fun hw => hw ▸ value_compOfLipschitzFDerivL_ae h hM hp u, fun hw => Wkp.ext 2 ?_⟩
  exact Lp.ext ((value_compOfLipschitzFDerivL_ae h hM hp u).trans hw.symm)

/-- For a change of variables of order two whose derivative is Lipschitz on {lean}`U`,
precomposition with {lean}`Φ` in $`W^{2,p}` is {name}`TauCeti.Wkp.compL`. -/
theorem compOfLipschitzFDerivL_eq_compL (h : IsChangeOfVariables 2 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) :
    compOfLipschitzFDerivL (h.mono one_le_two) hM hp = compL (mu := mu) (p := p) h := by
  ext1 u
  exact (compOfLipschitzFDerivL_eq_iff _ hM hp u _).2 (value_compL_ae h u)

/-- *The chain rule for the weak Hessian along a change of variables of class $`C^{1,1}`.* Let
{lean}`Φ` be a change of variables of order one from {lean}`U` into {lean}`V` whose derivative is
{lean}`M`-Lipschitz on {lean}`U`, and let $`1 \le p < \infty`. For $`u \in W^{2,p}(V)`,

$`\langle D^2(u \circ \Phi)(x) f, g\rangle = \langle D^2u(\Phi(x)) (D\Phi(x) f), D\Phi(x) g\rangle + \langle \nabla u(\Phi(x)), D^2\Phi(x) f g\rangle`

for almost every $`x \in U` and all directions $`f` and $`g`, where $`D^2\Phi(x)`, the derivative of
$`D\Phi`, exists at almost every $`x \in U` and is bounded by {lean}`M`. -/
theorem inner_iteratedGradient_compOfLipschitzFDerivL_ae (h : IsChangeOfVariables 1 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (u : Wkp mu V p 2) :
    ∀ᵐ x ∂mu.restrict U, ∀ f g : E,
      ⟪iteratedGradient 1 (compOfLipschitzFDerivL h hM hp u) x f, g⟫_ℝ =
        ⟪iteratedGradient 1 u (Φ x) (fderiv ℝ Φ x f), fderiv ℝ Φ x g⟫_ℝ +
          ⟪iteratedGradient 0 (lowerOrder 1 u) (Φ x), fderiv ℝ (fderiv ℝ Φ) x f g⟫_ℝ :=
  inner_iteratedGradient_ae_of_firstOrder_eq_w1pCompL h hM.locallyLipschitzOn hp u
    (firstOrder_compOfLipschitzFDerivL h hM hp u)

/-- *The first-order chain rule along a change of variables of class $`C^{1,1}`.* The weak gradient
of the first-order part of {lean}`compOfLipschitzFDerivL h hM hp u` is
$`D\Phi(x)^\dagger \nabla u(\Phi(x))`, almost everywhere on {lean}`U`. -/
theorem gradient_firstOrder_compOfLipschitzFDerivL_ae (h : IsChangeOfVariables 1 U V Φ L c)
    (hM : LipschitzOnWith M (fderiv ℝ Φ) U) (hp : p ≠ ⊤) (u : Wkp mu V p 2) :
    W1p.gradient (firstOrder 1 (compOfLipschitzFDerivL h hM hp u)) =ᵐ[mu.restrict U]
      fun x => (fderiv ℝ Φ x).adjoint (W1p.gradient (firstOrder 1 u) (Φ x)) := by
  rw [firstOrder_compOfLipschitzFDerivL]
  exact W1p.gradient_compL_ae Φ hp h.differentiableOn h.injOn h.mapsTo h.norm_fderiv_le h.pos
    h.le_abs_det _

/-- If {lean}`Ψ` maps {lean}`V` back into {lean}`U` inverse to {lean}`Φ`, and both are changes of
variables of class $`C^{1,1}`, then precomposing with {lean}`Φ` and then with {lean}`Ψ` is the
identity of $`W^{2,p}(V)`. -/
theorem compOfLipschitzFDerivL_compOfLipschitzFDerivL_of_rightInvOn
    (h : IsChangeOfVariables 1 U V Φ L c) (hM : LipschitzOnWith M (fderiv ℝ Φ) U) {Ψ : E → E}
    {L' c' : ℝ} {M' : ℝ≥0} (h' : IsChangeOfVariables 1 V U Ψ L' c')
    (hM' : LipschitzOnWith M' (fderiv ℝ Ψ) V) (hΦΨ : RightInvOn Ψ Φ V) (hp : p ≠ ⊤)
    (u : Wkp mu V p 2) :
    compOfLipschitzFDerivL h' hM' hp (compOfLipschitzFDerivL h hM hp u) = u := by
  refine (compOfLipschitzFDerivL_eq_iff h' hM' hp _ u).2 ?_
  filter_upwards [h'.ae_comp (value_compOfLipschitzFDerivL_ae h hM hp u),
    ae_restrict_mem V.isOpen.measurableSet] with y hy hyV
  rw [hy, hΦΨ hyV]

end LipschitzFDeriv

end TauCeti.Wkp
