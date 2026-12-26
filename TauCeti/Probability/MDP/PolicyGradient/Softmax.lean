/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import TauCeti.Probability.MDP.PolicyGradient.Direct
import scripts.DocRoles

set_option doc.verso true

/-!
# The policy gradient theorem for the softmax parametrization

The _softmax parametrization_ of policies of a finite Markov decision process assigns to a table of
scores $`\theta : S \to A \to \mathbb{R}` the policy
$`\pi_{\theta}(s) = \operatorname{softmax}(\theta(s))`, that is
$`\pi_{\theta}(a | s) = \exp \theta(s, a) / \sum_{b} \exp \theta(s, b)`
({forward}`TauCeti.MDP.softmaxPolicy`). Every policy with full support arises so, and the parameters
$`\theta` range over a whole vector space, so the averaged value
$`\theta \mapsto V^{\pi_{\theta}}(\mu)` can be maximised by unconstrained gradient ascent.

This file computes the gradient of $`\theta \mapsto V^{\pi_{\theta}}(\mu)`. By the chain rule
through the policy gradient theorem for the direct parametrization
({name}`TauCeti.MDP.fderiv_objective`) and the Jacobian of the softmax map
({name}`TauCeti.hasFDerivAt_softmax`), the Q-function is replaced by the advantage, because the
softmax Jacobian centres the Q-function at its $`\pi_{\theta}`-mean, which is the value.

## Main definitions

* {forward}`TauCeti.MDP.softmaxPolicy` $`\theta`: the softmax policy
  $`\pi_{\theta}(s) = \operatorname{softmax}(\theta(s))`.
* {forward}`TauCeti.MDP.softmaxGrad` $`\gamma` $`\mu` $`\theta`: the gradient of
  $`\theta \mapsto V^{\pi_{\theta}}(\mu)`, the vector of the partial derivatives
  $`\partial V^{\pi_{\theta}}(\mu) / \partial\theta(s, a)` indexed by $`S \times A`.

## Main results

* {forward}`TauCeti.MDP.fderiv_softmaxPolicy_apply`: the derivative of
  $`\theta \mapsto \pi_{\theta}` in the direction $`h` is, at each state $`s`, the softmax Jacobian
  at $`\theta s` applied to $`h(s)`.
* {forward}`TauCeti.MDP.fderiv_objective_softmaxPolicy`: the *policy gradient theorem* for the
  softmax parametrization: for $`\gamma < 1`, the derivative of
  $`\theta \mapsto V^{\pi_{\theta}}(\mu)` in the direction $`h` is
  $`\sum_{s} \sum_{a} h(s, a) \, d^{\pi_{\theta}}_{\mu}(s) \, \pi_{\theta}(a | s) \, A^{\pi_{\theta}}(s, a) / (1 - \gamma)`.
* {forward}`TauCeti.MDP.softmaxGrad_apply`:
  $`\partial V^{\pi_{\theta}}(\mu) / \partial\theta(s, a) = d^{\pi_{\theta}}_{\mu}(s) \pi_{\theta}(a | s) A^{\pi_{\theta}}(s, a) / (1 - \gamma)`,
  and {forward}`TauCeti.MDP.sum_softmaxGrad`: these partial derivatives sum to zero over the actions
  at every state.

## References

* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the theory of policy gradient methods:
  optimality, approximation, and distribution shift*, J. Mach. Learn. Res. *22* (2021), no. 98,
  equation (10) and Lemma 40.
* J. Mei, C. Xiao, Cs. Szepesvári and D. Schuurmans, *On the global convergence rates of softmax
  policy gradient methods*, ICML 2020, Lemma 1.
-/

public section

noncomputable section

open Matrix
open scoped NNReal

namespace TauCeti.MDP

variable {S A : Type*} [Fintype A]

/-! ### The softmax parametrization -/

/-- The *softmax policy* $`\pi_{\theta}(s) = \operatorname{softmax}(\theta(s))` of a table of scores
$`\theta : S \to A \to \mathbb{R}`, so
$`\pi_{\theta}(a | s) = \exp \theta(s, a) / \sum_{b} \exp \theta(s, b)`. It is a policy when
{lean}`A` is nonempty ({forward}`TauCeti.MDP.isChannel_softmaxPolicy`). -/
def softmaxPolicy (θ : S → A → ℝ) : S → A → ℝ :=
  fun s ↦ softmax (θ s)

/-- The row of the softmax policy at a state is the softmax of the scores at that state. -/
@[simp]
theorem softmaxPolicy_apply (θ : S → A → ℝ) (s : S) : softmaxPolicy θ s = softmax (θ s) := (rfl)

/-- Every entry of the softmax policy is positive. -/
theorem softmaxPolicy_pos (θ : S → A → ℝ) (s : S) (a : A) : 0 < softmaxPolicy θ s a :=
  softmax_pos (θ s) a

/-- When {lean}`A` is nonempty, the softmax policy is a policy. -/
theorem isChannel_softmaxPolicy [Nonempty A] (θ : S → A → ℝ) : IsChannel (softmaxPolicy θ) where
  nonneg s a := (softmaxPolicy_pos θ s a).le
  sum_eq_one s := sum_softmax (θ s)

/-- The softmax policy of the zero table is uniform. -/
@[simp]
theorem softmaxPolicy_zero : softmaxPolicy (0 : S → A → ℝ) = fun _ _ ↦ (Fintype.card A : ℝ)⁻¹ :=
  funext fun _ ↦ softmax_const 0

/-- Adding a function of the state alone to the scores does not change the softmax policy. -/
@[simp]
theorem softmaxPolicy_add_const (θ : S → A → ℝ) (c : S → ℝ) :
    softmaxPolicy (fun s a ↦ θ s a + c s) = softmaxPolicy θ :=
  funext fun s ↦ softmax_add_const (θ s) (c s)

section Derivative

variable [Finite S] [DecidableEq A]

/-- The softmax parametrization $`\theta \mapsto \pi_{\theta}` has at {lean}`θ` the derivative that
applies, at each state $`s`, the softmax Jacobian at $`\theta s` to the row $`h(s)` of the
direction.
-/
theorem hasFDerivAt_softmaxPolicy (θ : S → A → ℝ) :
    HasFDerivAt (softmaxPolicy : (S → A → ℝ) → S → A → ℝ)
      (ContinuousLinearMap.pi fun s ↦
        (LinearMap.toContinuousLinearMap (toLin' (softmaxJacobian (softmax (θ s))))).comp
          (ContinuousLinearMap.proj s)) θ := by
  have := Fintype.ofFinite S
  refine hasFDerivAt_pi'' fun s ↦ ?_
  simp only [softmaxPolicy_apply, ContinuousLinearMap.proj_pi]
  exact (hasFDerivAt_softmax (θ s)).comp θ (hasFDerivAt_apply s θ)

/-- The derivative of the softmax parametrization at {lean}`θ` in the direction {lean}`h` is, at
each state {lean}`s`, the softmax Jacobian at {lean}`θ s` applied to {lean}`h s`. -/
theorem fderiv_softmaxPolicy_apply (θ h : S → A → ℝ) (s : S) :
    fderiv ℝ softmaxPolicy θ h s = softmaxJacobian (softmax (θ s)) *ᵥ h s := by
  rw [(hasFDerivAt_softmaxPolicy θ).fderiv]
  simp

end Derivative

/-- The softmax parametrization is differentiable. -/
theorem differentiable_softmaxPolicy [Finite S] :
    Differentiable ℝ (softmaxPolicy : (S → A → ℝ) → S → A → ℝ) := by
  classical
  exact fun θ ↦ (hasFDerivAt_softmaxPolicy θ).differentiableAt

/-! ### The policy gradient theorem -/

variable [Fintype S] [DecidableEq S] {M : MDP S A} {γ : ℝ≥0}

/-- For $`\gamma < 1`, the matrix $`1 - \gamma P^{\pi_{\theta}}` of a softmax policy is invertible.
When {lean}`A` is empty, $`P^{\pi_{\theta}}` is zero. -/
private theorem isUnit_one_sub_smul_transMatrix_softmaxPolicy (hγ : γ < 1) (θ : S → A → ℝ) :
    IsUnit (1 - (γ : ℝ) • M.transMatrix (softmaxPolicy θ)) := by
  cases isEmpty_or_nonempty A
  · have h0 : M.transMatrix (softmaxPolicy θ) = 0 := by
      ext s s'
      simp
    simp [h0]
  · exact isUnit_one_sub_smul_transMatrix hγ (isChannel_softmaxPolicy θ)

/-- The softmax Jacobian centres the Q-function at its mean, which is the value: for $`\gamma < 1`,
the $`(J h)`-weighted sum of $`Q^{\pi_{\theta}} s`, with $`J` the softmax Jacobian at {lean}`θ s`,
is the $`h \pi_{\theta}`-weighted sum of the advantage $`A^{\pi_{\theta}} s`. -/
private theorem sum_softmaxJacobian_mulVec_mul_policyQ [DecidableEq A] (hγ : γ < 1)
    (θ h : S → A → ℝ) (s : S) :
    ∑ a, (softmaxJacobian (softmax (θ s)) *ᵥ h s) a * M.policyQ γ (softmaxPolicy θ) s a =
      ∑ a, h s a * softmaxPolicy θ s a * M.advantage γ (softmaxPolicy θ) s a := by
  cases isEmpty_or_nonempty A
  · simp
  have hV := sum_mul_policyQ_eq_policyValue (M := M) hγ (isChannel_softmaxPolicy θ) s
  have hc := sum_softmaxJacobian_mulVec_smul (softmax (θ s)) (h s) (M.policyQ γ (softmaxPolicy θ) s)
  simp only [smul_eq_mul, softmaxPolicy_apply] at hc hV ⊢
  rw [hc, hV]
  simp only [advantage_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- For $`\gamma < 1`, the averaged value $`\theta \mapsto V^{\pi_{\theta}}(\mu)` of softmax
policies has at {lean}`θ` the derivative of $`\theta \mapsto V^{\theta}(\mu)` at $`\pi_{\theta}`
composed with the derivative of the softmax parametrization. -/
private theorem hasFDerivAt_objective_softmaxPolicy (hγ : γ < 1) (μ : S → ℝ)
    (θ : S → A → ℝ) :
    HasFDerivAt (fun θ ↦ M.objective γ μ (softmaxPolicy θ))
      ((fderiv ℝ (M.objective γ μ) (softmaxPolicy θ)).comp (fderiv ℝ softmaxPolicy θ)) θ :=
  ((differentiableAt_objective (isUnit_one_sub_smul_transMatrix_softmaxPolicy hγ θ)
    μ).hasFDerivAt).comp θ (differentiable_softmaxPolicy θ).hasFDerivAt

/-- For $`\gamma < 1`, the averaged value $`\theta \mapsto V^{\pi_{\theta}}(\mu)` of softmax
policies is differentiable. -/
theorem differentiableAt_objective_softmaxPolicy (hγ : γ < 1) (μ : S → ℝ) (θ : S → A → ℝ) :
    DifferentiableAt ℝ (fun θ ↦ M.objective γ μ (softmaxPolicy θ)) θ :=
  (hasFDerivAt_objective_softmaxPolicy hγ μ θ).differentiableAt

/-- *The policy gradient theorem* for the softmax parametrization: for $`\gamma < 1`, every weight
vector {lean}`μ` and every table of scores {lean}`θ`, the derivative of the averaged value
$`\theta \mapsto V^{\pi_{\theta}}(\mu)` at {lean}`θ` in the direction {lean}`h` is
$`\sum_{s} \sum_{a} h(s, a) \, d^{\pi_{\theta}}_{\mu}(s) \, \pi_{\theta}(a | s) \, A^{\pi_{\theta}}(s, a) / (1 - \gamma)`.
So the partial derivative of $`V^{\pi_{\theta}}(\mu)` in the score $`\theta(s, a)` is
$`d^{\pi_{\theta}}_{\mu}(s) \pi_{\theta}(a | s) A^{\pi_{\theta}}(s, a) / (1 - \gamma)`. -/
theorem fderiv_objective_softmaxPolicy (hγ : γ < 1) (μ : S → ℝ) (θ h : S → A → ℝ) :
    fderiv ℝ (fun θ ↦ M.objective γ μ (softmaxPolicy θ)) θ h =
      ∑ s, ∑ a, h s a * M.visitation γ μ (softmaxPolicy θ) s * softmaxPolicy θ s a *
        M.advantage γ (softmaxPolicy θ) s a / (1 - γ) := by
  classical
  rw [(hasFDerivAt_objective_softmaxPolicy hγ μ θ).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_objective (isUnit_one_sub_smul_transMatrix_softmaxPolicy hγ θ) hγ.ne μ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  -- At each state, the visitation weight and `1 - γ` factor out of the sum over the actions.
  have key := sum_softmaxJacobian_mulVec_mul_policyQ (M := M) hγ θ h s
  simp only [fderiv_softmaxPolicy_apply]
  calc ∑ a, (softmaxJacobian (softmax (θ s)) *ᵥ h s) a * M.visitation γ μ (softmaxPolicy θ) s *
        M.policyQ γ (softmaxPolicy θ) s a / (1 - γ)
      = M.visitation γ μ (softmaxPolicy θ) s / (1 - γ) *
          ∑ a, (softmaxJacobian (softmax (θ s)) *ᵥ h s) a * M.policyQ γ (softmaxPolicy θ) s a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = _ := by
        rw [key, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring

/-! ### The softmax gradient -/

variable [DecidableEq A]

variable (M) in
/-- The *softmax gradient* $`\nabla_{\theta} V^{\pi_{\theta}}(\mu)`: the vector, indexed by the
state-action pairs, of the partial derivatives
$`\partial V^{\pi_{\theta}}(\mu) / \partial\theta(s, a)` of the averaged value of softmax policies.
Its entries are computed by {forward}`TauCeti.MDP.softmaxGrad_apply`. -/
def softmaxGrad (γ : ℝ≥0) (μ : S → ℝ) (θ : S → A → ℝ) : S × A → ℝ :=
  fun i ↦ fderiv ℝ (fun θ ↦ M.objective γ μ (softmaxPolicy θ)) θ (Pi.single i.1 (Pi.single i.2 1))

/-- The softmax gradient is the vector of the partial derivatives of
$`\theta \mapsto V^{\pi_{\theta}}(\mu)`. -/
theorem softmaxGrad_def (μ : S → ℝ) (θ : S → A → ℝ) (i : S × A) :
    M.softmaxGrad γ μ θ i =
      fderiv ℝ (fun θ ↦ M.objective γ μ (softmaxPolicy θ)) θ (Pi.single i.1 (Pi.single i.2 1)) :=
  (rfl)

/-- The entries of the softmax gradient: for $`\gamma < 1`,
$`\partial V^{\pi_{\theta}}(\mu) / \partial\theta(s, a) = d^{\pi_{\theta}}_{\mu}(s) \cdot \pi_{\theta}(a | s) \cdot A^{\pi_{\theta}}(s, a) / (1 - \gamma)`.
-/
theorem softmaxGrad_apply (hγ : γ < 1) (μ : S → ℝ) (θ : S → A → ℝ) (s : S) (a : A) :
    M.softmaxGrad γ μ θ (s, a) =
      M.visitation γ μ (softmaxPolicy θ) s * softmaxPolicy θ s a *
        M.advantage γ (softmaxPolicy θ) s a / (1 - γ) := by
  rw [softmaxGrad_def, fderiv_objective_softmaxPolicy hγ, Finset.sum_eq_single s,
    Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp
  · intro s' _ hs'
    simp [hs']
  · simp

/-- The derivative of $`\theta \mapsto V^{\pi_{\theta}}(\mu)` in the direction {lean}`h` is the
pairing of {lean}`h` with the softmax gradient. -/
theorem fderiv_objective_softmaxPolicy_eq_sum_softmaxGrad (μ : S → ℝ) (θ h : S → A → ℝ) :
    fderiv ℝ (fun θ ↦ M.objective γ μ (softmaxPolicy θ)) θ h =
      ∑ s, ∑ a, h s a * M.softmaxGrad γ μ θ (s, a) := by
  have hh : h = ∑ s, ∑ a, h s a • (Pi.single s (Pi.single a 1) : S → A → ℝ) := by
    ext s a
    simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  conv_lhs => rw [hh]
  simp only [map_sum, map_smul, smul_eq_mul, softmaxGrad_def]

/-- For $`\gamma < 1`, the partial derivatives of $`\theta \mapsto V^{\pi_{\theta}}(\mu)` sum to
zero over the actions at every state, because adding a function of the state alone to {lean}`θ` does
not change $`\pi_{\theta}`. -/
@[simp]
theorem sum_softmaxGrad (hγ : γ < 1) (μ : S → ℝ) (θ : S → A → ℝ) (s : S) :
    ∑ a, M.softmaxGrad γ μ θ (s, a) = 0 := by
  cases isEmpty_or_nonempty A
  · simp
  simp only [softmaxGrad_apply hγ, mul_assoc, ← Finset.sum_div, ← Finset.mul_sum,
    sum_mul_advantage_eq_zero hγ (isChannel_softmaxPolicy θ) s, mul_zero, zero_div]

end TauCeti.MDP
