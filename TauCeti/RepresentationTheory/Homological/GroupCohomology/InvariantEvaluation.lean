/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Evaluation
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.RepresentationTheory.LinHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation of first cohomology classes by an invariant functional

Let $`A` be a representation of a group $`G` over a commutative ring $`k`, let $`g : G`, and let
$`\mathcal{l} : A \to N` be a linear map that is invariant under $`g`. Then $`\mathcal{l}` vanishes
on the values at $`g` of the coboundaries. So $`c \mapsto \mathcal{l}(c(g))` is a linear map on
$`H^1(G, A)`. It does not change when $`g` is replaced by $`\sigma \cdot g \cdot \sigma^{-1}` and
$`\mathcal{l}` by $`\mathcal{l} \circ \rho \sigma^{-1}`.

The second part treats $`A = \operatorname{Hom}(M, N)`. Suppose that $`g` multiplies a vector
$`m : M` by a scalar $`x`, and multiplies all of $`N` by the same $`x`. Then evaluation at $`m` is
invariant under $`g`, and $`c \mapsto c g m` is a linear map from
$`H^1(G, \operatorname{Hom}(M, N))` to $`N`. Let $`H` be a finite group of exponent $`d`, let
$`M = H^{\mathrm{ab}}` and $`N = \mu_d`, and let $`x` be the value at $`g` of the cyclotomic
character. Then this map is the *conjugacy-power evaluation* at a class $`h` with $`g[h] = [h^x]`.

## Main definitions

* {forward}`groupCohomology.H1EvalInvariant`: the linear map $`[c] \mapsto \mathcal{l}(c(g))` on
  $`H^1(G, A)`.
* {forward}`groupCohomology.H1EvalEigenvector`: the linear map $`[c] \mapsto c g m` on
  $`H^1(G, \operatorname{Hom}(M, N))`.

## Main results

* {forward}`groupCohomology.H1EvalInvariant_conj`: the evaluation depends only on the conjugacy
  class of the pair $`(g, \mathcal{l})`.

## References

* Y. Harpaz and O. Wittenberg, _The Massey vanishing conjecture for number fields_, Section 3.
-/

public section

universe u

namespace groupCohomology

section Invariant

variable {k G : Type u} [CommRing k] [Group G] {A : Rep k G} {N : Type*} [AddCommGroup N]
  [Module k N]

/-- The evaluation $`[c] \mapsto \mathcal{l}(c(g))` on $`H^1(G, A)`, for a linear map $`\mathcal{l}`
on {lean}`A` that is invariant under {lean}`g`. -/
noncomputable def H1EvalInvariant (g : G) (l : A →ₗ[k] N) (hl : ∀ a, l (A.ρ g a) = l a) :
    H1 A →ₗ[k] N :=
  (LinearMap.range (A.ρ g - 1)).liftQ l (by rintro _ ⟨a, rfl⟩; simp [hl]) ∘ₗ H1Eval A g

/-- The evaluation of the class of a cocycle {lean}`c` is $`\mathcal{l}(c(g))`. -/
@[simp]
theorem H1EvalInvariant_H1π (g : G) (l : A →ₗ[k] N) (hl : ∀ a, l (A.ρ g a) = l a)
    (c : cocycles₁ A) : H1EvalInvariant g l hl (H1π A c) = l (c g) := by
  rw [H1EvalInvariant, LinearMap.comp_apply, H1Eval_H1π]
  exact Submodule.liftQ_apply ..

/-- The evaluation does not change when the pair $`(g, \mathcal{l})` is conjugated by {lean}`σ`. -/
theorem H1EvalInvariant_conj (σ g : G) (l : A →ₗ[k] N) (hl : ∀ a, l (A.ρ g a) = l a) :
    H1EvalInvariant (σ * g * σ⁻¹) (l ∘ₗ A.ρ σ⁻¹) (fun a ↦ by simp [hl]) =
      H1EvalInvariant g l hl := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using H1_induction_on with | h c => ?_
  have h := cocycles₁_map_inv_mul_mul c σ⁻¹ g
  rw [inv_inv] at h
  rw [H1EvalInvariant_H1π, H1EvalInvariant_H1π, LinearMap.comp_apply, h]
  simp [hl]

end Invariant

section Eigenvector

variable {k G M N : Type u} [CommRing k] [Group G] [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] {ρM : Representation k G M} {ρN : Representation k G N}

/-- The evaluation $`[c] \mapsto c g m` on $`H^1(G, \operatorname{Hom}(M, N))`, when {lean}`g`
multiplies {lean}`m` and all of {lean}`N` by the same scalar. It does not depend on the choice of
the scalar. -/
noncomputable def H1EvalEigenvector (g : G) (m : M)
    (h : ∃ x : k, ρM g m = x • m ∧ ∀ y, ρN g y = x • y) :
    H1 (Rep.of (Representation.linHom ρM ρN)) →ₗ[k] N :=
  H1EvalInvariant g (LinearMap.applyₗ m) fun f ↦
    h.elim fun _ hx ↦ Representation.linHom_apply_apply_eq_of_eq_smul hx.1 hx.2 f

/-- The evaluation of the class of a cocycle {lean}`c` is {lean}`c g m`. -/
@[simp]
theorem H1EvalEigenvector_H1π (g : G) (m : M)
    (h : ∃ x : k, ρM g m = x • m ∧ ∀ y, ρN g y = x • y)
    (c : cocycles₁ (Rep.of (Representation.linHom ρM ρN))) :
    H1EvalEigenvector g m h (H1π _ c) = (c g : M →ₗ[k] N) m :=
  H1EvalInvariant_H1π ..

end Eigenvector

end groupCohomology
