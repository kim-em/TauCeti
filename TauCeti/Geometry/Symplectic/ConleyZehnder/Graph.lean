/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.ConleyZehnder.Crossing
public import TauCeti.Geometry.Symplectic.Lagrangian.Crossing

import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# The crossing forms of the graph of a path of linear symplectic maps

Let $`(V, \omega)` be a symplectic vector space. The graph $`\{(u, \Psi u)\}` of a linear map
$`\Psi` preserving $`\omega` is a Lagrangian subspace of the twisted product
$`(V \times V, \omega \ominus \omega)`
({name}`TauCeti.SymplecticForm.IsSymplectomorphism.isLagrangian_graph`), framed by
$`u \mapsto (u, \Psi u)`, and it meets the diagonal $`\Delta` in the fixed vectors of $`\Psi`. So a
path $`\Psi` of linear symplectic maps has a path of Lagrangian graphs, whose crossings with the
diagonal are the crossings of $`\Psi`: the times at which $`\Psi t` has the eigenvalue $`1`.

This file compares the two crossing forms at such a time. In the frame $`u \mapsto (u, \Psi u)`,
with velocity $`u \mapsto (0, \Psi' u)`, the crossing form of the graph relative to the diagonal
({name}`TauCeti.SymplecticForm.lagrangianCrossingForm`) is

$`(\omega \ominus \omega)((u, \Psi u), (0, \Psi' u)) = \omega(u, 0) - \omega(\Psi u, \Psi' u) = \omega(\Psi' u, u)`

at a fixed vector $`u` of $`\Psi`: it is the crossing form
{name}`TauCeti.SymplecticForm.crossingForm` of $`\Psi` that computes the Conley–Zehnder index
({forward}`TauCeti.SymplecticForm.lagrangianCrossingFormGraphIsometryEquiv`). This holds for every
linear map $`\Psi` and velocity $`\Psi'`, symplectic or not. With the crossing form formula
{name}`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_crossingForm_add_finsum`, the Conley–Zehnder
index of a path with regular crossings is minus the Robbin–Salamon count of the crossings of its
graph with the diagonal of $`(V \times V, \omega \ominus \omega)`
({forward}`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_lagrangianCrossingForm_graph_add_finsum`):

$`\operatorname{CZ}(\Psi) = -\left(\frac{\operatorname{sign} \Gamma(\operatorname{Gr} \Psi, \Delta, 0) + \operatorname{sign} \Gamma(\operatorname{Gr} \Psi, \Delta, 1)}{2} + \sum_{t \in (0, 1)} \operatorname{sign} \Gamma(\operatorname{Gr} \Psi, \Delta, t)\right)`.

On $`\mathbb{R}^{2n}` with the form $`x \cdot J y` of {name}`Matrix.J`, used to normalize the index,
the twisted product $`\omega \ominus \omega` is the form $`(-\omega_0) \oplus \omega_0` of Robbin
and Salamon for $`\omega_0 = -\omega = \Sigma dx_i \land dy_i`, and the formula reads
$`\operatorname{CZ}(\Psi) = -\mu(\operatorname{Gr} \Psi, \Delta)` in their notation.

## Main definitions

* {forward}`TauCeti.SymplecticForm.lagrangianCrossingFormGraphIsometryEquiv`: the crossing form of
  the graph of $`\Psi` relative to the diagonal is the crossing form of $`\Psi`.

## Main results

* {forward}`TauCeti.SymplecticForm.conleyZehnderIndex_eq_neg_lagrangianCrossingForm_graph_add_finsum`:
  the Conley–Zehnder index is minus the crossing count of the graph relative to the diagonal.

## References

* J. Robbin and D. Salamon, _The Maslov index for paths_, Topology *32* (1993), 827–844,
  Section 4 (the Conley–Zehnder index as the Maslov index of the graph relative to the diagonal).
-/

public section

noncomputable section

open Module Set
open scoped unitInterval

namespace TauCeti.SymplecticForm

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (ω : SymplecticForm V)

/-- *The crossing form of the graph.* In the twisted product $`(V \times V, \omega \ominus \omega)`,
the crossing form of the frame $`u \mapsto (u, \Psi u)` with velocity $`u \mapsto (0, \Psi' u)`,
relative to the diagonal, is the crossing form $`v \mapsto \omega (\Psi' v, v)` of {lean}`Ψ` and
{lean}`Ψ'` on the fixed vectors of {lean}`Ψ`. -/
def lagrangianCrossingFormGraphIsometryEquiv (Ψ Ψ' : V →ₗ[ℝ] V) :
    ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
      (LinearMap.id.prod Ψ) ((0 : V →ₗ[ℝ] V).prod Ψ')).IsometryEquiv (ω.crossingForm Ψ Ψ') where
  -- The frame sends `u` into the diagonal exactly when `Ψ u = u`.
  toLinearEquiv := LinearEquiv.ofEq _ _ (by ext; simp [LinearMap.mem_graph_iff, eq_comm])
  map_app' u := by
    have hu : Ψ u = u := by
      have h := Submodule.mem_comap.1 u.property
      rw [LinearMap.mem_graph_iff] at h
      simpa using h
    simp [hu, ← ω.neg_eq (Ψ' u)]

@[simp]
theorem coe_lagrangianCrossingFormGraphIsometryEquiv_apply (Ψ Ψ' : V →ₗ[ℝ] V)
    (u : (LinearMap.id : V →ₗ[ℝ] V).graph.comap (LinearMap.id.prod Ψ)) :
    (ω.lagrangianCrossingFormGraphIsometryEquiv Ψ Ψ' u : V) = u :=
  (rfl)

/-- The crossing forms of the graph relative to the diagonal and of {lean}`Ψ` have the same
signature. -/
theorem sigPos_sub_sigNeg_lagrangianCrossingForm_graph (Ψ Ψ' : V →ₗ[ℝ] V) :
    (sigPos ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
        (LinearMap.id.prod Ψ) ((0 : V →ₗ[ℝ] V).prod Ψ')) : ℤ) -
        sigNeg ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
          (LinearMap.id.prod Ψ) ((0 : V →ₗ[ℝ] V).prod Ψ')) =
      (sigPos (ω.crossingForm Ψ Ψ') : ℤ) - sigNeg (ω.crossingForm Ψ Ψ') := by
  have h : QuadraticMap.Equivalent _ _ := ⟨ω.lagrangianCrossingFormGraphIsometryEquiv Ψ Ψ'⟩
  rw [h.sigPos_eq, h.sigNeg_eq]

end Algebra

section Path

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V)

/-- *The Conley–Zehnder index is minus the crossing count of the graph.* Let {lean}`Ψ` be a path of
linear maps of $`(V, \omega)` preserving {lean}`ω`, read on $`[0, 1]` as a function {lean}`f`.
Suppose that at every crossing $`t \in [0, 1]`, where $`f(t)` has the eigenvalue $`1`, {lean}`f` has
derivative $`f'(t)` within $`[0, 1]` and the crossing form of the graph of {lean}`f` relative to the
diagonal of $`(V \times V, \omega \ominus \omega)`, read in the frame $`u \mapsto (u, f t u)` with
velocity $`u \mapsto (0, f' t u)`, is nondegenerate. Then the Conley–Zehnder index of {lean}`Ψ` is
minus the sum of the signatures of these crossing forms, the crossings at the endpoints counting one
half. -/
theorem conleyZehnderIndex_eq_neg_lagrangianCrossingForm_graph_add_finsum {A B : V →L[ℝ] V}
    (Ψ : Path A B) (hΨ : ∀ t u v, ω (Ψ t u) (Ψ t v) = ω u v) {f f' : ℝ → V →L[ℝ] V}
    (hf : ∀ t : I, Ψ t = f t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, End.HasEigenvalue (f t : V →ₗ[ℝ] V) 1 →
      HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, End.HasEigenvalue (f t : V →ₗ[ℝ] V) 1 →
      ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
        (LinearMap.id.prod (f t : V →ₗ[ℝ] V))
        ((0 : V →ₗ[ℝ] V).prod (f' t : V →ₗ[ℝ] V))).Nondegenerate) :
    ω.conleyZehnderIndex Ψ hΨ =
      -((((sigPos ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
              (LinearMap.id.prod (f 0 : V →ₗ[ℝ] V))
              ((0 : V →ₗ[ℝ] V).prod (f' 0 : V →ₗ[ℝ] V))) : ℤ) -
            sigNeg ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
              (LinearMap.id.prod (f 0 : V →ₗ[ℝ] V))
              ((0 : V →ₗ[ℝ] V).prod (f' 0 : V →ₗ[ℝ] V))) +
          ((sigPos ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
              (LinearMap.id.prod (f 1 : V →ₗ[ℝ] V))
              ((0 : V →ₗ[ℝ] V).prod (f' 1 : V →ₗ[ℝ] V))) : ℤ) -
            sigNeg ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
              (LinearMap.id.prod (f 1 : V →ₗ[ℝ] V))
              ((0 : V →ₗ[ℝ] V).prod (f' 1 : V →ₗ[ℝ] V)))) : ℤ) : ℝ) / 2 +
        ((∑ᶠ t ∈ Ioo (0 : ℝ) 1,
          ((sigPos ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
              (LinearMap.id.prod (f t : V →ₗ[ℝ] V))
              ((0 : V →ₗ[ℝ] V).prod (f' t : V →ₗ[ℝ] V))) : ℤ) -
            sigNeg ((twistedProd ω ω).lagrangianCrossingForm (LinearMap.id : V →ₗ[ℝ] V).graph
              (LinearMap.id.prod (f t : V →ₗ[ℝ] V))
              ((0 : V →ₗ[ℝ] V).prod (f' t : V →ₗ[ℝ] V)))) : ℤ) : ℝ)) := by
  simp only [sigPos_sub_sigNeg_lagrangianCrossingForm_graph]
  exact ω.conleyZehnderIndex_eq_neg_crossingForm_add_finsum Ψ hΨ hf hd fun t ht h ↦
    (ω.lagrangianCrossingFormGraphIsometryEquiv _ _).nondegenerate_iff.1 (hreg t ht h)

end Path

end TauCeti.SymplecticForm
