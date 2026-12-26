/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous maps on a one-point compactification vanishing at infinity

Let $`S` be a discrete space. A finitely supported function $`S \to_0 M` into a topological space
$`M` with a zero extends by $`0` at $`\infty` to a continuous map on the one-point compactification
$`S^+` of $`S`, since it is eventually $`0` along the cofinite filter. When $`M` is a discrete
topological module, conversely, a continuous map $`S^+ \to M` that vanishes at $`\infty` is
determined by its values on $`S`, and these values form a finitely supported function: continuity at
$`\infty` says that all but finitely many of them are $`0`. The two constructions are the mutually
inverse linear maps of {forward}`TauCeti.OnePoint.finsuppLinearEquivKerEvalInfty`, an isomorphism
between $`S \to_0 M` and the kernel of evaluation at $`\infty` on $`C(S^+, M)`.

## Main definitions

* {forward}`TauCeti.OnePoint.continuousMapOfFinsupp`: the extension by $`0` at $`\infty` of a
  finitely supported function on a discrete space, as a continuous map on the one-point
  compactification, for any topological codomain.
* {forward}`TauCeti.OnePoint.finsuppLinearEquivKerEvalInfty`: the linear isomorphism between
  $`S \to_0 M` and the continuous maps $`S^+ \to M` vanishing at $`\infty`, for $`S` and $`M`
  discrete.
-/

public section

open Filter Topology
open scoped OnePoint

namespace TauCeti

namespace OnePoint

universe u v

variable {S : Type u} [TopologicalSpace S] [DiscreteTopology S]

/-- A continuous map from the one-point compactification of a discrete space to a discrete space
takes the value $`f \infty` at all but finitely many points of {lean}`S`. -/
theorem finite_setOf_apply_coe_ne_apply_infty {Y : Type*} [TopologicalSpace Y]
    [DiscreteTopology Y] (f : C(OnePoint S, Y)) : {s : S | f s ≠ f ∞}.Finite := by
  simpa [nhds_discrete, eventually_cofinite] using
    (_root_.OnePoint.continuous_iff_from_discrete f).mp f.continuous

section Zero

variable {M : Type v} [Zero M] [TopologicalSpace M]

/-- A finitely supported function {lean}`S →₀ M` is eventually $`0` along the cofinite filter, so
its extension by $`0` at $`\infty` is continuous on the one-point compactification of the discrete
space {lean}`S`, whatever the topology of {lean}`M`. -/
noncomputable def continuousMapOfFinsupp (g : S →₀ M) : C(OnePoint S, M) :=
  _root_.OnePoint.continuousMapMkDiscrete g 0 <|
    (tendsto_cofinite_pure_iff.mpr g.hasFiniteSupport).mono_right (pure_le_nhds 0)

@[simp]
theorem continuousMapOfFinsupp_apply_coe (g : S →₀ M) (s : S) :
    continuousMapOfFinsupp g s = g s :=
  (rfl)

@[simp]
theorem continuousMapOfFinsupp_apply_infty (g : S →₀ M) : continuousMapOfFinsupp g ∞ = 0 :=
  (rfl)

end Zero

section Module

variable (R : Type*) [Semiring R]
variable (M : Type v) [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M] [Module R M]
  [ContinuousConstSMul R M]

variable (S)

/-- *Continuous maps vanishing at infinity are finitely supported functions.* For a discrete space
{lean}`S` and a discrete topological module {lean}`M`, restriction to {lean}`S` identifies the
continuous maps $`S^+ \to M` vanishing at $`\infty` with the finitely supported functions
{lean}`S →₀ M`, as {lean}`R`-modules. The inverse extends a finitely supported function by $`0` at
$`\infty`. -/
noncomputable def finsuppLinearEquivKerEvalInfty :
    (S →₀ M) ≃ₗ[R] (ContinuousMap.evalCLM R (∞ : OnePoint S) : C(OnePoint S, M) →L[R] M).ker where
  toFun g := ⟨continuousMapOfFinsupp g, by simp⟩
  map_add' g₁ g₂ := by ext x; induction x using OnePoint.rec <;> simp
  map_smul' c g := by ext x; induction x using OnePoint.rec <;> simp
  invFun f := Finsupp.ofSupportFinite (fun s ↦ f.val s) <| by
    have h : f.val ∞ = 0 := LinearMap.map_coe_ker (ContinuousMap.evalCLM R ∞).toLinearMap f
    simpa [h, Function.support] using finite_setOf_apply_coe_ne_apply_infty f.val
  left_inv g := by ext; simp
  right_inv f := by
    have h : f.val ∞ = 0 := LinearMap.map_coe_ker (ContinuousMap.evalCLM R ∞).toLinearMap f
    ext x
    induction x using OnePoint.rec <;> simp [h]

@[simp]
theorem coe_finsuppLinearEquivKerEvalInfty_apply (g : S →₀ M) :
    ((finsuppLinearEquivKerEvalInfty S R M g :
      (ContinuousMap.evalCLM R (∞ : OnePoint S) : C(OnePoint S, M) →L[R] M).ker) :
        C(OnePoint S, M)) =
      continuousMapOfFinsupp g :=
  (rfl)

@[simp]
theorem finsuppLinearEquivKerEvalInfty_symm_apply
    (f : (ContinuousMap.evalCLM R (∞ : OnePoint S) : C(OnePoint S, M) →L[R] M).ker) (s : S) :
    (finsuppLinearEquivKerEvalInfty S R M).symm f s = (f : C(OnePoint S, M)) s :=
  (rfl)

end Module

end OnePoint

end TauCeti
