/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Covariant
public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Normed
public import TauCeti.Analysis.CStarAlgebra.Action.Covariant.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrated ⋆-representations of twisted covariant pairs

The vector-valued integrated form $`f \mapsto \int \pi(f(s)) U_s \, d\mu(s)` of a twisted
covariant pair $`(\pi, U)` for a central multiplier cocycle $`\omega` is multiplicative for
cocycle-twisted convolution and sends the cocycle-twisted involution to the operator adjoint. It is
therefore a nonunital ⋆-homomorphism
{forward}`TauCeti.CStarAction.CentralCovariantPair.integratedStarAlgHom`
from the convolution ⋆-algebra
{name (full := TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra)}`ConvolutionAlgebra` of
$`\omega` and $`\mu` to the bounded operators, contractive for the $`L^1` seminorm. Extending by
continuity gives a contractive ⋆-homomorphism
{forward}`TauCeti.CStarAction.CentralCovariantPair.integratedStarAlgHomL1` on the twisted $`L^1`
algebra, the {name}`UniformSpace.Completion` of that convolution ⋆-algebra. These are the
representations whose supremum defines the norm of the twisted crossed product
$`A \rtimes_{\alpha, \omega} G`.

For the trivial cocycle the integrated ⋆-homomorphism of a twisted covariant pair is that of the
corresponding covariant representation, transported along
{name (full := TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.oneStarAlgEquiv)}`ConvolutionAlgebra.oneStarAlgEquiv`.

The measure is only assumed left-invariant and finite on compact sets; no full support,
σ-finiteness, separability, or unitality of the coefficient algebra is needed.

## Main definitions

* {forward}`TauCeti.CStarAction.CentralCovariantPair.integratedStarAlgHom`: the integrated
  form as a nonunital ⋆-homomorphism on the convolution ⋆-algebra
  {name (full := TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra)}`ConvolutionAlgebra`.
* {forward}`TauCeti.CStarAction.CentralCovariantPair.integratedStarAlgHomL1`: its extension to
  the twisted $`L^1` algebra.

## Main statements

* {forward}`TauCeti.CStarAction.CentralCovariantPair.norm_integratedStarAlgHom_le_norm` and
  {forward}`TauCeti.CStarAction.CentralCovariantPair.norm_integratedStarAlgHomL1_le`: the
  integrated forms are contractive for the $`L^1` norm.
* {forward}`TauCeti.CStarAction.CentralCovariantPair.integratedStarAlgHom_comp_oneStarAlgEquiv`:
  comparison with the untwisted integrated form at $`\omega = 1`.

## References

* Judith A. Packer and Iain Raeburn, _Twisted crossed products of C\*-algebras_, Math. Proc.
  Cambridge Philos. Soc. 106 (1989), 293–311, Section 2 and Proposition 2.7.
-/

public section

noncomputable section

open MeasureTheory UniformSpace
open scoped CompactlySupported

namespace TauCeti.CStarAction.CentralCovariantPair

variable {G A H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {α : CStarAction G A} {ω : CentralCocycle α} (P : CentralCovariantPair H α ω)
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- The integrated form of a twisted covariant pair as a nonunital complex ⋆-algebra homomorphism
on the convolution ⋆-algebra of the cocycle. Its values are defined by Hilbert-space vector
integrals. -/
def integratedStarAlgHom : ω.ConvolutionAlgebra μ →⋆ₙₐ[ℂ] (H →L[ℂ] H) where
  toFun f := P.integratedOperator μ f.ofConv
  map_zero' := by simp
  map_add' f g := by simp
  map_mul' f g := by simp
  map_smul' c f := by simp
  map_star' f := by simp

/-- Evaluation of the integrated ⋆-homomorphism uses the compactly supported coefficient function
underlying the convolution-algebra element. -/
@[simp]
theorem integratedStarAlgHom_apply (f : ω.ConvolutionAlgebra μ) :
    P.integratedStarAlgHom μ f = P.integratedOperator μ f.ofConv :=
  (rfl)

/-- The integrated ⋆-homomorphism is bounded by the $`L^1` norm of the convolution algebra. -/
theorem norm_integratedStarAlgHom_le_norm (f : ω.ConvolutionAlgebra μ) :
    ‖P.integratedStarAlgHom μ f‖ ≤ ‖f‖ := by
  simpa [CentralCocycle.ConvolutionAlgebra.norm_eq_integral_norm] using
    P.norm_integratedOperator_le μ f.ofConv

/-- The integrated ⋆-homomorphism is continuous in the $`L^1` topology. -/
@[fun_prop]
theorem continuous_integratedStarAlgHom : Continuous (P.integratedStarAlgHom μ) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun f => by
    simpa only [one_mul] using P.norm_integratedStarAlgHom_le_norm μ f

/-- The integrated form on the twisted $`L^1` algebra: the extension by continuity of
{name}`CentralCovariantPair.integratedStarAlgHom` to the completion of the convolution algebra in
its $`L^1` seminorm. -/
def integratedStarAlgHomL1 : Completion (ω.ConvolutionAlgebra μ) →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  (P.integratedStarAlgHom μ).fromCompletion (P.continuous_integratedStarAlgHom μ)

/-- On compactly supported coefficients the $`L^1` integrated form is the integrated form. -/
@[simp]
theorem integratedStarAlgHomL1_coe (f : ω.ConvolutionAlgebra μ) :
    P.integratedStarAlgHomL1 μ f = P.integratedOperator μ f.ofConv :=
  NonUnitalStarAlgHom.fromCompletion_apply_coe _ _ f

/-- The $`L^1` integrated ⋆-homomorphism is continuous. -/
@[fun_prop]
theorem continuous_integratedStarAlgHomL1 : Continuous (P.integratedStarAlgHomL1 μ) :=
  NonUnitalStarAlgHom.continuous_fromCompletion _ _

/-- The $`L^1` integrated ⋆-homomorphism is a contraction on the twisted $`L^1` algebra. -/
theorem norm_integratedStarAlgHomL1_le (x : Completion (ω.ConvolutionAlgebra μ)) :
    ‖P.integratedStarAlgHomL1 μ x‖ ≤ ‖x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih f =>
    rw [Completion.norm_coe, integratedStarAlgHomL1_coe, ← integratedStarAlgHom_apply]
    exact P.norm_integratedStarAlgHom_le_norm μ f

/-- For the trivial cocycle, the integrated ⋆-homomorphism of a twisted covariant pair is the
integrated ⋆-homomorphism of the corresponding covariant representation, composed with the
⋆-isomorphism
{name (full := TauCeti.CStarAction.CentralCocycle.ConvolutionAlgebra.oneStarAlgEquiv)}`ConvolutionAlgebra.oneStarAlgEquiv`
onto the untwisted convolution algebra. -/
theorem integratedStarAlgHom_comp_oneStarAlgEquiv (P : CentralCovariantPair H α 1) :
    (P.toCovariantRepresentation.integratedStarAlgHom μ).comp
        (CentralCocycle.ConvolutionAlgebra.oneStarAlgEquiv α μ).toNonUnitalStarAlgHom =
      P.integratedStarAlgHom μ := by
  ext f : 1
  simp

end TauCeti.CStarAction.CentralCovariantPair
