/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Trace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Corestriction through the coinduced trace in degree two

For an open subgroup $`U` of a profinite group $`G`, the trace $`\operatorname{Coind}_U^G M \to M`
induces the same map on second cohomology as Shapiro's isomorphism followed by corestriction. Thus
degree-two corestriction {name}`TauCeti.ContCohomology.explicitCor2` can be computed by inverse
Shapiro followed by the coefficient map of the trace, exactly as in degrees zero and one.

Unlike degree one, no coboundary appears once the transversal is adapted to the inverse Shapiro
cochain. The inverse Shapiro cochain {name}`TauCeti.ContCohomology.coindCochain2` of a $`2`-cochain
$`c` of $`U` is built from a right-coset factorization $`w : G \to U`, and its value at
$`(\gamma, \eta)` is the function
$`y \mapsto \operatorname{homogeneous2}(c, w(y), w(y \gamma), w(y \gamma \eta))`. For the adapted
transversal $`t`, namely {name}`TauCeti.factorizationTransversal` of $`w`, with $`w (t x)^{-1} = 1`
for every coset $`x`, the factorization sends $`(t x)^{-1} \gamma` to the transversal word
$`\mathcal{l}^t_x(\gamma)`, so the trace of that value is the degree-two corestriction cochain
$`\sum_x t(x) \cdot c(\ell^t_x(\gamma), \ell^t_{\gamma^{-1} \cdot x}(\eta))` on the nose. The
general statement then follows from the independence of
{forward_lean (ns := TauCeti.ContCohomology)}`explicitCor2` of the transversal.

## Main declarations

* {forward}`TauCeti.ContCohomology.trace_coindCochain2`: the trace of the inverse Shapiro cochain is
  the corestriction cochain for the transversal adapted to the factorization.
* {forward}`TauCeti.ContCohomology.explicitCor2_eq_explicitCoeff2_trace`: degree-two corestriction
  is inverse Shapiro followed by the coefficient map of the trace.

## References

* K. S. Brown, _Cohomology of Groups_, Chapter III, §9, for the coinduced construction of the
  transfer.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (1.5.7), for the
  transversal normalization of corestriction.
-/

public section

namespace TauCeti.ContCohomology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Subgroup G} [U.FiniteIndex]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

section Cochains

variable (w : G → U) (hw : Continuous w) (hwmul : ∀ (u : U) (g : G), w ((u : G) * g) = u * w g)
  {c : U × U → M} (hc : Continuous c)

omit [ContinuousSMul G M] in
/-- *The trace of the inverse Shapiro cochain is the corestriction cochain.* For the transversal
adapted to the factorization {lean}`w`, the trace $`\operatorname{Coind}_U^G M \to M` of the inverse
Shapiro $`2`-cochain of {lean}`c` is, at every pair $`(\gamma, \eta)`, the degree-two corestriction
cochain of {lean}`c`. No cocycle condition on {lean}`c` is needed, and only the action of {lean}`U`
on {lean}`M` has to be continuous. -/
theorem trace_coindCochain2 [ContinuousSMul U M] (γ η : G) :
    DiscreteCoind.trace G U M (coindCochain2 w c hw hwmul hc (γ, η)) =
      cochainsCor2 G M U (factorizationTransversal w) (factorizationTransversal_mk w) c (γ, η) := by
  rw [DiscreteCoind.trace_eq_sum_transversal _ (factorizationTransversal_mk w),
    cochainsCor2_apply]
  refine Finset.sum_congr rfl fun x _ => congrArg (factorizationTransversal w x • ·) ?_
  have hγη : (factorizationTransversal w x)⁻¹ * γ * η =
      (factorizationTransversal w x)⁻¹ * (γ * η) := mul_assoc _ _ _
  rw [coindCochain2_apply, apply_inv_factorizationTransversal w hwmul, hγη,
    apply_inv_factorizationTransversal_mul w hwmul,
    apply_inv_factorizationTransversal_mul w hwmul,
    ← mk_lWord_mul_mk_lWord U _ (factorizationTransversal_mk w) x γ η, homogeneous2_one_left,
    inv_mul_cancel_left]

end Cochains

section Cohomology

variable [CompactSpace G] [TotallyDisconnectedSpace G] (hU : IsOpen (U : Set G))

/-- *Degree-two corestriction is inverse Shapiro followed by the coefficient map of the trace.*
The subgroup is open, and the Shapiro isomorphism uses its resulting closedness. -/
theorem explicitCor2_eq_explicitCoeff2_trace :
    explicitCor2 G M U hU =
      (explicitCoeff2 G (DiscreteCoind G U M) (DiscreteCoind.trace G U M)
        DiscreteCoind.continuous_trace).comp
          (explicitShapiro2 G U M (U.isClosed_of_isOpen hU)).symm.toAddMonoidHom := by
  obtain ⟨w, -, hw, -, -, hwmul, -, -⟩ :=
    exists_continuous_rightCosetFactorization U (U.isClosed_of_isOpen hU)
  refine AddMonoidHom.ext fun x => ?_
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      explicitShapiro2_symm_apply G U M _ hw hwmul, explicitCoeff2_mk,
      explicitCor2_eq_transversal G M U (factorizationTransversal w)
        (factorizationTransversal_mk w) hU, explicitCor2Transversal_mk]
    congr 1
    refine Subtype.ext (funext fun ⟨γ, η⟩ => ?_)
    rw [coe_cocyclesCor2, ← trace_coindCochain2 w hw hwmul (mem_Z2_iff.1 c.property).1 γ η]
    -- `rw [cocyclesMap2_apply]` fails here: `explicitCoeff2` states its equivariance proof through
    -- the `MulActionHom` coercion of the trace, so the motive is not type-correct at reducible
    -- transparency. Unifying against the lemma instead leaves only the coercions to unfold.
    refine Eq.trans ?_ (cocyclesMap2_apply G (DiscreteCoind G U M) G M _ _ _ _ _ γ η).symm
    simp only [coe_coindCocycle2, ContinuousMonoidHom.id_toFun, AddMonoidHom.coe_ofClass]

end Cohomology

end TauCeti.ContCohomology
