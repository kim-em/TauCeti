/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain
public import TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import Mathlib.Analysis.Normed.Operator.Banach
import scripts.DocRoles

set_option doc.verso true

/-!
# The graph space of the operator of a common domain

Let $`\iota : D \to L H` be injective and $`A : D \to L K`, and let $`T` be the partial operator
{name}`LinearMap.domainOperator` of $`\iota`, $`A` and the injectivity of $`\iota`, from $`H` to
$`K`, with domain $`\operatorname{range}(\iota)`, acting by $`\iota x \mapsto A x`. If $`D`, $`H`
and $`K` are Banach spaces and $`T` is closed, then $`x \mapsto (\iota x, A x)` is an isomorphism
from $`D` onto the graph space of $`T`
({forward}`ContinuousLinearMap.domainOperatorGraphSpaceEquiv`), by the open mapping theorem, so the
graph norm of $`T` is equivalent to the norm of $`D`. Read through this isomorphism, $`T` as a
bounded operator on its graph space ({name}`LinearPMap.graphSnd`) is $`A`
({forward}`ContinuousLinearMap.graphSnd_comp_domainOperatorGraphSpaceEquiv`). In particular it is
Fredholm exactly when $`A` is
({forward}`ContinuousLinearMap.isFredholm_graphSnd_domainOperator_iff`), with the same index
({forward}`ContinuousLinearMap.index_graphSnd_domainOperator`).

For a differential or pseudodifferential operator of order $`m` realized in $`L^2` with domain a
Sobolev space $`H^m`, this says that the graph norm is equivalent to the $`H^m` norm. That a dense
space of smooth functions is a core is {name}`ContinuousLinearMap.hasCore_domainOperator_map`, in
{module}`TauCeti.Topology.Algebra.Module.LinearPMap.CommonDomain`.

## References

* T. Kato, _Perturbation Theory for Linear Operators_, Section IV.1.1 (the graph norm of a closed
  operator).
-/

public section

noncomputable section

open Function

namespace ContinuousLinearMap

/-! ### The graph space -/

section GraphSpace

variable {𝕜 D H K : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup D] [NormedSpace 𝕜 D] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [NormedAddCommGroup K] [NormedSpace 𝕜 K] {ι : D →L[𝕜] H} {A : D →L[𝕜] K} {hι : Injective ι}

/-- The map $`x \mapsto (\iota x, A x)` from {lean}`D` to the graph space of
{lean}`ι.toLinearMap.domainOperator A.toLinearMap hι`. -/
private def toGraphSpaceDomainOperator :
    D →L[𝕜] (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpace :=
  (((WithLp.prodContinuousLinearEquiv 2 𝕜 H K).symm : H × K →L[𝕜] WithLp 2 (H × K)) ∘L
      ι.prod A).codRestrict _ fun x ↦ by
    rw [comp_apply, ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
      prod_apply, LinearPMap.toLp_mem_graphSpace_iff, LinearMap.mem_graph_domainOperator_iff]
    exact ⟨x, rfl, rfl⟩

private theorem coe_toGraphSpaceDomainOperator_apply (x : D) :
    (toGraphSpaceDomainOperator (ι := ι) (A := A) (hι := hι) x : WithLp 2 (H × K)) =
      WithLp.toLp 2 (ι x, A x) := by
  simp [toGraphSpaceDomainOperator]

private theorem bijective_toGraphSpaceDomainOperator :
    Bijective (toGraphSpaceDomainOperator (ι := ι) (A := A) (hι := hι)) := by
  refine ⟨fun x y h ↦ hι ?_, fun z ↦ ?_⟩
  · simpa [coe_toGraphSpaceDomainOperator_apply] using
      congrArg (fun z : (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpace ↦
        (z : WithLp 2 (H × K)).fst) h
  · obtain ⟨x, hx₁, hx₂⟩ := (LinearMap.mem_graph_domainOperator_iff _ _ _).1
      ((LinearPMap.mem_graphSpace_iff _).1 z.property)
    refine ⟨x, Subtype.ext ?_⟩
    rw [coe_toGraphSpaceDomainOperator_apply]
    exact congrArg (WithLp.toLp 2) (Prod.ext hx₁ hx₂)

variable [CompleteSpace D] [CompleteSpace H] [CompleteSpace K]

/-- *The graph norm of a closed operator on a common domain.* If {lean}`D`, {lean}`H` and {lean}`K`
are Banach spaces and {lean}`ι.toLinearMap.domainOperator A.toLinearMap hι` is closed, then
$`x \mapsto (\iota x, A x)` is an isomorphism from {lean}`D` onto its graph space: the graph norm
$`(\|\iota x\|^2 + \|A x\|^2)^{1/2}` is equivalent to the norm of {lean}`D`. -/
def domainOperatorGraphSpaceEquiv
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) :
    D ≃L[𝕜] (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpace :=
  have := hcl.completeSpace_graphSpace
  .ofBijective toGraphSpaceDomainOperator
    (LinearMap.ker_eq_bot.2 bijective_toGraphSpaceDomainOperator.1)
    (LinearMap.range_eq_top.2 bijective_toGraphSpaceDomainOperator.2)

/-- The isomorphism {name}`ContinuousLinearMap.domainOperatorGraphSpaceEquiv` sends {lean}`x` to
{lean}`(ι x, A x)`. -/
@[simp]
theorem coe_domainOperatorGraphSpaceEquiv_apply
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) (x : D) :
    (domainOperatorGraphSpaceEquiv hcl x : WithLp 2 (H × K)) = WithLp.toLp 2 (ι x, A x) := by
  have := hcl.completeSpace_graphSpace
  rw [domainOperatorGraphSpaceEquiv, ContinuousLinearEquiv.coeFn_ofBijective]
  exact coe_toGraphSpaceDomainOperator_apply x

/-- The inverse of {name}`ContinuousLinearMap.domainOperatorGraphSpaceEquiv` sends a vector
{lean}`z` of the graph space to the point of {lean}`D` whose image under {lean}`ι` is the first
coordinate of {lean}`z`. -/
@[simp]
theorem apply_domainOperatorGraphSpaceEquiv_symm_eq_fst
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed)
    (z : (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpace) :
    ι ((domainOperatorGraphSpaceEquiv hcl).symm z) = (z : WithLp 2 (H × K)).fst := by
  obtain ⟨x, rfl⟩ := (domainOperatorGraphSpaceEquiv hcl).surjective z
  simp

/-- The image under {lean}`A` of the inverse of
{name}`ContinuousLinearMap.domainOperatorGraphSpaceEquiv` applied to a vector {lean}`z` of the graph
space is the second coordinate of {lean}`z`. -/
@[simp]
theorem apply_domainOperatorGraphSpaceEquiv_symm_eq_snd
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed)
    (z : (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSpace) :
    A ((domainOperatorGraphSpaceEquiv hcl).symm z) = (z : WithLp 2 (H × K)).snd := by
  obtain ⟨x, rfl⟩ := (domainOperatorGraphSpaceEquiv hcl).surjective z
  simp

/-- Read through {name}`ContinuousLinearMap.domainOperatorGraphSpaceEquiv`, the operator
{lean}`ι.toLinearMap.domainOperator A.toLinearMap hι` as a bounded operator on its graph space is
{lean}`A`. -/
@[simp]
theorem graphSnd_comp_domainOperatorGraphSpaceEquiv
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSnd ∘L
      (domainOperatorGraphSpaceEquiv hcl : D →L[𝕜] _) = A := by
  ext x
  simp

/-- Read through {name}`ContinuousLinearMap.domainOperatorGraphSpaceEquiv`, the inclusion of the
graph space of {lean}`ι.toLinearMap.domainOperator A.toLinearMap hι` into {lean}`H` is {lean}`ι`. -/
@[simp]
theorem graphFst_comp_domainOperatorGraphSpaceEquiv
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).graphFst ∘L
      (domainOperatorGraphSpaceEquiv hcl : D →L[𝕜] _) = ι := by
  ext x
  simp

variable [CompleteSpace 𝕜] in
/-- The operator {lean}`ι.toLinearMap.domainOperator A.toLinearMap hι`, as a bounded operator on
its graph space, is Fredholm exactly when {lean}`A` is. -/
theorem isFredholm_graphSnd_domainOperator_iff
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSnd.IsFredholm ↔ A.IsFredholm := by
  rw [← isFredholm_comp_equiv (f := domainOperatorGraphSpaceEquiv hcl),
    graphSnd_comp_domainOperatorGraphSpaceEquiv]

/-- The operator {lean}`ι.toLinearMap.domainOperator A.toLinearMap hι`, as a bounded operator on
its graph space, has the index of {lean}`A`. -/
theorem index_graphSnd_domainOperator
    (hcl : (ι.toLinearMap.domainOperator A.toLinearMap hι).IsClosed) :
    (ι.toLinearMap.domainOperator A.toLinearMap hι).graphSnd.index = A.index := by
  rw [← index_comp_equiv _ (domainOperatorGraphSpaceEquiv hcl),
    graphSnd_comp_domainOperatorGraphSpaceEquiv]

end GraphSpace

end ContinuousLinearMap
