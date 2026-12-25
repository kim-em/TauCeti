/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DirectSum
public import TauCeti.LinearAlgebra.Submodule.InfSup
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinant lines of two subspaces, their intersection and their sum

Two subspaces $`U` and $`W` of a vector space $`V` sit in the exact sequence

$`0 \to U \sqcap W \to U \times W \to V \to V / (U \sqcup W) \to 0`,

whose maps are the diagonal $`x \mapsto (x, x)` ({name}`Submodule.infToProd`), the difference
$`(u, w) \mapsto u - w` ({name}`Submodule.prodSub`) and the quotient map, from
{module}`TauCeti.LinearAlgebra.Submodule.InfSup`. When $`V` is finite-dimensional this
identifies determinant lines:

$`\det U \otimes \det W \otimes (\det V)^* \simeq \det (U \sqcap W) \otimes (\det (V / (U \sqcup W)))^*`

({forward}`Submodule.detLineInfSupEquiv`), through the four-term isomorphism
{name}`TauCeti.detLineFourTermEquiv` and the product isomorphism {name}`TauCeti.detLineProdEquiv`.
When the two subspaces are transverse, $`U \sqcup W = \top`, the sequence is short exact and the
identification reads $`\det (U \sqcap W) \otimes \det V \simeq \det U \otimes \det W`
({forward}`Submodule.detLineInfEquivOfSupEqTop`).

This is the linear algebra of orienting an intersection: at a point of the intersection of two
submanifolds, $`U` and $`W` are their tangent spaces and $`V` the ambient tangent space. For the
linearization of a gradient trajectory, $`U` and $`W` are the initial values of the solutions
decaying in backward and in forward time, and the determinant line of the trajectory operator is
$`\det (U \sqcap W) \otimes (\det (V / (U \sqcup W)))^*`.

## Main definitions

* {forward}`Submodule.detLineInfSupEquiv`: the isomorphism
  $`\det U \otimes \det W \otimes (\det V)^* \simeq \det (U \sqcap W) \otimes (\det (V / (U \sqcup W)))^*`.
* {forward}`Submodule.detLineInfEquivOfSupEqTop`: for transverse subspaces, the isomorphism
  $`\det (U \sqcap W) \otimes \det V \simeq \det U \otimes \det W`.

## Main results

* {forward}`Submodule.coe_detLineProdEquiv_detLineInfEquivOfSupEqTop_tmul`: the value of the
  transverse isomorphism on exterior products.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (determinant lines of exact sequences).
-/

public section

noncomputable section

open Module TensorProduct TauCeti

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (U W : Submodule K V)

/-- *The determinant lines of two subspaces.* For subspaces {lean}`U` and {lean}`W` of a
finite-dimensional vector space {lean}`V`, the exact sequence
$`0 \to U \sqcap W \to U \times W \to V \to V / (U \sqcup W) \to 0` of {name}`Submodule.infToProd`,
{name}`Submodule.prodSub` and the quotient map identifies
$`\det U \otimes \det W \otimes (\det V)^*` with
$`\det (U \sqcap W) \otimes (\det (V / (U \sqcup W)))^*`. This is the product isomorphism
{name}`TauCeti.detLineProdEquiv` followed by the four-term isomorphism
{name}`TauCeti.detLineFourTermEquiv` of that sequence. -/
def detLineInfSupEquiv :
    (detLine K U ⊗[K] detLine K W) ⊗[K] Dual K (detLine K V) ≃ₗ[K]
      detLine K ↥(U ⊓ W) ⊗[K] Dual K (detLine K (V ⧸ (U ⊔ W))) :=
  LinearEquiv.rTensor _ (detLineProdEquiv K U W) ≪≫ₗ
    detLineFourTermEquiv (infToProd_injective U W) (exact_infToProd_prodSub U W)
      (exact_prodSub_mkQ U W) (U ⊔ W).mkQ_surjective

/-- {name}`Submodule.detLineInfSupEquiv` sends $`(a \otimes b) \otimes \varphi` to the four-term
isomorphism of the exact sequence of {lean}`U` and {lean}`W` applied to the product of {lean}`a` and
{lean}`b`, tensored with {lean}`φ`. -/
theorem detLineInfSupEquiv_tmul (a : detLine K U) (b : detLine K W)
    (φ : Dual K (detLine K V)) :
    detLineInfSupEquiv U W ((a ⊗ₜ b) ⊗ₜ φ) =
      detLineFourTermEquiv (infToProd_injective U W) (exact_infToProd_prodSub U W)
        (exact_prodSub_mkQ U W) (U ⊔ W).mkQ_surjective (detLineProdEquiv K U W (a ⊗ₜ b) ⊗ₜ φ) :=
  (rfl)

/-- *The determinant lines of two transverse subspaces.* For subspaces {lean}`U` and {lean}`W` of a
finite-dimensional vector space {lean}`V` with $`U \sqcup W = V`, the short exact sequence
$`0 \to U \sqcap W \to U \times W \to V \to 0` of {name}`Submodule.infToProd` and
{name}`Submodule.prodSub` identifies $`\det (U \sqcap W) \otimes \det V` with $`\det (U \times W)`,
which is $`\det U \otimes \det W` by {name}`TauCeti.detLineProdEquiv`. -/
def detLineInfEquivOfSupEqTop (h : U ⊔ W = ⊤) :
    detLine K ↥(U ⊓ W) ⊗[K] detLine K V ≃ₗ[K] detLine K U ⊗[K] detLine K W :=
  detLineShortExactEquiv (infToProd_injective U W) (exact_infToProd_prodSub U W)
      (prodSub_surjective_of_sup_eq_top U W h) ≪≫ₗ
    (detLineProdEquiv K U W).symm

/-- *The value of {name}`Submodule.detLineInfEquivOfSupEqTop` on exterior products.* For vectors
$`x_1, \ldots, x_a` of $`U \sqcap W` and pairs $`v_1, \ldots, v_c` of $`U \times W`, the product
$`\det U \otimes \det W \simeq \det (U \times W)` of the image of
$`(x_1 \land \cdots \land x_a) \otimes ((v_{1,1} - v_{1,2}) \land \cdots \land (v_{c,1} - v_{c,2}))`
is $`(x_1, x_1) \land \cdots \land (x_a, x_a) \land v_1 \land \cdots \land v_c`, as an element of
the exterior algebra of $`U \times W`. -/
theorem coe_detLineProdEquiv_detLineInfEquivOfSupEqTop_tmul (h : U ⊔ W = ⊤)
    (x : Fin (finrank K ↥(U ⊓ W)) → ↥(U ⊓ W)) (v : Fin (finrank K V) → ↥U × ↥W) :
    (detLineProdEquiv K U W (detLineInfEquivOfSupEqTop U W h
        (exteriorPower.ιMulti K _ x ⊗ₜ exteriorPower.ιMulti K _ (prodSub U W ∘ v))) :
        ExteriorAlgebra K (↥U × ↥W)) =
      ExteriorAlgebra.ιMulti K _ (Fin.append (infToProd U W ∘ x) v) := by
  rw [detLineInfEquivOfSupEqTop, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    coe_detLineShortExactEquiv_tmul]

end Submodule
