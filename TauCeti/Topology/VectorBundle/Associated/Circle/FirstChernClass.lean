/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Circle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
import TauCeti.Topology.VectorBundle.Associated.Equiv
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern classes of the inverse and the tensor product of circle bundles

A principal $`U(1)`-bundle $`P` has the Hermitian line $`P \times_{U(1)} \mathbb{C}`
({name}`TauCeti.AssociatedBundle` of {name}`Circle`, $`P` and $`\mathbb{C}`), and its first Chern
class is that of this line. The inverse $`P^{-1}` ({name}`TauCeti.PrincipalBundle.Inverse`) and
the tensor product $`P \otimes Q`
({name}`TauCeti.PrincipalBundle.Tensor`) of principal $`U(1)`-bundles have as lines the conjugate
line and the tensor product of the lines ({name}`TauCeti.PrincipalBundle.inverseLineEquiv`,
{name}`TauCeti.PrincipalBundle.tensorLineEquiv`). This file computes their first Chern classes:

$`c_1(P^{-1}) = -c_1(P)`,  $`c_1(P \otimes Q) = c_1(P) + c_1(Q)`

({forward}`TauCeti.PrincipalBundle.lineFirstChernClass_inverse`,
{forward}`TauCeti.PrincipalBundle.lineFirstChernClass_tensor`). The first holds because the Euler
class of a conjugate line is the negative of that of the line
({name}`TauCeti.complexEulerClass_eq_neg_of_finrank_eq_one_of_conjugateFiberwise`); the second by
the additivity of the first Chern class of a tensor product of lines over an arbitrary base
({name}`TauCeti.firstChernClass_tensorProduct_eq_add`). So, on the isomorphism classes of principal
$`U(1)`-bundles, the first Chern class is a homomorphism to $`H^2(B; \mathbb{Z})`. For instance, for
the canonical circle bundle $`K` of an almost Hermitian four-manifold
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.ChargeConjugation")}`TauCeti.OrthonormalFrameBundle.canonicalBundle`)
and a principal $`U(1)`-bundle $`E`, the twisting bundle $`K \otimes E^{-1}` of the charge
conjugation isomorphism
$`\operatorname{conj}(s_{\omega} \otimes E) \simeq s_{\omega} \otimes (K \otimes E^{-1})`
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.ChargeConjugation")}`TauCeti.OrthonormalFrameBundle.chargeConjTwistEquivTwistCanonicalBundle`)
has first Chern class $`c_1(K) - c_1(E)`. The first Chern class depends only on the equivalence
class of the principal $`U(1)`-bundle
({forward}`TauCeti.PrincipalBundle.Equiv.lineFirstChernClass_eq`).

## Main results

* {forward}`TauCeti.PrincipalBundle.lineFirstChernClass_inverse`: $`c_1(P^{-1}) = -c_1(P)`.
* {forward}`TauCeti.PrincipalBundle.lineFirstChernClass_tensor`:
  $`c_1(P \otimes Q) = c_1(P) + c_1(Q)`.
* {forward}`TauCeti.PrincipalBundle.Equiv.lineFirstChernClass_eq`: equivalent principal
  $`U(1)`-bundles have equal first Chern classes.

## References

* D. Husemoller, _Fibre Bundles_, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 17, §3.
-/

public section

open Bundle Module
open scoped TensorProduct TauCeti.ModuleTopology

namespace TauCeti.PrincipalBundle

variable {B : Type} [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]
  (Q : B → Type) [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]

/-- *The first Chern class of the inverse circle bundle* is the negative: the line of
$`P^{-1} = P \times_{z \mapsto z^{-1}} U(1)` is the conjugate of the line of {lean}`P`, so
$`c_1(P^{-1}) = -c_1(P)`.
-/
@[simp]
theorem lineFirstChernClass_inverse :
    lineFirstChernClass ℂ (AssociatedBundle Circle (Inverse Circle P) ℂ) (finrank_self ℂ) =
      -lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) := by
  rw [lineFirstChernClass_def, lineFirstChernClass_def,
    complexEulerClass_eq_neg_of_finrank_eq_one_of_conjugateFiberwise (finrank_self ℂ)
      (finrank_self ℂ) (continuous_inverseLineEquiv P), neg_neg]

/-- *The first Chern class of a tensor product of circle bundles* is the sum: the line of
$`P \otimes Q` is the tensor product of the lines of {lean}`P` and {lean}`Q`, so
$`c_1(P \otimes Q) = c_1(P) + c_1(Q)`. -/
@[simp]
theorem lineFirstChernClass_tensor :
    lineFirstChernClass ℂ (AssociatedBundle Circle (Tensor Circle P Q) ℂ) (finrank_self ℂ) =
      lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) +
        lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  rw [← firstChernClass_eq_lineFirstChernClass, ← firstChernClass_eq_lineFirstChernClass,
    ← firstChernClass_eq_lineFirstChernClass,
    firstChernClass_eq_of_fiberwise (continuous_tensorLineEquiv P Q)]
  exact firstChernClass_tensorProduct_eq_add (finrank_self ℂ) (finrank_self ℂ)

variable {P Q} in
/-- *Equivalent principal $`U(1)`-bundles have equal first Chern classes*: an equivalence
$`\psi : P \simeq Q` induces the isomorphism $`[p, w] \mapsto [\psi p, w]` of their lines,
continuous on total spaces. -/
theorem Equiv.lineFirstChernClass_eq (ψ : Equiv Circle P Q) :
    lineFirstChernClass ℂ (AssociatedBundle Circle P ℂ) (finrank_self ℂ) =
      lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  rw [lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_of_fiberwise (finrank_self ℂ) (finrank_self ℂ)
    (ψ.continuous_associatedContinuousLinearEquiv (𝕜 := ℂ) (F := ℂ))

end TauCeti.PrincipalBundle
