/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.Additive
public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Spinor
import scripts.DocRoles

set_option doc.verso true

/-!
# The first Chern class of a twisted $`\mathrm{Spin}^c` structure

Let $`s` be a $`\mathrm{Spin}^c` structure with determinant line $`L`, and let $`Q` be a principal
$`U(1)`-bundle over the same base, with Hermitian line $`E = Q \times_{U(1)} \mathbb{C}` and first
Chern class $`e = c_1(E)`. The twist of $`s` by $`Q` ({name}`TauCeti.SpinCStructure.twist`) has
determinant line $`L \otimes E \otimes E`
({name}`TauCeti.SpinCStructure.determinantLineTwistEquiv`), and the first Chern class is additive on
tensor products of lines ({name}`TauCeti.firstChernClass_tensorProduct_eq_add`), so

$`c_1(\operatorname{twist}(s, Q)) = c_1(s) + 2 e`

({forward}`TauCeti.SpinCStructure.firstChernClass_twist`). The twist by $`E` changes the class of
the determinant line by $`2 e`, not by $`e`: the central circle of $`\mathrm{Spin}^c(n)` acts with
weight two on the determinant line. For the canonical structure $`s_{\omega}` of an almost complex
four-manifold, with $`c_1(s_{\omega}) = -\kappa`, this is the label $`l = -\kappa + 2 e` of
$`s_{\omega} \otimes E`
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.Twist")}`TauCeti.OrthonormalFrameBundle.firstChernClass_twist_canonicalSpinCStructure`).

## Main results

* {forward}`TauCeti.SpinCStructure.firstChernClass_twist`:
  $`c_1(\operatorname{twist}(s, Q)) = c_1(s) + 2 c_1(E)`.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
* C. Okonek and A. Teleman, _Seiberg–Witten invariants and the Van de Ven conjecture_, 1995, §5.
-/

public section

open Bundle Module
open scoped TensorProduct TauCeti.ModuleTopology

namespace TauCeti

namespace SpinCStructure

variable {X : Type} [TopologicalSpace X] {F : Type*} {V : X → Type}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V]
  [VectorBundle ℝ F V]
  (Q : X → Type) [TopologicalSpace (TotalSpace Circle Q)] [∀ x, TopologicalSpace (Q x)]
  [FiberBundle Circle Q] [∀ x, MulAction Circleᵐᵒᵖ (Q x)] [PrincipalBundle Circle Q]
  {n : ℕ} [NeZero n]

/-- *The first Chern class of a twisted $`\mathrm{Spin}^c` structure*: twisting {lean}`s` by a
principal $`U(1)`-bundle {lean}`Q` with Hermitian line $`E` tensors its determinant line with
$`E \otimes E`, so $`c_1(\operatorname{twist}(s, Q)) = c_1(s) + 2 c_1(E)`. -/
@[simp]
theorem firstChernClass_twist (s : SpinCStructure F V n) :
    (s.twist Q).firstChernClass =
      s.firstChernClass +
        2 • lineFirstChernClass ℂ (AssociatedBundle Circle Q ℂ) (finrank_self ℂ) := by
  have hL := DeterminantModel.finrank_eq_one n
  have hE : finrank ℂ (ProjectiveTensor ℂ ℂ ℂ) = 1 := by
    rw [(ProjectiveTensor.linearEquiv ℂ ℂ ℂ).finrank_eq, finrank_tensorProduct, finrank_self]
  rw [firstChernClass_def, firstChernClass_def, ← firstChernClass_eq_lineFirstChernClass hL,
    ← firstChernClass_eq_lineFirstChernClass hL, ← firstChernClass_eq_lineFirstChernClass,
    firstChernClass_eq_of_fiberwise (continuous_determinantLineTwistEquiv Q s),
    firstChernClass_tensorProduct_eq_add hL hE, firstChernClass_tensorProduct_eq_add
      (finrank_self ℂ) (finrank_self ℂ), two_smul]

end SpinCStructure

end TauCeti
