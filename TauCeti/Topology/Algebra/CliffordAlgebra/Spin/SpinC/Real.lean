/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.Real
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Euclidean
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactness of $`\operatorname{Spin}^c(n)` and its rotations of $`\mathbb{R}^n`

The group $`\operatorname{Spin}^c(n)` of the standard positive-definite form on $`\mathbb{R}^n`
({name}`CliffordAlgebra.realCliffordSpinCGroupZero`) is compact
({forward}`CliffordAlgebra.instCompactSpaceRealCliffordSpinCGroupZero`), as a quotient of the
compact group $`\operatorname{Spin}(n) \times U(1)`
({name}`CliffordAlgebra.spinCGroup.compactSpace_of_posDef_or_negDef`).

Its rotation homomorphism $`[s, z] \mapsto \pi(s)`
({name}`CliffordAlgebra.spinCGroup.toSpecialOrthogonal`) preserves the Euclidean norm of
$`\mathbb{R}^n` ({forward}`CliffordAlgebra.spinCGroup.norm_toLp_toSpecialOrthogonal_apply`), and
rotating a fixed vector is continuous in the group element
({forward}`CliffordAlgebra.spinCGroup.continuous_toSpecialOrthogonal_apply`). These are the norm and
continuity hypotheses of
{name (scope := "TauCeti.Topology.VectorBundle.OrthonormalFrame.Extension")}`TauCeti.OrthonormalFrameLift.extend`
for extensions of structure group to $`\operatorname{Spin}^c(n)`. Conversely every rotation of
$`\mathbb{R}^n` is the rotation of an element of $`\operatorname{Spin}^c(n)`
({forward}`CliffordAlgebra.spinCGroup.exists_toSpecialOrthogonal_eq_euclideanLinearEquivHom`).

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
-/

public section

namespace CliffordAlgebra

/-- $`\operatorname{Spin}^c(n)` is compact, as a quotient of $`\operatorname{Spin}(n) \times U(1)`.
-/
instance instCompactSpaceRealCliffordSpinCGroupZero (n : ℕ) [NeZero n] :
    CompactSpace (realCliffordSpinCGroupZero n) :=
  spinCGroup.compactSpace_of_posDef_or_negDef _ _ (.inl (TauCeti.posDef_realCliffordForm_zero n))

namespace spinCGroup

variable {n : ℕ} [NeZero n]

/-- The rotations of $`\operatorname{Spin}^c(n)` preserve the Euclidean norm of $`\mathbb{R}^n`. -/
theorem norm_toLp_toSpecialOrthogonal_apply (h : realCliffordSpinCGroupZero n) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 ((toSpecialOrthogonal (TauCeti.realCliffordForm n 0) _ h :
      (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) v)‖ = ‖WithLp.toLp 2 v‖ :=
  TauCeti.CliffordAlgebra.norm_toLp_specialOrthogonalGroup_realCliffordForm_apply n _ v

/-- Rotating a fixed vector of $`\mathbb{R}^n` by an element of $`\operatorname{Spin}^c(n)` is
continuous in the element. -/
@[fun_prop]
theorem continuous_toSpecialOrthogonal_apply (v : Fin n → ℝ) :
    Continuous fun h : realCliffordSpinCGroupZero n ↦
      (toSpecialOrthogonal (TauCeti.realCliffordForm n 0) _ h :
        (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) v :=
  (TauCeti.CliffordAlgebra.continuous_specialOrthogonalGroup_realCliffordForm_apply n v).comp
    (continuous_toSpecialOrthogonal_pi _ _)

/-- *Every rotation of $`\mathbb{R}^n` lifts to $`\operatorname{Spin}^c(n)`*: a special orthogonal
transformation {lean}`g` of {lean}`EuclideanSpace ℝ (Fin n)` is, on coordinate vectors, the rotation
of some element of $`\operatorname{Spin}^c(n)`.
-/
theorem exists_toSpecialOrthogonal_eq_euclideanLinearEquivHom
    {g : unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hg : g ∈ TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) :
    ∃ x : realCliffordSpinCGroupZero n,
      (toSpecialOrthogonal (TauCeti.realCliffordForm n 0) _ x : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) =
        TauCeti.euclideanLinearEquivHom ℝ (Fin n) g := by
  obtain ⟨s, hs⟩ :=
    TauCeti.CliffordAlgebra.realCliffordSpinToEuclideanSpecialOrthogonal_surjective n ⟨g, hg⟩
  refine ⟨mk _ _ (s, 1), LinearEquiv.ext fun v ↦ ?_⟩
  rw [toSpecialOrthogonal_mk, TauCeti.euclideanLinearEquivHom_apply, ← Subtype.coe_mk g hg, ← hs,
    TauCeti.CliffordAlgebra.realCliffordSpinToEuclideanSpecialOrthogonal_apply_apply,
    coe_spinToSpecialOrthogonal_apply]

end spinCGroup

end CliffordAlgebra
