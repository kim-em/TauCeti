/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Field
public import TauCeti.GroupTheory.Abelianization.TensorProduct
public import TauCeti.GroupTheory.Automorphism.FiniteConjugacyOrbit
public import TauCeti.RepresentationTheory.Transvection
import scripts.DocRoles

set_option doc.verso true

/-!
# Abelianization unipotent representations

For a group $`G` and a commutative ring $`k`, the abelianization map $`a : G \to k \otimes G^{ab}`,
$`\gamma \mapsto 1 \otimes [\gamma]` ({name}`TauCeti.abelianizationToTensor`), gives the
abelianization unipotent representation {forward}`TauCeti.abelianizationTransvectionLinearEquiv` of
$`k` and $`G`: the transvection representation {name}`MonoidHom.transvectionLinearEquiv` of $`k` and
$`a`, $`\gamma \mapsto ((v, t) \mapsto (v + t \cdot a \gamma, t))`, on
$`(k \otimes G^{ab}) \times k`.

Every automorphism $`\alpha` of $`G` is matched by the induced linear automorphism $`\beta` of
$`k \otimes G^{ab}` ({name}`TauCeti.abelianizationTensorAut`), with
$`a \circ \alpha = \beta \circ a`, so conjugation by $`\beta \times 1` carries the representation to
its twist by $`\alpha`. Hence the conjugacy class of the abelianization unipotent representation is
fixed by every automorphism of $`G`, and it has finite conjugacy orbit under every group of
automorphisms. When $`k \otimes G^{ab} \ne 0` it does not split, and if moreover $`k` is a field of
characteristic zero its image is infinite.

## Main definitions

* {forward}`TauCeti.abelianizationTransvectionLinearEquiv`: the abelianization unipotent
  representation.

## Main results

* {forward}`TauCeti.hasFiniteConjugacyOrbitUnder_abelianizationTransvectionLinearEquiv`: the class
  of the abelianization unipotent representation is fixed by all automorphisms, so its orbit is
  finite.
* {forward}`TauCeti.not_exists_abelianizationTransvectionLinearEquiv_fixed`: for
  $`k \otimes G^{ab} \ne 0` it does not split.
* {forward}`TauCeti.infinite_range_abelianizationTransvectionLinearEquiv`: for
  $`k \otimes G^{ab} \ne 0` and a field $`k` of characteristic zero its image is infinite.

## References

* A. Landesman and D. Litt, _Canonical representations of surface groups_, Annals of Mathematics
  199 (2024), Example 10.1.6(3) and Remark 10.2.7.
-/

public section

namespace TauCeti

open MonoidHom _root_.MulAction TensorProduct

section Abelianization

variable (k G : Type*) [CommRing k] [Group G]

/-- *The abelianization unipotent representation* $`U_G(\gamma)(v, t) = (v + t a(\gamma), t)` on
$`(k \otimes G^{ab}) \times k`, for the abelianization map $`a`. -/
noncomputable abbrev abelianizationTransvectionLinearEquiv :
    G →* (((k ⊗[ℤ] Additive (Group.Abelianization G)) × k) ≃ₗ[k]
      ((k ⊗[ℤ] Additive (Group.Abelianization G)) × k)) :=
  transvectionLinearEquiv k (abelianizationToTensor k G)

/-- *The conjugacy class of the abelianization unipotent representation is fixed by every
automorphism of {lean}`G`.* -/
theorem smul_conjugacyClass_abelianizationTransvectionLinearEquiv (α : MulAut G) :
    α • (abelianizationTransvectionLinearEquiv k G).conjugacyClass =
      (abelianizationTransvectionLinearEquiv k G).conjugacyClass := by
  rw [ConjugacyClass.smul_conjugacyClass, conjugacyClass_eq_iff]
  exact ⟨_, transvectionLinearEquiv_comp_eq_conj _ α.symm _
    fun γ ↦ (abelianizationTensorAut_toAdd_abelianizationToTensor k G α.symm γ).symm⟩

/-- The abelianization unipotent representation has finite conjugacy orbit under every group of
automorphisms. -/
theorem hasFiniteConjugacyOrbitUnder_abelianizationTransvectionLinearEquiv
    (H : Subgroup (MulAut G)) :
    HasFiniteConjugacyOrbitUnder H (abelianizationTransvectionLinearEquiv k G) := by
  have htop : stabilizer H (abelianizationTransvectionLinearEquiv k G).conjugacyClass = ⊤ :=
    eq_top_iff.2 fun φ _ ↦ mem_stabilizer_iff.2 <| by
      rw [Subgroup.smul_def]
      exact smul_conjugacyClass_abelianizationTransvectionLinearEquiv k G φ
  rw [hasFiniteConjugacyOrbitUnder_iff_finiteIndex, htop]
  infer_instance

/-- *The abelianization unipotent representation does not split* when $`k \otimes G^{ab} \ne 0`: no
vector $`(v_0, 1)` is fixed. -/
theorem not_exists_abelianizationTransvectionLinearEquiv_fixed
    [Nontrivial (k ⊗[ℤ] Additive (Group.Abelianization G))] :
    ¬∃ v₀, ∀ γ, abelianizationTransvectionLinearEquiv k G γ (v₀, 1) = (v₀, 1) := by
  rw [exists_transvectionLinearEquiv_fixed_iff]
  exact abelianizationToTensor_ne_one k G

end Abelianization

/-- *The abelianization unipotent representation has infinite image* when $`k \otimes G^{ab} \ne 0`
and {lean}`k` is a field of characteristic zero. -/
theorem infinite_range_abelianizationTransvectionLinearEquiv (k G : Type*) [Field k]
    [CharZero k] [Group G] [Nontrivial (k ⊗[ℤ] Additive (Group.Abelianization G))] :
    (Set.range (abelianizationTransvectionLinearEquiv k G)).Infinite :=
  have := HasUniqueDiv.of_isTorsionFree k (k ⊗[ℤ] Additive (Group.Abelianization G))
  infinite_range_transvectionLinearEquiv _ (abelianizationToTensor_ne_one k G)

end TauCeti
