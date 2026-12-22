/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import Mathlib.Algebra.Lie.Weights.Linear
import TauCeti.Algebra.Lie.Weights.SelfAdjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricted root spaces as weight spaces

Let $`\mathfrak{a}` be a Lie subalgebra of a Lie algebra $`L`, acting on $`L` by
{name}`LieAlgebra.ad`. For a linear functional $`\lambda` on $`\mathfrak{a}`, the restricted root
space
$`\mathfrak{g}_{\lambda} = \{x \mid [H, x] = \lambda(H) x \text{ for all } H \in \mathfrak{a}\}` is
Mathlib's weight space $`\operatorname{weightSpace}(L, \lambda)` of this action. When $`L` carries a
Cartan involution $`\theta` and $`\mathfrak{a}` lies in the $`-1`-eigenspace $`\mathfrak{p}` of
$`\theta`, $`\mathfrak{a}` is abelian, and every $`\operatorname{ad}(H)`, $`H \in \mathfrak{a}`, is
self-adjoint for the inner product $`B_{\theta}`, so it is semisimple and the generalized weight
spaces $`\operatorname{genWeightSpace}(L, \lambda)` are the weight spaces. Hence
$`\mathfrak{g}_{\lambda}` is the generalized weight space of $`\lambda`, and the restricted roots
$`\Sigma` are the nonzero weights {name}`LieModule.Weight` of $`\mathfrak{a}` on $`L`. These apply
to a maximal abelian subspace $`\mathfrak{a}` of $`\mathfrak{p}`
({name}`LieEquiv.IsMaximalAbelianInP`) through $`\operatorname{lieSpan}(K, L, \mathfrak{a})`, whose
carrier is $`\mathfrak{a}` ({name}`LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero`) and
which is abelian ({name}`LieSubalgebra.isLieAbelian_lieSpan_iff`).

## Main definitions

* {forward}`LieEquiv.IsCartanInvolution.restrictedRootsEquivWeight`: for
  $`\mathfrak{a} \subseteq \mathfrak{p}`, the restricted roots are the nonzero weights of
  $`\mathfrak{a}` acting on $`L`.

## Main results

* {forward}`LieSubalgebra.toSubmodule_weightSpace_eq_restrictedRootSpace`: $`\mathfrak{g}_{\lambda}`
  is a weight space.
* {forward}`LieEquiv.IsCartanInvolution.genWeightSpace_eq_weightSpace`: for
  $`\mathfrak{a} \subseteq \mathfrak{p}`, generalized weight spaces are weight spaces.
* {forward}`LieEquiv.IsCartanInvolution.toSubmodule_genWeightSpace_eq_restrictedRootSpace`: for
  $`\mathfrak{a} \subseteq \mathfrak{p}`, $`\mathfrak{g}_{\lambda}` is a generalized weight space.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §4.
-/

public section

open LieAlgebra LieModule Module

/-! ### Restricted root spaces are weight spaces -/

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- *The restricted root space $`\mathfrak{g}_{\lambda}` of a Lie subalgebra {lean}`𝔞` is the weight
space of $`\lambda`* for the action of {lean}`𝔞` on {lean}`L` by {name}`ad`. -/
theorem toSubmodule_weightSpace_eq_restrictedRootSpace (𝔞 : LieSubalgebra R L)
    (μ : Dual R 𝔞.toSubmodule) :
    (weightSpace L fun H : 𝔞 ↦ μ ⟨H, H.property⟩).toSubmodule =
      𝔞.toSubmodule.restrictedRootSpace μ := by
  ext x
  simp only [LieSubmodule.mem_toSubmodule, mem_weightSpace, Submodule.mem_restrictedRootSpace,
    LieSubalgebra.coe_bracket_of_module]
  exact ⟨fun h H ↦ h ⟨H, H.property⟩, fun h H ↦ h ⟨H, H.property⟩⟩

end LieSubalgebra

/-! ### The case of a Cartan involution -/

namespace LieEquiv.IsCartanInvolution

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L} (hθ : θ.IsCartanInvolution)
  {𝔞 : LieSubalgebra K L} (h𝔞 : 𝔞.toSubmodule ≤ θ.cartanP)

include hθ h𝔞

omit [LinearOrder K] [IsStrictOrderedRing K] hθ in
/-- For $`\mathfrak{a} \subseteq \mathfrak{p}` and a Cartan involution {lean}`θ`, every
{forward_lean}`ad H`, $`H \in \mathfrak{a}`, is self-adjoint for the twisted Killing form
$`B_{\theta}`. -/
private theorem isSelfAdjoint_toEnd (H : 𝔞) :
    θ.twistedKillingForm.IsSelfAdjoint (toEnd K 𝔞 L H) :=
  (LinearMap.mem_selfAdjointSubmodule _).mp
    (ad_mem_selfAdjointSubmodule_twistedKillingForm (h𝔞 H.property))

omit [IsStrictOrderedRing K] in
/-- *Generalized weight spaces of $`\mathfrak{a} \subseteq \mathfrak{p}` are weight spaces.* For a
Cartan involution {lean}`θ` and a Lie subalgebra {lean}`𝔞` of $`\mathfrak{p}`, the operators
{forward_lean}`ad H`, $`H \in \mathfrak{a}`, are self-adjoint for the inner product $`B_{\theta}`,
so the generalized weight spaces of {lean}`𝔞` acting on {lean}`L` are its weight spaces. -/
theorem genWeightSpace_eq_weightSpace [LieRing.IsNilpotent 𝔞] (χ : 𝔞 → K) :
    genWeightSpace L χ = weightSpace L χ :=
  TauCeti.genWeightSpace_eq_weightSpace_of_isSelfAdjoint
    hθ.posDef_twistedKillingForm.anisotropic (isSelfAdjoint_toEnd h𝔞) χ

omit [IsStrictOrderedRing K] in
/-- *The restricted root space $`\mathfrak{g}_{\lambda}` is the generalized weight space of
$`\lambda`* for a Lie subalgebra {lean}`𝔞` of $`\mathfrak{p}` acting on {lean}`L` by {name}`ad`. -/
theorem toSubmodule_genWeightSpace_eq_restrictedRootSpace [LieRing.IsNilpotent 𝔞]
    (μ : Dual K 𝔞.toSubmodule) :
    (genWeightSpace L fun H : 𝔞 ↦ μ ⟨H, H.property⟩).toSubmodule =
      𝔞.toSubmodule.restrictedRootSpace μ := by
  rw [genWeightSpace_eq_weightSpace hθ h𝔞, 𝔞.toSubmodule_weightSpace_eq_restrictedRootSpace]

/-- The weight of {lean}`𝔞` on {lean}`L` given by a restricted root. -/
private def weightOfRestrictedRoot [LieRing.IsNilpotent 𝔞] (μ : 𝔞.toSubmodule.restrictedRoots) :
    Weight K 𝔞 L where
  toFun H := μ.val ⟨H, H.property⟩
  genWeightSpace_ne_bot' := by
    rw [ne_eq, ← LieSubmodule.toSubmodule_eq_bot,
      toSubmodule_genWeightSpace_eq_restrictedRootSpace hθ h𝔞]
    exact (Submodule.mem_restrictedRoots.mp μ.property).2

/-- A nonzero weight of {lean}`𝔞` on {lean}`L` is linear and so a restricted root. -/
private def restrictedRootOfWeight [LieRing.IsNilpotent 𝔞]
    (α : {α : Weight K 𝔞 L // α.IsNonZero}) : 𝔞.toSubmodule.restrictedRoots :=
  have := isLieAbelian_of_le_cartanP (IsUnit.mk0 _ two_ne_zero) h𝔞
  ⟨α.val.toLinear, Submodule.mem_restrictedRoots.mpr
    ⟨Weight.coe_toLinear_ne_zero_iff.mpr α.property, by
      have h := α.val.genWeightSpace_ne_bot
      rw [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at h
      rwa [← toSubmodule_genWeightSpace_eq_restrictedRootSpace hθ h𝔞]⟩⟩

/-- *The restricted roots are the nonzero weights.* For a Cartan involution {lean}`θ` and a Lie
subalgebra {lean}`𝔞` of $`\mathfrak{p}`, a restricted root $`\lambda \in \Sigma` is the nonzero
weight $`H \mapsto \lambda(H)` of {lean}`𝔞` acting on {lean}`L` by {name}`ad`, and every nonzero
weight arises in this way. -/
noncomputable def restrictedRootsEquivWeight [LieRing.IsNilpotent 𝔞] :
    𝔞.toSubmodule.restrictedRoots ≃ {α : Weight K 𝔞 L // α.IsNonZero} where
  toFun μ := ⟨weightOfRestrictedRoot hθ h𝔞 μ, fun h ↦
    have := isLieAbelian_of_le_cartanP (IsUnit.mk0 _ two_ne_zero) h𝔞
    (Submodule.mem_restrictedRoots.mp μ.property).1 (Weight.coe_toLinear_eq_zero_iff.mpr h)⟩
  invFun α := restrictedRootOfWeight hθ h𝔞 α
  left_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (Weight.ext fun _ ↦ rfl)

/-- The weight attached to a restricted root $`\lambda` is $`H \mapsto \lambda(H)`. -/
@[simp]
theorem restrictedRootsEquivWeight_apply_apply [LieRing.IsNilpotent 𝔞]
    (μ : 𝔞.toSubmodule.restrictedRoots) (H : 𝔞) :
    (restrictedRootsEquivWeight hθ h𝔞 μ).val H = μ.val ⟨H, H.property⟩ :=
  (rfl)

/-- The restricted root attached to a nonzero weight {lean}`α` is $`H \mapsto \alpha(H)`. -/
@[simp]
theorem restrictedRootsEquivWeight_symm_apply_apply [LieRing.IsNilpotent 𝔞]
    (α : {α : Weight K 𝔞 L // α.IsNonZero}) (H : 𝔞.toSubmodule) :
    ((restrictedRootsEquivWeight hθ h𝔞).symm α).val H = α.val ⟨H, H.property⟩ :=
  (rfl)

end LieEquiv.IsCartanInvolution
