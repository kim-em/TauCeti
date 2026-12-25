/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Star
import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The idelic reflex norms of a CM type and of its complementary type

Let $`\Phi` be a CM type on a number field $`E`, $`\iota\Phi` its complementary type, and
$`k \subseteq \mathbb{C}` a number field containing the reflex field $`E^* = (\iota\Phi)^*`. On
ideles $`a \in \mathbb{A}_k^x` the idelic reflex norms satisfy

$`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a) = N_{k/\mathbb{Q}}(a)`,

where $`N_{k/\mathbb{Q}} : \mathbb{A}_k^x \to \mathbb{A}_{\mathbb{Q}}^x` is the norm map of ideles
({name}`TauCeti.GlobalNumberFields.ideleNormMap`) and the right side is read in $`\mathbb{A}_E^x`
through $`\mathbb{A}_{\mathbb{Q}} \to \mathbb{A}_E`. This is the idelic form of Milne's identity (b)
(_Complex Multiplication_, Remark 1.24(b), p.16): on $`\mathbb{A}_{\mathbb{Q}}`-points it is
{name}`TauCeti.CMType.reflexNormBaseChange_mul_reflexNormBaseChange_star`, with the norm of
$`\mathbb{A}_{\mathbb{Q}} \otimes_{\mathbb{Q}} k` over $`\mathbb{A}_{\mathbb{Q}}`, and the base
change of adeles carries that norm to the norm map of adeles
({name}`TauCeti.GlobalNumberFields.adeleNorm_adeleBaseChangeAlgEquiv`).

## Main results

* {forward}`TauCeti.CMType.idelicReflexNorm_mul_idelicReflexNorm_star`:
  $`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a) = N_{k/\mathbb{Q}}(a)` on ideles.

## References

* J. S. Milne, _Complex Multiplication_, Remark 1.24(b), p.16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct AdeleExtension

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] {k : IntermediateField ℚ ℂ} [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- *The idelic reflex norms of {lean}`Φ` and $`\iota\Phi` multiply to the norm.* For an idele
$`a \in \mathbb{A}_k^x`, $`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a)` is the idele norm
$`N_{k/\mathbb{Q}}(a) \in \mathbb{A}_{\mathbb{Q}}^x`, extended to $`\mathbb{A}_E^x`. -/
theorem idelicReflexNorm_mul_idelicReflexNorm_star (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : IdeleGroup (𝓞 k) k) :
    Φ.idelicReflexNorm hk a * (star Φ).idelicReflexNorm (reflexField_star Φ ▸ hk) a =
      ideleExtension ℚ E (ideleNormMap ℚ k a) := by
  refine Units.ext ?_
  -- On `𝔸_ℚ`-points, `N_Φ · N_ιΦ` is `1 ⊗ N(b)` for the preimage `b ∈ k ⊗[ℚ] 𝔸_ℚ` of `a`.
  rw [Units.val_mul, coe_idelicReflexNorm_apply, coe_idelicReflexNorm_apply, ← map_mul,
    reflexNormBaseChange_mul_reflexNormBaseChange_star]
  -- The base change of adeles carries the norm of `b` to the adele norm of `a`.
  rw [← adeleNorm_adeleBaseChangeAlgEquiv]
  simp

end CMType

end TauCeti
