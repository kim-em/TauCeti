/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.IdelicSubtorus
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.ComplexConj
import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Idelic.Star.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The idelic reflex norm factors through the subtorus $`x \iota_E(x) \in \mathbb{G}_m`

Let $`\Phi` be a CM type on a CM field $`E` with complex conjugation $`\iota_E`, and
$`k \subseteq \mathbb{C}` a number field containing the reflex field. On ideles
$`a \in \mathbb{A}_k^x` the idelic reflex norm satisfies

$`N_{k,\Phi}(a) \cdot \iota_E(N_{k,\Phi}(a)) = N_{k/\mathbb{Q}}(a)`,

where $`\iota_E` acts on $`\mathbb{A}_E` through the action of $`\operatorname{Aut}(E/\mathbb{Q})`
on the adeles and the right side is the idele norm
$`N_{k/\mathbb{Q}}(a) \in \mathbb{A}_{\mathbb{Q}}^x` read in $`\mathbb{A}_E^x`. This is Milne's
identity (b) on ideles (_Complex Multiplication_, Remark 1.24(b), p.16): it combines
$`N_{k,\Phi}(a) \cdot N_{k,\iota\Phi}(a) = N_{k/\mathbb{Q}}(a)`
({name}`TauCeti.CMType.idelicReflexNorm_mul_idelicReflexNorm_star`) with
$`N_{k,\iota\Phi} = \iota_E \circ N_{k,\Phi}`
({name}`TauCeti.CMType.coe_idelicReflexNorm_star_apply`). Hence $`N_{k,\Phi}` takes values in the
idelic points {name}`TauCeti.GlobalNumberFields.ideleCMSubtorus` (at $`E`) of the subtorus
$`x \iota_E(x) \in \mathbb{G}_m` of $`\operatorname{Res}_{E/\mathbb{Q}} \mathbb{G}_m`.

## Main definitions

* {forward}`TauCeti.CMType.idelicReflexNormSubtorus` (for a CM type $`\Phi` whose reflex field lies
  in $`k`): the idelic reflex norm $`N_{k,\Phi}` with values
  in $`\operatorname{ideleCMSubtorus}(E)`.

## Main results

* {forward}`TauCeti.CMType.coe_idelicReflexNorm_mul_complexConj_idelicReflexNorm`:
  $`N_{k,\Phi}(a) \cdot \iota_E(N_{k,\Phi}(a)) = N_{k/\mathbb{Q}}(a)` on ideles.
* {forward}`TauCeti.CMType.idelicReflexNorm_mem_ideleCMSubtorus`: the idelic reflex norm takes
  values in the subtorus.
* {forward}`TauCeti.CMType.subtype_comp_idelicReflexNormSubtorus`: the factorization of
  $`N_{k,\Phi}` through the subtorus.

## References

* J. S. Milne, _Complex Multiplication_, Remark 1.24(b), p.16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti

namespace CMType

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {k : IntermediateField ℚ ℂ}
  [NumberField k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- *Milne's identity (b) on ideles.* For an idele $`a \in \mathbb{A}_k^x`,
$`N_{k,\Phi}(a) \cdot \iota_E(N_{k,\Phi}(a))` is the idele norm
$`N_{k/\mathbb{Q}}(a) \in \mathbb{A}_{\mathbb{Q}}^x`, extended to $`\mathbb{A}_E`. -/
theorem coe_idelicReflexNorm_mul_complexConj_idelicReflexNorm (Φ : CMType E)
    (hk : Φ.reflexField ≤ k) (a : IdeleGroup (𝓞 k) k) :
    (Φ.idelicReflexNorm hk a : AdeleRing (𝓞 E) E) *
        adeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ)
          (Φ.idelicReflexNorm hk a) =
      ideleExtension ℚ E (ideleNormMap ℚ k a) := by
  rw [← coe_idelicReflexNorm_star_apply, ← Units.val_mul,
    idelicReflexNorm_mul_idelicReflexNorm_star]

/-- *The idelic reflex norm lies in the subtorus $`x \iota_E(x) \in \mathbb{G}_m`.* For an idele
$`a \in \mathbb{A}_k^x`, $`N_{k,\Phi}(a)` lies in {lean}`ideleCMSubtorus E`. -/
theorem idelicReflexNorm_mem_ideleCMSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : IdeleGroup (𝓞 k) k) : Φ.idelicReflexNorm hk a ∈ ideleCMSubtorus E :=
  mem_ideleCMSubtorus.2
    ⟨ideleNormMap ℚ k a, coe_idelicReflexNorm_mul_complexConj_idelicReflexNorm Φ hk a⟩

/-- *The idelic reflex norm factors through the subtorus $`x \iota_E(x) \in \mathbb{G}_m`.* The
idelic reflex norm $`N_{k,\Phi} : \mathbb{A}_k^x \to \mathbb{A}_E^x` with values in the idelic
points {lean}`ideleCMSubtorus E` of the subtorus of
$`\operatorname{Res}_{E/\mathbb{Q}} \mathbb{G}_m`. -/
def idelicReflexNormSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    IdeleGroup (𝓞 k) k →* ideleCMSubtorus E :=
  (Φ.idelicReflexNorm hk).codRestrict _ (idelicReflexNorm_mem_ideleCMSubtorus Φ hk)

/-- The idelic reflex norm with values in the subtorus, followed by the inclusion into
$`\mathbb{A}_E^x`, is the idelic reflex norm $`N_{k,\Phi}`. -/
@[simp]
theorem coe_idelicReflexNormSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : IdeleGroup (𝓞 k) k) :
    (Φ.idelicReflexNormSubtorus hk a : IdeleGroup (𝓞 E) E) = Φ.idelicReflexNorm hk a :=
  (rfl)

/-- The idelic reflex norm with values in the subtorus, composed with the inclusion of the
subtorus, is {name}`TauCeti.CMType.idelicReflexNorm`. -/
@[simp]
theorem subtype_comp_idelicReflexNormSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (ideleCMSubtorus E).subtype.comp (Φ.idelicReflexNormSubtorus hk) = Φ.idelicReflexNorm hk :=
  (rfl)

end CMType

end TauCeti
