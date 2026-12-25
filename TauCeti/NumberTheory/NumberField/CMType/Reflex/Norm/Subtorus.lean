/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.Subtorus
public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Norm.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# The reflex norm factors through the subtorus $`x \iota_E(x) \in \mathbb{G}_m`

Let $`E` be a CM field with complex conjugation $`\iota_E`, and let {name}`TauCeti.cmSubtorusUnits`
of $`E` and $`R` be the $`R`-points of the subtorus $`x \iota_E(x) \in \mathbb{G}_m` of
$`\operatorname{Res}_{E/\mathbb{Q}} \mathbb{G}_m`, for a commutative $`\mathbb{Q}`-algebra $`R`. For
a CM type $`\Phi` on $`E` and a subfield $`k \subseteq \mathbb{C}` of finite degree containing the
reflex field, Milne's identity
$`N_{k,\Phi}(a) \cdot (\iota_E \otimes \operatorname{id})(N_{k,\Phi}(a)) = 1 \otimes \operatorname{Nm}_{R \otimes_{\mathbb{Q}} k / R}(a)`
({name}`TauCeti.CMType.reflexNormBaseChange_mul_complexConjBaseChange`) shows that the reflex norm
$`N_{k,\Phi} : (k \otimes_{\mathbb{Q}} R)^\times \to (E \otimes_{\mathbb{Q}} R)^\times` takes values
in this subgroup (Milne, *Complex Multiplication*, Remark 1.24(b), p.16).

## Main definitions

* {forward}`TauCeti.CMType.reflexNormSubtorus` applied to Φ, R and hk: the reflex norm $`N_{k,\Phi}`
  with values in $`\operatorname{cmSubtorusUnits}(E, R)`.

## Main results

* {forward}`TauCeti.CMType.reflexNormUnits_mem_cmSubtorusUnits`: the reflex norm takes values in the
  subtorus.
* {forward}`TauCeti.CMType.subtype_comp_reflexNormSubtorus`: the factorization of $`N_{k,\Phi}`
  through the subtorus.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]
variable {R : Type*} [CommRing R] [Algebra ℚ R]

namespace CMType

variable {k : IntermediateField ℚ ℂ} [FiniteDimensional ℚ k]

-- A number field is formally unramified over `ℚ`, so its reflex norm is defined.
attribute [local instance] Algebra.FormallyUnramified.of_isSeparable

/-- *The reflex norm lies in the subtorus $`x \iota_E(x) \in \mathbb{G}_m`.* For a unit {lean}`a` of
$`k \otimes_{\mathbb{Q}} R`, $`N_{k,\Phi}(a)` lies in {lean}`cmSubtorusUnits E R`. -/
theorem reflexNormUnits_mem_cmSubtorusUnits (Φ : CMType E) (hk : Φ.reflexField ≤ k)
    (a : (k ⊗[ℚ] R)ˣ) : Φ.reflexNormUnits hk R a ∈ cmSubtorusUnits E R :=
  mem_cmSubtorusUnits.2
    ⟨((a.isUnit.map (Algebra.TensorProduct.comm ℚ k R)).map (Algebra.norm R)).unit, by
      rw [IsUnit.unit_spec, coe_reflexNormUnits_apply]
      exact reflexNormBaseChange_mul_complexConjBaseChange Φ hk R a⟩

variable (R) in
/-- *The reflex norm factors through the subtorus $`x \iota_E(x) \in \mathbb{G}_m`.* The reflex norm
$`N_{k,\Phi} : (k \otimes_{\mathbb{Q}} R)^\times \to (E \otimes_{\mathbb{Q}} R)^\times` with values
in the {lean}`R`-points {lean}`cmSubtorusUnits E R` of the subtorus of
$`\operatorname{Res}_{E/\mathbb{Q}} \mathbb{G}_m`. -/
def reflexNormSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (k ⊗[ℚ] R)ˣ →* cmSubtorusUnits E R :=
  (Φ.reflexNormUnits hk R).codRestrict _ (reflexNormUnits_mem_cmSubtorusUnits Φ hk)

/-- The reflex norm with values in the subtorus, followed by the inclusion into
$`(E \otimes_{\mathbb{Q}} R)^\times`, is the reflex norm $`N_{k,\Phi}`. -/
@[simp]
theorem coe_reflexNormSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k) (a : (k ⊗[ℚ] R)ˣ) :
    (Φ.reflexNormSubtorus R hk a : (E ⊗[ℚ] R)ˣ) = Φ.reflexNormUnits hk R a :=
  (rfl)

/-- The reflex norm with values in the subtorus, composed with the inclusion of the subtorus,
is {name}`TauCeti.CMType.reflexNormUnits`. -/
@[simp]
theorem subtype_comp_reflexNormSubtorus (Φ : CMType E) (hk : Φ.reflexField ≤ k) :
    (cmSubtorusUnits E R).subtype.comp (Φ.reflexNormSubtorus R hk) = Φ.reflexNormUnits hk R :=
  (rfl)

end CMType

end TauCeti
