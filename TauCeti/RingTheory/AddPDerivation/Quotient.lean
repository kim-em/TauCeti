/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Quotients of additive $`p`-derivations

If an additive $`p`-derivation $`\delta` on a commutative ring $`R` maps an ideal $`I` into itself,
then it descends to an additive $`p`-derivation $`\operatorname{quotient}(\delta, I, hI)` on
$`R / I`, compatible with the quotient map. The $`\delta`-structure on the quotient of a
$`\delta`-ring by a $`\delta`-stable ideal
({name (scope := "TauCeti.RingTheory.DeltaRing.Quotient")}`TauCeti.DeltaRing.quotient`) is built on
it.

## Main definitions

* {forward}`TauCeti.AddPDerivation.quotient`: the additive $`p`-derivation induced on $`R / I` when
  $`\delta` maps the ideal $`I` into itself.
-/

public section

namespace TauCeti

namespace AddPDerivation

open DeltaRing

variable {p : ℕ} {R : Type*} [CommRing R]

section Quotient

variable (δ : AddPDerivation p R) {I : Ideal R}

/-- {name}`Quotient.lift` computes on {lean}`Ideal.Quotient.mk I a`: the latter is by definition the
class of {lean}`a` for the setoid {lean}`Submodule.quotientRel I`, on which {name}`Quotient.lift`
reduces. -/
private theorem lift_mk {β : Sort*} (f : R → β)
    (hf : ∀ a b, (Submodule.quotientRel I).r a b → f a = f b) (a : R) :
    Quotient.lift (s := Submodule.quotientRel I) f hf (Ideal.Quotient.mk I a) = f a :=
  (rfl)

variable (I) in
/-- The additive {lean}`p`-derivation induced on $`R / I` by an additive {lean}`p`-derivation
{lean}`δ` with $`\delta I \subseteq I`. It is the only one making the quotient map compatible with
{lean}`δ`, since that map is surjective. -/
def quotient (hI : ∀ x ∈ I, δ x ∈ I) : AddPDerivation p (R ⧸ I) where
  toFun := Quotient.lift (s := Submodule.quotientRel I) (fun a ↦ Ideal.Quotient.mk I (δ a))
    fun a b h ↦ Ideal.Quotient.eq.mpr <|
      δ.map_sub_map_mem hI <| (Submodule.quotientRel_def I).mp h
  map_add' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, lift_mk, lift_mk, lift_mk, δ.map_add, map_add, map_add,
      map_addCorrection]
  map_one_eq_zero' := by
    rw [← map_one (Ideal.Quotient.mk I), lift_mk, δ.map_one_eq_zero, map_zero]

/-- The induced additive {lean}`p`-derivation on $`R / I` sends the class of {lean}`x` to the class
of {lean}`δ x`. -/
@[simp]
theorem quotient_mk (hI : ∀ x ∈ I, δ x ∈ I) (x : R) :
    δ.quotient I hI (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (δ x) :=
  lift_mk _ (fun _ _ h ↦ Ideal.Quotient.eq.mpr <|
    δ.map_sub_map_mem hI <| (Submodule.quotientRel_def I).mp h) x

end Quotient

end AddPDerivation

end TauCeti
