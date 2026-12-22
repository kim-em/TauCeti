/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommHopfAlgCat
import scripts.DocRoles

set_option doc.verso true

/-!
# Monoid actions on commutative Hopf algebras from categorical endomorphisms

For $`H`, an object of {name}`CommHopfAlgCat` over $`R` and $`\rho`, a monoid homomorphism from
$`\Theta` to {name}`CategoryTheory.End` of $`H`, multiplication in {name}`CategoryTheory.End` of
$`H` agrees with function composition ($`(f \cdot g)(h) = f(g(h))` rather than diagram order
$`f \gg g`), so $`\theta \cdot h` is the underlying ring map of $`\rho(\theta)` applied to $`h`
defines a left $`\Theta`-{name}`MulSemiringAction` on $`H` commuting with the base $`R`-action.
Declarations live in root {name}`CommHopfAlgCat` for dot notation on $`H`.

## Main declarations

* {forward}`CommHopfAlgCat.mulSemiringActionOfEnd`: the left $`\Theta`-{name}`MulSemiringAction` on
  $`H` from $`\rho`.
* {forward}`CommHopfAlgCat.smul_mulSemiringActionOfEnd` and
  {forward}`CommHopfAlgCat.smulCommClass_mulSemiringActionOfEnd`: evaluation and $`R`-linearity.
-/

public section

namespace CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R] (H : CommHopfAlgCat.{v} R)

/-- A monoid homomorphism {lean}`ρ : Θ →* CategoryTheory.End H` induces a left action of {lean}`Θ`
on {lean}`H` by ring endomorphisms ($`\theta \cdot h` is the underlying ring map of $`\rho(\theta)`
applied to $`h`), since multiplication in {lean}`CategoryTheory.End H` agrees with function
composition rather than categorical diagram order.
-/
@[instance_reducible]
def mulSemiringActionOfEnd {Θ : Type w} [Monoid Θ] (ρ : Θ →* CategoryTheory.End H) :
    MulSemiringAction Θ H where
  smul θ h := (ρ θ).asHom.hom h
  one_smul h := congrArg (fun e : CategoryTheory.End H ↦ e.asHom.hom h) (map_one ρ)
  mul_smul θ₁ θ₂ h := congrArg (fun e : CategoryTheory.End H ↦ e.asHom.hom h) (map_mul ρ θ₁ θ₂)
  smul_zero θ := map_zero (ρ θ).asHom.hom
  smul_add θ := map_add (ρ θ).asHom.hom
  smul_one θ := map_one (ρ θ).asHom.hom
  smul_mul θ := map_mul (ρ θ).asHom.hom

/-- Under {lean}`H.mulSemiringActionOfEnd ρ`, $`\theta \cdot h` is {lean}`(ρ θ).asHom.hom h`. -/
@[simp]
theorem smul_mulSemiringActionOfEnd {Θ : Type w} [Monoid Θ] (ρ : Θ →* CategoryTheory.End H)
    (θ : Θ) (h : H) : letI := H.mulSemiringActionOfEnd ρ; θ • h = (ρ θ).asHom.hom h :=
  (rfl)

/-- The {lean}`Θ`-action {lean}`H.mulSemiringActionOfEnd ρ` commutes with the base {lean}`R`-action
on {lean}`H`. -/
theorem smulCommClass_mulSemiringActionOfEnd {Θ : Type w} [Monoid Θ]
    (ρ : Θ →* CategoryTheory.End H) :
    letI := H.mulSemiringActionOfEnd ρ; SMulCommClass Θ R H := by
  let _ := H.mulSemiringActionOfEnd ρ
  exact ⟨fun θ r h ↦ (ρ θ).asHom.hom.toAlgHom.map_smul_of_tower r h⟩

end CommHopfAlgCat
