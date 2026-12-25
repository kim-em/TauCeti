/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois action on the pretilt of $`{\mathcal{O}_{\mathbb{C}}}_p`

This file lifts the Galois action of $`\operatorname{Gal}(\operatorname{PadicAlgCl}(p) / K)` on
$`{\mathcal{O}_{\mathbb{C}}}_p` ({name}`TauCeti.PadicComplexInt.galoisEquiv`) functorially to a
{name}`MulSemiringAction` on $`\operatorname{PreTilt}({\mathcal{O}_{\mathbb{C}}}_p, p)`
({forward}`TauCeti.PadicComplexInt.galoisPreTiltAction`).

## Main results

* {forward}`TauCeti.PadicComplexInt.galoisPreTiltAction`: the {name}`MulSemiringAction` of the
  group of $`K`-algebra automorphisms of $`\operatorname{PadicAlgCl}(p)` on
  $`\operatorname{PreTilt}({\mathcal{O}_{\mathbb{C}}}_p, p)`.
* {forward}`TauCeti.PadicComplexInt.galoisPreTiltAction_smul`: evaluates $`s \cdot x` as
  {name}`PreTilt.map` at the ring homomorphism underlying
  $`\operatorname{galoisEquiv}(s)`, applied to $`x`.
* {forward}`TauCeti.PadicComplexInt.galoisPreTiltAction_toRingHom`: identifies
  {name}`MulSemiringAction.toRingHom` with {name}`PreTilt.map` at the ring homomorphism
  underlying {name}`TauCeti.PadicComplexInt.galoisEquiv` of $`s`.
-/

public section

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- The Galois action of {lean}`Gal(PadicAlgCl p / K)` on {lean}`PreTilt 𝓞_ℂ_[p] p` via
{name}`PreTilt.map`. -/
@[instance_reducible]
noncomputable def galoisPreTiltAction :
    MulSemiringAction (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (PreTilt 𝓞_ℂ_[p] p) :=
  MulSemiringAction.compHom (PreTilt 𝓞_ℂ_[p] p)
    { toFun := fun s ↦ PreTilt.mapEquiv p (galoisEquiv s)
      map_one' := RingEquiv.ext fun x ↦ by
        simp [galoisEquiv_one]
      map_mul' := fun s t ↦ RingEquiv.ext fun x ↦ by
        simp [PreTilt.map_comp] }

section

attribute [local instance] galoisPreTiltAction

/-- The Galois action on {lean}`PreTilt 𝓞_ℂ_[p] p` acts by
{lean}`PreTilt.map p (galoisEquiv s).toRingHom`. -/
@[simp]
theorem galoisPreTiltAction_smul (s : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : PreTilt 𝓞_ℂ_[p] p) :
    s • x = PreTilt.map p (galoisEquiv s).toRingHom x := by
  simp [MulAction.compHom_smul_def, RingAut.smul_def]

/-- {name}`MulSemiringAction.toRingHom` for {name}`galoisPreTiltAction` is
{lean}`PreTilt.map p (galoisEquiv s).toRingHom`. -/
@[simp]
theorem galoisPreTiltAction_toRingHom (s : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (PreTilt 𝓞_ℂ_[p] p) s =
      PreTilt.map p (galoisEquiv s).toRingHom :=
  RingHom.ext fun x ↦ galoisPreTiltAction_smul s x

end

end TauCeti.PadicComplexInt
