/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ContinuousLift
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting the completed group algebra by a continuous character, and its involution

Let $`R` be a compact, Hausdorff, totally disconnected commutative ring, such as $`\mathbb{Z}_p` or
the ring of integers $`O` of a finite extension of $`\mathbb{Q}_p`, and let $`\Gamma` be a compact
group. A continuous character $`\kappa : \Gamma \to R^{\times}` defines the *twist*
$`\operatorname{Tw}_{\kappa}`, the unique continuous $`R`-algebra automorphism of the completed
group algebra $`R[[\Gamma]]` with

```
Tw_κ(γ) = κ(γ) γ.
```

It is the continuous lift ({name}`TauCeti.completedGroupAlgebra.continuousLift`) of the homomorphism
$`\gamma \mapsto \kappa(\gamma) \gamma`; reading $`R[[\Gamma]]` as the algebra of $`R`-valued
measures on $`\Gamma`, it multiplies a measure by the function $`\kappa`. The levelwise universal
property {name}`TauCeti.completedGroupAlgebra.lift` does not produce $`\operatorname{Tw}_{\kappa}`
unless $`\kappa` factors through a finite quotient of $`\Gamma`, which fails for instance for the
cyclotomic character. The twists compose like the characters,
$`\operatorname{Tw}_{\kappa} \circ \operatorname{Tw}_{\kappa'} = \operatorname{Tw}_{\kappa\kappa'}`
and $`\operatorname{Tw}_1 = \operatorname{id}`, so the inverse of $`\operatorname{Tw}_{\kappa}` is
$`\operatorname{Tw}_{\kappa^{-1}}`. The comparison $`x \mapsto x \otimes t_{\kappa}` between the
Iwasawa cohomology of $`T` and of its twist $`T(\kappa)` is
$`\operatorname{Tw}_{\kappa^{-1}}`-semilinear, which is how Iwasawa modules of twisted Galois
representations are compared.

For commutative $`\Gamma`, inversion $`\gamma \mapsto \gamma^{-1}` is a continuous automorphism and
induces the *involution* $`\iota` of $`R[[\Gamma]]`, with $`\iota(\gamma) = \gamma^{-1}` and
$`\iota \circ \iota = id`; it is the $`R`-algebra automorphism along which Iwasawa duality and the
Pontryagin duals of Iwasawa modules are twisted. Conjugating a twist by the involution inverts the
character: $`\iota \circ \operatorname{Tw}_{\kappa} \circ \iota = \operatorname{Tw}_{\kappa^{-1}}`.

## Main definitions

* {forward}`TauCeti.completedGroupAlgebra.charTwist` κ: the twist $`\operatorname{Tw}_{\kappa}`, an
  $`R`-algebra automorphism of $`R[[\Gamma]]`, by a continuous character
  $`\kappa : \Gamma \to R^{\times}`.
* {forward}`TauCeti.completedGroupAlgebra.involution` R: the involution $`\iota` of $`R[[\Gamma]]`
  for a commutative $`\Gamma`, an $`R`-algebra automorphism induced by inversion.

## Main results

* {forward}`TauCeti.completedGroupAlgebra.charTwist_of`,
  {forward}`TauCeti.completedGroupAlgebra.continuous_charTwist` and
  {forward}`TauCeti.completedGroupAlgebra.eq_charTwist`:
  $`\operatorname{Tw}_{\kappa}(\gamma) = \kappa(\gamma) \gamma`, $`\operatorname{Tw}_{\kappa}` is
  continuous, and it is the only continuous $`R`-algebra endomorphism with this property.
* {forward}`TauCeti.completedGroupAlgebra.charTwist_charTwist`,
  {forward}`TauCeti.completedGroupAlgebra.charTwist_one` and
  {forward}`TauCeti.completedGroupAlgebra.charTwist_symm`: the twists compose like the characters.
* {forward}`TauCeti.completedGroupAlgebra.involution_of`,
  {forward}`TauCeti.completedGroupAlgebra.involution_involution` and
  {forward}`TauCeti.completedGroupAlgebra.continuous_involution`: $`\iota(\gamma) = \gamma^{-1}`,
  and $`\iota` is a continuous involution.
* {forward}`TauCeti.completedGroupAlgebra.involution_charTwist_involution`:
  $`\iota \circ \operatorname{Tw}_{\kappa} \circ \iota = \operatorname{Tw}_{\kappa^{-1}}`.

## References

* J. Nekovář, _Selmer complexes_, Astérisque 310 (2006), §§8.4.1–8.4.2, for the twists
  $`\operatorname{Tw}_{\kappa}` and the involution $`\iota` of an Iwasawa algebra.
* K. Kato, _p-adic Hodge theory and values of zeta functions of modular forms_, Astérisque 295
  (2004), §15, and J. Johnson-Leung, G. Kings, *On the equivariant and the non-equivariant main
  conjecture for imaginary quadratic fields*, J. reine angew. Math. 653 (2011), Lemma 4.7, for
  twisting Iwasawa cohomology by characters.
-/

public section

namespace TauCeti

namespace completedGroupAlgebra

universe u v

section CharTwist

variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [TotallyDisconnectedSpace R]
  {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [CompactSpace Γ]

/-- The group elements scaled by a character, $`\gamma \mapsto \kappa(\gamma) \gamma`, as a
homomorphism into the completed group algebra. -/
private noncomputable def twistedOf (κ : Γ →ₜ* Rˣ) : Γ →* completedGroupAlgebra R Γ where
  toFun γ := (κ γ : R) • of R Γ γ
  map_one' := by rw [map_one, map_one, Units.val_one, one_smul]
  map_mul' γ δ := by simp only [map_mul, Units.val_mul, smul_mul_smul_comm]

omit [IsTopologicalRing R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
  [SeparatelyContinuousMul Γ] [CompactSpace Γ] in
private theorem twistedOf_apply (κ : Γ →ₜ* Rˣ) (γ : Γ) :
    twistedOf κ γ = (κ γ : R) • of R Γ γ :=
  (rfl)

omit [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] [CompactSpace Γ] in
private theorem continuous_twistedOf (κ : Γ →ₜ* Rˣ) : Continuous (twistedOf κ) :=
  (Units.continuous_val.comp κ.continuous).smul (continuous_of R Γ)

/-- The twist by {lean}`κ` as an algebra endomorphism: the continuous lift of
$`\gamma \mapsto \kappa(\gamma) \gamma`. -/
private noncomputable def charTwistAlgHom (κ : Γ →ₜ* Rˣ) :
    completedGroupAlgebra R Γ →ₐ[R] completedGroupAlgebra R Γ :=
  continuousLift (isCompactModule R Γ) (twistedOf κ) (continuous_twistedOf κ)

private theorem charTwistAlgHom_of (κ : Γ →ₜ* Rˣ) (γ : Γ) :
    charTwistAlgHom κ (of R Γ γ) = (κ γ : R) • of R Γ γ := by
  rw [charTwistAlgHom, continuousLift_of, twistedOf_apply]

private theorem continuous_charTwistAlgHom (κ : Γ →ₜ* Rˣ) : Continuous (charTwistAlgHom κ) :=
  continuous_continuousLift _ _ _

/-- Twisting by {lean}`κ'` and then by {lean}`κ` is twisting by $`\kappa \cdot \kappa'`: both are
continuous and agree on the group elements. -/
private theorem charTwistAlgHom_comp (κ κ' : Γ →ₜ* Rˣ) :
    (charTwistAlgHom κ).comp (charTwistAlgHom κ') = charTwistAlgHom (κ * κ') :=
  eq_continuousLift _ _ _ ((continuous_charTwistAlgHom κ).comp (continuous_charTwistAlgHom κ'))
    fun γ ↦ by simp [charTwistAlgHom_of, twistedOf_apply, smul_smul, mul_comm]

/-- Twisting by the trivial character is the identity. -/
private theorem charTwistAlgHom_one :
    charTwistAlgHom (1 : Γ →ₜ* Rˣ) = AlgHom.id R (completedGroupAlgebra R Γ) :=
  (eq_continuousLift _ _ _ continuous_id fun γ ↦ by simp [twistedOf_apply]).symm

/-- *The twist by a continuous character.* For a continuous character {lean}`κ : Γ →ₜ* Rˣ`, the
{lean}`R`-algebra automorphism $`\operatorname{Tw}_{\kappa}` of the completed group algebra sending
each group element $`\gamma` to $`\kappa(\gamma) \gamma` ({forward}`charTwist_of`). It is continuous
({forward}`continuous_charTwist`), it is the only continuous {lean}`R`-algebra endomorphism with
these values ({forward}`eq_charTwist`), and its inverse is the twist by $`\kappa^{-1}`
({forward}`charTwist_symm`). -/
noncomputable def charTwist (κ : Γ →ₜ* Rˣ) :
    completedGroupAlgebra R Γ ≃ₐ[R] completedGroupAlgebra R Γ :=
  AlgEquiv.ofAlgHom (charTwistAlgHom κ) (charTwistAlgHom κ⁻¹)
    (by rw [charTwistAlgHom_comp, mul_inv_cancel, charTwistAlgHom_one])
    (by rw [charTwistAlgHom_comp, inv_mul_cancel, charTwistAlgHom_one])

/-- The twist by {lean}`κ` sends the group element {lean}`γ` to $`\kappa(\gamma) \gamma`. -/
@[simp]
theorem charTwist_of (κ : Γ →ₜ* Rˣ) (γ : Γ) :
    charTwist κ (of R Γ γ) = (κ γ : R) • of R Γ γ :=
  charTwistAlgHom_of κ γ

/-- The twist by a continuous character is continuous. -/
theorem continuous_charTwist (κ : Γ →ₜ* Rˣ) : Continuous (charTwist κ) :=
  continuous_charTwistAlgHom κ

/-- *Uniqueness of the twist.* A continuous {lean}`R`-algebra endomorphism of $`R[[\Gamma]]` sending
every group element $`\gamma` to $`\kappa(\gamma) \gamma` is the twist by {lean}`κ`. -/
theorem eq_charTwist (κ : Γ →ₜ* Rˣ)
    {φ : completedGroupAlgebra R Γ →ₐ[R] completedGroupAlgebra R Γ} (hφ : Continuous φ)
    (h : ∀ γ : Γ, φ (of R Γ γ) = (κ γ : R) • of R Γ γ) : φ = (charTwist κ : _ →ₐ[R] _) :=
  eq_continuousLift _ _ _ hφ h

/-- Twists compose like the characters: twisting by {lean}`κ'` and then by {lean}`κ` is twisting by
$`\kappa \cdot \kappa'`. -/
@[simp]
theorem charTwist_charTwist (κ κ' : Γ →ₜ* Rˣ) (x : completedGroupAlgebra R Γ) :
    charTwist κ (charTwist κ' x) = charTwist (κ * κ') x :=
  congr($(charTwistAlgHom_comp κ κ') x)

/-- The twist by the trivial character is the identity. -/
@[simp]
theorem charTwist_one : charTwist (1 : Γ →ₜ* Rˣ) = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ congr($(charTwistAlgHom_one (R := R) (Γ := Γ)) x)

/-- The inverse of the twist by {lean}`κ` is the twist by $`\kappa^{-1}`. -/
@[simp]
theorem charTwist_symm (κ : Γ →ₜ* Rˣ) : (charTwist κ).symm = charTwist κ⁻¹ :=
  AlgEquiv.ext fun x ↦ (charTwist κ).symm_apply_eq.2 (by simp)

end CharTwist

section Involution

variable (R : Type u) [CommRing R] {Γ : Type v} [CommGroup Γ] [TopologicalSpace Γ]
  [ContinuousInv Γ]

/-- *The involution of the completed group algebra.* For a commutative group {lean}`Γ` with
continuous inversion, the {lean}`R`-algebra automorphism $`\iota` of $`R[[\Gamma]]` induced by
inversion, sending each group element $`\gamma` to $`\gamma^{-1}` ({forward}`involution_of`). It is
its own inverse ({forward}`involution_involution`). -/
noncomputable def involution : completedGroupAlgebra R Γ ≃ₐ[R] completedGroupAlgebra R Γ :=
  domCongr R
    { MulEquiv.inv Γ with continuous_toFun := continuous_inv, continuous_invFun := continuous_inv }

/-- The involution sends the group element {lean}`γ` to $`\gamma^{-1}`. -/
@[simp]
theorem involution_of (γ : Γ) : involution R (of R Γ γ) = of R Γ γ⁻¹ :=
  domCongr_of R _ γ

/-- The involution is its own inverse. -/
@[simp]
theorem involution_symm : (involution R).symm = involution R (Γ := Γ) :=
  (domCongr_symm R _).trans <| congrArg (domCongr R) <| ContinuousMulEquiv.ext fun _ ↦ rfl

/-- The involution is involutive. -/
@[simp]
theorem involution_involution (x : completedGroupAlgebra R Γ) :
    involution R (involution R x) = x := by
  simpa only [involution_symm] using (involution R).symm_apply_apply x

/-- The involution is continuous when the open normal quotients of {lean}`Γ` are finite. -/
theorem continuous_involution [TopologicalSpace R] [ContinuousAdd R]
    [∀ U : OpenNormalSubgroup Γ, Finite (Γ ⧸ U.toSubgroup)] :
    Continuous (involution R (Γ := Γ)) := by
  rw [involution, coe_domCongr]
  exact continuous_map R _ _

end Involution

section InvolutionCharTwist

variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
  [T2Space R] [TotallyDisconnectedSpace R]
  {Γ : Type v} [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]

/-- *Conjugating a twist by the involution inverts the character:*
$`\iota \circ \operatorname{Tw}_{\kappa} \circ \iota = \operatorname{Tw}_{\kappa^{-1}}`. Both sides
are continuous and send $`\gamma` to $`\kappa(\gamma)^{-1} \gamma`. -/
theorem involution_charTwist_involution (κ : Γ →ₜ* Rˣ) (x : completedGroupAlgebra R Γ) :
    involution R (charTwist κ (involution R x)) = charTwist κ⁻¹ x := by
  let φ : completedGroupAlgebra R Γ →ₐ[R] completedGroupAlgebra R Γ :=
    (involution R (Γ := Γ)).toAlgHom.comp
      ((charTwist κ).toAlgHom.comp (involution R (Γ := Γ)).toAlgHom)
  have hφ : φ = (charTwist κ⁻¹ : _ →ₐ[R] _) :=
    eq_charTwist κ⁻¹ ((continuous_involution R).comp
      ((continuous_charTwist κ).comp (continuous_involution R))) fun γ ↦ by
        simp only [φ, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply, involution_of,
          charTwist_of, map_inv, map_smul, inv_inv, inv_apply]
  exact congr($hφ x)

end InvolutionCharTwist

end completedGroupAlgebra

end TauCeti
