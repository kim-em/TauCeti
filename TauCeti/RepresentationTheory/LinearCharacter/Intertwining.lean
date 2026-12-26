/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.LinearCharacter.WeightSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Intertwining maps between tensor products of lines

Let χ, a monoid homomorphism from $`G` to $`k^\times`, be a linear character and
{name}`Representation.ofLinearCharacter` applied to χ its line. An intertwining map out of the line
of $`\chi` into a representation $`\tau` is determined by the image of $`1`, which is a vector on
which $`G` acts through $`\chi`; conversely every such vector $`u` gives the intertwining map
$`c \mapsto c \cdot u`. So $`\operatorname{Hom}_G(\chi, \tau)` is the weight space of $`\chi` in
$`\tau`.

The tensor product of the lines of $`\chi_1` and $`\chi_2` is the line of $`\chi_1 \chi_2`, along
the multiplication $`k \otimes k \simeq k` ({name}`Representation.ofLinearCharacterTprodEquiv`).
Combining the two, the intertwining maps $`\chi_1 \otimes \chi_2 \to \tau` are identified with the
weight space of $`\chi_1 \chi_2` in $`\tau` by evaluation at $`1 \otimes 1`. For a third line
$`\psi` this is the simplest model space $`\operatorname{Hom}_G(\chi_1 \otimes \chi_2, \psi)` of a
restriction problem:

* if $`\chi_1 \chi_2 = \psi`, evaluation at $`1 \otimes 1` is a linear equivalence with $`k`, whose
  inverse sends $`c` to $`x \otimes y \mapsto x \cdot y \cdot c`; in particular the model has rank
  $`1`;
* if $`\chi_1 \chi_2 \ne \psi` and $`k` has no zero divisors, the model is zero.

For instance, the circle group $`U(1)` acting on two lines by $`z` and $`z^{-1}` has a
one-dimensional space of invariant functionals on their tensor product, while acting by $`z` on both
lines it has none. More generally, over a commutative ring without zero divisors, an intertwining
map from any representation to the line of $`\psi` vanishes on every vector fixed by some $`g` with
$`\psi g \ne 1`; in particular an intertwining map $`\rho \otimes \sigma \to \psi` vanishes on
$`v \otimes w` as soon as some such $`g` fixes $`v` and $`w`.

## Main definitions

* {forward}`Representation.intertwiningMapOfLinearCharacterEquiv`:
  $`\operatorname{Hom}_G(\chi, \tau)` is the weight space of $`\chi` in $`\tau`, by evaluation at
  $`1`.
* {forward}`Representation.intertwiningMapOfLinearCharacterTprodEquiv`:
  $`\operatorname{Hom}_G(\chi_1 \otimes \chi_2, \tau)` is the weight space of $`\chi_1 \chi_2` in
  $`\tau`, by evaluation at $`1 \otimes 1`.
* {forward}`Representation.intertwiningMapOfLinearCharacterTprodEquivOfMulEq`: for
  $`\chi_1 \chi_2 = \psi`, $`\operatorname{Hom}_G(\chi_1 \otimes \chi_2, \psi)` is $`k`, by
  evaluation at $`1 \otimes 1`.

## Main results

* {forward}`Representation.subsingleton_intertwiningMap_ofLinearCharacter_tprod`: for
  $`\chi_1 \chi_2 \ne \psi`, the only intertwining map $`\chi_1 \otimes \chi_2 \to \psi` is zero.
* {forward}`Representation.finrank_intertwiningMap_ofLinearCharacter_tprod`: over a commutative
  domain, the space of intertwining maps $`\chi_1 \otimes \chi_2 \to \psi` has
  {name}`Module.finrank` $`1` if $`\chi_1 \chi_2 = \psi` and $`0` otherwise.
* {forward}`Representation.IntertwiningMap.apply_eq_zero_of_apply_eq_self`: an intertwining map into
  the line of $`\psi` vanishes on every vector fixed by some $`g` with $`\psi g \ne 1`;
  {forward}`Representation.IntertwiningMap.apply_tmul_eq_zero_of_apply_eq_self` is its form on
  $`v \otimes w`.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §14.
-/

public section

open Module TensorProduct

namespace Representation

variable {k G U : Type*} [Monoid G]

section CommSemiring

variable [CommSemiring k] [AddCommMonoid U] [Module k U]

/-- *Intertwining maps out of a line are weight vectors.* An intertwining map from the line of a
linear character {lean}`χ` to a representation {lean}`τ` is determined by the image of $`1`, which
lies in the weight space of {lean}`χ`; the inverse sends a weight vector $`u` to
$`c \mapsto c \cdot u`. -/
noncomputable def intertwiningMapOfLinearCharacterEquiv (χ : G →* kˣ)
    (τ : Representation k G U) :
    IntertwiningMap (ofLinearCharacter χ) τ ≃ₗ[k] τ.weightSpace ((Units.coeHom k).comp χ) where
  toFun f := ⟨f 1, mem_weightSpace.2 fun g ↦ by simp [← f.isIntertwining, ← map_smul]⟩
  invFun u := (LinearMap.toSpanSingleton k U u).intertwiningMap_of_isIntertwiningMap _ _
    fun g c ↦ by
      have hu := mem_weightSpace.1 u.property g
      simp only [MonoidHom.comp_apply, Units.coeHom_apply] at hu
      simp [map_smul, hu, smul_smul, mul_comm]
  map_add' f f' := rfl
  map_smul' c f := rfl
  left_inv f := IntertwiningMap.ext <| LinearMap.ext fun c ↦ by
    simp [← map_smul]
  right_inv u := Subtype.ext (by simp)

@[simp]
theorem coe_intertwiningMapOfLinearCharacterEquiv_apply (χ : G →* kˣ)
    (τ : Representation k G U) (f : IntertwiningMap (ofLinearCharacter χ) τ) :
    (intertwiningMapOfLinearCharacterEquiv χ τ f : U) = f 1 :=
  (rfl)

@[simp]
theorem intertwiningMapOfLinearCharacterEquiv_symm_apply_apply (χ : G →* kˣ)
    (τ : Representation k G U) (u : τ.weightSpace ((Units.coeHom k).comp χ)) (c : k) :
    (intertwiningMapOfLinearCharacterEquiv χ τ).symm u c = c • (u : U) :=
  (rfl)

/-- *Intertwining maps out of a tensor product of two lines are weight vectors.* Evaluation at
$`1 \otimes 1` identifies the intertwining maps from the tensor product of the lines of {lean}`χ₁`
and {lean}`χ₂` to a representation {lean}`τ` with the weight space of $`\chi_1 \chi_2` in {lean}`τ`.
-/
noncomputable def intertwiningMapOfLinearCharacterTprodEquiv (χ₁ χ₂ : G →* kˣ)
    (τ : Representation k G U) :
    IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)) τ ≃ₗ[k]
      τ.weightSpace ((Units.coeHom k).comp (χ₁ * χ₂)) :=
  (Equiv.intertwiningMapCongr (ofLinearCharacterTprodEquiv χ₁ χ₂) (Equiv.refl τ)).trans
    (intertwiningMapOfLinearCharacterEquiv (χ₁ * χ₂) τ)

@[simp]
theorem coe_intertwiningMapOfLinearCharacterTprodEquiv_apply (χ₁ χ₂ : G →* kˣ)
    (τ : Representation k G U)
    (f : IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)) τ) :
    (intertwiningMapOfLinearCharacterTprodEquiv χ₁ χ₂ τ f : U) = f (1 ⊗ₜ 1) := by
  simp [intertwiningMapOfLinearCharacterTprodEquiv]

@[simp]
theorem intertwiningMapOfLinearCharacterTprodEquiv_symm_apply_tmul (χ₁ χ₂ : G →* kˣ)
    (τ : Representation k G U) (u : τ.weightSpace ((Units.coeHom k).comp (χ₁ * χ₂))) (x y : k) :
    (intertwiningMapOfLinearCharacterTprodEquiv χ₁ χ₂ τ).symm u (x ⊗ₜ y) = (x * y) • (u : U) := by
  simp [intertwiningMapOfLinearCharacterTprodEquiv]

/-- *The model $`\operatorname{Hom}_G(\chi_1 \otimes \chi_2, \psi)` is a line when
$`\chi_1 \chi_2 = \psi`.* Evaluation at $`1 \otimes 1` identifies the intertwining maps from the
tensor product of the lines of {lean}`χ₁` and {lean}`χ₂` to the line of {lean}`ψ` with {lean}`k`;
the inverse sends $`c` to the map $`x \otimes y \mapsto x \cdot y \cdot c`. -/
noncomputable def intertwiningMapOfLinearCharacterTprodEquivOfMulEq {χ₁ χ₂ ψ : G →* kˣ}
    (h : χ₁ * χ₂ = ψ) :
    IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂)) (ofLinearCharacter ψ)
      ≃ₗ[k] k :=
  (intertwiningMapOfLinearCharacterTprodEquiv χ₁ χ₂ (ofLinearCharacter ψ)).trans
    (LinearEquiv.ofTop _ (h ▸ weightSpace_ofLinearCharacter_self (χ₁ * χ₂)))

@[simp]
theorem intertwiningMapOfLinearCharacterTprodEquivOfMulEq_apply {χ₁ χ₂ ψ : G →* kˣ}
    (h : χ₁ * χ₂ = ψ)
    (f : IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂))
      (ofLinearCharacter ψ)) :
    intertwiningMapOfLinearCharacterTprodEquivOfMulEq h f = f (1 ⊗ₜ 1) := by
  simp [intertwiningMapOfLinearCharacterTprodEquivOfMulEq]

@[simp]
theorem intertwiningMapOfLinearCharacterTprodEquivOfMulEq_symm_apply_tmul {χ₁ χ₂ ψ : G →* kˣ}
    (h : χ₁ * χ₂ = ψ) (c x y : k) :
    (intertwiningMapOfLinearCharacterTprodEquivOfMulEq h).symm c (x ⊗ₜ y) = x * y * c := by
  simp [intertwiningMapOfLinearCharacterTprodEquivOfMulEq, LinearEquiv.ofTop_symm_apply]

end CommSemiring

section CommRing

variable [CommRing k] [NoZeroDivisors k]

/-- *The model $`\operatorname{Hom}_G(\chi_1 \otimes \chi_2, \psi)` is zero when
$`\chi_1 \chi_2 \ne \psi`*, over a commutative ring without zero divisors: the image of
$`1 \otimes 1` would be a nonzero vector of the line of {lean}`ψ` on which {lean}`G` acts through
$`\chi_1 \chi_2`. -/
theorem subsingleton_intertwiningMap_ofLinearCharacter_tprod {χ₁ χ₂ ψ : G →* kˣ}
    (h : χ₁ * χ₂ ≠ ψ) :
    Subsingleton
      (IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂))
        (ofLinearCharacter ψ)) := by
  have : Subsingleton
      ((ofLinearCharacter ψ).weightSpace ((Units.coeHom k).comp (χ₁ * χ₂))) := by
    rw [weightSpace_ofLinearCharacter_eq_bot (Ne.symm h)]
    infer_instance
  exact
    (intertwiningMapOfLinearCharacterTprodEquiv χ₁ χ₂ (ofLinearCharacter ψ)).toEquiv.subsingleton

/-- *Equivariant functionals vanish on vectors fixed by an element acting nontrivially on the target
line.* If {lean}`g` fixes {lean}`x` and {lean}`ψ g ≠ 1`, every intertwining map from {lean}`ρ` to
the line of {lean}`ψ` vanishes on {lean}`x`. -/
theorem IntertwiningMap.apply_eq_zero_of_apply_eq_self {V : Type*} [AddCommMonoid V] [Module k V]
    {ρ : Representation k G V} {ψ : G →* kˣ} (f : IntertwiningMap ρ (ofLinearCharacter ψ))
    {g : G} (hψ : ψ g ≠ 1) {x : V} (hx : ρ g x = x) : f x = 0 := by
  have h := IntertwiningMap.isIntertwining _ _ f g x
  rw [hx, ofLinearCharacter_apply] at h
  have h' : ((ψ g : k) - 1) * f x = 0 := by linear_combination -h
  exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 fun h1 ↦ hψ (Units.val_eq_one.1 h1))

/-- *Equivariant functionals on a tensor product vanish on pure tensors of fixed vectors.* If
{lean}`g` fixes {lean}`v` and {lean}`w` and {lean}`ψ g ≠ 1`, every intertwining map from
$`\rho \otimes \sigma` to the line of {lean}`ψ` vanishes on $`v \otimes w`. -/
theorem IntertwiningMap.apply_tmul_eq_zero_of_apply_eq_self {V W : Type*} [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} {ψ : G →* kˣ}
    (f : IntertwiningMap (ρ.tprod σ) (ofLinearCharacter ψ)) {g : G} (hψ : ψ g ≠ 1) {v : V}
    {w : W} (hv : ρ g v = v) (hw : σ g w = w) : f (v ⊗ₜ w) = 0 :=
  f.apply_eq_zero_of_apply_eq_self hψ (by rw [tprod_apply, map_tmul, hv, hw])

end CommRing

/-- *The dimension of the model $`\operatorname{Hom}_G(\chi_1 \otimes \chi_2, \psi)`.* Over a
commutative domain, the intertwining maps from the tensor product of the lines of {lean}`χ₁` and
{lean}`χ₂` to the line of {lean}`ψ` have {name}`finrank` $`1` if $`\chi_1 \chi_2 = \psi` and $`0`
otherwise. -/
theorem finrank_intertwiningMap_ofLinearCharacter_tprod [CommRing k] [IsDomain k]
    (χ₁ χ₂ ψ : G →* kˣ)
    [Decidable (χ₁ * χ₂ = ψ)] :
    finrank k
        (IntertwiningMap ((ofLinearCharacter χ₁).tprod (ofLinearCharacter χ₂))
          (ofLinearCharacter ψ)) =
      if χ₁ * χ₂ = ψ then 1 else 0 := by
  split_ifs with h
  · rw [(intertwiningMapOfLinearCharacterTprodEquivOfMulEq h).finrank_eq, finrank_self]
  · have := subsingleton_intertwiningMap_ofLinearCharacter_tprod h
    exact finrank_zero_of_subsingleton

end Representation
