/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.GaloisAction
public import TauCeti.NumberTheory.ModularForms.Newforms.NumberField
public import TauCeti.NumberTheory.ModularForms.Newforms.QuadraticSelfTwist
import TauCeti.NumberTheory.ModularForms.Newforms.Galois.Conjugate
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus
import scripts.DocRoles

set_option doc.verso true

/-!
# Inner twists of newforms

Fix the algebraic numbers
$`\mathbb{Q}^{alg} = \operatorname{algebraicClosure}(\mathbb{Q}, \mathbb{C})` inside $`\mathbb{C}`.
They contain the coefficients of every newform
({name}`HeckeRing.GL2.Newform.qExpansion_coeff_mem_algebraicClosure`), so an automorphism $`\sigma`
of $`\mathbb{Q}^{alg}` conjugates a newform $`f` to the newform $`f^{\sigma}` with coefficients
$`\sigma(a_n(f))`. An _inner twist_ of $`f` is a pair $`(\psi, \sigma)` of a primitive Dirichlet
character $`\psi` and an automorphism $`\sigma` of $`\mathbb{Q}^{alg}` mapping the coefficient field
$`K_f` onto itself, such that $`f^{\sigma}` is the primitive twist of $`f` by $`\psi`:
$`a_n(\operatorname{primitive}(f \otimes \psi)) = \sigma(a_n(f))` for every $`n \ge 1`.

Characters are identified with the primitive characters inducing them, which form a group
({name}`TauCeti.PrimitiveDirichletCharacter.instCommGroup`) on which $`\sigma` acts through the
values. The inner twists of $`f` form a subgroup
{forward_lean}`HeckeRing.GL2.Newform.innerTwists f` of the
semidirect product of this group by $`\operatorname{Gal}(\mathbb{Q}^{alg}/\mathbb{Q})`, whose law
$`(\psi, \sigma) (\varphi, \tau) = (\psi \cdot \sigma(\varphi), \sigma \circ \tau)` applies
$`(\varphi, \tau)` first: if $`f^{\tau} = f \otimes \varphi` and $`f^{\sigma} = f \otimes \psi`,
then
$`f^{\sigma\tau} = (f \otimes \varphi)^{\sigma} = f^{\sigma} \otimes \sigma(\varphi) = f \otimes \psi \, \sigma(\varphi)`,
all twists being primitive. The identity is $`(1, \operatorname{id})`, and the inverse of
$`(\psi, \sigma)` is $`(\sigma^{-1}(\psi^{-1}), \sigma^{-1})`. The middle step is the compatibility
of Galois conjugation with primitive twisting
({name}`HeckeRing.GL2.Newform.qExpansion_coeff_primitiveTwist_ringHomComp`): for an automorphism
$`\sigma` of $`\mathbb{C}`, the conjugate of the primitive twist of $`f` by $`\psi` and the
primitive twist of the conjugate of $`f` by $`\sigma \circ \psi` have the same nebentypus and the
same eigenvalues at the good primes, so they are equal by the uniqueness of primitive twists. The
group law needs the primitive twists: the raw twist by $`\psi` and then by $`\psi^{-1}` deletes the
coefficients at the primes dividing the modulus.

The inner twists $`(\psi, id)` are the self-twists $`\operatorname{primitive}(f \otimes \psi) = f`.
They are quadratic, since twisting by $`\psi` multiplies the nebentypus by $`\psi^2`, and the
nontrivial ones are the quadratic self-twists, the CM case of Atkin–Li, §§3–4.

## Main definitions

* {forward}`HeckeRing.GL2.Newform.IsInnerTwist`: $`(\psi, \sigma)` is an inner twist of a newform.
* {forward}`HeckeRing.GL2.Newform.innerTwists`: the group of inner twists of a newform.

## Main results

* {forward}`HeckeRing.GL2.Newform.isInnerTwist_one`,
  {forward}`HeckeRing.GL2.Newform.IsInnerTwist.mul`,
  {forward}`HeckeRing.GL2.Newform.IsInnerTwist.inv`: the identity, the composition law and the
  inverse.
* {forward}`HeckeRing.GL2.Newform.mk_one_mem_innerTwists_iff`: the inner twists with $`\sigma = id`
  are the self-twists.
* {forward}`HeckeRing.GL2.Newform.sq_eq_one_of_mk_one_mem_innerTwists`: self-twists are quadratic.
* {forward}`HeckeRing.GL2.Newform.isQuadraticSelfTwist_iff_mk_one_mem_innerTwists`: the nontrivial
  self-twists are the quadratic self-twists.

## References

* A. O. L. Atkin, W.-C. W. Li, _Twists of newforms and pseudo-eigenvalues of $`W`-operators_,
  Invent. Math. 48 (1978), §§3–4.
* K. A. Ribet, _Twists of modular forms and endomorphisms of abelian varieties_, Math. Ann. 253
  (1980).
-/

public section

namespace HeckeRing.GL2.Newform

open TauCeti UpperHalfPlane

variable {M N : ℕ} [NeZero N] {k : ℤ}

/-- *Inner twists.* $`(\psi, \sigma)` is an inner twist of {lean}`f` when the automorphism {name}`σ`
of $`\mathbb{Q}^{alg}` maps the coefficient field $`K_f` onto itself and the primitive twist of
{lean}`f` by the primitive character {lean}`ψ` is the Galois conjugate $`f^{\sigma}`:
$`a_n(\operatorname{primitive}(f \otimes \psi)) = \sigma(a_n(f))` for every $`n \ge 1`. -/
structure IsInnerTwist (f : Newform N k) (ψ : PrimitiveDirichletCharacter)
    (σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ) : Prop where
  /-- {name}`σ` maps the coefficient field onto itself. -/
  mem_coefficientField_iff (a : algebraicClosure ℚ ℂ) :
    (σ a : ℂ) ∈ CoefficientField f ↔ (a : ℂ) ∈ CoefficientField f
  /-- The coefficients of the primitive twist by {lean}`ψ` are the conjugates by {name}`σ` of those
  of {lean}`f`. -/
  qExpansion_coeff_primitiveTwist (n : ℕ+) :
    (qExpansion 1 (f.primitiveTwist ψ.character).toCuspForm).coeff n =
      σ ⟨(qExpansion 1 f.toCuspForm).coeff n, f.qExpansion_coeff_mem_algebraicClosure n⟩

/-- *The identity inner twist* is $`(1, \operatorname{id})`. -/
theorem isInnerTwist_one (f : Newform N k) : f.IsInnerTwist 1 1 where
  mem_coefficientField_iff a := by rw [AlgEquiv.one_apply]
  qExpansion_coeff_primitiveTwist n := by
    rw [PrimitiveDirichletCharacter.character_one, coe_primitiveTwist_one, AlgEquiv.one_apply]

/-- *The composition law.* Applying the inner twist $`(\varphi, \tau)` and then $`(\psi, \sigma)`
gives the inner twist $`(\psi \cdot \sigma(\varphi), \sigma \circ \tau)`, where $`\sigma(\varphi)`
is the primitive character with values conjugated by {name}`σ`:
$`f^{\sigma\tau} = (f \otimes \varphi)^{\sigma} = f^{\sigma} \otimes \sigma(\varphi) = f \otimes \psi \, \sigma(\varphi)`,
all twists being primitive. -/
theorem IsInnerTwist.mul {f : Newform N k} {ψ φ : PrimitiveDirichletCharacter}
    {σ τ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ} (h : f.IsInnerTwist ψ σ)
    (h' : f.IsInnerTwist φ τ) : f.IsInnerTwist (ψ * σ • φ) (σ * τ) where
  mem_coefficientField_iff a :=
    (h.mem_coefficientField_iff (τ a)).trans (h'.mem_coefficientField_iff a)
  qExpansion_coeff_primitiveTwist n := by
    obtain ⟨σ', hσ', hσχ⟩ := MulChar.exists_ringEquiv_smul_eq_ringHomComp σ
    rw [← coe_primitiveTwist_primitiveTwist_character, PrimitiveDirichletCharacter.character_smul,
      hσχ, qExpansion_coeff_primitiveTwist_ringHomComp f φ.character σ' _
        fun m ↦ (h.qExpansion_coeff_primitiveTwist m).trans (hσ' _).symm,
      h'.qExpansion_coeff_primitiveTwist n, AlgEquiv.mul_apply, hσ']

/-- *The inverse.* The inverse of the inner twist $`(\psi, \sigma)` is
$`(\sigma^{-1}(\psi^{-1}), \sigma^{-1})`. -/
theorem IsInnerTwist.inv {f : Newform N k} {ψ : PrimitiveDirichletCharacter}
    {σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ} (h : f.IsInnerTwist ψ σ) :
    f.IsInnerTwist (σ⁻¹ • ψ⁻¹) σ⁻¹ where
  mem_coefficientField_iff a := by
    simpa using (h.mem_coefficientField_iff (σ⁻¹ a)).symm
  qExpansion_coeff_primitiveTwist n := by
    obtain ⟨ρ, hρ, hρχ⟩ := MulChar.exists_ringEquiv_smul_eq_ringHomComp σ⁻¹
    rw [PrimitiveDirichletCharacter.character_smul, PrimitiveDirichletCharacter.character_inv,
      hρχ, qExpansion_coeff_primitiveTwist_ringHomComp (f.primitiveTwist ψ.character)
        ψ.character⁻¹ ρ f fun m ↦ ?_, coe_primitiveTwist_primitiveTwist_inv]
    · exact hρ ⟨_, _⟩
    rw [h.qExpansion_coeff_primitiveTwist m, hρ, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply]

/-- *The group of inner twists of a newform*: the inner twists $`(\psi, \sigma)` of {lean}`f`, a
subgroup of the semidirect product of the group of primitive Dirichlet characters by
$`\operatorname{Gal}(\mathbb{Q}^{alg}/\mathbb{Q})` acting on values. The product
$`(\psi, \sigma) (\varphi, \tau) = (\psi \cdot \sigma(\varphi), \sigma \circ \tau)` applies
$`(\varphi, \tau)` first. -/
noncomputable def innerTwists (f : Newform N k) :
    Subgroup (PrimitiveDirichletCharacter ⋊[MulDistribMulAction.toMulAut _ _]
      (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)) where
  carrier := {x | f.IsInnerTwist x.left x.right}
  one_mem' := by
    simpa only [Set.mem_ofPred_eq, SemidirectProduct.one_left, SemidirectProduct.one_right] using
      f.isInnerTwist_one
  mul_mem' h h' := by
    simpa only [Set.mem_ofPred_eq, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply] using h.mul h'
  inv_mem' h := by
    simpa only [Set.mem_ofPred_eq, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
      MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply] using h.inv

/-- Membership in the group of inner twists of {lean}`f`. -/
@[simp]
theorem mem_innerTwists_iff (f : Newform N k)
    (x : PrimitiveDirichletCharacter ⋊[MulDistribMulAction.toMulAut _ _]
      (algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ)) :
    x ∈ f.innerTwists ↔ f.IsInnerTwist x.left x.right :=
  Iff.rfl

/-- *Self-twists.* $`(\psi, id)` is an inner twist of {lean}`f` exactly when the primitive twist of
{lean}`f` by {lean}`ψ` is {lean}`f`. -/
theorem mk_one_mem_innerTwists_iff (f : Newform N k) (ψ : PrimitiveDirichletCharacter) :
    SemidirectProduct.mk ψ 1 ∈ f.innerTwists ↔
      ⇑(f.primitiveTwist ψ.character).toCuspForm = ⇑f.toCuspForm := by
  rw [mem_innerTwists_iff]
  refine ⟨fun h' ↦ (level_eq_and_coe_eq_of_forall_notMem_qExpansion_coeff_eq _ f (S := ∅)
    fun n _ _ _ ↦ ?_).2, fun h ↦ ⟨fun a ↦ by rw [AlgEquiv.one_apply], fun n ↦ ?_⟩⟩
  · simpa only [AlgEquiv.one_apply] using h'.qExpansion_coeff_primitiveTwist n
  · rw [h, AlgEquiv.one_apply]

/-- *Self-twists are quadratic*: an inner twist $`(\psi, id)` of {lean}`f` has $`\psi^2 = 1`. -/
theorem sq_eq_one_of_mk_one_mem_innerTwists {f : Newform N k} {ψ : PrimitiveDirichletCharacter}
    (h : SemidirectProduct.mk ψ 1 ∈ f.innerTwists) : ψ ^ 2 = 1 := by
  have := congrArg PrimitiveDirichletCharacter.of
    (sq_eq_one_of_coe_primitiveTwist_eq ((mk_one_mem_innerTwists_iff f ψ).mp h))
  rwa [pow_two, PrimitiveDirichletCharacter.of_mul, PrimitiveDirichletCharacter.of_character,
    PrimitiveDirichletCharacter.of_one, ← pow_two] at this

/-- *Quadratic self-twists are inner twists.* A nonprincipal {lean}`ψ` is a quadratic self-twist of
{lean}`f`, the CM case of Atkin–Li §§3–4, exactly when $`(\psi_0, id)` is an inner twist of
{lean}`f`, where $`\psi_0` is the primitive character inducing {lean}`ψ`. -/
theorem isQuadraticSelfTwist_iff_mk_one_mem_innerTwists [NeZero M] {f : Newform N k}
    {ψ : DirichletCharacter ℂ M} (hψ : ψ ≠ 1) :
    f.IsQuadraticSelfTwist ψ ↔
      SemidirectProduct.mk (PrimitiveDirichletCharacter.of ψ) 1 ∈ f.innerTwists := by
  rw [mk_one_mem_innerTwists_iff, coe_primitiveTwist_character_of]
  exact ⟨IsQuadraticSelfTwist.coe_primitiveTwist, fun h ↦
    (isQuadraticSelfTwist_iff_coe_primitiveTwist_eq hψ (sq_eq_one_of_coe_primitiveTwist_eq h)).mpr
      h⟩

end HeckeRing.GL2.Newform
