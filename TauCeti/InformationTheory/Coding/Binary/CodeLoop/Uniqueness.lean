/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.CodeLoop.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The code loop does not depend on the factor set

The three invariants of a factor set of a binary linear code $`C` determine it up to a coboundary:
any two factor sets $`\theta` and $`\theta'` satisfy
$`\theta'(d, e) = \theta(d, e) + \varphi(d) + \varphi(e) + \varphi(d + e)` for some function
$`\varphi : C \to \mathbb{F}_2`. Indeed the sum $`\theta + \theta'` is a symmetric cocycle with zero
diagonal, so it twists $`\mathbb{F}_2 \times C` into an abelian group of exponent two, that is a
vector space over $`\mathbb{F}_2`, in which the projection onto $`C` has a linear section
$`d \mapsto (\varphi(d), d)`.

Rescaling by $`\varphi` is then an isomorphism between the two code loops that covers the identity
of $`C`. This is Griess's theorem that a doubly even code has exactly one code loop, and it is what
lets one speak of _the_ Parker loop.

## Main definitions

* {forward}`TauCeti.BinaryCode.CodeLoop.rescaleEquiv`: the isomorphism of code loops attached to a
  function whose coboundary is the difference of the two factor sets.

## Main results

* {forward}`TauCeti.BinaryCode.LoopFactorSet.exists_eq_add_coboundary`: two factor sets of a binary
  linear code differ by a coboundary.
* {forward}`TauCeti.BinaryCode.CodeLoop.exists_mulEquiv_forall_word_eq`,
  {forward}`TauCeti.BinaryCode.CodeLoop.nonempty_mulEquiv`: the code loops of two factor sets of the
  same code are isomorphic, by an isomorphism that preserves the codeword below each element.

## References

* R. L. Griess, _Code loops_, J. Algebra 100 (1986), 224–234.
-/

public section

namespace TauCeti.BinaryCode

variable {ι : Type*} [Fintype ι] {C : LinearCode (ZMod 2) ι}

namespace LoopFactorSet

/-- The set $`\mathbb{F}_2 \times C` with the addition twisted by the sum of two factor sets of
{lean}`C`. It is an abelian group of exponent two, and is only used to split off the coboundary in
{forward}`TauCeti.BinaryCode.LoopFactorSet.exists_eq_add_coboundary`. -/
@[ext]
private structure Twist (θ θ' : LoopFactorSet C) where
  /-- The component in $`\mathbb{F}_2`. -/
  sign : ZMod 2
  /-- The component in the code. -/
  word : C

namespace Twist

variable {θ θ' : LoopFactorSet C}

private instance : Add (Twist θ θ') where
  add x y := ⟨x.sign + y.sign + (θ x.word y.word + θ' x.word y.word), x.word + y.word⟩

private instance : Zero (Twist θ θ') where zero := ⟨0, 0⟩

private instance : Neg (Twist θ θ') where neg x := x

private theorem add_sign (x y : Twist θ θ') :
    (x + y).sign = x.sign + y.sign + (θ x.word y.word + θ' x.word y.word) := rfl

private theorem add_word (x y : Twist θ θ') : (x + y).word = x.word + y.word := rfl

private theorem zero_sign : (0 : Twist θ θ').sign = 0 := rfl

private theorem zero_word : (0 : Twist θ θ').word = 0 := rfl

/-- Every element of the twisted sum has order two, because the two factor sets have the same
diagonal. -/
private theorem add_self (x : Twist θ θ') : x + x = 0 := by
  ext : 1
  · rw [add_sign, θ.apply_self, θ'.apply_self]
    exact (by decide : ∀ a b : ZMod 2, a + a + (b + b) = 0) _ _
  · exact ZModModule.add_self _

/-- The twisted sum is an abelian group: it is associative because the two factor sets have the
same coboundary, and commutative because they have the same symmetrization. -/
private instance : AddCommGroup (Twist θ θ') where
  __ := AddGroup.ofLeftAxioms (G := Twist θ θ')
    (fun x y z ↦ by
      have h := θ.cocycle x.word y.word z.word
      have h' := θ'.cocycle x.word y.word z.word
      ext : 1
      · simp only [add_sign, add_word]; grind
      · exact add_assoc _ _ _)
    (fun x ↦ by
      ext : 1
      · rw [add_sign, zero_sign, zero_word]
        simp
      · exact zero_add _)
    add_self
  add_comm x y := by
    have h := θ.apply_add_apply_swap x.word y.word
    have h' := θ'.apply_add_apply_swap x.word y.word
    ext : 1
    · simp only [add_sign]; grind
    · exact add_comm _ _

end Twist

/-- *Two factor sets of a binary linear code differ by a coboundary*: there is a function $`\varphi`
on the code with $`\theta'(d, e) = \theta(d, e) + \varphi(d) + \varphi(e) + \varphi(d + e)`. -/
theorem exists_eq_add_coboundary (θ θ' : LoopFactorSet C) :
    ∃ φ : C → ZMod 2, ∀ d e, θ' d e = θ d e + (φ d + φ e + φ (d + e)) := by
  -- The twisted sum is a vector space over `𝔽₂`, so its projection to the code has a section.
  let : Module (ZMod 2) (Twist θ θ') := AddCommGroup.zmodModule fun x ↦ by
    rw [two_nsmul, Twist.add_self]
  let π : Twist θ θ' →ₗ[ZMod 2] C :=
    AddMonoidHom.toZModLinearMap 2 { toFun := Twist.word, map_zero' := rfl, map_add' _ _ := rfl }
  obtain ⟨g, hg⟩ := π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr fun d ↦ ⟨⟨0, d⟩, rfl⟩)
  have hword (d : C) : (g d).word = d := congr($hg d)
  refine ⟨fun d ↦ (g d).sign, fun d e ↦ ?_⟩
  have h := congrArg Twist.sign (map_add g d e)
  rw [Twist.add_sign, hword, hword] at h
  grind

end LoopFactorSet

namespace CodeLoop

variable {θ θ' : LoopFactorSet C}

/-- The isomorphism between the code loops of two factor sets that differ by the coboundary of
{lean}`φ`: it keeps the codeword and adds {lean}`φ` of the codeword to the sign. -/
def rescaleEquiv (φ : C → ZMod 2) (h : ∀ d e, θ' d e = θ d e + (φ d + φ e + φ (d + e))) :
    CodeLoop θ ≃* CodeLoop θ' where
  toFun x := ⟨x.sign + φ x.word, x.word⟩
  invFun x := ⟨x.sign + φ x.word, x.word⟩
  left_inv x := by ext : 1 <;> simp [add_assoc, CharTwo.add_self_eq_zero]
  right_inv x := by ext : 1 <;> simp [add_assoc, CharTwo.add_self_eq_zero]
  map_mul' x y := by
    ext : 1
    · simp only [mul_sign, mul_word, h]; grind
    · rfl

@[simp]
theorem rescaleEquiv_apply (φ : C → ZMod 2)
    (h : ∀ d e, θ' d e = θ d e + (φ d + φ e + φ (d + e))) (x : CodeLoop θ) :
    rescaleEquiv φ h x = ⟨x.sign + φ x.word, x.word⟩ :=
  (rfl)

@[simp]
theorem rescaleEquiv_symm_apply (φ : C → ZMod 2)
    (h : ∀ d e, θ' d e = θ d e + (φ d + φ e + φ (d + e))) (x : CodeLoop θ') :
    (rescaleEquiv φ h).symm x = ⟨x.sign + φ x.word, x.word⟩ :=
  (rfl)

/-- *The code loop of a binary linear code does not depend on the factor set* (Griess): the
code loops of two factor sets are isomorphic by an isomorphism covering the identity of the
code. -/
theorem exists_mulEquiv_forall_word_eq (θ θ' : LoopFactorSet C) :
    ∃ f : CodeLoop θ ≃* CodeLoop θ', ∀ x, (f x).word = x.word := by
  obtain ⟨φ, hφ⟩ := θ.exists_eq_add_coboundary θ'
  exact ⟨rescaleEquiv φ hφ, fun _ ↦ rfl⟩

/-- The code loops of two factor sets of the same binary linear code are isomorphic. -/
theorem nonempty_mulEquiv (θ θ' : LoopFactorSet C) : Nonempty (CodeLoop θ ≃* CodeLoop θ') :=
  (exists_mulEquiv_forall_word_eq θ θ').nonempty

end CodeLoop

end TauCeti.BinaryCode
