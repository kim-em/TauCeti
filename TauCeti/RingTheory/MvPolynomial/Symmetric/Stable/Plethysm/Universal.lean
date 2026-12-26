/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LambdaRing
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The symmetric functions as the free special λ-ring, and associativity of plethysm

The ring $`\Lambda_{\mathbb{Z}}` of symmetric functions over $`\mathbb{Z}`, with the λ-operations
{name}`TauCeti.PreLambdaStructure.symmetricFunction` computed in finite alphabets, is the free
special λ-ring on the generator $`e_1`: for every element $`g` of a special λ-ring $`B` there is
exactly one morphism $`\Lambda_{\mathbb{Z}} \to B` of λ-rings sending $`e_1` to $`g`. It is the
plethysm $`f \mapsto f[g]`, which sends $`e_n` to $`\lambda^n(g)`, $`p_n` to $`\psi^n(g)` and $`h_n`
to $`(-1)^n \lambda^n(-g)`. The statement has the form of
{name}`TauCeti.PreLambdaStructure.IsSpecial.lineMonomialHomEquiv`, the universal property of
$`\mathbb{Z}[M]`.

That $`f \mapsto f[g]` commutes with the λ-operations, $`(\lambda^n f)[g] = \lambda^n(f[g])`, gives
the associativity of plethysm, $`(f[g])[h] = f[g[h]]` for $`f` and $`g` in $`\Lambda_{\mathbb{Z}}`
and $`h` in a special λ-ring: both sides are ring homomorphisms in $`f` with the value
$`\lambda^n(g[h])` at $`e_n`.

The compatibility with the λ-operations and the associativity are proved over a special λ-ring $`A`
of coefficients, and for special λ-rings $`B` that are $`A`-algebras whose structure map $`A \to B`
commutes with the λ-operations. With $`B = \Lambda_A` this is the associativity
$`(f[g])[h] = f[g[h]]` for symmetric functions over $`A`.

As an application, the Adams operations of a special λ-ring commute with its λ-operations,
$`\psi^n(\lambda^m(x)) = \lambda^m(\psi^n(x))` for $`n \ge 1`. In $`\Lambda_{\mathbb{Z}}` the Adams
operation $`\psi^n` is the substitution $`x_i \mapsto x_i^n` in every finite alphabet, which
commutes with the λ-operations, and the identity transfers along the morphism
$`\Lambda_{\mathbb{Z}} \to B` with value $`x` at $`e_1`. So each $`\psi^n`, $`n \ge 1`, is an
endomorphism of the special λ-ring.

## Main definitions

* {forward}`TauCeti.SymmetricFunction.plethysmHom`: the plethysm $`f \mapsto f[g]` with an element
  of a special λ-ring, as a morphism of pre-λ structures.
* {forward}`TauCeti.PreLambdaStructure.IsSpecial.symmetricFunctionHomEquiv`: for a special λ-ring
  $`B`, morphisms $`\Lambda_{\mathbb{Z}} \to B` correspond to elements of $`B`, by evaluation at
  $`e_1`.
* {forward}`TauCeti.PreLambdaStructure.IsSpecial.adamsHom`: an Adams operation $`\psi^n`,
  $`n \ge 1`, of a special λ-ring, as a morphism of pre-λ structures.

## Main results

* {forward}`TauCeti.SymmetricFunction.plethysm_lambda`,
  {forward}`TauCeti.SymmetricFunction.plethysm_lambda_int`: $`(\lambda^n f)[g] = \lambda^n(f[g])`.
* {forward}`TauCeti.SymmetricFunction.plethysm_plethysm`,
  {forward}`TauCeti.SymmetricFunction.plethysm_plethysm_int`: $`(f[g])[h] = f[g[h]]`.
* {forward}`TauCeti.PreLambdaStructure.IsSpecial.adams_lambda`:
  $`\psi^n(\lambda^m(x)) = \lambda^m(\psi^n(x))` for $`n \ge 1`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 8.
* D. Knutson, _λ-rings and the representation theory of the symmetric group_, Chapter I.
* C. A. Weibel, _The K-book_, §II.4, pp. 93–94.
-/

public noncomputable section

namespace TauCeti

open PreLambdaStructure

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}
variable {B : Type*} [CommRing B] {Λ' : PreLambdaStructure B}

namespace SymmetricFunction

section Algebra

variable [Algebra A B]

/-- *The plethysm $`f \mapsto f[g]` is a morphism of λ-rings*: let {lean}`B` be a special λ-ring
that is an algebra over a special λ-ring {lean}`A`, such that the structure map $`A \to B` commutes
with the λ-operations. For {lean}`g` in {lean}`B`, the plethysm $`f \mapsto f[g]` is a morphism from
$`\Lambda_A` to {lean}`B`. -/
def plethysmHom (hA : Λ.IsSpecial) (hB : Λ'.IsSpecial)
    (hAB : ∀ n a, algebraMap A B (Λ.lambda n a) = Λ'.lambda n (algebraMap A B a)) (g : B) :
    PreLambdaHom (symmetricFunction Λ) Λ' :=
  (isSpecial_symmetricFunction hA).homOfClosureLambda hB (plethysm A Λ' g).toRingHom
    (closure_symmetricFunction_lambda hA.isLine_one) fun n => by
      rintro _ (rfl | ⟨a, rfl⟩)
      · simp [hA.isLine_one]
      · simp [hAB]

@[simp]
theorem coe_plethysmHom (hA : Λ.IsSpecial) (hB : Λ'.IsSpecial)
    (hAB : ∀ n a, algebraMap A B (Λ.lambda n a) = Λ'.lambda n (algebraMap A B a)) (g : B) :
    ⇑(plethysmHom hA hB hAB g) = plethysm A Λ' g :=
  IsSpecial.coe_homOfClosureLambda _ _ _ _ _

/-- *Plethysm commutes with the λ-operations of the outer function*:
$`(\lambda^n f)[g] = \lambda^n(f[g])` for {lean}`f` over a special λ-ring {lean}`A` and {lean}`g` in
a special λ-ring {lean}`B` that is an {lean}`A`-algebra whose structure map commutes with the
λ-operations. -/
theorem plethysm_lambda (hA : Λ.IsSpecial) (hB : Λ'.IsSpecial)
    (hAB : ∀ n a, algebraMap A B (Λ.lambda n a) = Λ'.lambda n (algebraMap A B a)) (g : B) (n : ℕ)
    (f : SymmetricFunction A) :
    plethysm A Λ' g ((symmetricFunction Λ).lambda n f) = Λ'.lambda n (plethysm A Λ' g f) := by
  simpa only [coe_plethysmHom] using (plethysmHom hA hB hAB g).map_lambda n f

/-- *Plethysm is associative*: $`(f[g])[h] = f[g[h]]` for {lean}`f` and {lean}`g` over a special
λ-ring {lean}`A` and {lean}`h` in a special λ-ring {lean}`B` that is an {lean}`A`-algebra whose
structure map commutes with the λ-operations. -/
theorem plethysm_plethysm (hA : Λ.IsSpecial) (hB : Λ'.IsSpecial)
    (hAB : ∀ n a, algebraMap A B (Λ.lambda n a) = Λ'.lambda n (algebraMap A B a)) (h : B)
    (g f : SymmetricFunction A) :
    plethysm A Λ' h (plethysm A (symmetricFunction Λ) g f) =
      plethysm A Λ' (plethysm A Λ' h g) f := by
  simpa only [coe_plethysmHom] using
    (plethysmHom hA hB hAB h).map_plethysm (fun a => by simp) g f

end Algebra

end SymmetricFunction

open SymmetricFunction

namespace PreLambdaStructure.IsSpecial

/-- *The universal property of the symmetric functions*: $`\Lambda_{\mathbb{Z}}` is the free special
λ-ring on $`e_1`. For a special λ-ring {lean}`B`, the morphisms from $`\Lambda_{\mathbb{Z}}` to
{lean}`B` correspond to the elements of {lean}`B`, by evaluation at $`e_1`; the morphism with value
$`g` at $`e_1` is the plethysm $`f \mapsto f[g]`. -/
def symmetricFunctionHomEquiv (h : Λ'.IsSpecial) :
    PreLambdaHom (symmetricFunction (binomial ℤ)) Λ' ≃ B where
  toFun φ := φ (DirectSum.of _ 1 (stableEsymm ℤ 1))
  invFun := plethysmHom isSpecial_binomial_int h (algebraMap_binomial_int_lambda h.isLine_one)
  left_inv φ := symmetricFunction_binomial_int_hom_ext <| by simp
  right_inv g := by simp

@[simp]
theorem symmetricFunctionHomEquiv_apply (h : Λ'.IsSpecial)
    (φ : PreLambdaHom (symmetricFunction (binomial ℤ)) Λ') :
    h.symmetricFunctionHomEquiv φ = φ (DirectSum.of _ 1 (stableEsymm ℤ 1)) :=
  (rfl)

@[simp]
theorem coe_symmetricFunctionHomEquiv_symm_apply [Algebra ℤ B] (h : Λ'.IsSpecial) (g : B) :
    ⇑(h.symmetricFunctionHomEquiv.symm g) = plethysm ℤ Λ' g := by
  have hg : h.symmetricFunctionHomEquiv.symm g =
      plethysmHom isSpecial_binomial_int h (algebraMap_binomial_int_lambda h.isLine_one) g :=
    h.symmetricFunctionHomEquiv.symm_apply_eq.2 <| by simp
  rw [hg, coe_plethysmHom]

/-- *The universal property is natural*: composing the morphism $`\Lambda_{\mathbb{Z}} \to B` with
value {lean}`g` at $`e_1` with a morphism $`\varphi : B \to B'` of special λ-rings gives the
morphism with value {lean}`φ g`. -/
theorem comp_symmetricFunctionHomEquiv_symm {B' : Type*} [CommRing B']
    {Λ'' : PreLambdaStructure B'} (h : Λ'.IsSpecial) (h' : Λ''.IsSpecial) (φ : PreLambdaHom Λ' Λ'')
    (g : B) :
    φ.comp (h.symmetricFunctionHomEquiv.symm g) = h'.symmetricFunctionHomEquiv.symm (φ g) :=
  symmetricFunction_binomial_int_hom_ext <| by simp

/-- *The Adams operations of a special λ-ring commute with the λ-operations*:
$`\psi^n(\lambda^m(x)) = \lambda^m(\psi^n(x))` for $`n \ge 1`. -/
theorem adams_lambda (h : Λ'.IsSpecial) {n : ℕ} (hn : n ≠ 0) (m : ℕ) (x : B) :
    Λ'.adams n (Λ'.lambda m x) = Λ'.lambda m (Λ'.adams n x) := by
  have : NeZero n := ⟨hn⟩
  -- transfer the identity in `Λ_ℤ`, where `ψⁿ` is a morphism, along the morphism `φ` with value
  -- `x` at `e₁`
  set φ := h.symmetricFunctionHomEquiv.symm x
  have hx : φ (DirectSum.of _ 1 (stableEsymm ℤ 1)) = x := by
    simpa only [symmetricFunctionHomEquiv_apply] using
      h.symmetricFunctionHomEquiv.apply_symm_apply x
  calc Λ'.adams n (Λ'.lambda m x)
      = φ ((symmetricFunction (binomial ℤ)).adams n
          ((symmetricFunction (binomial ℤ)).lambda m (DirectSum.of _ 1 (stableEsymm ℤ 1)))) := by
        rw [PreLambdaHom.map_adams, PreLambdaHom.map_lambda, hx]
    _ = φ ((symmetricFunction (binomial ℤ)).lambda m
          ((symmetricFunction (binomial ℤ)).adams n (DirectSum.of _ 1 (stableEsymm ℤ 1)))) := by
        congr 1
        simpa only [coe_symmetricFunctionAdams, symmetricFunction_binomial_int_adams_apply] using
          (symmetricFunctionAdams (binomial ℤ) n).map_lambda m (DirectSum.of _ 1 (stableEsymm ℤ 1))
    _ = Λ'.lambda m (Λ'.adams n x) := by
        rw [PreLambdaHom.map_lambda, PreLambdaHom.map_adams, hx]

/-- *An Adams operation of a special λ-ring*, $`\psi^n` for $`n \ge 1`, as an endomorphism of pre-λ
structures. -/
def adamsHom (h : Λ'.IsSpecial) {n : ℕ} (hn : n ≠ 0) : PreLambdaHom Λ' Λ' where
  __ := h.adamsRingHom hn
  map_lambda' m x := by simpa using h.adams_lambda hn m x

@[simp]
theorem coe_adamsHom (h : Λ'.IsSpecial) {n : ℕ} (hn : n ≠ 0) : ⇑(h.adamsHom hn) = Λ'.adams n :=
  h.coe_adamsRingHom hn

end PreLambdaStructure.IsSpecial

namespace SymmetricFunction

/-- *Plethysm over $`\mathbb{Z}` commutes with the λ-operations of the outer function*:
$`(\lambda^n f)[g] = \lambda^n(f[g])` for {lean}`f` in $`\Lambda_{\mathbb{Z}}` and {lean}`g` in a
special λ-ring.
-/
theorem plethysm_lambda_int [Algebra ℤ B] (hB : Λ'.IsSpecial) (g : B) (n : ℕ)
    (f : SymmetricFunction ℤ) :
    plethysm ℤ Λ' g ((symmetricFunction (binomial ℤ)).lambda n f) =
      Λ'.lambda n (plethysm ℤ Λ' g f) :=
  plethysm_lambda isSpecial_binomial_int hB (algebraMap_binomial_int_lambda hB.isLine_one) g n f

/-- *Plethysm over $`\mathbb{Z}` is associative*: $`(f[g])[h] = f[g[h]]` for {lean}`f` and {lean}`g`
in $`\Lambda_{\mathbb{Z}}` and {lean}`h` in a special λ-ring. -/
theorem plethysm_plethysm_int [Algebra ℤ B] (hB : Λ'.IsSpecial) (h : B)
    (g f : SymmetricFunction ℤ) :
    plethysm ℤ Λ' h (plethysm ℤ (symmetricFunction (binomial ℤ)) g f) =
      plethysm ℤ Λ' (plethysm ℤ Λ' h g) f :=
  plethysm_plethysm isSpecial_binomial_int hB (algebraMap_binomial_int_lambda hB.isLine_one) h g f

end SymmetricFunction

end TauCeti
