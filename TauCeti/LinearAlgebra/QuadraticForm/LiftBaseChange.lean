/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import TauCeti.LinearAlgebra.BilinearMap.BaseChange
public import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.LinearAlgebra.End.InvertibleTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending quadratic maps with values in a larger module of scalars

Let $`A` be a commutative $`R`-algebra and $`N` an $`A`-module. An $`R`-linear map $`M \to N`
extends uniquely to an $`A`-linear map $`A \otimes_{R} M \to N` (Mathlib's
{name}`LinearMap.liftBaseChange`), and an $`R`-bilinear map to an $`A`-bilinear map
({name}`LinearMap.BilinMap.liftBaseChange`). This file proves the analogue for quadratic maps: when
$`2` is invertible in $`A`, an $`R`-quadratic map $`Q : M \to N` extends to the unique
$`A`-quadratic map on $`A \otimes_{R} M` taking the value $`Q(m)` at $`1 \otimes m`, and hence the
value $`(a \cdot a) \cdot Q(m)` at $`a \otimes m`. It is half the diagonal of the extension of the
polar form of $`Q`.

This needs no hypothesis on $`R`. Mathlib's {name}`QuadraticForm.baseChange` applies only to forms
with values in $`R`, and asks for $`2` to be invertible in $`R`; so does the more general
{name}`QuadraticMap.tensorDistrib`, whose values lie in a tensor product. Here the values stay in an
arbitrary $`A`-module $`N`, and $`2` need only be invertible in $`A`. The basic example is
$`R = \mathbb{Z}`, $`A = \mathbb{Q}` and $`N = \mathbb{R}`, which extends a $`\mathbb{Z}`-quadratic
map on an abelian group $`M`, such as the canonical height on the Mordell–Weil group of an elliptic
curve, to the $`\mathbb{Q}`-vector space $`\mathbb{Q} \otimes_{\mathbb{Z}} M`.

When $`A` is a localization of $`R` at a submonoid $`S`, every element of $`A \otimes_{R} M` becomes
a pure tensor $`1 \otimes m` after multiplication by an element $`s` of $`S`, so every value of the
extension is, up to the factor $`s \cdot s`, a value of $`Q`
({forward}`QuadraticMap.exists_smul_liftBaseChange_eq`). This is how positivity statements pass from
$`Q` to its extension.

## Main definition

* {forward}`QuadraticMap.liftBaseChange` applied to $`A` and $`Q`: the extension of an
  $`R`-quadratic map $`Q` with values in an $`A`-module to an $`A`-quadratic map on
  $`A \otimes_{R} M`.

## Main results

* {forward}`QuadraticMap.liftBaseChange_tmul`:
  $`\operatorname{liftBaseChange}(Q, A)(a \otimes m) = (a \cdot a) \cdot Q(m)`.
* {forward}`QuadraticMap.eq_liftBaseChange_iff`: $`\operatorname{liftBaseChange}(Q, A)` is the
  unique $`A`-quadratic map on $`A \otimes_{R} M` agreeing with $`Q` on the pure tensors
  $`1 \otimes m`.
* {forward}`QuadraticMap.liftBaseChange_comp_baseChange`: extension commutes with pulling back along
  a linear map.
* {forward}`QuadraticMap.polarBilin_liftBaseChange`,
  {forward}`QuadraticMap.associated_liftBaseChange`: its polar form and its associated bilinear map
  are the extensions of those of $`Q`.
* {forward}`QuadraticMap.two_smul_liftBaseChange_sum_tmul`: twice its value at
  $`\sum_k d(k) \otimes \gamma(k)` is
  $`\sum_k \sum_l (d(k) \cdot d(l)) \cdot \operatorname{polar}(Q, \gamma(k), \gamma(l))`.
* {forward}`QuadraticMap.two_mul_liftBaseChange_sum_tmul`: for $`Q` with values in $`A`, the same
  value is $`d \cdot (P d)` for the matrix $`P` of polar values
  $`\operatorname{polar}(Q, \gamma(k), \gamma(l))`.
* {forward}`QuadraticMap.exists_smul_liftBaseChange_eq`: over a localization, every element of
  $`A \otimes_{R} M` is a fraction $`(1 \otimes m) / s`, and the value of the extension there is
  $`Q(m) / (s \cdot s)`.
-/

public section

open scoped TensorProduct Matrix
open TensorProduct

namespace QuadraticMap

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A] [Invertible (2 : A)]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

variable (A) in
/-- The extension of an {lean}`R`-quadratic map $`Q : M \to N` with values in an {lean}`A`-module to
an {lean}`A`-quadratic map on $`A \otimes_{R} M`, taking the value $`(a \cdot a) \cdot Q(m)` at
$`a \otimes m`. It is half the diagonal of the extension of the polar form of {lean}`Q`. Unlike
Mathlib's {name}`QuadraticForm.baseChange`, which applies only to forms with values in {lean}`R`, it
allows values in any {lean}`A`-module, and it needs $`2` to be invertible only in {lean}`A`, so it
applies for $`R = \mathbb{Z}`. -/
noncomputable def liftBaseChange (Q : QuadraticMap R M N) : QuadraticMap A (A ⊗[R] M) N :=
  (⅟(2 : A) • (polarBilin Q).liftBaseChange A).toQuadraticMap

@[simp]
theorem liftBaseChange_tmul (Q : QuadraticMap R M N) (a : A) (m : M) :
    Q.liftBaseChange A (a ⊗ₜ m) = (a * a) • Q m := by
  simp [liftBaseChange, polar_self, smul_comm (a * a), ← ofNat_smul_eq_nsmul (R := A), smul_smul]

theorem liftBaseChange_one_tmul (Q : QuadraticMap R M N) (m : M) :
    Q.liftBaseChange A (1 ⊗ₜ m) = Q m := by
  simp

/-- {lean}`Q.liftBaseChange A` is the unique {lean}`A`-quadratic map on $`A \otimes_{R} M` agreeing
with {lean}`Q` on the pure tensors $`1 \otimes m`. -/
theorem eq_liftBaseChange_iff {Q : QuadraticMap R M N} {Q' : QuadraticMap A (A ⊗[R] M) N} :
    Q' = Q.liftBaseChange A ↔ ∀ m, Q' (1 ⊗ₜ m) = Q m :=
  ⟨fun h m ↦ by simp [h], fun h ↦ baseChange_ext fun m ↦ by simp [h]⟩

/-- The extension of {lean}`Q` is the unique {lean}`A`-quadratic map on $`A \otimes_{R} M` agreeing
with {lean}`Q` on the pure tensors $`1 \otimes m`. -/
theorem existsUnique_liftBaseChange (Q : QuadraticMap R M N) :
    ∃! Q' : QuadraticMap A (A ⊗[R] M) N, ∀ m, Q' (1 ⊗ₜ m) = Q m :=
  ⟨Q.liftBaseChange A, liftBaseChange_one_tmul Q, fun _ h ↦ eq_liftBaseChange_iff.mpr h⟩

/-- Extending scalars commutes with pulling back along a linear map: the extension of $`Q \circ f`
is the extension of {lean}`Q` composed with the base change of {lean}`f`. -/
theorem liftBaseChange_comp_baseChange {M' : Type*} [AddCommGroup M'] [Module R M']
    (Q : QuadraticMap R M N) (f : M' →ₗ[R] M) :
    (Q.liftBaseChange A).comp (f.baseChange A) = (Q.comp f).liftBaseChange A :=
  eq_liftBaseChange_iff.mpr fun m ↦ by simp

/-- The polar form of the extension of {lean}`Q` is the extension of the polar form of {lean}`Q`. -/
theorem polarBilin_liftBaseChange (Q : QuadraticMap R M N) :
    polarBilin (Q.liftBaseChange A) = (polarBilin Q).liftBaseChange A :=
  LinearMap.BilinMap.eq_liftBaseChange_iff.mpr fun m n ↦ by
    simp [polar, ← tmul_add]

/-- Twice the value of the extension of {lean}`Q` at a finite combination
$`\sum_k d(k) \otimes \gamma(k)` is the double sum of the polar values
$`\operatorname{polar}(Q, \gamma(k), \gamma(l))` weighted by $`d(k) \cdot d(l)`. -/
theorem two_smul_liftBaseChange_sum_tmul {ι : Type*} [Fintype ι] (Q : QuadraticMap R M N)
    (d : ι → A) (γ : ι → M) :
    (2 : A) • Q.liftBaseChange A (∑ k, d k ⊗ₜ γ k) =
      ∑ k, ∑ l, (d k * d l) • polar Q (γ k) (γ l) := by
  rw [ofNat_smul_eq_nsmul, ← polar_self, ← polarBilin_apply_apply, polarBilin_liftBaseChange]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.BilinMap.liftBaseChange_tmul,
    polarBilin_apply_apply]
  exact Finset.sum_comm

/-- For a quadratic map {lean}`Q` with values in {lean}`A`, twice the value of its extension at a
finite combination $`\sum_k d(k) \otimes \gamma(k)` is the quadratic form at {lean}`d` of the matrix
of polar values $`\operatorname{polar}(Q, \gamma(k), \gamma(l))`. -/
theorem two_mul_liftBaseChange_sum_tmul {ι : Type*} [Fintype ι] (Q : QuadraticMap R M A)
    (d : ι → A) (γ : ι → M) :
    2 * Q.liftBaseChange A (∑ k, d k ⊗ₜ γ k) =
      d ⬝ᵥ (Matrix.of fun k l ↦ polar Q (γ k) (γ l)) *ᵥ d := by
  rw [← smul_eq_mul, two_smul_liftBaseChange_sum_tmul]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, smul_eq_mul]
  exact Fintype.sum_congr _ _ fun k ↦ Fintype.sum_congr _ _ fun l ↦ by ring

/-- The bilinear map associated with the extension of {lean}`Q` is the extension of the bilinear map
associated with {lean}`Q`, whenever doubling is invertible on {lean}`N` as an {lean}`R`-module (for
instance for $`R = \mathbb{Z}` and a real vector space {lean}`N`). -/
theorem associated_liftBaseChange [Invertible (2 : Module.End R N)] (Q : QuadraticMap R M N) :
    associated (Q.liftBaseChange A) = (associated Q).liftBaseChange A :=
  LinearMap.BilinMap.eq_liftBaseChange_iff.mpr fun m n ↦ by
    simp [associated_apply, ← tmul_add, TauCeti.invOf_two_moduleEnd_apply A]

/-- Over a localization {lean}`A` of {lean}`R` at {lean}`S`, every $`x : A \otimes_{R} M` is a
fraction: some $`s \in S` carries it to a pure tensor $`1 \otimes m`, and then the value of the
extension of {lean}`Q` at {lean}`x`, multiplied by $`s \cdot s`, is $`Q(m)`. -/
theorem exists_smul_liftBaseChange_eq (S : Submonoid R) [IsLocalization S A]
    (Q : QuadraticMap R M N) (x : A ⊗[R] M) :
    ∃ (s : S) (m : M), (s : R) • x = 1 ⊗ₜ m ∧ ((s : R) * s) • Q.liftBaseChange A x = Q m := by
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj S (TensorProduct.mk R A M 1) x
  have hx : (s : R) • x = 1 ⊗ₜ m := by simpa [Submonoid.smul_def] using hs
  exact ⟨s, m, hx, by rw [← map_smul_of_tower, hx, liftBaseChange_one_tmul]⟩

end QuadraticMap
