/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.OrderOfVanishing.Basic
import TauCeti.Algebra.TensorProduct.Mul
import TauCeti.RingTheory.Ideal.Quotient.Colon
import TauCeti.RingTheory.Flat.Extensions
import scripts.DocRoles

set_option doc.verso true

/-!
# Flat quotients by universally regular elements

Let $`B` be a flat algebra over a commutative ring $`R` and $`g \in B`. If multiplication by $`g` on
$`(R / I) \otimes_{R} B` is injective for every finitely generated ideal $`I` of $`R`, then
$`B / (g)` is a flat $`R`-module.

Conversely, if $`g` is a nonzerodivisor on $`B` and $`B / (g)` is flat over $`R`, then $`g` stays a
nonzerodivisor after every base change. Thus, when $`B` itself is flat over $`R` and $`g` is a
nonzerodivisor on $`B`, flatness of the quotient is equivalent to universal regularity of $`g`.
This is the algebraic criterion that makes a relative effective Cartier divisor remain an
effective Cartier divisor after arbitrary base change.

This is the claim inside Wedhorn's proof of Lemma 8.31(2): for $`B = A\langle X\rangle` over a
complete noetherian Tate ring $`A`, and $`g = f - X` or $`g = 1 - f X`, the quotient is flat because
multiplication by $`g` is injective on $`M\langle X\rangle = M \otimes_{A} A\langle X\rangle` for
every finitely generated $`M` — in particular for every $`M = A / I`, which is all the argument
uses. Wedhorn proves the claim with the long exact $`\operatorname{Tor}` sequence. What the sequence
encodes is a diagram chase, and that chase is what is carried out here, against Mathlib's ideal
criterion for flatness: $`B / (g)` is flat once
$`I \otimes_{R} (B / (g)) \to R \otimes_{R} (B / (g))` is injective for every finitely generated
ideal $`I`.

## Main results

* {forward}`Module.Flat.quotient_span_singleton_of_lTensor_mulLeft_injective`: the statement above.
* {forward}`Module.Flat.lTensor_mulLeft_injective_of_quotient_span_singleton`: flatness of
  $`B / (g)` makes multiplication by a regular $`g` stay injective after tensoring with any module.
* {forward}`Module.Flat.isSMulRegular_one_tmul_of_quotient_span_singleton`: after any algebra base
  change $`R \to S`, assuming only a semiring structure on $`S`, $`1 \otimes g` is a nonzerodivisor
  on $`S \otimes_{R} B`.
* {forward}`Module.Flat.quotient_span_singleton_iff_forall_lTensor_mulLeft_injective`: for a flat
  $`R`-algebra $`B` and a nonzerodivisor $`g` on $`B`, flatness of $`B / (g)` is equivalent to
  injectivity after tensoring with every $`R`-module.
* {forward}`Module.Flat.quotient_span_singleton_iff_forall_isSMulRegular_one_tmul`: for a flat
  $`R`-algebra $`B` and a nonzerodivisor $`g` on $`B`, flatness of $`B / (g)` is equivalent to this
  universal regularity.

## Implementation notes

The forward implication asks only about $`(R / I) \otimes_{R} B` for finitely generated ideals $`I`,
which is exactly what the chase consumes; a hypothesis on every finitely generated module, as
Wedhorn states it, specialises to this. The converse applies the standard fact that tensoring a
short exact sequence whose cokernel is flat preserves injectivity. Statements use the coefficient
module on the left, matching the orientation of Mathlib's flatness API.

The equivalences allow test modules and algebras in any universe at least that of $`R`.
Their reverse implications test universe lifts of the quotients $`R / I`.

The chase is carried out once, for an exact pair $`N \to P \to Q \to 0` with $`P` flat, by
{name}`Module.Flat.of_exact_of_lTensor_quotient_injective` in
{module}`TauCeti.RingTheory.Flat.Extensions`. For $`B / (g)` it reads, for a finitely generated
ideal $`I`: an element of $`I \otimes (B / (g))` killed in $`R \otimes (B / (g))` lifts to
$`I \otimes B`, is there the image of $`g` times some $`w` in $`R \otimes B`, and injectivity of
$`g` on $`(R / I) \otimes B` shows that $`w` comes from $`I \otimes B`, so the element is $`g` times
an element of $`I \otimes B` and dies in $`I \otimes (B / (g))`. Flatness of $`B` enters twice: as
exactness of $`I \otimes B \to R \otimes B \to (R / I) \otimes B`, and as injectivity of
$`I \otimes B \to R \otimes B`.

The product criterion {forward}`TauCeti.flat_quotient_span_singleton_mul` applies flatness of
extensions to sums of relative effective Cartier divisors: if $`B / (a)` and $`B / (b)` are flat
over $`R` and $`b` is a nonzerodivisor, then $`B / (a \cdot b)` is flat over $`R`. Neither flatness
of $`B` nor regularity of $`a` is required.

The colon sequence gives two companion criteria without regularity: if the last quotient
$`B/(J + (b))` is flat, flatness of either $`B/J` or $`B/(J : b)` implies that of the other.
These criteria supply flatness of residual closed subschemes.

## References

* {cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], Lemma 8.31.

-/

public section

open TensorProduct

namespace Module.Flat

universe u v w

variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]

/-! ### A flat quotient gives universal regularity -/

/-- If {lean}`g` is a nonzerodivisor on {lean}`B` and $`B / (g)` is flat over {lean}`R`,
multiplication by {lean}`g` remains injective after tensoring {lean}`B` with any {lean}`R`-module.
This is the short exact sequence $`0 \to B \to B \to B / (g) \to 0` tensored with that module. -/
theorem lTensor_mulLeft_injective_of_quotient_span_singleton {g : B}
    (hg : IsSMulRegular B g) [Flat R (B ⧸ Ideal.span {g})]
    (M : Type w) [AddCommGroup M] [Module R M] :
    Function.Injective (LinearMap.lTensor M (LinearMap.mulLeft R g)) := by
  let π : B →ₗ[R] B ⧸ Ideal.span {g} :=
    (Ideal.Quotient.mkₐ R (Ideal.span {g})).toLinearMap
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hexact : Function.Exact (LinearMap.mulLeft R g) π := fun y ↦ by
    simp [π, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton', mul_comm]
  exact LinearMap.lTensor_injective_of_exact_of_flat π hπ (LinearMap.mulLeft R g) hg
    hexact M

/-- If {lean}`g` is a nonzerodivisor on {lean}`B` and $`B / (g)` is flat over {lean}`R`, then
$`1 \otimes g` is a nonzerodivisor after every algebra base change $`R \to S`. Only a semiring
structure on {lean}`S` is required; no commutativity or flatness assumption on {lean}`S` is needed.
-/
theorem isSMulRegular_one_tmul_of_quotient_span_singleton {g : B}
    (hg : IsSMulRegular B g) [Flat R (B ⧸ Ideal.span {g})]
    (S : Type w) [Semiring S] [Algebra R S] :
    IsSMulRegular (S ⊗[R] B) ((1 : S) ⊗ₜ[R] g) := by
  let _ : AddCommGroup S := Module.addCommMonoidToAddCommGroup R
  exact (Algebra.TensorProduct.isSMulRegular_one_tmul_iff_lTensor_mulLeft_injective S g).mpr
    (lTensor_mulLeft_injective_of_quotient_span_singleton (R := R) hg S)

/-! ### Universal regularity gives a flat quotient -/

/-- *A flat algebra modulo an element acting injectively on each $`(R / I) \otimes_{R} B` is flat.*
Let {lean}`B` be a flat {lean}`R`-algebra and $`g \in B`. If
$`id \otimes (g \cdot \cdot) : (R / I) \otimes_{R} B \to (R / I) \otimes_{R} B` is injective for
every finitely generated ideal $`I`, then $`B / (g)` is a flat {lean}`R`-module. This is the
$`\operatorname{Tor}`-sequence step of Wedhorn's Lemma 8.31(2); a consumer holding injectivity for
every finitely generated module, as Wedhorn states it, passes it at $`M = R / I`. -/
theorem quotient_span_singleton_of_lTensor_mulLeft_injective [Flat R B] (g : B)
    (hg : ∀ ⦃I : Ideal R⦄, I.FG →
      Function.Injective (LinearMap.lTensor (R ⧸ I) (LinearMap.mulLeft R g))) :
    Flat R (B ⧸ Ideal.span {g}) :=
  of_exact_of_lTensor_quotient_injective (LinearMap.mulLeft R g)
    (Ideal.Quotient.mkₐ R (Ideal.span {g})).toLinearMap
    (fun y ↦ by simp [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton', mul_comm])
    Ideal.Quotient.mk_surjective hg

/-- For a flat {lean}`R`-algebra {lean}`B` and a nonzerodivisor {lean}`g`, the quotient $`B / (g)`
is flat over {lean}`R` if and only if multiplication by {lean}`g` remains injective after tensoring
with every {lean}`R`-module. -/
theorem quotient_span_singleton_iff_forall_lTensor_mulLeft_injective [Flat R B] (g : B)
    (hg : IsSMulRegular B g) :
    Flat R (B ⧸ Ideal.span {g}) ↔
      ∀ (M : Type (max u w)) [AddCommGroup M] [Module R M],
        Function.Injective (LinearMap.lTensor M (LinearMap.mulLeft R g)) := by
  constructor
  · intro h M _ _
    let _ : Flat R (B ⧸ Ideal.span {g}) := h
    exact lTensor_mulLeft_injective_of_quotient_span_singleton hg M
  · intro h
    apply quotient_span_singleton_of_lTensor_mulLeft_injective g
    intro I _
    let e := (ULift.moduleEquiv : ULift.{w} (R ⧸ I) ≃ₗ[R] (R ⧸ I)).rTensor B
    rw [← EquivLike.injective_comp e]
    simpa only [e, ← LinearEquiv.coe_toLinearMap, ← LinearMap.coe_comp, LinearEquiv.coe_rTensor,
      LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor] using
      e.injective.comp (h (ULift.{w} (R ⧸ I)))

/-- *Flatness of a quotient by a nonzerodivisor is equivalent to universal regularity.* If {lean}`B`
is flat over {lean}`R` and {lean}`g` is a nonzerodivisor on {lean}`B`, then $`B / (g)` is flat over
{lean}`R` exactly when $`1 \otimes g` is a nonzerodivisor on $`S \otimes_{R} B` for every semiring
{lean}`R`-algebra $`S`, including noncommutative algebras. -/
theorem quotient_span_singleton_iff_forall_isSMulRegular_one_tmul [Flat R B] (g : B)
    (hg : IsSMulRegular B g) :
    Flat R (B ⧸ Ideal.span {g}) ↔
      ∀ (S : Type (max u w)) [Semiring S] [Algebra R S],
        IsSMulRegular (S ⊗[R] B) ((1 : S) ⊗ₜ[R] g) := by
  constructor
  · intro h S _ _
    let _ : Flat R (B ⧸ Ideal.span {g}) := h
    exact isSMulRegular_one_tmul_of_quotient_span_singleton hg S
  · intro h
    apply quotient_span_singleton_of_lTensor_mulLeft_injective g
    intro I _
    let e : ULift.{w} (R ⧸ I) ⊗[R] B ≃ₐ[R] (R ⧸ I) ⊗[R] B :=
      Algebra.TensorProduct.congr ULift.algEquiv (AlgEquiv.refl : B ≃ₐ[R] B)
    have hregular : IsSMulRegular ((R ⧸ I) ⊗[R] B) ((1 : R ⧸ I) ⊗ₜ[R] g) :=
      (Equiv.isSMulRegular_congr (e := e.toEquiv)
        (r := (1 : ULift.{w} (R ⧸ I)) ⊗ₜ[R] g) fun x ↦ by
          simp [e, smul_eq_mul]).mp (h (ULift.{w} (R ⧸ I)))
    exact (Algebra.TensorProduct.isSMulRegular_one_tmul_iff_lTensor_mulLeft_injective
      (R ⧸ I) g).mp hregular

end Module.Flat

namespace Ideal

open scoped Pointwise

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- Multiplying an arbitrary ideal by a regular element preserves flatness of the quotient
when the quotients by the ideal and by the element are flat over the coefficient ring. -/
theorem flat_quotient_smul (J : Ideal B) {b : B} (hb : IsSMulRegular B b)
    [Module.Flat R (B ⧸ J)] [Module.Flat R (B ⧸ Ideal.span {b})] :
    Module.Flat R (B ⧸ (b • J)) := by
  have hb' : b ∈ nonZeroDivisors B :=
    (isLeftRegular_iff_isRegular.mp hb.isLeftRegular).mem_nonZeroDivisors
  -- Restricting scalars changes only the linear structure, leaving the underlying functions
  -- unchanged. The annotation selects R as the coefficient ring for the flatness criterion.
  exact (show Function.Exact ((Ideal.mulQuot b J).restrictScalars R)
      ((Ideal.quotOfMul b J).restrictScalars R) from
    Ideal.exact_mulQuot_quotOfMul J).flat_of_injective_of_surjective
      (Ideal.mulQuot_injective _ hb') (Ideal.quotOfMul_surjective _)

/-- If $`B/(J : b)` and $`B/(J + (b))` are flat over {lean}`R`, then $`B/J` is flat.
Neither regularity of {lean}`b` nor flatness of {lean}`B` is required. -/
theorem flat_quotient_of_colon_span_singleton (J : Ideal B) (b : B)
    [Module.Flat R (B ⧸ J.colon {b})]
    [Module.Flat R (B ⧸ (J ⊔ Ideal.span {b}))] : Module.Flat R (B ⧸ J) :=
  (TauCeti.ColonQuotient.exact_mulColon_factorₐ R J b).flat_of_injective_of_surjective
    (TauCeti.ColonQuotient.mulColon_injective R J b) (Ideal.Quotient.factor_surjective le_sup_left)

/-- If $`B/J` and $`B/(J + (b))` are flat over {lean}`R`, then $`B/(J : b)` is flat.
The ideal {lean}`J` is arbitrary and the multiplier {lean}`b` need not be regular. -/
theorem flat_quotient_colon_span_singleton (J : Ideal B) (b : B)
    [Module.Flat R (B ⧸ J)] [Module.Flat R (B ⧸ (J ⊔ Ideal.span {b}))] :
    Module.Flat R (B ⧸ J.colon {b}) :=
  (TauCeti.ColonQuotient.exact_mulColon_factorₐ R J b).flat_left_of_injective_of_surjective
    (TauCeti.ColonQuotient.mulColon_injective R J b) (Ideal.Quotient.factor_surjective le_sup_left)

end Ideal

namespace TauCeti

open scoped Pointwise

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- If $`B / (a)` and $`B / (b)` are flat over {lean}`R` and {lean}`b` is a nonzerodivisor on
{lean}`B`, then $`B / (a \cdot b)` is flat over {lean}`R`. Geometrically, this gives closure of
relative effective Cartier divisors under sums over an arbitrary base, without flatness of the
ambient scheme. -/
theorem flat_quotient_span_singleton_mul {a b : B} (hb : IsSMulRegular B b)
    [Module.Flat R (B ⧸ Ideal.span {a})] [Module.Flat R (B ⧸ Ideal.span {b})] :
    Module.Flat R (B ⧸ Ideal.span {a * b}) := by
  have hab : b • Ideal.span {a} = Ideal.span {a * b} := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul,
      Ideal.span_singleton_mul_span_singleton, mul_comm]
  have := Ideal.flat_quotient_smul (R := R) (Ideal.span {a}) hb
  exact Module.Flat.of_linearEquiv (Ideal.quotientEquivAlgOfEq R hab).symm.toLinearEquiv

end TauCeti
