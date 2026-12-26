/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.Subalgebra
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of Lusztig's integral form to the field of fractions

Let $`A = \mathbb{Z}[v, v^{-1}]` and let $`K` be a field with an $`A`-algebra structure, and write
$`U_v` = {name}`TauCeti.QuantizedEnvelopingAlgebra` of $`D` and $`v` for the image $`v \in K` of the
variable. Lusztig's integral form $`U_A = \operatorname{integralForm}(D, K)` is an $`A`-subalgebra
of $`U_v`. This file proves that when $`K` is the field of fractions of $`A`, for instance
$`\mathbb{Q}(v)`, multiplication $`K \otimes_A U_A \to U_v`, $`c \otimes x \mapsto c \cdot x`, is an
isomorphism of $`K`-algebras. So $`U_A` is an $`A`-form of $`U_v`: every element of $`U_v` is a
$`K`-multiple of an element of $`U_A`, and an element of $`K \otimes_A U_A` that vanishes in $`U_v`
is zero.

The spanning half holds more generally. As soon as $`v_i \ne v_i^{-1}` for every $`i`, the divided
powers $`E_i^1`, $`F_i^1` are the generators $`E_i`, $`F_i`, so $`U_A` contains all the generators
of $`U_v` and spans it over $`K`. Over the field of fractions, a spanning $`A`-subalgebra of a
$`K`-algebra is a base change ({name}`Subalgebra.isBaseChange_val`), and
{name}`IsBaseChange.algEquiv` turns this into the isomorphism of algebras.

## Main results

* {forward}`TauCeti.QuantizedEnvelopingAlgebra.adjoin_integralForm_eq_top`,
  {forward}`TauCeti.QuantizedEnvelopingAlgebra.span_integralForm_eq_top`: when $`v_i \ne v_i^{-1}`
  for all $`i`, $`U_A` generates $`U_v` as a $`K`-algebra and spans it as a $`K`-vector space.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.isBaseChange_integralForm`: over the field of
  fractions, the inclusion $`U_A \to U_v` exhibits $`U_v` as the base change of $`U_A` to $`K`.
* {forward}`TauCeti.QuantizedEnvelopingAlgebra.integralFormBaseChangeEquiv`: the resulting
  isomorphism of $`K`-algebras $`K \otimes_A U_A \simeq U_v`.

## References

* G. Lusztig, _Quantum groups at roots of 1_, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial TensorProduct

open scoped nonZeroDivisors

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] (D : CartanDatum ι X Y)
  (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- When $`v_i \ne v_i^{-1}` for every $`i`, Lusztig's integral form $`U_A` generates $`U_v` as a
{lean}`K`-algebra. -/
theorem adjoin_integralForm_eq_top
    (hv : ∀ i,
      laurentParameter K ^ D.symmetrizer i - (laurentParameter K ^ D.symmetrizer i)⁻¹ ≠ 0) :
    Algebra.adjoin K
      (integralForm D K : Set (QuantizedEnvelopingAlgebra D (laurentParameter K))) = ⊤ := by
  refine eq_top_iff.mpr ((adjoin_range_generator D _).symm.le.trans (Algebra.adjoin_mono ?_))
  rintro _ ⟨i | i | y, rfl⟩ <;> simp only [generator_e, generator_f, generator_k, SetLike.mem_coe]
  exacts [e_mem_integralForm (hv i), f_mem_integralForm (hv i), k_mem_integralForm y]

/-- When $`v_i \ne v_i^{-1}` for every $`i`, Lusztig's integral form $`U_A` spans $`U_v` as a
{lean}`K`-vector space. -/
theorem span_integralForm_eq_top
    (hv : ∀ i,
      laurentParameter K ^ D.symmetrizer i - (laurentParameter K ^ D.symmetrizer i)⁻¹ ≠ 0) :
    Submodule.span K
      (integralForm D K : Set (QuantizedEnvelopingAlgebra D (laurentParameter K))) = ⊤ := by
  -- `U_A` is closed under multiplication, so the subalgebra it generates is its `K`-span.
  rw [← Algebra.adjoin_coe_eq_span, adjoin_integralForm_eq_top D K hv, Algebra.top_toSubmodule]

variable [IsFractionRing ℤ[T;T⁻¹] K]

/-- Over the field of fractions {lean}`K` of $`\mathbb{Z}[v, v^{-1}]`, the inclusion of Lusztig's
integral form $`U_A \to U_v` exhibits $`U_v` as the base change of $`U_A` to {lean}`K`. -/
theorem isBaseChange_integralForm :
    IsBaseChange K (integralForm D K).val.toLinearMap :=
  (integralForm D K).isBaseChange_val ℤ[T;T⁻¹]⁰ <| span_integralForm_eq_top D K fun i =>
    ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)).sub_inv_ne_zero

/-- The isomorphism of {lean}`K`-algebras $`K \otimes_A U_A \simeq U_v`,
$`c \otimes x \mapsto c \cdot x`, from the base change of Lusztig's integral form to the field of
fractions {lean}`K` of $`A = \mathbb{Z}[v, v^{-1}]`. -/
noncomputable def integralFormBaseChangeEquiv :
    K ⊗[ℤ[T;T⁻¹]] integralForm D K ≃ₐ[K] QuantizedEnvelopingAlgebra D (laurentParameter K) :=
  (isBaseChange_integralForm D K).algEquiv

/-- The base-change isomorphism sends $`c \otimes x` to $`c \cdot x`. -/
@[simp]
theorem integralFormBaseChangeEquiv_tmul (c : K) (x : integralForm D K) :
    integralFormBaseChangeEquiv D K (c ⊗ₜ x) = c • (x : QuantizedEnvelopingAlgebra D _) :=
  IsBaseChange.algEquiv_tmul _ c x

/-- The inverse of the base-change isomorphism sends an element {lean}`x` of $`U_A` to
$`1 \otimes x`. -/
@[simp]
theorem integralFormBaseChangeEquiv_symm_coe (x : integralForm D K) :
    (integralFormBaseChangeEquiv D K).symm (x : QuantizedEnvelopingAlgebra D _) = 1 ⊗ₜ x :=
  IsBaseChange.algEquiv_symm_apply _ x

end TauCeti.QuantizedEnvelopingAlgebra
