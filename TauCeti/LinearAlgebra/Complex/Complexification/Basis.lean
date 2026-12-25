/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import TauCeti.LinearAlgebra.Complex.Complexification
import scripts.DocRoles

set_option doc.verso true

/-!
# The complexification of a real basis

A basis $`(b_i)` of a real vector space $`X` is also a basis of its complexification
$`X_{\mathbb{C}} = X \oplus i X` over $`\mathbb{C}` ({forward}`Module.Basis.complexification`), with
the same vectors $`b_i \in X \subseteq X_{\mathbb{C}}`. The coordinates of $`x + i y` in it are
$`b_i\cdot(x) + i(b_i)\cdot(y)` ({forward}`Module.Basis.complexification_repr_apply`): the complex
coordinates of a vector are read from the real coordinates of its real and imaginary parts. It is
the basis that $`X \subseteq X_{\mathbb{C}}`, a base change of $`X` to $`\mathbb{C}`
({name}`TauCeti.Complexification.isBaseChange`), deduces from $`b` ({name}`IsBaseChange.basis`).

## Main definitions

* {forward}`Module.Basis.complexification`: the basis of $`X_{\mathbb{C}}` over $`\mathbb{C}` with
  the vectors of a real basis of $`X`.
-/

public section

noncomputable section

namespace Module.Basis

open TauCeti TauCeti.Complexification

variable {ι X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The *complexification* of a basis $`(b_i)` of a real vector space {lean}`X`: the basis of its
complexification $`X_{\mathbb{C}}` over $`\mathbb{C}` with the same vectors $`b_i`, deduced from
{lean}`b` by the base change $`X \subseteq X_{\mathbb{C}}`
({name}`TauCeti.Complexification.isBaseChange`). -/
def complexification (b : Basis ι ℝ X) : Basis ι ℂ (Complexification X) :=
  (Complexification.isBaseChange X).basis b

@[simp]
theorem complexification_apply (b : Basis ι ℝ X) (i : ι) :
    b.complexification i = Complexification.ofReal (b i) := by
  rw [complexification]
  simpa using (Complexification.isBaseChange X).basis_apply b i

/-- The coordinates of $`x + i y` in the complexification of a real basis {lean}`b` are
$`b_i\cdot(x) + i(b_i)\cdot(y)`. -/
@[simp]
theorem complexification_repr_apply (b : Basis ι ℝ X) (z : Complexification X) (i : ι) :
    b.complexification.repr z i = b.repr z.re i + Complex.I * b.repr z.im i := by
  have h : ∀ x : X, b.complexification.repr (Complexification.ofReal x) i = b.repr x i :=
    fun x ↦ by
      rw [complexification]
      simpa using (Complexification.isBaseChange X).basis_repr_comp_apply b x i
  conv_lhs => rw [← re_add_I_smul_im z]
  rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  exact congrArg₂ _ (h _) (congrArg _ (h _))

theorem complexification_coord_apply (b : Basis ι ℝ X) (z : Complexification X) (i : ι) :
    b.complexification.coord i z = b.coord i z.re + Complex.I * b.coord i z.im :=
  complexification_repr_apply b z i

end Module.Basis
