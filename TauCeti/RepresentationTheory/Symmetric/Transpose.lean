/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Symmetrizer
import scripts.DocRoles

set_option doc.verso true

/-!
# The sign automorphism and the transposed tableau

Transposing a $`\mu`-tableau $`t` ({name}`TauCeti.YoungTableau.transpose`) exchanges its rows and
its columns, so it exchanges the row group and the column group of $`t`
({name}`TauCeti.YoungTableau.rowSubgroup_transpose`,
{name}`TauCeti.YoungTableau.colSubgroup_transpose`). In the group algebra $`R[S_n]` the *sign
automorphism* {forward_lean}`ε = TauCeti.signTwist`,
$`\sigma \mapsto \operatorname{sgn}(\sigma) \sigma`, turns the sum over a group into the signed sum
over the same group and back. Together these give the identities

$`\varepsilon(a_t) = b_{t^t}`, $`\varepsilon(b_t) = a_{t^t}`, hence
$`\varepsilon(c_t) = b_{t^t} a_{t^t}`,

between the row symmetrizer $`a_t`, the column antisymmetrizer $`b_t` and the Young symmetrizer
$`c_t = a_t b_t` of $`t` and the corresponding elements of $`t^t`. The last one is the Young
symmetrizer of $`t^t` with its two factors in the opposite order. These identities are the starting
point of the comparison of the Specht module of $`\lambda`, twisted by the sign representation, with
the Specht module of the transposed shape.

The labels of $`t^t` are {forward_lean}`Fin (YoungDiagram.card μ.transpose)`, not
{forward_lean}`Fin (YoungDiagram.card μ)`; the two symmetric groups are identified by
{name}`Equiv.permCongrHom` along {forward_lean}`finCongr (YoungDiagram.card_transpose μ)`, and the
group algebras by {name}`MonoidAlgebra.domCongr` of that isomorphism.

## Main results

* {forward}`TauCeti.YoungTableau.signTwist_rowSymmetrizer`,
  {forward}`TauCeti.YoungTableau.signTwist_columnAntisymmetrizer` and
  {forward}`TauCeti.YoungTableau.signTwist_youngSymmetrizer`: $`\varepsilon(a_t) = b_{t^t}`,
  $`\varepsilon(b_t) = a_{t^t}` and $`\varepsilon(c_t) = b_{t^t} a_{t^t}`.
* {forward}`TauCeti.YoungTableau.signTransposeAlgEquiv`: the same identities read as an isomorphism
  $`\psi` of group algebras from the labels of $`\mu` to those of $`\mu^t`, which is free of
  transports: $`\psi(a_t) = b_{t^t}`, $`\psi(b_t) = a_{t^t}`, and $`\psi \circ \psi` is the
  relabelling from $`\mu` to $`\mu^{tt}`.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 4, §4.1.
-/

public section

namespace TauCeti

namespace YoungTableau

variable {R : Type*} [CommRing R] {μ : YoungDiagram}

/-- *The sign automorphism sends the row symmetrizer of {lean}`t` to the column antisymmetrizer of
$`t^t`*: $`\varepsilon(a_t) = b_{t^t}`, the labels of $`t^t` being read in {lean}`Fin μ.card`. -/
@[simp]
theorem signTwist_rowSymmetrizer (t : YoungTableau μ) :
    signTwist R _ (rowSymmetrizer t) =
      MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_transpose μ)).permCongrHom
        (columnAntisymmetrizer (transpose t)) := by
  ext τ
  obtain ⟨σ, rfl⟩ := (finCongr (YoungDiagram.card_transpose μ)).permCongrHom.surjective τ
  rw [MonoidAlgebra.coeff_domCongr, MulEquiv.symm_apply_apply]
  simp only [coeff_signTwist, rowSymmetrizer_coeff, columnAntisymmetrizer_coeff,
    Equiv.permCongrHom_coe, Equiv.Perm.sign_permCongr]
  by_cases h : σ ∈ colSubgroup (transpose t)
  · simp [h, mem_colSubgroup_transpose.mp h]
  · simp [h, mt mem_colSubgroup_transpose.mpr h]

/-- *The sign automorphism sends the column antisymmetrizer of {lean}`t` to the row symmetrizer of
$`t^t`*: $`\varepsilon(b_t) = a_{t^t}`, the labels of $`t^t` being read in {lean}`Fin μ.card`. -/
@[simp]
theorem signTwist_columnAntisymmetrizer (t : YoungTableau μ) :
    signTwist R _ (columnAntisymmetrizer t) =
      MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_transpose μ)).permCongrHom
        (rowSymmetrizer (transpose t)) := by
  ext τ
  obtain ⟨σ, rfl⟩ := (finCongr (YoungDiagram.card_transpose μ)).permCongrHom.surjective τ
  rw [MonoidAlgebra.coeff_domCongr, MulEquiv.symm_apply_apply]
  simp only [coeff_signTwist, columnAntisymmetrizer_coeff, rowSymmetrizer_coeff,
    Equiv.permCongrHom_coe, Equiv.Perm.sign_permCongr]
  by_cases h : σ ∈ rowSubgroup (transpose t)
  · simp [h, mem_rowSubgroup_transpose.mp h, ← Int.cast_mul]
  · simp [h, mt mem_rowSubgroup_transpose.mpr h]

/-- *The sign automorphism sends the Young symmetrizer of {lean}`t` to the Young symmetrizer of
$`t^t` with its factors in the opposite order*: $`\varepsilon(c_t) = b_{t^t} a_{t^t}`, the labels of
$`t^t` being read in {lean}`Fin μ.card`. -/
@[simp]
theorem signTwist_youngSymmetrizer (t : YoungTableau μ) :
    signTwist R _ (youngSymmetrizer t) =
      MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_transpose μ)).permCongrHom
        (columnAntisymmetrizer (transpose t) * rowSymmetrizer (transpose t)) := by
  rw [youngSymmetrizer_def, map_mul, signTwist_rowSymmetrizer, signTwist_columnAntisymmetrizer,
    map_mul]

/-! ## The sign-transpose isomorphism of group algebras -/

variable (R) in
/-- The *sign-transpose isomorphism* $`\psi` from $`R[S_n]` on the labels of {lean}`μ` to $`R[S_n]`
on the labels of $`\mu^t`: the sign automorphism followed by the identification of the two label
sets, so that $`\psi(\sigma) = \operatorname{sgn}(\sigma) \sigma`. It exchanges row symmetrizers and
column antisymmetrizers. -/
noncomputable def signTransposeAlgEquiv (μ : YoungDiagram) :
    MonoidAlgebra R (Equiv.Perm (Fin μ.card)) ≃ₐ[R]
      MonoidAlgebra R (Equiv.Perm (Fin μ.transpose.card)) :=
  (signTwist R _).trans
    (MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_transpose μ)).permCongrHom).symm

/-- The sign-transpose isomorphism multiplies {lean}`σ` by its sign and reads it on the labels of
$`\mu^t`. -/
@[simp]
theorem signTransposeAlgEquiv_single (σ : Equiv.Perm (Fin μ.card)) (r : R) :
    signTransposeAlgEquiv R μ (MonoidAlgebra.single σ r) =
      MonoidAlgebra.single ((finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom σ)
        (((Equiv.Perm.sign σ : ℤ) : R) * r) := by
  rw [signTransposeAlgEquiv, AlgEquiv.trans_apply, signTwist_single, MonoidAlgebra.domCongr_symm,
    MonoidAlgebra.domCongr_single]
  -- the inverse of conjugation along `finCongr h` is conjugation along `finCongr h.symm`
  rfl

/-- The sign-transpose isomorphism carries $`\operatorname{sgn}(g)\, g` to {lean}`g`, read on the
labels of $`\mu^t`.
-/
theorem signTransposeAlgEquiv_sign_smul_single (g : Equiv.Perm (Fin μ.card)) :
    signTransposeAlgEquiv R μ (((Equiv.Perm.sign g : ℤ) : R) • MonoidAlgebra.single g 1) =
      MonoidAlgebra.single ((finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom g) 1 := by
  rw [map_smul, signTransposeAlgEquiv_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

/-- *The sign-transpose isomorphism sends the row symmetrizer of {lean}`t` to the column
antisymmetrizer of $`t^t`*: $`\psi(a_t) = b_{t^t}`. -/
@[simp]
theorem signTransposeAlgEquiv_rowSymmetrizer (t : YoungTableau μ) :
    signTransposeAlgEquiv R μ (rowSymmetrizer t) = columnAntisymmetrizer (transpose t) := by
  rw [signTransposeAlgEquiv, AlgEquiv.trans_apply, signTwist_rowSymmetrizer,
    AlgEquiv.symm_apply_apply]

/-- *The sign-transpose isomorphism sends the column antisymmetrizer of {lean}`t` to the row
symmetrizer of $`t^t`*: $`\psi(b_t) = a_{t^t}`. -/
@[simp]
theorem signTransposeAlgEquiv_columnAntisymmetrizer (t : YoungTableau μ) :
    signTransposeAlgEquiv R μ (columnAntisymmetrizer t) = rowSymmetrizer (transpose t) := by
  rw [signTransposeAlgEquiv, AlgEquiv.trans_apply, signTwist_columnAntisymmetrizer,
    AlgEquiv.symm_apply_apply]

/-- *The sign-transpose isomorphism sends the Young symmetrizer of {lean}`t` to the Young
symmetrizer of $`t^t` with its factors in the opposite order*: $`\psi(c_t) = b_{t^t} a_{t^t}`. -/
@[simp]
theorem signTransposeAlgEquiv_youngSymmetrizer (t : YoungTableau μ) :
    signTransposeAlgEquiv R μ (youngSymmetrizer t) =
      columnAntisymmetrizer (transpose t) * rowSymmetrizer (transpose t) := by
  rw [youngSymmetrizer_def, map_mul, signTransposeAlgEquiv_rowSymmetrizer,
    signTransposeAlgEquiv_columnAntisymmetrizer]

/-- *Applying the sign-transpose isomorphism twice cancels the signs*, leaving the identification
of the labels of {lean}`μ` with those of $`\mu^{tt}`. -/
@[simp]
theorem signTransposeAlgEquiv_transpose_apply (x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) :
    signTransposeAlgEquiv R μ.transpose (signTransposeAlgEquiv R μ x) =
      MonoidAlgebra.domCongr R R
        (finCongr ((YoungDiagram.card_transpose μ).symm.trans
          (YoungDiagram.card_transpose μ.transpose).symm)).permCongrHom x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ r =>
    simp only [signTransposeAlgEquiv_single, MonoidAlgebra.domCongr_single,
      Equiv.permCongrHom_coe, Equiv.Perm.sign_permCongr, ← mul_assoc, ← Int.cast_mul,
      Int.units_coe_mul_self, Int.cast_one, one_mul]
    -- conjugating along two casts in turn is conjugating along their composite
    congr 1

end YoungTableau

end TauCeti
